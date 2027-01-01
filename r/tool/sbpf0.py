pass 
import struct ,sys 
M64 =(1 <<64 )-1 
def s64 (x ):return x -(1 <<64 )if x >>63 else x 
def s32 (x ):x &=0xFFFFFFFF ;return x -(1 <<32 )if x >>31 else x 
def murmur3_32 (data ,seed =0 ):
    c1 ,c2 =0xcc9e2d51 ,0x1b873593 ;h =seed ;n =len (data )//4 
    rol =lambda x ,r :((x <<r )|(x >>(32 -r )))&0xFFFFFFFF 
    for i in range (n ):
        k =struct .unpack_from ("<I",data ,i *4 )[0 ];k =(k *c1 )&0xFFFFFFFF ;k =rol (k ,15 );k =(k *c2 )&0xFFFFFFFF 
        h ^=k ;h =rol (h ,13 );h =(h *5 +0xe6546b64 )&0xFFFFFFFF 
    tail =data [n *4 :];k =0 
    for i ,b in enumerate (tail ):k |=b <<(8 *i )
    if tail :k =(k *c1 )&0xFFFFFFFF ;k =rol (k ,15 );k =(k *c2 )&0xFFFFFFFF ;h ^=k 
    h ^=len (data );h ^=h >>16 ;h =(h *0x85ebca6b )&0xFFFFFFFF ;h ^=h >>13 ;h =(h *0xc2b2ae35 )&0xFFFFFFFF ;h ^=h >>16 
    return h 

class Elf :
    def __init__ (self ,raw ):
        self .raw =bytearray (raw )
        e_shoff =struct .unpack_from ("<Q",raw ,0x28 )[0 ];e_shentsize ,e_shnum ,e_shstrndx =struct .unpack_from ("<HHH",raw ,0x3A )
        self .entry =struct .unpack_from ("<Q",raw ,0x18 )[0 ];self .flags =struct .unpack_from ("<I",raw ,0x30 )[0 ]
        sh =[]
        for i in range (e_shnum ):
            name ,typ ,flags ,addr ,off ,size ,link ,info ,align ,entsize =struct .unpack_from ("<IIQQQQIIQQ",raw ,e_shoff +i *e_shentsize )
            sh .append (dict (name =name ,type =typ ,addr =addr ,off =off ,size =size ,link =link ,entsize =entsize ))
        strtab =sh [e_shstrndx ]
        def nm (o ):
            e =raw .index (b"\0",strtab ["off"]+o );return raw [strtab ["off"]+o :e ].decode ()
        for s in sh :s ["n"]=nm (s ["name"])
        self .sh ={s ["n"]:s for s in sh }
        t =self .sh [".text"];self .text_off ,self .text_size ,self .text_addr =t ["off"],t ["size"],t ["addr"]
        self .syscall_at ={}
        self .relocs =[]
        dynsym ,dynstr =self .sh .get (".dynsym"),self .sh .get (".dynstr")
        rel =self .sh .get (".rel.dyn")
        if rel :
            for i in range (rel ["size"]//16 ):
                r_off ,r_info =struct .unpack_from ("<QQ",raw ,rel ["off"]+i *16 );typ ,sym =r_info &0xFFFFFFFF ,r_info >>32 
                self .relocs .append ((r_off ,typ ,sym ))
                if typ ==8 :
                    if self .text_off <=r_off <self .text_off +self .text_size :
                        lo =struct .unpack_from ("<I",self .raw ,r_off +4 )[0 ];hi =struct .unpack_from ("<I",self .raw ,r_off +12 )[0 ]
                        v =(hi <<32 )|lo 
                        if v <0x100000000 :v +=0x100000000 
                        struct .pack_into ("<I",self .raw ,r_off +4 ,v &0xFFFFFFFF );struct .pack_into ("<I",self .raw ,r_off +12 ,v >>32 )
                    else :
                        v =struct .unpack_from ("<I",self .raw ,r_off +4 )[0 ]+0x100000000 
                        struct .pack_into ("<Q",self .raw ,r_off ,v )
                elif typ ==10 :
                    st_name ,st_info ,st_other ,st_shndx ,st_value ,st_size =struct .unpack_from ("<IBBHQQ",raw ,dynsym ["off"]+sym *24 )
                    e =raw .index (b"\0",dynstr ["off"]+st_name );name =raw [dynstr ["off"]+st_name :e ].decode ()
                    pc =(r_off -self .text_off )//8 
                    if (st_info &0xF )==2 and st_value !=0 :
                        self .syscall_at [pc ]=("fn",(st_value -self .text_addr )//8 )
                    else :
                        self .syscall_at [pc ]=("sys",name )
        self .entry_pc =(self .entry -self .text_addr )//8 
    def insn (self ,pc ):
        o =self .text_off +pc *8 
        op ,regs ,off ,imm =struct .unpack_from ("<BBhi",self .raw ,o )
        return op ,regs &0xF ,regs >>4 ,off ,imm 

class Fault (Exception ):pass 

class Vm :
    STACK ,HEAP ,INPUT ,PROG =0x200000000 ,0x300000000 ,0x400000000 ,0x100000000 
    def __init__ (self ,elf ,inp ,cu =200000 ,trace =False ):
        self .elf =elf ;self .inp =bytearray (inp );self .stack =bytearray (4096 *64 *2 );self .heap =bytearray (32768 )
        self .r =[0 ]*11 ;self .r [1 ]=self .INPUT ;self .r [10 ]=self .STACK +4096 ;self .pc =elf .entry_pc ;self .frames =[]
        self .cu =cu ;self .used =0 ;self .trace =[]if trace else None ;self .logs =[];self .loads =[];self .stores =[]
    def region (self ,a ,n ,write ):
        if self .STACK <=a and a +n <=self .STACK +len (self .stack ):
            off =a -self .STACK 
            if (off //4096 )%2 ==1 or ((off +n -1 )//4096 )%2 ==1 :raise Fault (f"stack gap {a :#x}")
            return self .stack ,off 
        if self .INPUT <=a and a +n <=self .INPUT +len (self .inp ):return self .inp ,a -self .INPUT 
        if self .HEAP <=a and a +n <=self .HEAP +len (self .heap ):return self .heap ,a -self .HEAP 
        if not write and self .PROG <=a and a +n <=self .PROG +len (self .elf .raw ):return self .elf .raw ,a -self .PROG 
        raise Fault (f"access violation {a :#x} len {n } write {write } pc {self .pc }")
    def ld (self ,a ,n ):
        b ,o =self .region (a ,n ,False );v =int .from_bytes (b [o :o +n ],"little")
        if self .trace is not None :self .loads .append ((self .pc ,a ,n ,v ))
        return v 
    def st (self ,a ,n ,v ):
        b ,o =self .region (a ,n ,True );b [o :o +n ]=(v &((1 <<(8 *n ))-1 )).to_bytes (n ,"little")
        if self .trace is not None :self .stores .append ((self .pc ,a ,n ,v &((1 <<(8 *n ))-1 )))
    def syscall (self ,name ):
        r =self .r 
        if name =="sol_log_":self .logs .append (bytes (self .mem (r [1 ],r [2 ])).decode (errors ="replace"));r [0 ]=0 
        elif name =="sol_memcpy_":d =self .mem (r [2 ],r [3 ]);self .put (r [1 ],d );r [0 ]=0 
        elif name =="sol_memmove_":d =self .mem (r [2 ],r [3 ]);self .put (r [1 ],d );r [0 ]=0 
        elif name =="sol_memset_":self .put (r [1 ],bytes ([r [2 ]&255 ])*r [3 ]);r [0 ]=0 
        elif name =="sol_memcmp_":
            a ,b =self .mem (r [1 ],r [3 ]),self .mem (r [2 ],r [3 ]);res =0 
            for x ,y in zip (a ,b ):
                if x !=y :res =x -y ;break 
            self .st (r [4 ],4 ,res &0xFFFFFFFF );r [0 ]=0 
        elif name in ("abort","sol_panic_"):raise Fault ("abort/panic")
        else :raise Fault (f"syscall {name } not modelled")
    def mem (self ,a ,n ):
        if n ==0 :return b""
        b ,o =self .region (a ,n ,False );return bytes (b [o :o +n ])
    def put (self ,a ,d ):
        if not d :return 
        b ,o =self .region (a ,len (d ),True );b [o :o +len (d )]=d 
    def step1 (self ):
        r =self .r ;e =self .elf 
        if self .used >=self .cu :raise Fault ("out of compute")
        pc =self .pc ;op ,dst ,src ,off ,imm =e .insn (pc );self .used +=1 
        if self .trace is not None :self .trace .append (pc )
        self .pc =pc +1 ;cls =op &7 
        if op ==0x18 :
            _ ,_ ,_ ,_ ,imm2 =e .insn (pc +1 );r [dst ]=((imm2 &0xFFFFFFFF )<<32 )|(imm &0xFFFFFFFF );self .pc =pc +2 ;return None 
        if cls ==1 :
            n ={0x61 :4 ,0x69 :2 ,0x71 :1 ,0x79 :8 }[op ];r [dst ]=self .ld ((r [src ]+off )&M64 ,n );return None 
        if cls ==2 :
            n ={0x62 :4 ,0x6a :2 ,0x72 :1 ,0x7a :8 }[op ];self .st ((r [dst ]+off )&M64 ,n ,imm &M64 );return None 
        if cls ==3 :
            n ={0x63 :4 ,0x6b :2 ,0x73 :1 ,0x7b :8 }[op ];self .st ((r [dst ]+off )&M64 ,n ,r [src ]);return None 
        if cls in (4 ,7 ):
            is64 =cls ==7 ;code =op >>4 ;b =(imm &M64 )if not (op &8 )else r [src ];a =r [dst ]
            if code ==0xd :
                if op ==0xd4 :r [dst ]=a &((1 <<imm )-1 )if imm <64 else a 
                else :r [dst ]=int .from_bytes ((a &((1 <<imm )-1 )).to_bytes (imm //8 ,"little"),"big")
                return None 
            if not is64 :a &=0xFFFFFFFF ;b &=0xFFFFFFFF 
            mask =M64 if is64 else 0xFFFFFFFF ;sh =63 if is64 else 31 
            if code ==0 :v =a +b 
            elif code ==1 :v =a -b 
            elif code ==2 :v =a *b 
            elif code ==3 :
                if b ==0 :raise Fault ("div by zero")
                v =a //b 
            elif code ==4 :v =a |b 
            elif code ==5 :v =a &b 
            elif code ==6 :v =a <<(b &sh )
            elif code ==7 :v =a >>(b &sh )
            elif code ==8 :v =-a 
            elif code ==9 :
                if b ==0 :raise Fault ("div by zero")
                v =a %b 
            elif code ==0xa :v =a ^b 
            elif code ==0xb :v =b 
            elif code ==0xc :v =(s64 (a )if is64 else s32 (a ))>>(b &sh )
            else :raise Fault (f"bad alu {op :#x}")
            v &=mask 
            if not is64 and code in (0 ,1 ,2 ):v =s32 (v )&M64 
            r [dst ]=v ;return None 
        if cls ==5 :
            code =op >>4 
            if op ==0x05 :self .pc =pc +1 +off ;return None 
            if op ==0x85 :
                if pc in e .syscall_at :
                    kind ,what =e .syscall_at [pc ]
                    if kind =="sys":self .syscall (what );return None 
                    tgt =what 
                elif src ==1 :tgt =pc +1 +imm 
                else :raise Fault (f"call with unknown key {imm :#x} at {pc }")
                if len (self .frames )+1 >=64 :raise Fault ("call depth")
                self .frames .append ((r [6 ],r [7 ],r [8 ],r [9 ],r [10 ],pc +1 ));r [10 ]=(r [10 ]+8192 )&M64 ;self .pc =tgt ;return None 
            if op ==0x8d :
                tgt =(r [imm &0xF ]-self .PROG -e .text_addr )//8 
                self .frames .append ((r [6 ],r [7 ],r [8 ],r [9 ],r [10 ],pc +1 ));r [10 ]=(r [10 ]+8192 )&M64 ;self .pc =tgt ;return None 
            if op ==0x95 :
                if not self .frames :return (r [0 ],)
                r [6 ],r [7 ],r [8 ],r [9 ],r [10 ],self .pc =self .frames .pop ();return None 
            a =r [dst ];b =(imm &M64 )if not (op &8 )else r [src ]
            t ={1 :a ==b ,2 :a >b ,3 :a >=b ,4 :(a &b )!=0 ,5 :a !=b ,6 :s64 (a )>s64 (b ),7 :s64 (a )>=s64 (b ),
            0xa :a <b ,0xb :a <=b ,0xc :s64 (a )<s64 (b ),0xd :s64 (a )<=s64 (b )}[code ]
            if t :self .pc =pc +1 +off 
            return None 
        raise Fault (f"bad opcode {op :#x} at {pc }")


    def run (self ):
        while True :
            x =self .step1 ()
            if x is not None :return x [0 ]

def serialize (accounts ,data ,program_id ):
    pass 
    out =bytearray (struct .pack ("<Q",len (accounts )));offs =[]
    for a in accounts :
        if isinstance (a ,tuple ):out +=bytes ([a [1 ]])+bytes (7 );offs .append (None );continue 
        offs .append (len (out ))
        out +=bytes ([0xFF ,a .get ("signer",0 ),a .get ("writable",0 ),a .get ("executable",0 )])+bytes (4 )
        out +=a ["key"]+a ["owner"]+struct .pack ("<QQ",a ["lamports"],len (a ["data"]))+a ["data"]+bytes (10240 )
        out +=bytes ((-len (out ))%8 )+struct .pack ("<Q",a .get ("rent_epoch",M64 ))
    out +=struct .pack ("<Q",len (data ))+data +program_id 
    return bytes (out ),offs 
