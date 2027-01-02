pass 
import struct ,copy 
from gen import ALU ,JC ,LDW ,STW ,SXW ,INPUT ,lit ,sx ,num ,V ,insn_lean ,fact_value ,sp_alu 
from sbpf0 import Elf ,M64 


def s64 (x ):
    return x -(1 <<64 )if x >>63 else x 


def fold64 (name ,a ,b ):
    if name =="add":return (a +b )&M64 
    if name =="sub":return (a -b )&M64 
    if name =="mul":return (a *b )&M64 
    if name =="or":return a |b 
    if name =="and":return a &b 
    if name =="xor":return a ^b 
    if name =="lsh":return (a <<(b &63 ))&M64 
    if name =="rsh":return a >>(b &63 )
    if name =="mov":return b 
    return None 


def fold32 (name ,a ,b ):
    a32 ,b32 =a &0xFFFFFFFF ,b &0xFFFFFFFF 
    sxt =lambda r :(r |0xFFFFFFFF00000000 )if r >>31 else r 
    if name =="add":return sxt ((a32 +b32 )&0xFFFFFFFF )
    if name =="sub":return sxt ((a32 -b32 )&0xFFFFFFFF )
    if name =="mul":return sxt ((a32 *b32 )&0xFFFFFFFF )
    if name =="or":return a32 |b32 
    if name =="and":return a32 &b32 
    if name =="xor":return a32 ^b32 
    if name =="lsh":return (a32 <<(b32 &31 ))&0xFFFFFFFF 
    if name =="rsh":return a32 >>(b32 &31 )
    if name =="mov":return b32 
    return None 


def jcc (name ,a ,b ):
    return {"eq":a ==b ,"gt":a >b ,"ge":a >=b ,"set":(a &b )!=0 ,"ne":a !=b ,"sgt":s64 (a )>s64 (b ),
    "sge":s64 (a )>=s64 (b ),"lt":a <b ,"le":a <=b ,"slt":s64 (a )<s64 (b ),"sle":s64 (a )<=s64 (b )}[name ]


class Stop (Exception ):
    pass 


class St :
    pass 
    def __init__ (self ,pc ):
        self .pc ,self .k =pc ,0 
        self .reg =[V (f"r{i }")for i in range (11 )]
        self .reg [1 ]=V (lit (INPUT ),const =INPUT ,ptr =(0 ,None ))
        self .reg [10 ]=V ("r10",sp =0 )
        self .data ="inp"
        self .steps ,self .states ,self .hyps =[],[],[]
        self .known ={}
        self .maxc ,self .syms =0 ,{}
        self .writes =[]
        self .slots ={}
        self .dirs =""

    def fork (self ):
        s =copy .copy (self )
        s .reg =list (self .reg );s .steps =list (self .steps );s .states =list (self .states );s .hyps =list (self .hyps )
        s .known =dict (self .known );s .syms =dict (self .syms );s .writes =list (self .writes );s .slots =dict (self .slots )
        return s 

    def state (self ):
        r =" ".join (f"({v .lean })"for v in self .reg )
        mem ="m"if self .data =="inp"else f"(withIn m {self .data })"
        return f"(mkSt {r } {self .pc } (c - Int64.ofNat {self .k }) #[] {mem })"


class Explorer :
    def __init__ (self ,elf_bytes ,forced =None ,max_steps =400 ,max_leaves =400 ,facts =None ):
        self .raw =bytes (elf_bytes )
        self .elf =Elf (elf_bytes )
        self .forced =forced or {}
        self .facts =facts or {}
        self .max_steps ,self .max_leaves =max_steps ,max_leaves 
        self .code ={}
        self .leaves =[]
        self .arr ={}

    def access (self ,s ,base ,off ,w ):
        if base .ptr is None :raise Stop (f"access through {base .lean [:60 ]}")
        cst ,sym =base .ptr 
        tot =cst +off 
        if sym is None :
            if tot <0 :raise Stop ("below the input")
            s .maxc =max (s .maxc ,tot +w )
            addr ,offn ,ha =lit (INPUT +tot ),str (tot ),"(by decide)"
        else :
            if cst <0 or off <0 :raise Stop ("symbolic address with a negative offset")
            s .syms [sym .lean ]=max (s .syms .get (sym .lean ,0 ),cst +off +w )
            addr =f"{base .lean } + {lit (off )}"
            offn =f"({sym .lean }).toNat + {cst +off }"
            ha =f"(addr_rel ({sym .lean }) {off } (by omega))"if cst ==0 else f"(addr_rel2 ({sym .lean }) {cst } {off } (by omega))"
        hb =f"(by show {offn } + {w } ≤ ({s .data }).size; first | omega | (simp only [size_writeBytesLE]; omega))"
        return addr ,offn ,ha ,hb 

    def mem_lemma (self ,s ,kind ,w ):
        if s .data =="inp":return f"{kind }_input L .b{w }"
        return f"{kind }_input_w L {s .data } .b{w }"

    def explore (self ,entry =None ):
        work =[St (self .elf .entry_pc if entry is None else entry )]
        while work :
            s =work .pop ()
            try :
                while True :
                    if s .k >=self .max_steps :raise Stop ("step limit")
                    self .arr .setdefault (s .pc ,[]).append ((getattr (s ,'prev',None ),list (s .reg ),s .data ,dict (s .slots )))
                    nxt =self .step (s )
                    if nxt =="halt":break 
                    if nxt is not None :
                        if len (self .leaves )+len (work )>=self .max_leaves :raise Stop ("leaf limit")
                        work .append (nxt )
            except Stop as e :
                self .leaves .append (("stop",s ,str (e )))
        return self 

    def step (self ,s ):
        pass 
        e =self .elf 
        pc ,k =s .pc ,s .k 
        op ,dst ,src ,off ,imm =e .insn (pc )
        rop ,rregs ,roff ,rimm =struct .unpack_from ("<BBhi",self .raw ,e .text_off +pc *8 )
        cls =op &7 
        if op in (0x85 ,0x8d ):raise Stop ("call")
        if op ==0x18 :
            raw_imm =((struct .unpack_from ("<I",self .raw ,e .text_off +pc *8 +12 )[0 ])<<32 )|(rimm &0xFFFFFFFF )
            imm2 =e .insn (pc +1 )[4 ]
            if raw_imm !=(((imm2 &0xFFFFFFFF )<<32 )|(imm &0xFFFFFFFF )):raise Stop ("relocated constant")
        elif rimm !=imm :raise Stop ("relocated instruction")
        ins =insn_lean (self .raw ,e .text_off ,pc )
        H =f"(cu_pos c {k } NSTEPS hc (by decide) (by decide)) (pc_lt hN (show ({pc } : Nat) < NSLOTS by decide)) (hcode {pc } _ rfl)"
        tail =f"(cu_next c {k }) rfl"
        R =s .reg 
        pre =s .state ()
        other =None 
        if op ==0x18 :
            R [dst ]=V (lit (raw_imm ),const =raw_imm )
            step ,npc =f"step_lddw {H } {tail }",pc +2 
        elif cls ==1 and R [src ].sp is not None :
            k_ =R [src ].sp -off 
            if LDW [op ]!=8 or k_ not in s .slots :raise Stop ("stack load")
            R [dst ]=s .slots [k_ ]
            step ,npc ="stack",pc +1 
        elif cls ==3 and R [dst ].sp is not None :
            k_ =R [dst ].sp -off 
            if SXW [op ]!=8 or not (8 <=k_ <=4096 )or k_ %8 or any (j !=k_ and abs (j -k_ )<8 for j in s .slots ):
                raise Stop ("stack store")
            s .slots [k_ ]=R [src ]
            step ,npc ="stack",pc +1 
        elif cls ==1 :
            w =LDW [op ]
            addr ,offn ,ha ,hb =self .access (s ,R [src ],off ,w )
            val =V (f"rd .b{w } {s .data } ({offn })")
            fv =fact_value (self .facts ,val .lean )if s .data =="inp"else None 
            if fv :val =fv [0 ]
            step =(f"step_ldx {H } (a := {addr }) (v := {val .lean }) rfl ({self .mem_lemma (s ,'load',w )} _ ({offn }) {ha } {hb }) {tail }")
            R [dst ]=val 
            npc =pc +1 
        elif cls in (2 ,3 ):
            w =(STW if cls ==2 else SXW )[op ]
            addr ,offn ,ha ,hb =self .access (s ,R [dst ],off ,w )
            x_lean =lit (sx (imm ))if cls ==2 else R [src ].lean 
            lem_m =self .mem_lemma (s ,"store",w )
            s .writes .append ((offn ,w ,x_lean ))
            s .data =f"(writeBytesLE {s .data } ({offn }) .b{w } ({x_lean }))"
            lem ="step_stImm"if cls ==2 else "step_stx"
            step =f"{lem } {H } (a := {addr }) (x := {x_lean }) rfl rfl ({lem_m } _ _ ({offn }) {ha } {hb }) {tail }"
            npc =pc +1 
        elif cls in (4 ,7 ):
            is64 =cls ==7 
            code =op >>4 
            if code ==0xd :raise Stop ("endian")
            isimm =not (op &8 )
            a =R [dst ]
            b =V (lit (sx (imm )),const =sx (imm ))if isimm else R [src ]
            name =ALU [code ]
            const ,ptr =None ,None 
            if b .const is not None and (a .const is not None or name =="mov"):
                const =(fold64 if is64 else fold32 )(name ,a .const or 0 ,b .const )
            par =lambda t :t if " "not in t else f"({t })"
            if not is64 :
                lean =f"(evalAlu32 .v0 .{name } {'true'if isimm else 'false'} ({a .lean }) ({b .lean })).get!"
            elif name =="mov":
                lean ,ptr =b .lean ,b .ptr 
            elif name =="add":
                lean =f"{par (a .lean )} + {par (b .lean )}"
                if a .ptr and a .ptr [1 ]is None and b .const is not None :
                    ptr =(a .ptr [0 ]+s64 (b .const ),None )
                elif a .ptr ==(0 ,None )and b .ptr is None and b .const is None :
                    ptr =(0 ,b )
                elif a .ptr and a .ptr [1 ]is not None and a .ptr [0 ]==0 and b .const is not None and 0 <b .const <2 **31 :
                    ptr =(b .const ,a .ptr [1 ])
                elif b .ptr ==(0 ,None )and a .ptr is None and a .const is None :
                    raise Stop ("address built the other way round")
            elif name in ("sub","mul","or","and","xor"):
                sym ={"sub":"-","mul":"*","or":"|||","and":"&&&","xor":"^^^"}[name ]
                lean =f"{par (a .lean )} {sym } {par (b .lean )}"
            elif name in ("lsh","rsh"):
                lean =f"{par (a .lean )} {'<<<'if name =='lsh'else '>>>'} ({par (b .lean )} &&& 63)"
            elif name =="neg":
                lean =f"0 - {par (a .lean )}"
            else :
                lean =f"(evalAlu64 .v0 .{name } {'true'if isimm else 'false'} ({a .lean }) ({b .lean })).get!"
            if ptr is not None and ptr [1 ]is None :
                const =INPUT +ptr [0 ]
                if ptr [0 ]<0 :raise Stop ("address below the input")
            if const is not None :
                lean =lit (const )
                if ptr is None and INPUT <=const <INPUT +2 **31 :ptr =(const -INPUT ,None )
            v =V (lean ,const =const ,ptr =ptr )
            spv =sp_alu ("r10",name ,is64 ,a ,b ,s64 )
            if spv =="out":raise Stop ("stack address out of the frame")
            if spv :v =spv [0 ]
            lem =("step_alu64"if is64 else "step_alu32")+("Imm"if isimm else "Reg")
            step =f"{lem } {H } (v := {v .lean }) (by rw [hv]; rfl) {tail }"
            R [dst ]=v 
            npc =pc +1 
        elif op ==0x05 :
            step ,npc =f"step_ja {H } {tail }",pc +1 +off 
        elif op ==0x95 :
            s .steps .append (f"step_exit_top {H } rfl {tail }")
            s .states .append (pre )
            self .code [pc ]=ins 
            s .k +=1 
            s .final =s .state ()
            self .leaves .append (("halt",s ,R [0 ].lean ))
            return "halt"
        else :
            code =op >>4 
            if (op &7 )!=5 :raise Stop ("32-bit branch")
            isimm =not (op &8 )
            a =R [dst ]
            b =V (lit (sx (imm )),const =sx (imm ))if isimm else R [src ]
            cname =JC [code ]
            lem ="step_jcc64Imm"if isimm else "step_jcc64Reg"
            key =(cname ,a .lean ,b .lean )
            flip =({"eq":"ne","ne":"eq"}.get (cname ),a .lean ,b .lean )
            stmt =lambda t :f"evalJcc64 .{cname } ({a .lean }) ({b .lean }) = {'true'if t else 'false'}"
            if a .const is not None and b .const is not None :
                t ,ht =jcc (cname ,a .const ,b .const ),"(by decide)"
            elif key in s .known :
                ht ,t =s .known [key ]
            elif flip in s .known :
                h0 ,t0 =s .known [flip ]
                t ,ht =(not t0 ),f"(jcc_flip_{flip [0 ]} {h0 })"
            elif pc in self .forced :
                t =self .forced [pc ]
                ht =f"hb{k }"
                s .hyps .append ((ht ,stmt (t ),pc ));s .known [key ]=(ht ,t )
            else :

                ht =f"hb{k }"
                other =s .fork ()
                other .hyps .append ((ht ,stmt (True ),pc ));other .known [key ]=(ht ,True )
                other .steps .append (f"{lem } {H } (t := true) {ht } {tail }");other .states .append (pre )
                other .pc ,other .k ,other .dirs =pc +1 +off ,k +1 ,s .dirs +"T"
                other .prev =pc 
                s .hyps .append ((ht ,stmt (False ),pc ));s .known [key ]=(ht ,False )
                s .dirs +="F"
                t =False 
            step =f"{lem } {H } (t := {'true'if t else 'false'}) {ht } {tail }"
            npc =pc +1 +off if t else pc +1 
        self .code [pc ]=ins 
        s .steps .append (step );s .states .append (pre )
        s .pc ,s .k ,s .prev =npc ,k +1 ,pc 
        return other 


def theorem (name ,kind ,s ,nslots ,code_name ="code"):
    pass 
    n =s .k 
    hy =[f"(hv : prog.version = .v0) (hN : prog.numSlots = {nslots })",
    f"(hcode : ∀ pc i, {code_name } pc = some i → prog.insns[pc]! = some i)",
    f"(L : Layout m inp) (hc : ({n } : Int) ≤ c.toInt)",
    f"(hsz : {s .maxc } ≤ inp.size)"]
    for i ,(t ,mx )in enumerate (s .syms .items ()):
        hy .append (f"(hs{i } : ({t }).toNat + {mx } ≤ inp.size) (hr{i } : ({t }).toNat + {mx } < 2 ^ 32)")
    for hn ,st ,pc in s .hyps :
        hy .append (f"({hn } : {st })")
    out =[f"theorem {name } (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) (f : Nat)",
    "    (r0 r2 r3 r4 r5 r6 r7 r8 r9 r10 : UInt64)"]
    out +=["    "+h for h in hy ]
    first =s .states [0 ]if s .states else s .state ()
    if kind =="halt":
        out .append (f"    : runFuel prog sys (f + {n }) {first }\n      = .halt .ok {s .final } := by")
    else :
        out .append (f"    : runFuel prog sys (f + {n }) {first }\n      = runFuel prog sys f {s .state ()} := by")
    states =s .states +[s .final if kind =="halt"else s .state ()]
    for i ,st in enumerate (s .steps ):
        st =st .replace ("NSTEPS",str (n )).replace ("NSLOTS",str (nslots ))
        if kind =="halt"and i ==n -1 :
            out .append (f"  exact run_halt\n    ({st })")
        else :
            out .append (f"  refine run_cont (st' := {states [i +1 ]})\n    ({st }) ?_")
    if kind !="halt":
        out .append ("  rfl")
    return "\n".join (out )+"\n"
