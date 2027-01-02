pass 
import re ,struct ,copy 
from gen import ALU ,JC ,LDW ,STW ,SXW ,INPUT ,lit ,sx ,num ,V ,insn_lean ,fact_value ,sp_alu 
from sym import Explorer ,Stop ,fold64 ,fold32 ,jcc ,s64 
from sbpf0 import M64 

GENERIC =re .compile (r"\b(x\d+|d|r\d+)\b")


class B :
    pass 
    def __init__ (self ,pc ,reg ,data ,slots =None ):
        self .pc ,self .k ,self .reg ,self .data ,self .known =pc ,0 ,list (reg ),data ,{}
        self .slots =dict (slots or {})
        self .slot_proof ={k :f"hsl{k }"for k in self .slots }
        self .m ,self .stk ,self .Lp ,self .Fp ="m","stk","L","F"

    def fork (self ):
        s =copy .copy (self );s .reg =list (self .reg );s .known =dict (self .known )
        s .slots =dict (self .slots );s .slot_proof =dict (self .slot_proof );return s 

    def cu (self ):
        return "c"if self .k ==0 else f"(c - Int64.ofNat {self .k })"

    def state (self ):
        r =" ".join (f"({v .lean })"for v in self .reg )
        return f"(mkSt {r } {self .pc } {self .cu ()} #[] (withIn {self .m } {self .data }))"


class Blocks :
    def __init__ (self ,elf_bytes ,forced ,nslots ,prefix ="blk",extra_cuts =(),facts =None ):
        self .raw ,self .forced ,self .nslots ,self .prefix =bytes (elf_bytes ),forced ,nslots ,prefix 
        self .facts =facts or {}
        self .ex =Explorer (elf_bytes ,forced =forced ,max_leaves =100000 ,facts =self .facts ).explore ()
        self .elf =self .ex .elf 
        self .entry =self .elf .entry_pc 
        self .code ={}
        self .maxc ,self .syms =0 ,{}
        self .blk ={}
        self .order =[]
        joins ={pc for pc ,a in self .ex .arr .items ()if len ({x [0 ]for x in a })>=2 }
        self .cuts =joins |{self .entry }|set (extra_cuts )
        for pc in sorted (self .cuts ):pass 


    def start (self ,pc ):
        if pc ==self .entry :
            reg =[V (f"x{i }")for i in range (11 )]
            reg [1 ]=V (lit (INPUT ),const =INPUT ,ptr =(0 ,None ))
            reg [10 ]=V ("x10",sp =0 )
            return reg ,"inp",{}
        arr =self .ex .arr [pc ]
        reg =[]
        for i in range (11 ):
            terms ={a [1 ][i ].lean for a in arr }
            v =arr [0 ][1 ][i ]
            if i !=10 and len (terms )==1 and not GENERIC .search (v .lean ):reg .append (v )
            else :reg .append (V (f"x{i }",sp =0 if i ==10 else None ))
        datas ={a [2 ]for a in arr }
        slots ={}
        for k in set .intersection (*[set (a [3 ])for a in arr ]):
            terms ={a [3 ][k ].lean for a in arr }
            v =arr [0 ][3 ][k ]
            slots [k ]=v if len (terms )==1 and not GENERIC .search (v .lean )else V (f"s{k }")
        return reg ,(arr [0 ][2 ]if len (datas )==1 else "d"),slots 

    def access (self ,s ,base ,off ,w ):
        if base .ptr is None :raise Stop (f"access through {base .lean [:50 ]}")
        cst ,sym =base .ptr 
        tot =cst +off 
        if sym is None :
            if tot <0 :raise Stop ("below the input")
            self .maxc =max (self .maxc ,tot +w )
            addr ,offn ,ha =lit (INPUT +tot ),str (tot ),"(by decide)"
        else :
            if cst <0 or off <0 :raise Stop ("symbolic address with a negative offset")
            if GENERIC .search (sym .lean ):raise Stop ("address from a value of this block")
            self .syms [sym .lean ]=max (self .syms .get (sym .lean ,0 ),cst +off +w )
            addr =f"{base .lean } + {lit (off )}"
            offn =f"({sym .lean }).toNat + {cst +off }"
            ha =f"(addr_rel ({sym .lean }) {off } (by omega))"if cst ==0 else f"(addr_rel2 ({sym .lean }) {cst } {off } (by omega))"
        hb =f"(by show {offn } + {w } ≤ ({s .data }).size; first | omega | (simp only [size_writeBytesLE]; omega))"
        return addr ,offn ,ha ,hb 

    def head (self ,s ):
        cu ="(cu_pos0 c NSTEPS hc (by decide))"if s .k ==0 else f"(cu_pos c {s .k } NSTEPS hc (by decide) (by decide))"
        nxt ="(cu_next0 c)"if s .k ==0 else f"(cu_next c {s .k })"
        return f"{cu } (pc_lt hN (show ({s .pc } : Nat) < {self .nslots } by decide)) (hcode {s .pc } _ rfl)",f"{nxt } rfl"

    def walk (self ,s ,first =True ):
        pass 
        steps =[]
        while True :
            if s .pc in self .cuts and not first :
                q =self .gen (s .pc )
                if q ["needsF"]:self .cur_needsF =True 
                if q ["thmF"]:self .cur_thmF =True 
                args =[s .reg [i ].lean for i in q ["generic"]]+[s .slots [k ].lean for k in q ["slotgeneric"]]
                args +=[s .data ]if q ["data"]=="d"else []
                return steps ,dict (kind ="call",pc =s .pc ,k =s .k ,args =args ,n =s .k +q ["n"],data =s .data ,m =s .m ,stk =s .stk ,
                Lp =s .Lp ,Fp =s .Fp ,slotp =[s .slot_proof [k ]for k in sorted (q ["slots"])])
            first =False 
            try :
                r =self .step (s )
            except Stop as e :
                return steps ,dict (kind ="goes",state =s .state (),k =s .k ,n =s .k ,why =str (e ),pc =s .pc )
            if r [0 ]=="lin":
                steps .append ((r [1 ],s .state ()))
            elif r [0 ]=="halt":
                return steps ,dict (kind ="halt",step =r [1 ],state =r [2 ],k =s .k ,n =s .k ,r0 =s .reg [0 ].lean ,data =s .data )
            else :
                _ ,cond ,hn ,mk ,tpc ,fpc ,key =r 
                t =s .fork ();f =s 
                t .known [key ]=(hn ,True );f .known [key ]=(hn ,False )
                tstep ,fstep =mk ("true"),mk ("false")
                t .pc ,t .k =tpc ,s .k +1 
                f .pc ,f .k =fpc ,s .k +1 
                ts ,fs =t .state (),f .state ()
                T ,F =self .walk (t ,False ),self .walk (f ,False )
                return steps ,dict (kind ="split",cond =cond ,hn =hn ,T =T ,F =F ,tstep =(tstep ,ts ),fstep =(fstep ,fs ),
                n =max (T [1 ]["n"],F [1 ]["n"]))

    def step (self ,s ):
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
        H ,tail =self .head (s )
        R =s .reg 
        if op ==0x18 :
            R [dst ]=V (lit (raw_imm ),const =raw_imm )
            step ,npc =f"step_lddw {H } {tail }",pc +2 
        elif cls ==1 and R [src ].sp is not None :
            k_ =R [src ].sp -off 
            if LDW [op ]!=8 or k_ not in s .slots :raise Stop ("stack load")
            val =s .slots [k_ ]
            a_term ,ha =self .stack_addr (s ,R [src ],off ,k_ )
            step =(f"step_ldx {H } (a := {a_term }) (v := {val .lean }) rfl "
            f"(load_stack {s .Lp } {s .Fp } {k_ } ({val .lean }) (by decide) {s .slot_proof [k_ ]} _ {ha } {s .data }) {tail }")
            R [dst ]=val 
            self .cur_thmF =True 
            npc =pc +1 
        elif cls ==3 and R [dst ].sp is not None :
            k_ =R [dst ].sp -off 
            if SXW [op ]!=8 or not (8 <=k_ <=4096 )or k_ %8 or any (j !=k_ and abs (j -k_ )<8 for j in s .slots ):
                raise Stop ("stack store")
            X =R [src ]
            offn =f"fp - {k_ }"
            a_term ,ha =self .stack_addr (s ,R [dst ],off ,k_ )
            step =(f"step_stx {H } (a := {a_term }) (x := {X .lean }) rfl rfl "
            f"(store_stack {s .Lp } {s .Fp } {s .data } .b8 _ _ ({offn }) {ha } "
            f"(by have h1 := {s .Fp }.lo; have h2 := {s .Fp }.hi; show {offn } + 8 ≤ ({s .stk }).size; omega)) {tail }")
            for j in s .slots :
                if j !=k_ :
                    s .slot_proof [j ]=(f"(slot_keep {s .Fp } {j } {k_ } ({s .slots [j ].lean }) ({X .lean }) (by decide) (by decide) "
                    f"(by decide) {s .slot_proof [j ]})")
            s .slots [k_ ]=X 
            s .slot_proof [k_ ]=f"(slot_new {s .Fp } {k_ } ({X .lean }) (by decide))"
            self .cur_thmF =True 
            newS =f"(writeBytesLE {s .stk } ({offn }) .b8 ({X .lean }))"
            s .Lp ,s .Fp =f"({s .Lp }.write {s .Fp } ({offn }) .b8 ({X .lean }))",f"({s .Fp }.write ({offn }) .b8 ({X .lean }))"
            s .m ,s .stk =f"(withSt {s .m } {newS })",newS 
            self .cur_needsF =True 
            npc =pc +1 
        elif cls ==1 :
            w =LDW [op ]
            addr ,offn ,ha ,hb =self .access (s ,R [src ],off ,w )
            val =V (f"rd .b{w } {s .data } ({offn })")
            ld =f"(load_input_w {s .Lp } {s .data } .b{w } _ ({offn }) {ha } {hb })"
            fv =fact_value (self .facts ,val .lean )if s .data =="inp"else None 
            if fv :val ,ld =fv [0 ],f"(Eq.trans {ld } (congrArg some {fv [1 ]}))"
            step =f"step_ldx {H } (a := {addr }) (v := {val .lean }) rfl {ld } {tail }"
            R [dst ]=val 
            npc =pc +1 
        elif cls in (2 ,3 ):
            w =(STW if cls ==2 else SXW )[op ]
            addr ,offn ,ha ,hb =self .access (s ,R [dst ],off ,w )
            x_lean =lit (sx (imm ))if cls ==2 else R [src ].lean 
            lem ="step_stImm"if cls ==2 else "step_stx"
            step =f"{lem } {H } (a := {addr }) (x := {x_lean }) rfl rfl (store_input_w {s .Lp } {s .data } .b{w } _ _ ({offn }) {ha } {hb }) {tail }"
            s .data =f"(writeBytesLE {s .data } ({offn }) .b{w } ({x_lean }))"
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
                if ptr [0 ]<0 :raise Stop ("address below the input")
                const =INPUT +ptr [0 ]
            if const is not None :
                lean =lit (const )
                if ptr is None and INPUT <=const <INPUT +2 **31 :ptr =(const -INPUT ,None )
            v =V (lean ,const =const ,ptr =ptr )
            how ="(by rw [hv]; rfl)"
            if is64 and const is not None and a .const is not None and b .const is not None and name !="mov":
                how =(f"(by rw [hv]; first | rfl | exact (show evalAlu64 .v0 .{name } {'true'if isimm else 'false'} "
                f"({a .lean }) ({b .lean }) = some ({lit (const )}) from by decide))")
            spv =sp_alu ("x10",name ,is64 ,a ,b ,s64 )
            if spv =="out":raise Stop ("stack address out of the frame")
            if spv :v ,how =spv [0 ],(spv [1 ]or how )
            lem =("step_alu64"if is64 else "step_alu32")+("Imm"if isimm else "Reg")
            step =f"{lem } {H } (v := {v .lean }) {how } {tail }"
            R [dst ]=v 
            npc =pc +1 
        elif op ==0x05 :
            step ,npc =f"step_ja {H } {tail }",pc +1 +off 
        elif op ==0x95 :
            self .code [pc ]=ins 
            step =f"step_exit_top {H } rfl {tail }"
            s .k +=1 
            return ("halt",step ,s .state ())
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
            cond =f"evalJcc64 .{cname } ({a .lean }) ({b .lean })"
            self .code [pc ]=ins 
            if a .const is not None and b .const is not None :
                t =jcc (cname ,a .const ,b .const )
                ht =f"(show {cond } = {'true'if t else 'false'} from by decide)"
            elif key in s .known :
                ht ,t =s .known [key ]
            elif flip in s .known :
                h0 ,t0 =s .known [flip ]
                t ,ht =(not t0 ),f"(jcc_flip_{flip [0 ]} {h0 })"
            elif pc in self .forced :
                t =self .forced [pc ]
                ht =f"hg{pc }"
                self .cur_forced .append ((ht ,f"{cond } = {'true'if t else 'false'}"))
                s .known [key ]=(ht ,t )
            else :
                hn =f"hb{k }"
                mk =lambda tv :f"{lem } {H } (t := {tv }) {hn } {tail }"
                return ("split",cond ,hn ,mk ,pc +1 +off ,pc +1 ,key )
            step =f"{lem } {H } (t := {'true'if t else 'false'}) {ht } {tail }"
            npc =pc +1 +off if t else pc +1 
        self .code [pc ]=ins 
        s .pc ,s .k =npc ,k +1 
        return ("lin",step )

    def gen (self ,pc ):
        if pc in self .blk :return self .blk [pc ]
        reg ,data ,slots =self .start (pc )
        generic =[i for i in range (11 )if reg [i ].lean ==f"x{i }"]
        info =dict (pc =pc ,generic =generic ,data =data ,n =None ,reg =reg ,slots =slots ,
        slotgeneric =[k for k in sorted (slots )if slots [k ].lean ==f"s{k }"])
        saved =getattr (self ,"cur_forced",None )
        savedF ,savedT =getattr (self ,"cur_needsF",False ),getattr (self ,"cur_thmF",False )
        self .cur_forced ,self .cur_needsF ,self .cur_thmF =[],False ,bool (slots )
        s =B (pc ,reg ,data ,slots )
        info ["state0"]=s .state ()
        tree =self .walk (s )
        info ["tree"],info ["forced"],info ["needsF"]=tree ,self .cur_forced ,self .cur_needsF 
        info ["thmF"]=self .cur_thmF or self .cur_needsF 
        self .cur_forced ,self .cur_needsF ,self .cur_thmF =saved ,savedF ,savedT 
        last =tree [1 ]
        info ["n"]=last ["n"]
        self .blk [pc ]=info 
        self .order .append (pc )
        return info 


    def name (self ,pc ):
        return f"{self .prefix }{pc }"

    def expr (self ,tree ,ind ):
        steps ,end =tree 
        p =" "*ind 
        if end ["kind"]=="halt":return f"{p }.halt {end ['state']}"
        if end ["kind"]=="goes":return f"{p }.goes {end ['state']}"
        if end ["kind"]=="call":
            cu ="c"if end ["k"]==0 else f"(c - Int64.ofNat {end ['k']})"
            fr =f" {end ['stk']} fp"if self .blk [end ["pc"]]["needsF"]else ""
            return f"{p }{self .name (end ['pc'])} {end ['m']} inp {cu }{fr } "+" ".join (f"({a })"for a in end ["args"])
        return (f"{p }bif {end ['cond']} then\n{self .expr (end ['T'],ind +2 )}\n{p }else\n{self .expr (end ['F'],ind +2 )}")

    def proof (self ,tree ,ind ,n ):
        steps ,end =tree 
        p =" "*ind 
        out =[]
        for st ,after in steps :
            out .append (f"{p }refine Reaches.step (st' := {after })\n{p }  ({st }) ?_")
        if end ["kind"]=="halt":
            out .append (f"{p }exact Reaches.exit\n{p }  ({end ['step']})")
        elif end ["kind"]=="goes":
            out .append (f"{p }exact Reaches.here")
        elif end ["kind"]=="call":
            q =self .blk [end ["pc"]]
            cu ="c"if end ["k"]==0 else f"(c - Int64.ofNat {end ['k']})"
            hcq ="hc"if end ["k"]==0 and q ["n"]==n else (
            f"(cu_le c {n } {q ['n']} hc (by decide))"if end ["k"]==0 else 
            f"(cu_sub c {end ['k']} {n } {q ['n']} hc (by decide) (by decide))")
            args =" ".join (f"({a })"for a in end ["args"])
            hd =""
            if q ["data"]=="d":
                t =end ["data"]
                while t .startswith ("(writeBytesLE "):t =t [len ("(writeBytesLE "):]
                base =t .split ()[0 ].rstrip (")")
                if end ["data"]=="d":hd =" hd"
                elif end ["data"]=="inp":hd =" rfl"
                elif base =="d":hd =" (by simp only [size_writeBytesLE]; exact hd)"
                else :hd =" (by simp only [size_writeBytesLE])"
            fr =f" {end ['stk']} fp"if q ["thmF"]else ""
            fp_ =f" {end ['Fp']}"if q ["thmF"]else ""
            sl ="".join (f" {x }"for x in end ["slotp"])
            out .append (f"{p }exact {self .name (end ['pc'])}_ok prog sys {end ['m']} inp {cu }{fr } {args } hv hN hcode {end ['Lp']}{fp_ } {hcq } hsz{self .symargs ()}{self .factargs ()}{hd }{sl }")
        else :
            out .append (f"{p }refine Reaches.split (fun {end ['hn']} => ?_) (fun {end ['hn']} => ?_)")
            for (st ,after ),sub in ((end ["tstep"],end ["T"]),(end ["fstep"],end ["F"])):
                out .append (f"{p }· refine Reaches.step (st' := {after })\n{p }    ({st }) ?_")
                out .append (self .proof (sub ,ind +2 ,n ))
        return "\n".join (x .replace ("NSTEPS",str (n ))for x in out )

    def symargs (self ):
        return "".join (f" hs{i } hr{i }"for i in range (len (self .syms )))

    def factargs (self ):
        return "".join (f" {hq }"for _ ,hq in self .facts .values ())

    def stack_addr (self ,s ,base ,off ,k_ ):
        pass 
        bound =f"{s .Fp }.at_ (Frame.fp_le {s .Lp } {s .Fp }) (by have := {s .Fp }.lo; omega) (by decide)"
        if base .sp ==0 :
            return f"x10 + {lit (off &M64 )}",f"(addr_stack x10 fp {k_ } {bound })"
        return (f"x10 + {lit (-base .sp )} + {lit (off &M64 )}",
        f"(addr_stack2 x10 fp {k_ } ({lit (-base .sp )}) ({lit (off &M64 )}) (by decide) {bound })")

    def lean (self ,pc ):
        b =self .blk [pc ]
        xs =" ".join ([f"x{i }"for i in b ["generic"]]+[f"s{k }"for k in b ["slotgeneric"]])
        fr ="(stk : ByteArray) (fp : Nat) "if b ["needsF"]else ""
        params =fr +(f"({xs } : UInt64)"if xs else "")+(" (d : ByteArray)"if b ["data"]=="d"else "")
        tparams =params if b ["needsF"]or not b ["thmF"]else "(stk : ByteArray) (fp : Nat) "+params 
        args =("stk fp "if b ["needsF"]else "")+xs +(" d"if b ["data"]=="d"else "")
        nm =self .name (pc )
        out =[f"def {nm } (m : GuestMem) (inp : ByteArray) (c : Int64) {params } : Out :=",self .expr (b ["tree"],2 ),""]
        hy =[f"(hv : prog.version = .v0) (hN : prog.numSlots = {self .nslots })",
        "(hcode : ∀ pc i, code pc = some i → prog.insns[pc]! = some i)",
        "(L : Layout m inp)"+(" (F : Frame m stk x10 fp)"if b ["thmF"]else "")+f" (hc : ({b ['n']} : Int) ≤ c.toInt)",
        f"(hsz : {self .maxc } ≤ inp.size)"]
        for i ,(t ,mx )in enumerate (self .syms .items ()):
            hy .append (f"(hs{i } : ({t }).toNat + {mx } ≤ inp.size) (hr{i } : ({t }).toNat + {mx } < 2 ^ 32)")
        for term ,(cst ,hq )in self .facts .items ():hy .append (f"({hq } : {term } = {lit (cst )})")
        if b ["data"]=="d":hy .append ("(hd : d.size = inp.size)")
        for k in sorted (b ["slots"]):
            hy .append (f"(hsl{k } : rd .b8 stk (fp - {k }) = ({b ['slots'][k ].lean }))")
        for hn ,st in b ["forced"]:hy .append (f"({hn } : {st })")
        out .append (f"theorem {nm }_ok (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64) {tparams }")
        out +=["    "+h for h in hy ]
        out .append (f"    : Reaches prog sys {b ['state0']}\n        ({nm } m inp c {args }) := by")
        out .append (f"  unfold {nm }")
        out .append (self .proof (b ["tree"],2 ,b ["n"]))
        return "\n".join (out )+"\n"

    def stats (self ):
        def count (tree ):
            steps ,end =tree 
            n =len (steps )
            if end ["kind"]=="split":return n +2 +count (end ["T"])+count (end ["F"])
            return n +(1 if end ["kind"]=="halt"else 0 )
        return {pc :count (self .blk [pc ]["tree"])for pc in self .order }

    def ends (self ,pc =None ,acc =None ):
        pass 
        acc =[]
        def rec (b ,tree ):
            steps ,end =tree 
            if end ["kind"]=="split":rec (b ,end ["T"]);rec (b ,end ["F"])
            else :acc .append ((b ,end ))
        for pc in self .order :rec (pc ,self .blk [pc ]["tree"])
        return acc 
