pass 
import struct 
from sbpf0 import Elf ,Vm ,Fault ,M64 

ALU ={0 :"add",1 :"sub",2 :"mul",3 :"div",4 :"or",5 :"and",6 :"lsh",7 :"rsh",8 :"neg",9 :"mod",0xa :"xor",
0xb :"mov",0xc :"arsh"}
JC ={1 :"eq",2 :"gt",3 :"ge",4 :"set",5 :"ne",6 :"sgt",7 :"sge",0xa :"lt",0xb :"le",0xc :"slt",0xd :"sle"}
LDW ={0x61 :4 ,0x69 :2 ,0x71 :1 ,0x79 :8 }
STW ={0x62 :4 ,0x6a :2 ,0x72 :1 ,0x7a :8 }
SXW ={0x63 :4 ,0x6b :2 ,0x73 :1 ,0x7b :8 }
INPUT =0x400000000 


def lit (x ):
    pass 
    x &=M64 
    return str (x )if x <4096 else hex (x )


def sx (imm ):
    return imm &M64 


def num (i ):
    pass 
    return str (i )if i >=0 else f"({i })"


class V :
    pass 
    def __init__ (self ,lean ,const =None ,ptr =None ,sp =None ):
        self .lean ,self .const ,self .ptr ,self .sp =lean ,const ,ptr ,sp 


def fact_value (facts ,term ):
    pass 
    if term not in facts :return None 
    cst ,hq =facts [term ]
    return V (lit (cst ),const =cst ,ptr =(cst -INPUT ,None )if INPUT <=cst <INPUT +2 **31 else None ),hq 


def sp_alu (X10 ,name ,is64 ,a ,b ,s64 ):
    pass 
    if not is64 :return None 
    if name =="mov"and b .sp is not None :return V (b .lean ,sp =b .sp ),None 
    if name =="add"and a .sp is not None and b .const is not None :
        sp =a .sp -s64 (b .const )
        if not (8 <=sp <=4096 ):return "out"
        v =V (f"{X10 } + {lit (-sp )}",sp =sp )
        if a .sp ==0 :return v ,None 
        return v ,f"(by rw [hv]; exact congrArg some (sp_add {X10 } ({lit (-a .sp )}) ({b .lean }) ({lit (-sp )}) (by decide)))"
    return None 


def insn_lean (raw ,text_off ,pc ):
    pass 
    o =text_off +pc *8 
    op ,regs ,off ,imm =struct .unpack_from ("<BBhi",raw ,o )
    dst ,src =regs &0xF ,regs >>4 
    cls =op &7 
    if op ==0x18 :
        imm2 =struct .unpack_from ("<i",raw ,o +12 )[0 ]
        return f".lddw {dst } {lit (((imm2 &0xFFFFFFFF )<<32 )|(imm &0xFFFFFFFF ))}"
    if cls ==1 :return f".ldx .b{LDW [op ]} {dst } {src } {num (off )}"
    if cls ==2 :return f".stImm .b{STW [op ]} {dst } {num (off )} {num (imm )}"
    if cls ==3 :return f".stx .b{SXW [op ]} {dst } {src } {num (off )}"
    if cls in (4 ,7 ):
        k ="alu64"if cls ==7 else "alu32"
        code =op >>4 
        if code ==0xd :raise NotImplementedError ("endian")
        if op &8 :return f".{k }Reg .{ALU [code ]} {dst } {src }"
        return f".{k }Imm .{ALU [code ]} {dst } {num (imm )}"
    if op ==0x05 :return f".ja {num (off )}"
    if op ==0x95 :return ".exit"
    if op in (0x85 ,0x8d ):raise NotImplementedError ("call")
    code =op >>4 
    if op &8 :return f".jcc64Reg .{JC [code ]} {dst } {src } {num (off )}"
    return f".jcc64Imm .{JC [code ]} {dst } {num (off )} {num (imm )}"


class Path :
    def __init__ (self ,elf_bytes ,inp ,name ,cu =200000 ):
        self .raw0 =bytes (elf_bytes )
        self .elf =Elf (elf_bytes )
        self .vm =Vm (self .elf ,inp )
        self .name =name 
        self .reg =[V (f"r{i }")for i in range (11 )]
        self .reg [1 ]=V (lit (INPUT ),const =INPUT ,ptr =(0 ,None ))
        self .data ="inp"
        self .steps =[]
        self .states =[]
        self .hyps =[]
        self .code ={}
        self .maxc =0 
        self .syms ={}
        self .trace =[]
        self .result =None 


    def state (self ,pc ,k ):
        r =" ".join (f"({v .lean })"for v in self .reg )
        mem ="m"if self .data =="inp"else f"(withIn m {self .data })"
        return f"(mkSt {r } {pc } (c - Int64.ofNat {k }) #[] {mem })"

    def mem_lemma (self ,kind ,w ):
        pass 
        if self .data =="inp":return f"{kind }_input L .b{w }"
        return f"{kind }_input_w L {self .data } .b{w }"

    def access (self ,base ,off ,w ):
        pass 
        if base .ptr is None :raise NotImplementedError (f"access through a value that is no input address: {base .lean }")
        cst ,sym =base .ptr 
        tot =cst +off 
        if sym is None :
            if tot <0 :raise NotImplementedError ("below the input")
            self .maxc =max (self .maxc ,tot +w )
            addr ,offn ,ha =lit (INPUT +tot ),str (tot ),"(by decide)"
        else :
            if cst !=0 or off <0 :raise NotImplementedError ("symbolic address with a constant inside")
            self .syms [sym .lean ]=max (self .syms .get (sym .lean ,0 ),off +w )
            addr =f"{base .lean } + {lit (off )}"
            offn =f"({sym .lean }).toNat + {off }"
            ha =f"(addr_rel ({sym .lean }) {off } (by omega))"
        hb =f"(by show {offn } + {w } ≤ ({self .data }).size; first | omega | (simp only [size_writeBytesLE]; omega))"
        return addr ,offn ,ha ,hb 

    def head (self ,k ,pc ):
        return f"(cu_pos c {k } NSTEPS hc (by decide) (by decide)) (pc_lt hN (show ({pc } : Nat) < NSLOTS by decide)) (hcode {pc } _ rfl)"

    def run (self ):
        e ,vm =self .elf ,self .vm 
        k =0 
        while True :
            pc =vm .pc 
            self .trace .append (pc )
            op ,dst ,src ,off ,imm =e .insn (pc )
            self .code [pc ]=insn_lean (self .raw0 ,e .text_off ,pc )
            self .states .append (self .state (pc ,k ))
            cls =op &7 
            before =list (vm .r )
            x =vm .step1 ()
            H =self .head (k ,pc )
            tail =f"(cu_next c {k }) rfl"
            R =self .reg 
            if op ==0x18 :
                raw_imm =int (self .code [pc ].split ()[-1 ],0 )
                if raw_imm !=vm .r [dst ]:raise NotImplementedError ("lddw that the loader relocates")
                R [dst ]=V (lit (raw_imm ),const =raw_imm )
                self .steps .append (f"step_lddw {H } {tail }")
            elif cls ==1 :
                w =LDW [op ]
                addr ,offn ,ha ,hb =self .access (R [src ],off ,w )
                val =V (f"rd .b{w } {self .data } ({offn })")
                self .steps .append (f"step_ldx {H } (a := {addr }) (v := {val .lean }) rfl "
                f"({self .mem_lemma ('load',w )} _ ({offn }) {ha } {hb }) {tail }")
                R [dst ]=val 
            elif cls in (2 ,3 ):
                w =(STW if cls ==2 else SXW )[op ]
                addr ,offn ,ha ,hb =self .access (R [dst ],off ,w )
                x_lean =lit (sx (imm ))if cls ==2 else R [src ].lean 
                lem_m =self .mem_lemma ('store',w )
                self .data =f"(writeBytesLE {self .data } ({offn }) .b{w } ({x_lean }))"
                lem ="step_stImm"if cls ==2 else "step_stx"
                self .steps .append (f"{lem } {H } (a := {addr }) (x := {x_lean }) rfl rfl "
                f"({lem_m } _ _ ({offn }) {ha } {hb }) {tail }")
            elif cls in (4 ,7 ):
                is64 =cls ==7 
                code =op >>4 
                isimm =not (op &8 )
                a =R [dst ]
                b =V (lit (sx (imm )),const =sx (imm ))if isimm else R [src ]
                name =ALU [code ]
                const =vm .r [dst ]if (a .const is not None or name =="mov")and b .const is not None else None 
                ptr =None 
                if not is64 :
                    lean =f"(evalAlu32 .v0 .{name } {'true'if isimm else 'false'} ({a .lean }) ({b .lean })).get!"
                elif name =="mov":
                    lean ,ptr =b .lean ,b .ptr 
                elif name =="add":
                    lean =f"{a .lean } + {b .lean }"if a .lean .count (" ")==0 or a .ptr else f"({a .lean }) + {b .lean }"
                    if " "in b .lean :lean =f"{a .lean if a .ptr or ' 'not in a .lean else '('+a .lean +')'} + ({b .lean })"
                    if a .ptr and b .const is not None and a .ptr [1 ]is None :
                        ptr =(a .ptr [0 ]+(b .const if b .const <1 <<63 else b .const -(1 <<64 )),None )
                    elif a .ptr and a .ptr ==(0 ,None )and b .ptr is None :
                        ptr =(0 ,b )
                elif name in ("sub","mul","or","and","xor"):
                    sym ={"sub":"-","mul":"*","or":"|||","and":"&&&","xor":"^^^"}[name ]
                    lean =f"({a .lean }) {sym } ({b .lean })"
                elif name in ("lsh","rsh"):
                    lean =f"({a .lean }) {'<<<'if name =='lsh'else '>>>'} (({b .lean }) &&& 63)"
                elif name =="neg":
                    lean =f"0 - ({a .lean })"
                else :
                    lean =f"(evalAlu64 .v0 .{name } {'true'if isimm else 'false'} ({a .lean }) ({b .lean })).get!"
                if const is not None and ptr is None :
                    lean =lit (const )
                v =V (lean ,const =const if ptr is None else (INPUT +ptr [0 ]if ptr [1 ]is None else None ),ptr =ptr )
                lem =("step_alu64"if is64 else "step_alu32")+("Imm"if isimm else "Reg")
                self .steps .append (f"{lem } {H } (v := {v .lean }) (by rw [hv]; rfl) {tail }")
                R [dst ]=v 
            elif op ==0x05 :
                self .steps .append (f"step_ja {H } {tail }")
            elif op ==0x95 :
                if x is None :raise NotImplementedError ("return from a call")
                self .steps .append (f"step_exit_top {H } rfl {tail }")
                self .states .append (self .state (pc ,k +1 ))
                self .result =x [0 ]
                break 
            elif op in (0x85 ,0x8d ):
                raise NotImplementedError ("call")
            else :
                code =op >>4 
                isimm =not (op &8 )
                a =R [dst ]
                b =V (lit (sx (imm )),const =sx (imm ))if isimm else R [src ]
                taken =vm .pc !=pc +1 
                t ="true"if taken else "false"
                if a .const is not None and b .const is not None :
                    ht ="(by decide)"
                else :
                    hn =f"hb{k }"
                    self .hyps .append ((hn ,f"evalJcc64 .{JC [code ]} ({a .lean }) ({b .lean }) = {t }",pc ))
                    ht =hn 
                lem ="step_jcc64Imm"if isimm else "step_jcc64Reg"
                self .steps .append (f"{lem } {H } (t := {t }) {ht } {tail }")
            k +=1 
        self .n =k +1 
        return self 

    def theorem (self ,nslots ,code_name ="code"):
        n =self .n 
        out =[]
        hy =[f"(hv : prog.version = .v0) (hN : prog.numSlots = {nslots })",
        f"(hcode : ∀ pc i, {code_name } pc = some i → prog.insns[pc]! = some i)",
        f"(L : Layout m inp) (hc : ({n } : Int) ≤ c.toInt)",
        f"(hsz : {self .maxc } ≤ inp.size)"]
        for i ,(s ,mx )in enumerate (self .syms .items ()):
            hy .append (f"(hs{i } : ({s }).toNat + {mx } ≤ inp.size) (hr{i } : ({s }).toNat + {mx } < 2 ^ 32)")
        for hn ,st ,pc in self .hyps :
            hy .append (f"({hn } : {st })")
        out .append (f"theorem {self .name } (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (inp : ByteArray) (c : Int64)")
        out .append ("    (r0 r2 r3 r4 r5 r6 r7 r8 r9 r10 : UInt64)")
        for h in hy :out .append ("    "+h )
        out .append (f"    : runFuel prog sys {n } {self .states [0 ]}")
        out .append (f"      = .halt .ok {self .states [-1 ]} := by")
        for i ,st in enumerate (self .steps ):
            st =st .replace ("NSTEPS",str (n )).replace ("NSLOTS",str (nslots ))
            if i <n -1 :
                out .append (f"  refine run_cont (st' := {self .states [i +1 ]})\n    ({st }) ?_")
            else :
                out .append (f"  exact run_halt\n    ({st })")
        return "\n".join (out )+"\n"


def code_def (name ,code ):
    rows =",\n".join (f"  ({pc }, {ins })"for pc ,ins in sorted (code .items ()))
    return (f"def {name }List : List (Nat × Insn) := [\n{rows }]\n\n"
    f"def {name } (pc : Nat) : Option Insn := {name }List.lookup pc\n")
