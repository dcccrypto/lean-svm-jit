pass 
import sys ,struct 
sys .path .insert (0 ,__import__ ("os").path .dirname (__import__ ("os").path .abspath (__file__ )))
from sbpf0 import *
ALU ={0 :"add",1 :"sub",2 :"mul",3 :"div",4 :"or",5 :"and",6 :"lsh",7 :"rsh",8 :"neg",9 :"mod",0xa :"xor",0xb :"mov",0xc :"arsh"}
JC ={1 :"jeq",2 :"jgt",3 :"jge",4 :"jset",5 :"jne",6 :"jsgt",7 :"jsge",0xa :"jlt",0xb :"jle",0xc :"jslt",0xd :"jsle"}
W ={0x61 :4 ,0x69 :2 ,0x71 :1 ,0x79 :8 ,0x62 :4 ,0x6a :2 ,0x72 :1 ,0x7a :8 ,0x63 :4 ,0x6b :2 ,0x73 :1 ,0x7b :8 }
def dis (e ,pc ):
    op ,dst ,src ,off ,imm =e .insn (pc );cls =op &7 
    if op ==0x18 :
        imm2 =e .insn (pc +1 )[4 ];return f"lddw r{dst }, {((imm2 &0xFFFFFFFF )<<32 )|(imm &0xFFFFFFFF ):#x}"
    if cls ==1 :return f"ldx{W [op ]} r{dst }, [r{src }{off :+}]"
    if cls ==2 :return f"st{W [op ]} [r{dst }{off :+}], {imm }"
    if cls ==3 :return f"stx{W [op ]} [r{dst }{off :+}], r{src }"
    if cls in (4 ,7 ):
        n =ALU .get (op >>4 ,"?")+("64"if cls ==7 else "32")
        if (op >>4 )==0xd :return f"{'le'if op ==0xd4 else 'be'}{imm } r{dst }"
        return f"{n } r{dst }, "+(f"r{src }"if op &8 else f"{imm }")
    if op ==0x05 :return f"ja {pc +1 +off }"
    if op ==0x85 :return f"call {e .syscall_at .get (pc ,('rel',pc +1 +imm )if src ==1 else ('key',hex (imm &0xFFFFFFFF )))}"
    if op ==0x8d :return f"callx r{imm &15 }"
    if op ==0x95 :return "exit"
    return f"{JC [op >>4 ]} r{dst }, "+(f"r{src }"if op &8 else f"{imm }")+f", {pc +1 +off }"
if __name__ =="__main__":
    e =Elf (open (sys .argv [1 ],"rb").read ())
    rel ={(r -e .text_off )//8 for r ,t ,s in e .relocs if e .text_off <=r <e .text_off +e .text_size }
    pc ,end =int (sys .argv [2 ]),int (sys .argv [3 ])
    while pc <=end :
        print (f"{pc :5d}{'*'if pc in rel else ' '} {dis (e ,pc )}")
        pc +=2 if e .insn (pc )[0 ]==0x18 else 1 
