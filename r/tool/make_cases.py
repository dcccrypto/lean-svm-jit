pass 
import sys ,struct ,random ,hashlib 
sys .path .insert (0 ,__import__ ("os").path .dirname (__import__ ("os").path .abspath (__file__ )))
from sbpf0 import Elf ,Vm ,Fault ,serialize ,M64 
from inputs import TOKEN ,b58d ,k 
TOKEN22 =b58d ("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb")
raw =open (sys .argv [1 ],"rb").read ()
e =Elf (raw )
rnd =random .Random (20270101 )
mint ,alice ,bob =k ("mint"),k ("alice"),k ("bob")

def flip (key ,word ):
    b =bytearray (key );b [word *8 +rnd .randrange (8 )]^=1 <<rnd .randrange (8 );return bytes (b )

def case (**o ):
    g =o .get 
    d =bytearray (165 )
    d [0 :32 ]=g ("mint_s",mint );d [32 :64 ]=g ("owner_s",alice );d [64 :72 ]=struct .pack ("<Q",g ("amt_s",1000 ))
    d [72 :76 ]=bytes (g ("dtag",[0 ,0 ,0 ,0 ]));d [76 :108 ]=g ("delegate",bytes (32 ));d [108 ]=g ("state_s",1 )
    d [109 :113 ]=bytes (g ("ntag_s",[0 ,0 ,0 ,0 ]));d [113 :121 ]=struct .pack ("<Q",g ("nval_s",0 ))
    d [121 :129 ]=struct .pack ("<Q",g ("delegated",0 ))
    t =bytearray (165 )
    t [0 :32 ]=g ("mint_d",mint );t [32 :64 ]=bob ;t [64 :72 ]=struct .pack ("<Q",g ("amt_d",5 ));t [108 ]=g ("state_d",1 )
    t [109 :113 ]=bytes (g ("ntag_d",[0 ,0 ,0 ,0 ]))
    accs =[dict (key =k ("src"),owner =g ("prog_s",TOKEN ),lamports =g ("lam_s",2039280 ),data =bytes (d ),writable =g ("w_s",1 )),
    dict (key =k ("dst"),owner =g ("prog_d",TOKEN ),lamports =g ("lam_d",2039280 ),data =bytes (t ),writable =g ("w_d",1 )),
    dict (key =g ("auth",alice ),owner =g ("auth_owner",bytes (32 )),lamports =1 ,data =g ("auth_data",b""),signer =g ("signer",1 ))]
    ix =bytes ([3 ])+struct .pack ("<Q",g ("amt",300 ))+g ("ix_tail",b"")
    return serialize (accs ,ix ,TOKEN )[0 ]

def ms (m ,n ,init ,fill =0 ):
    return bytes ([m ,n ,init ])+bytes ([fill ])*352 

hand ={
"plain":{},"insufficient":dict (amt_s =100 ),"not_signer":dict (signer =0 ),"zero":dict (amt =0 ),
"zero_foreign_src":dict (amt =0 ,prog_s =k ("x")),"zero_foreign_dst":dict (amt =0 ,prog_d =k ("x")),
"dst_wraps":dict (amt_d =M64 -5 ),"mint_differs":dict (mint_s =k ("other")),"frozen_src":dict (state_s =2 ),
"frozen_dst":dict (state_d =2 ),"uninit_src":dict (state_s =0 ),"uninit_dst":dict (state_d =0 ),"state3":dict (state_s =3 ),
"not_owner":dict (auth =k ("eve")),"delegate":dict (auth =k ("dave"),dtag =[1 ,0 ,0 ,0 ],delegate =k ("dave"),delegated =500 ),
"delegate_exact":dict (auth =k ("dave"),dtag =[1 ,0 ,0 ,0 ],delegate =k ("dave"),delegated =300 ),
"delegate_short":dict (auth =k ("dave"),dtag =[1 ,0 ,0 ,0 ],delegate =k ("dave"),delegated =299 ),
"delegate_tag_1100":dict (auth =k ("dave"),dtag =[1 ,1 ,0 ,0 ],delegate =k ("dave"),delegated =500 ),
"delegate_zero_zero":dict (auth =k ("dave"),dtag =[1 ,0 ,0 ,0 ],delegate =k ("dave"),delegated =0 ,amt =0 ),
"native":dict (ntag_s =[1 ,0 ,0 ,0 ],ntag_d =[1 ,0 ,0 ,0 ],lam_s =5000 ,amt_s =3000 ),
"native_src_only":dict (ntag_s =[1 ,0 ,0 ,0 ],lam_s =5000 ,amt_s =3000 ),
"native_dst_only":dict (ntag_d =[1 ,0 ,0 ,0 ]),
"native_lamports_wrap":dict (ntag_s =[1 ,0 ,0 ,0 ],ntag_d =[1 ,0 ,0 ,0 ],lam_s =100 ),
"native_tag_2000":dict (ntag_s =[2 ,0 ,0 ,0 ],lam_s =5000 ),
"multisig_uninit_signer":dict (auth_data =ms (0 ,0 ,0 ),auth_owner =TOKEN ),
"multisig_init_m1":dict (auth_data =ms (1 ,1 ,1 ),auth_owner =TOKEN ),
"multisig_init_m0":dict (auth_data =ms (0 ,1 ,1 ),auth_owner =TOKEN ,signer =0 ),
"multisig_t22_m0":dict (auth_data =ms (0 ,1 ,1 ),auth_owner =TOKEN22 ,signer =0 ),
"multisig_init2":dict (auth_data =ms (1 ,1 ,2 ),auth_owner =TOKEN ),
"len355_system":dict (auth_data =ms (0 ,1 ,1 )),"len355_system_nosig":dict (auth_data =ms (0 ,1 ,1 ),signer =0 ),
"zero_readonly":dict (amt =0 ,w_s =0 ,w_d =0 ),"readonly_src":dict (w_s =0 ),"readonly_dst":dict (w_d =0 ),
"signer355_t22":dict (auth_data =ms (1 ,1 ,1 ),auth_owner =TOKEN22 ),
"native_dst_backed":dict (ntag_d =[1 ,0 ,0 ,0 ],lam_d =2039285 ),
"native_dst_lamports_wrap":dict (ntag_s =[1 ,0 ,0 ,0 ],ntag_d =[1 ,0 ,0 ,0 ],lam_s =5000 ,amt_s =3000 ,lam_d =M64 -99 ),
"native_uncovered_src":dict (ntag_s =[1 ,0 ,0 ,0 ],ntag_d =[1 ,0 ,0 ,0 ],lam_s =100 ,lam_d =M64 -199 ),
"auth_len_13":dict (auth_data =bytes (13 )),"ix_longer":dict (ix_tail =b"\x07\x07\x07"),
}

def randomcase ():
    o ={}
    r =rnd .random 
    if r ()<.25 :o ["state_s"]=rnd .choice ([0 ,1 ,2 ,3 ,255 ])
    if r ()<.25 :o ["state_d"]=rnd .choice ([0 ,1 ,2 ,3 ,255 ])
    o ["amt_s"]=rnd .choice ([0 ,1 ,300 ,1000 ,M64 ,rnd .getrandbits (64 )])
    o ["amt_d"]=rnd .choice ([0 ,5 ,M64 ,M64 -299 ,rnd .getrandbits (64 )])
    o ["amt"]=rnd .choice ([0 ,1 ,300 ,300 ,1000 ,M64 ,rnd .getrandbits (64 )])
    if r ()<.2 :o ["mint_s"]=flip (mint ,rnd .randrange (4 ))
    auth =rnd .choice ([alice ,k ("dave")])
    o ["auth"]=auth 
    if r ()<.5 :
        o ["dtag"]=rnd .choice ([[1 ,0 ,0 ,0 ],[1 ,0 ,0 ,0 ],[0 ,0 ,0 ,0 ],[2 ,0 ,0 ,0 ],[1 ,5 ,0 ,0 ]])
        o ["delegate"]=rnd .choice ([auth ,auth ,flip (auth ,rnd .randrange (4 )),k ("dave")])
        o ["delegated"]=rnd .choice ([0 ,299 ,300 ,1000 ,M64 ,o ["amt"],rnd .getrandbits (64 )])
    if r ()<.3 :o ["owner_s"]=rnd .choice ([auth ,flip (auth ,rnd .randrange (4 ))])
    if r ()<.2 :o ["signer"]=0 
    if r ()<.35 :
        o ["auth_data"]=rnd .choice ([ms (rnd .choice ([0 ,1 ,2 ]),1 ,rnd .choice ([0 ,1 ,1 ,2 ]),rnd .randrange (256 )),bytes (rnd .choice ([1 ,8 ,354 ,356 ]))])
        o ["auth_owner"]=rnd .choice ([TOKEN ,TOKEN22 ,bytes (32 ),flip (TOKEN ,rnd .randrange (4 )),flip (TOKEN22 ,rnd .randrange (4 ))])
    if r ()<.3 :
        o ["ntag_s"]=rnd .choice ([[1 ,0 ,0 ,0 ],[0 ,0 ,0 ,0 ],[2 ,0 ,0 ,0 ],[1 ,9 ,0 ,0 ]])
        o ["ntag_d"]=rnd .choice ([[1 ,0 ,0 ,0 ],[0 ,0 ,0 ,0 ]])
        o ["lam_s"]=rnd .choice ([0 ,100 ,2039280 ,M64 ]);o ["lam_d"]=rnd .choice ([0 ,2039280 ,M64 ])
    if r ()<.15 :o ["prog_s"]=rnd .choice ([k ("x"),flip (TOKEN ,rnd .randrange (4 ))])
    if r ()<.15 :o ["prog_d"]=rnd .choice ([k ("x"),flip (TOKEN ,rnd .randrange (4 ))])
    if r ()<.08 :o ["w_s"]=0 
    if r ()<.08 :o ["w_d"]=0 
    return o 

n =int (sys .argv [3 ])if len (sys .argv )>3 else 300 
mode =sys .argv [4 ]if len (sys .argv )>4 else "transfer"
if mode =="checked":
    import inputs 
    def case (**o ):return inputs .transfer_checked (**o )[0 ]
    extra ={"dec_differs":dict (dec =5 ),"mint_uninit":dict (mint_init =0 ),"mint_other_key":dict (mint_key =k ("other")),
    "mint_foreign":dict (prog_m =k ("x")),"mint_dec_9":dict (mint_dec =9 ,dec =9 ),"mint_init_2":dict (mint_init =2 )}
    payer ={"payer":dict (w_a =1 ,lam_a =1000000 ),"payer_insufficient":dict (w_a =1 ,amt_s =100 ),"payer_not_signer":dict (w_a =1 ,signer =0 ),
    "payer_len_13":dict (w_a =1 ,auth_data =bytes (13 )),"payer_zero":dict (w_a =1 ,amt =0 ),"mint_writable":dict (w_m =1 ),
    "payer_mint_writable":dict (w_a =1 ,w_m =1 ),"mint_writable_frozen":dict (w_m =1 ,state_s =2 )}
    hand ={a :b for a ,b in hand .items ()if "nval_s"not in b }
    hand ={**payer ,**hand }
    hand .update (extra )
    base_random =randomcase 
    def randomcase ():
        o =base_random ()
        r =rnd .random 
        if r ()<.12 :o ["dec"]=rnd .choice ([0 ,5 ,7 ,255 ])
        if r ()<.08 :o ["mint_init"]=rnd .choice ([0 ,2 ])
        if r ()<.10 :o ["mint_key"]=flip (mint ,rnd .randrange (4 ))
        if r ()<.08 :o ["prog_m"]=rnd .choice ([k ("x"),flip (TOKEN ,rnd .randrange (4 ))])
        return o 
if mode =="self":
    import inputs 
    vault =k ("vault")
    def case (**o ):return inputs .transfer_checked_self (**o )[0 ]
    dl =dict (dtag =[1 ,0 ,0 ,0 ],delegate =vault ,owner_s =k ("someone"))
    hand ={
    "plain":{},"mint_writable":dict (w_m =1 ),"mint_writable_insufficient":dict (w_m =1 ,amt_s =100 ),
    "mint_writable_zero":dict (w_m =1 ,amt =0 ),
    "insufficient":dict (amt_s =100 ),"not_signer":dict (signer =0 ),"zero":dict (amt =0 ),
    "zero_foreign_src":dict (amt =0 ,prog_s =k ("x")),"zero_foreign_dst":dict (amt =0 ,prog_d =k ("x")),
    "dst_wraps":dict (amt_d =M64 -5 ),"mint_differs":dict (mint_s =k ("other")),"mint_dst_differs":dict (mint_d =k ("other")),
    "frozen_src":dict (state_s =2 ),"frozen_dst":dict (state_d =2 ),"uninit_src":dict (state_s =0 ),
    "uninit_dst":dict (state_d =0 ),"state3":dict (state_s =3 ),"state3_dst":dict (state_d =3 ),
    "not_owner":dict (owner_s =k ("eve")),
    "delegate":dict (dl ,delegated =500 ),"delegate_exact":dict (dl ,delegated =300 ),
    "delegate_short":dict (dl ,delegated =299 ),"delegate_tag_1100":dict (dl ,dtag =[1 ,1 ,0 ,0 ],delegated =500 ),
    "delegate_zero_zero":dict (dl ,delegated =0 ,amt =0 ),"delegate_not_signer":dict (dl ,delegated =500 ,signer =0 ),
    "delegate_and_owner":dict (dtag =[1 ,0 ,0 ,0 ],delegate =vault ,delegated =500 ),
    "delegate_and_owner_short":dict (dtag =[1 ,0 ,0 ,0 ],delegate =vault ,delegated =299 ),
    "native":dict (ntag_s =[1 ,0 ,0 ,0 ],ntag_d =[1 ,0 ,0 ,0 ],lam_s =5000 ,amt_s =3000 ),
    "native_src_only":dict (ntag_s =[1 ,0 ,0 ,0 ],lam_s =5000 ,amt_s =3000 ),
    "native_dst_only":dict (ntag_d =[1 ,0 ,0 ,0 ]),
    "native_lamports_wrap":dict (ntag_s =[1 ,0 ,0 ,0 ],ntag_d =[1 ,0 ,0 ,0 ],lam_s =100 ),
    "native_tag_2000":dict (ntag_s =[2 ,0 ,0 ,0 ],lam_s =5000 ),
    "zero_readonly":dict (amt =0 ,w_s =0 ,w_d =0 ),"readonly_src":dict (w_s =0 ),"readonly_dst":dict (w_d =0 ),
    "native_dst_backed":dict (ntag_d =[1 ,0 ,0 ,0 ],lam_d =2039285 ),
    "native_dst_lamports_wrap":dict (ntag_s =[1 ,0 ,0 ,0 ],ntag_d =[1 ,0 ,0 ,0 ],lam_s =5000 ,amt_s =3000 ,lam_d =M64 -99 ),
    "native_uncovered_src":dict (ntag_s =[1 ,0 ,0 ,0 ],ntag_d =[1 ,0 ,0 ,0 ],lam_s =100 ,lam_d =M64 -199 ),
    "ix_longer":dict (ix_tail =b"\x07\x07\x07"),"ix_9_bytes":dict (ix_raw =bytes ([12 ])+bytes (8 )),
    "ix_1_byte":dict (ix_raw =bytes ([12 ])),
    "dec_differs":dict (dec =5 ),"mint_uninit":dict (mint_init =0 ),"mint_other_key":dict (mint_key =k ("other")),
    "mint_foreign":dict (prog_m =k ("x")),"mint_dec_9":dict (mint_dec =9 ,dec =9 ),"mint_init_2":dict (mint_init =2 ),
    }
    def randomcase ():
        o ={}
        r =rnd .random 
        if r ()<.25 :o ["state_s"]=rnd .choice ([0 ,1 ,2 ,3 ,255 ])
        if r ()<.25 :o ["state_d"]=rnd .choice ([0 ,1 ,2 ,3 ,255 ])
        o ["amt_s"]=rnd .choice ([0 ,1 ,300 ,1000 ,M64 ,rnd .getrandbits (64 )])
        o ["amt_d"]=rnd .choice ([0 ,5 ,M64 ,M64 -299 ,rnd .getrandbits (64 )])
        o ["amt"]=rnd .choice ([0 ,1 ,300 ,300 ,1000 ,M64 ,rnd .getrandbits (64 )])
        if r ()<.15 :o ["mint_s"]=flip (mint ,rnd .randrange (4 ))
        if r ()<.10 :o ["mint_d"]=flip (mint ,rnd .randrange (4 ))
        if r ()<.5 :
            o ["dtag"]=rnd .choice ([[1 ,0 ,0 ,0 ],[1 ,0 ,0 ,0 ],[0 ,0 ,0 ,0 ],[2 ,0 ,0 ,0 ],[1 ,5 ,0 ,0 ]])
            o ["delegate"]=rnd .choice ([vault ,vault ,flip (vault ,rnd .randrange (4 )),k ("dave")])
            o ["delegated"]=rnd .choice ([0 ,299 ,300 ,1000 ,M64 ,o ["amt"],rnd .getrandbits (64 )])
        if r ()<.4 :o ["owner_s"]=rnd .choice ([flip (vault ,rnd .randrange (4 )),k ("someone")])
        if r ()<.2 :o ["signer"]=0 
        if r ()<.3 :
            o ["ntag_s"]=rnd .choice ([[1 ,0 ,0 ,0 ],[0 ,0 ,0 ,0 ],[2 ,0 ,0 ,0 ],[1 ,9 ,0 ,0 ]])
            o ["ntag_d"]=rnd .choice ([[1 ,0 ,0 ,0 ],[0 ,0 ,0 ,0 ]])
            o ["lam_s"]=rnd .choice ([0 ,100 ,2039280 ,M64 ]);o ["lam_d"]=rnd .choice ([0 ,2039280 ,M64 ])
        if r ()<.15 :o ["prog_s"]=rnd .choice ([k ("x"),flip (TOKEN ,rnd .randrange (4 ))])
        if r ()<.15 :o ["prog_d"]=rnd .choice ([k ("x"),flip (TOKEN ,rnd .randrange (4 ))])
        if r ()<.08 :o ["w_s"]=0 
        if r ()<.08 :o ["w_d"]=0 
        if r ()<.12 :o ["dec"]=rnd .choice ([0 ,5 ,7 ,255 ])
        if r ()<.08 :o ["mint_init"]=rnd .choice ([0 ,2 ])
        if r ()<.10 :o ["mint_key"]=flip (mint ,rnd .randrange (4 ))
        if r ()<.08 :o ["prog_m"]=rnd .choice ([k ("x"),flip (TOKEN ,rnd .randrange (4 ))])
        if r ()<.05 :o ["ix_raw"]=bytes ([12 ])+bytes (rnd .randrange (0 ,9 ))
        elif r ()<.05 :o ["ix_tail"]=bytes (rnd .randrange (1 ,9 ))
        return o 
cases =list (hand .items ())+[(f"rnd{i }",randomcase ())for i in range (n )]
stats ={}
with open (sys .argv [2 ],"w")as f :
    for name ,o in cases :
        inp =case (**o )
        vm =Vm (e ,inp )
        try :
            r0 =vm .run ();res =str (r0 )
        except Fault as x :
            res ="FAULT"
        out =bytes (vm .inp )
        diff =",".join (f"{i }:{out [i ]}"for i in range (len (inp ))if inp [i ]!=out [i ])
        f .write (f"{name }|{inp .hex ()}|{res }|{vm .used }|{diff }\n")
        stats [res ]=stats .get (res ,0 )+1 
print (len (cases ),"cases; results by r0:",{(hex (int (a ))if a !="FAULT"else a ):b for a ,b in sorted (stats .items ())})
