pass 
import struct ,hashlib 
from sbpf0 import serialize ,M64 
ALPH ="123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58d (s ):
    n =0 
    for c in s :n =n *58 +ALPH .index (c )
    return n .to_bytes (32 ,"big")
TOKEN =b58d ("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
k =lambda s :hashlib .sha256 (s .encode ()).digest ()
def tokacc (mint ,owner ,amount ,state =1 ,delegate =None ,delegated =0 ,native =None ,close =None ):
    d =bytearray (165 );d [0 :32 ]=mint ;d [32 :64 ]=owner ;d [64 :72 ]=struct .pack ("<Q",amount )
    if delegate :d [72 :76 ]=struct .pack ("<I",1 );d [76 :108 ]=delegate 
    d [108 ]=state 
    if native is not None :d [109 :113 ]=struct .pack ("<I",1 );d [113 :121 ]=struct .pack ("<Q",native )
    d [121 :129 ]=struct .pack ("<Q",delegated )
    if close :d [129 :133 ]=struct .pack ("<I",1 );d [133 :165 ]=close 
    return bytes (d )
def transfer (src_amt =1000 ,dst_amt =5 ,amt =300 ,signer =1 ,auth_len =0 ,**kw ):
    mint ,alice ,bob =k ("mint"),k ("alice"),k ("bob")
    accs =[dict (key =k ("src"),owner =TOKEN ,lamports =2039280 ,data =tokacc (kw .get ("mint_s",mint ),alice ,src_amt ,kw .get ("state_s",1 )),writable =1 ),
    dict (key =k ("dst"),owner =TOKEN ,lamports =2039280 ,data =tokacc (mint ,bob ,dst_amt ,kw .get ("state_d",1 )),writable =1 ),
    dict (key =kw .get ("auth",alice ),owner =bytes (32 ),lamports =1 ,data =bytes (auth_len ),signer =signer )]
    return serialize (accs ,bytes ([3 ])+struct .pack ("<Q",amt ),TOKEN )

def mintacc (supply =10 **12 ,decimals =6 ,init =1 ,auth =None ):
    d =bytearray (82 )
    if auth :d [0 :4 ]=struct .pack ("<I",1 );d [4 :36 ]=auth 
    d [36 :44 ]=struct .pack ("<Q",supply );d [44 ]=decimals ;d [45 ]=init 
    return bytes (d )

def transfer_checked (**o ):
    g =o .get 
    mint ,alice ,bob =k ("mint"),k ("alice"),k ("bob")
    d =bytearray (tokacc (g ("mint_s",mint ),g ("owner_s",alice ),g ("amt_s",1000 ),g ("state_s",1 )))
    d [72 :76 ]=bytes (g ("dtag",[0 ,0 ,0 ,0 ]));d [76 :108 ]=g ("delegate",bytes (32 ));d [121 :129 ]=struct .pack ("<Q",g ("delegated",0 ))
    d [109 :113 ]=bytes (g ("ntag_s",[0 ,0 ,0 ,0 ]))
    t =bytearray (tokacc (g ("mint_d",mint ),bob ,g ("amt_d",5 ),g ("state_d",1 )))
    t [109 :113 ]=bytes (g ("ntag_d",[0 ,0 ,0 ,0 ]))
    accs =[dict (key =k ("src"),owner =g ("prog_s",TOKEN ),lamports =g ("lam_s",2039280 ),data =bytes (d ),writable =g ("w_s",1 )),
    dict (key =g ("mint_key",mint ),owner =g ("prog_m",TOKEN ),lamports =1461600 ,data =g ("mint_data",mintacc (decimals =g ("mint_dec",6 ),init =g ("mint_init",1 ))),writable =g ("w_m",0 )),
    dict (key =k ("dst"),owner =g ("prog_d",TOKEN ),lamports =g ("lam_d",2039280 ),data =bytes (t ),writable =g ("w_d",1 )),
    dict (key =g ("auth",alice ),owner =g ("auth_owner",bytes (32 )),lamports =g ("lam_a",1 ),data =g ("auth_data",b""),signer =g ("signer",1 ),writable =g ("w_a",0 ))]
    return serialize (accs ,bytes ([12 ])+struct .pack ("<Q",g ("amt",300 ))+bytes ([g ("dec",6 )])+g ("ix_tail",b""),TOKEN )

def transfer_checked_self (**o ):
    pass 
    g =o .get 
    mint ,bob ,vault =k ("mint"),k ("bob"),k ("vault")
    d =bytearray (tokacc (g ("mint_s",mint ),g ("owner_s",vault ),g ("amt_s",1000 ),g ("state_s",1 )))
    d [72 :76 ]=bytes (g ("dtag",[0 ,0 ,0 ,0 ]));d [76 :108 ]=g ("delegate",bytes (32 ));d [121 :129 ]=struct .pack ("<Q",g ("delegated",0 ))
    d [109 :113 ]=bytes (g ("ntag_s",[0 ,0 ,0 ,0 ]))
    t =bytearray (tokacc (g ("mint_d",mint ),bob ,g ("amt_d",5 ),g ("state_d",1 )))
    t [109 :113 ]=bytes (g ("ntag_d",[0 ,0 ,0 ,0 ]))
    accs =[dict (key =g ("key_s",vault ),owner =g ("prog_s",TOKEN ),lamports =g ("lam_s",2039280 ),data =bytes (d ),writable =g ("w_s",1 ),signer =g ("signer",1 )),
    dict (key =g ("mint_key",mint ),owner =g ("prog_m",TOKEN ),lamports =1461600 ,data =g ("mint_data",mintacc (decimals =g ("mint_dec",6 ),init =g ("mint_init",1 ))),writable =g ("w_m",0 )),
    dict (key =k ("dst"),owner =g ("prog_d",TOKEN ),lamports =g ("lam_d",2039280 ),data =bytes (t ),writable =g ("w_d",1 )),
    ("dup",0 )]
    ix =g ("ix_raw",bytes ([12 ])+struct .pack ("<Q",g ("amt",300 ))+bytes ([g ("dec",6 )])+g ("ix_tail",b""))
    return serialize (accs ,ix ,TOKEN )
