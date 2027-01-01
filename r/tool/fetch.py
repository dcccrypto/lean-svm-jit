pass 
import sys ,json ,base64 ,hashlib ,urllib .request 

B58 ="123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58enc (b ):
    n =int .from_bytes (b ,"big");s =""
    while n :n ,r =divmod (n ,58 );s =B58 [r ]+s 
    return "1"*(len (b )-len (b .lstrip (b"\0")))+s 

def account (url ,key ):
    req =urllib .request .Request (url ,json .dumps ({"jsonrpc":"2.0","id":1 ,"method":"getAccountInfo",
    "params":[key ,{"encoding":"base64"}]}).encode (),{"Content-Type":"application/json"})
    v =json .load (urllib .request .urlopen (req ,timeout =60 ))["result"]["value"]
    return v ["owner"],base64 .b64decode (v ["data"][0 ])

def main ():
    pid ,out =sys .argv [1 ],sys .argv [2 ]
    url =sys .argv [3 ]if len (sys .argv )>3 else "https://api.mainnet-beta.solana.com"
    owner ,data =account (url ,pid )
    if owner =="BPFLoaderUpgradeab1e11111111111111111111111":
        assert data [:4 ]==bytes ([2 ,0 ,0 ,0 ]),"not a program account"
        _ ,pd =account (url ,b58enc (data [4 :36 ]))
        assert pd [:4 ]==bytes ([3 ,0 ,0 ,0 ]),"not a programdata account"
        authority =b58enc (pd [13 :45 ])if pd [12 ]==1 else None 
        print (f"upgradeable loader; deployed in slot {int .from_bytes (pd [4 :12 ],'little')}; upgrade authority {authority }")
        if authority is not None :
            print ("The program has an upgrade authority: somebody can replace it. This was written for a program that nobody can change.")
            sys .exit (2 )
        data =pd [45 :]
    else :
        print (f"owner {owner }")
    assert data [:4 ]==b"\x7fELF","no ELF file in the account"
    open (out ,"wb").write (data )
    print (f"{out }: {len (data )} bytes, sha256 {hashlib .sha256 (data ).hexdigest ()}")

try :
    main ()
except Exception as e :
    print (f"no usable answer from the node: {type (e ).__name__ }: {str (e )[:120 ]}")
    sys .exit (1 )
