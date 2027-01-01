pass 
import re ,sys 
i =sys .argv .index ("--");mds ,srcs =sys .argv [1 :i ],sys .argv [i +1 :]
def norm (s ):
    s =re .sub (r"/-.*?-/"," ",s ,flags =re .S )
    s =re .sub (r"--[^\n]*"," ",s )
    return " ".join (s .split ())
src ="\n".join (norm (open (f ).read ())for f in srcs )
bad =n =0 
for md in mds :
    for block in re .findall (r"```lean\n(.*?)```",open (md ).read (),re .S ):
        for piece in norm (block ).split ("…"):
            piece =piece .strip ()
            if not piece :continue 
            n +=1 
            if piece not in src :
                bad +=1 ;print (f"NOT IN THE SOURCE ({md }): {piece [:110 ]}")
print (f"  {n } pieces of Lean shown in {', '.join (mds )}: {n -bad } stand in the source files")
if bad or not n :sys .exit (1 )
