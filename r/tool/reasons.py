pass 
import re ,sys 
out ,table =open (sys .argv [1 ]).read (),open (sys .argv [2 ]).read ()
rows =set (re .findall (r"^\| `([^`]+)`",table ,re .M ))
seen =set ()
for m in re .finditer (r"^  \S+ #\[(.*)\]$",out ,re .M ):
    for r in m .group (1 ).split (", "):
        if r :seen .add (r .split ("(")[0 ])
missing =sorted (seen -rows )
print (f"  {len (seen )} different reasons printed, {len (rows )} rows in {sys .argv [2 ]}")
if missing or not seen :
    print ("NO ROW FOR:",missing );sys .exit (1 )
