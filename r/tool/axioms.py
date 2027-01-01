pass 
import re ,sys 
text =" ".join (open (sys .argv [1 ]).read ().split ())
STD ={"propext","Classical.choice","Quot.sound"}
found ,bad ={},[]
for m in re .finditer (r"'([^']+)' depends on axioms: \[([^\]]*)\]",text ):
    found [m .group (1 )]=[a .strip ()for a in m .group (2 ).split (",")if a .strip ()]
for m in re .finditer (r"'([^']+)' does not depend on any axioms",text ):
    found [m .group (1 )]=[]
for name in sys .argv [2 :]:
    if name not in found :
        bad .append (f"{name }: not printed");continue 
    ax =found [name ]
    other =[a for a in ax if a not in STD and not a .endswith (".table_ok._native.native_decide.ax_1_1")]
    nd =[a for a in ax if a .endswith (".table_ok._native.native_decide.ax_1_1")]
    print (f"  {name }: {len ([a for a in ax if a in STD ])} standard"+(f" + native_decide for {', '.join (a .split ('.')[1 ]for a in nd )}'s instruction table"if nd else ""))
    if other :bad .append (f"{name }: {other }")
if bad :
    print ("NOT ACCEPTED:","; ".join (bad ));sys .exit (1 )
