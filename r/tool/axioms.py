pass 
import re ,sys 
text =" ".join (open (sys .argv [1 ]).read ().split ())
STD ={"propext","Classical.choice","Quot.sound"}
TABLE ={"Bytes.Transfer.table_ok._native.native_decide.ax_1_1":"Transfer",
"Bytes.TransferChecked.table_ok._native.native_decide.ax_1_1":"TransferChecked",
"Bytes.TransferCheckedSelf.table_ok._native.native_decide.ax_1_1":"T3"}
WITNESS ={"Bytes.Witness.transfer_witness","Bytes.Witness.field_witness","Bytes.Witness.pay_out_witness",
"Bytes.Witness.pay_out_works_witness","Bytes.Witness.four_accounts_works_witness",
"Bytes.CalleeWitness.pays_out_callee_witness","Bytes.CalleeWitness.pays_in_callee_witness",
"Bytes.ReturnedWitness.presents","Bytes.ReturnedWitness.pays_out_answered_witness",
"Bytes.ReturnedWitnessIn.presents","Bytes.ReturnedWitnessIn.pays_in_answered_witness",
"Bytes.AgreesWitness.pays_out_joins_witness","Bytes.AgreesWitness.pays_out_is_call_witness",
"Bytes.AgreesWitnessIn.pays_in_joins_witness","Bytes.AgreesWitnessIn.pays_in_is_call_witness"}
found ,bad ={},[]
for m in re .finditer (r"'([^']+)' depends on axioms: \[([^\]]*)\]",text ):
    found [m .group (1 )]=[a .strip ()for a in m .group (2 ).split (",")if a .strip ()]
for m in re .finditer (r"'([^']+)' does not depend on any axioms",text ):
    found [m .group (1 )]=[]
for name in sys .argv [2 :]:
    if name not in found :
        bad .append (f"{name }: not printed");continue 
    ax =found [name ]
    own =[a for a in ax if name in WITNESS and a .startswith (("Bytes.Witness.","Bytes.CalleeWitness.","Bytes.ReturnedWitness.","Bytes.ReturnedWitnessIn.","Bytes.AgreesWitness.","Bytes.AgreesWitnessIn."))
    and "._native.native_decide."in a ]
    other =[a for a in ax if a not in STD and a not in TABLE and a not in own ]
    nd =[TABLE [a ]for a in ax if a in TABLE ]
    mem =[a for a in own if a .startswith (("Bytes.ReturnedWitness.","Bytes.ReturnedWitnessIn.","Bytes.AgreesWitness.","Bytes.AgreesWitnessIn."))]
    files ="model/ReturnedWitness.lean and model/AgreesWitness.lean"if any (a .startswith (("Bytes.AgreesWitness.","Bytes.AgreesWitnessIn."))for a in mem )else "model/ReturnedWitness.lean"
    where =(f": {len (own )-len (mem )} in model/Witness.lean and model/CalleeWitness.lean (closed facts about their two chains), "
    f"{len (mem )} in {files } (closed facts about the memory of a caller)")if mem else " in model/Witness.lean and model/CalleeWitness.lean (closed facts about their two chains)"
    print (f"  {name }: {len ([a for a in ax if a in STD ])} standard"+(f" + native_decide for {', '.join (nd )}'s instruction table"if nd else "")
    +(f" + {len (own )} native_decide{where }"if own else ""))
    if other :bad .append (f"{name }: {other }")
if bad :
    print ("NOT ACCEPTED:","; ".join (bad ));sys .exit (1 )
