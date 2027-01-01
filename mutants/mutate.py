"""mutate.py SEED: one small random change in the engine's source; prints what it did."""
import random,re,sys
r=random.Random(int(sys.argv[1])); S="crates/lean-svm-jit/src/"
f=r.choices(["sbpf_jit.rs","runtime.rs","syscalls.rs","memory.rs","builtins.rs","transaction.rs"],[10,2,3,2,2,1])[0]
L=open(S+f).read().split("\n"); end=next((i for i,l in enumerate(L) if re.match(r"\s*#\[cfg\(test\)\]",l)),len(L))
R=[(r" < "," <= "),(r" <= "," < "),(r" > "," >= "),(r" >= "," > "),(r" == "," != "),(r" != "," == "),(r" \+ "," - "),(r" && "," || "),(r" \|\| "," && "),(r"\b8\b","4"),(r"\b1\b","2"),(r"\bB4\b","B2"),(r"\bB8\b","B4"),(r"Cond::B\b","Cond::Be"),(r"Cond::E\b","Cond::Ne"),(r"Cond::A\b","Cond::Ae"),(r"\btrue\b","false"),(r"\bfalse\b","true"),(r"saturating_sub","wrapping_sub")]
while True:
    i=r.randrange(end); l=L[i]; c=l.split("//")[0]
    if re.search(r"aarch64|assert|^\s*(#|use |pub use|pub fn|fn |const |pub const|->)",c): continue
    o=[(m,b) for a,b in R for m in re.finditer(a,c)]
    if o: break
m,b=r.choice(o); L[i]=l[:m.start()]+b+l[m.end():]
open(S+f,"w").write("\n".join(L)); print(f"{f}:{i+1}: {l.strip()[:150]}  =>  {L[i].strip()[:150]}")
