#!/bin/bash
bad=0
expect_fail() { # name, command...
  n=$1; shift
  if "$@" > n.out 2>&1; then echo "$n: PASSED (must fail)"; bad=1; else echo "$n: fails as it must: $(grep -m1 -o 'uncaught exception.*\|NOT ACCEPTED.*\|error:.*' n.out | cut -c1-160)"; fi
}
expect_pass() { n=$1; shift; if "$@" > n.out 2>&1; then echo "$n: passes"; else echo "$n: FAILS (must pass): $(grep -m1 -o 'uncaught exception.*\|error:.*' n.out | cut -c1-160)"; bad=1; fi; }
cp lean/cases.txt c.bak && cp lean/cases2.txt c2.bak && cp build/token.so t.bak || { echo "no full run before"; exit 1; }
expect_pass P1 bash -c "cd lean && lake env lean Test.lean"
expect_pass P2 bash -c "cd lean && lake env lean Test2.lean"
expect_pass P3 bash -c "cd model && lake env lean DiffTest.lean"
python3 - <<'PY'
for f in ("lean/cases.txt", "lean/cases2.txt"):
    ls = open(f).read().split("\n")
    p = ls[0].split("|"); assert p[2] == "0"; p[4] = p[4].replace("160:", "161:", 1) if p[4].startswith("160:") else p[4] + ",3:1"; ls[0] = "|".join(p)
    open(f, "w").write("\n".join(ls))
PY
expect_fail N1 bash -c "cd lean && lake env lean Test.lean"
expect_fail N2 bash -c "cd lean && lake env lean Test2.lean"
cp c.bak lean/cases.txt; cp c2.bak lean/cases2.txt
python3 - <<'PY'
for f in ("lean/cases.txt", "lean/cases2.txt"):
    ls = open(f).read().split("\n")
    i = next(i for i, l in enumerate(ls) if l.split("|")[2] == "1"); p = ls[i].split("|"); p[2] = "3"; ls[i] = "|".join(p)
    open(f, "w").write("\n".join(ls))
PY
expect_fail N3 bash -c "cd lean && lake env lean Test.lean"
expect_fail N4 bash -c "cd lean && lake env lean Test2.lean"
cp c.bak lean/cases.txt; cp c2.bak lean/cases2.txt
python3 -c "
b=bytearray(open('build/token.so','rb').read()); b[40000]^=1; open('build/token.so','wb').write(b)"
expect_fail N5 bash -c "cd lean && lake env lean Test.lean"
cp t.bak build/token.so
sed 's/inp.get! 10 == 0 || inp.get! 10514 == 0/false/' model/DiffTest.lean > model/N6.lean
cmp -s model/N6.lean model/DiffTest.lean && { echo "N6: no change made"; bad=1; }
expect_fail N6 bash -c "cd model && lake env lean N6.lean"
printf "'A.b' depends on axioms: [propext, sorryAx]\n" > n.txt
expect_fail N7 python3 tool/axioms.py n.txt A.b
printf "'A.b' depends on axioms: [propext]\n" > n.txt
expect_fail N8 python3 tool/axioms.py n.txt A.c
printf "theorem t : 1 = 2 := sorry\n#print axioms t\n" > lean/N9.lean
(cd lean && lake env lean N9.lean > ../n.txt 2>&1 || true)
expect_fail N9 python3 tool/axioms.py n.txt t
exit $bad
