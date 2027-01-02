#!/bin/bash
bad=0
expect_fail() { # name, command...
  n=$1; shift
  if "$@" > n.out 2>&1; then echo "$n: PASSED (must fail)"; bad=1; else echo "$n: fails as it must: $(grep -m1 -o 'uncaught exception.*\|NOT ACCEPTED.*\|NO ROW FOR.*\|error:.*' n.out | cut -c1-160)"; fi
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
cp lean/cases3.txt c3.bak
expect_pass P8 bash -c "cd lean && lake env lean Test4.lean"
python3 - <<'PY'
f = "lean/cases3.txt"
ls = open(f).read().split("\n")
p = ls[0].split("|"); assert p[2] == "0"; p[4] = p[4].replace("160:", "161:", 1) if p[4].startswith("160:") else p[4] + ",3:1"; ls[0] = "|".join(p)
open(f, "w").write("\n".join(ls))
PY
expect_fail N14 bash -c "cd lean && lake env lean Test4.lean"
cp c3.bak lean/cases3.txt
python3 - <<'PY'
f = "lean/cases3.txt"
ls = open(f).read().split("\n")
i = next(i for i, l in enumerate(ls) if l.split("|")[2] == "1"); p = ls[i].split("|"); p[2] = "3"; ls[i] = "|".join(p)
open(f, "w").write("\n".join(ls))
PY
expect_fail N15 bash -c "cd lean && lake env lean Test4.lean"
cp c3.bak lean/cases3.txt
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
cat > model/P4.lean <<'LEAN'
import Rule
open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.TransferChecked Bytes.Rule
open LeanSVM.Verify (ChainAcct Pubkey TokenProgramRule)
theorem goes_is_no_return (st : VmState) (r : UInt64) (d : ByteArray) : view (.goes st) ≠ .ok r d := by
  intro h
  have h' : (bif st.pc == 5080 then Res.err (st.getReg 1) (if st.getReg 1 = 0 then st.getReg 2 else 0)
      else Res.other st.pc) = .ok r d := h
  cases hb : (st.pc == 5080) <;> rw [hb] at h' <;> first | cases h' | simp at h'
theorem old (sys : SyscallHandler) (m : GuestMem) (c : Int64) (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (look : Pubkey → ChainAcct) (rentMin : Nat) (signers : List Pubkey) (aS aD : ChainAcct) :
    ∃ prog o, load elf = .ok prog ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 c #[] m) o ∧
      ∀ r d, view o = .ok r d → r = 0 ∧ ∀ bS bD, At d 48 80 96 bS → At d 20976 21008 21024 bD →
        TokenProgramRule look rentMin signers aS (some bS) ∧ TokenProgramRule look rentMin signers aD (some bD) := by
  obtain ⟨p, hp, _⟩ := tableOk_elim table_ok
  exact ⟨p, .goes _, hp, Reaches.here, fun r d h => absurd h (goes_is_no_return _ r d)⟩
LEAN
expect_pass P4 bash -c "cd model && lake env lean P4.lean"
python3 - <<'PY'
import re
s = open("model/Rule.lean").read()
i = s.index("theorem token_rule_on_mainnet"); j = s.index("    ∃ prog o,", i); k = s.index(":= by", j)
binders = s[i + len("theorem token_rule_on_mainnet"):j].rstrip().rstrip(":")
concl = s[j:k]
head = open("model/P4.lean").read().split("theorem old")[0]
open("model/N10.lean", "w").write(head + "theorem new" + binders + " :\n" + concl + """:= by
  obtain ⟨p, hp, _, _, he, _⟩ := tableOk_elim table_ok
  refine ⟨p, .goes _, hp, he, Reaches.here, ?_, ?_⟩
  · simp [view]
  · exact .inl ⟨0, 0, by simp [view]⟩
""")
open("model/P5.lean", "w").write(head + "theorem use" + binders + """
    (d : ByteArray) (hok : transferCheckedSpec inp = .ok 0 d) (bS bD : ChainAcct)
    (hBS : At d 48 80 96 bS) (hBD : At d 20976 21008 21024 bD) :
    TokenProgramRule look rentMin signers aS (some bS) ∧ TokenProgramRule look rentMin signers aD (some bD) := by
  obtain ⟨p, o, _, _, _, hv, h⟩ := token_rule_on_mainnet sys m inp c stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 L F hc G
    look rentMin signers aS aD hAS hAD signed authOwner authSize noWrap lamNoWrap nat
  rw [hv, hok] at h
  rcases h with ⟨code, custom, e⟩ | ⟨d', e, h⟩
  · cases e
  · cases e
    exact h bS bD hBS hBD
""")
PY
expect_fail N10 bash -c "cd model && lake env lean N10.lean"
expect_pass P5 bash -c "cd model && lake env lean P5.lean"
expect_pass P9 bash -c "cd model && lake env lean JoinTest.lean"
sed 's/^  (10504 ≤ i && i < 10512) || (20928 ≤ i && i < 20936) || (31432 ≤ i && i < 31440)$/  false/' model/JoinTest.lean > model/N16.lean
cmp -s model/N16.lean model/JoinTest.lean && { echo "N16: no change made"; bad=1; }
expect_fail N16 bash -c "cd model && lake env lean N16.lean"
sed 's/let signers := (if inp.get! 9 != 0 then \[aS.key\] else \[\]) ++/let signers := ([] : List Pubkey) ++/' model/JoinTest.lean > model/N17.lean
cmp -s model/N17.lean model/JoinTest.lean && { echo "N17: no change made"; bad=1; }
expect_fail N17 bash -c "cd model && lake env lean N17.lean"
sed 's/let wM := inp.get! 10514 != 0/let wM := false/' model/JoinTest.lean > model/N21.lean
cmp -s model/N21.lean model/JoinTest.lean && { echo "N21: no change made"; bad=1; }
expect_fail N21 bash -c "cd model && lake env lean N21.lean"
python3 - <<'PY'
s = open("model/Join.lean").read()
i = s.index("theorem pay_out_joins"); j = s.index("    ∃ prog o,", i)
binders = s[i + len("theorem pay_out_joins"):j].rstrip().rstrip(":")
head = s[:s.index("namespace Bytes.Join")].split("open LeanSvmJit", 1)[1]
def use(name, flags):
    b = binders.replace(" (wM wA : Bool)", "") if flags else binders
    f = flags or "wM wA"
    b = b.replace("kS kM kD wM wA", "kS kM kD " + f)
    open("model/" + name + ".lean", "w").write("import Join\nopen LeanSvmJit" + head + "open Bytes.Join\ntheorem use" + b + """
    (d : ByteArray) (hok : transferCheckedSelfSpec (payRegion c kS kM kD FLAGS signers ix) = .ok 0 d)
    (sPost : SvmState) (hpost : ∀ i, i < 31488 + ix.size → sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i)
    (k : Pubkey) :
    TokenProgramRule c.acctOrEmpty rentMin signers (c.acctOrEmpty k)
      ((commitIx c (payMetas kS kM kD FLAGS) signers sPost).accts k) := by
  obtain ⟨p, o, _, _, _, hv, h⟩ := pay_out_joins sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c kS kM kD FLAGS
    signers ix rentMin hSM hSD hMD sizeS sizeM sizeD ix0 ixSmall tag I L F hc
  rw [hv, hok] at h
  rcases h with ⟨code, custom, e⟩ | ⟨d', e, h⟩
  · cases e
  · cases e
    exact h sPost hpost k
""".replace("FLAGS", f))
use("P10", None)
use("P14", "true true")
PY
expect_pass P10 bash -c "cd model && lake env lean P10.lean"
expect_pass P14 bash -c "cd model && lake env lean P14.lean"
expect_pass P11 bash -c "cd model && lake env lean JoinFourTest.lean"
sed 's/^  (p + 41768 ≤ i && i < p + 41776)$/  false/' model/JoinFourTest.lean > model/N18.lean
cmp -s model/N18.lean model/JoinFourTest.lean && { echo "N18: no change made"; bad=1; }
expect_fail N18 bash -c "cd model && lake env lean N18.lean"
sed 's/^            (if inp.get! 31441 != 0 then \[aA.key\] else \[\])$/            ([] : List Pubkey)/' model/JoinFourTest.lean > model/N19.lean
cmp -s model/N19.lean model/JoinFourTest.lean && { echo "N19: no change made"; bad=1; }
expect_fail N19 bash -c "cd model && lake env lean N19.lean"
sed 's/let wA := inp.get! 31442 != 0/let wA := false/' model/JoinFourTest.lean > model/N20.lean
cmp -s model/N20.lean model/JoinFourTest.lean && { echo "N20: no change made"; bad=1; }
expect_fail N20 bash -c "cd model && lake env lean N20.lean"
python3 - <<'PY'
s = open("model/JoinFour.lean").read()
i = s.index("theorem four_accounts_join"); j = s.index("    ∃ prog o,", i)
binders = s[i + len("theorem four_accounts_join"):j].rstrip().rstrip(":")
head = s[:s.index("namespace Bytes.JoinFour")].split("open LeanSvmJit", 1)[1]
def use(name, flags):
    b = binders.replace(" (wM wA : Bool)", "") if flags else binders
    f = flags or "wM wA"
    b = b.replace("kS kM kD kA wM wA", "kS kM kD kA " + f)
    open("model/" + name + ".lean", "w").write("import JoinFour\nopen LeanSvmJit" + head + "open Bytes.JoinFour\ntheorem use" + b + """
    (d : ByteArray) (hok : transferCheckedSpec (fourRegion c kS kM kD kA FLAGS signers ix) = .ok 0 d)
    (sPost : SvmState)
    (hpost : ∀ i, i < padOf (c.acctOrEmpty kA).data.size + 41816 + ix.size →
      sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i)
    (k : Pubkey) :
    TokenProgramRule c.acctOrEmpty rentMin signers (c.acctOrEmpty k)
      ((commitIx c (fourMetas kS kM kD kA FLAGS) signers sPost).accts k) := by
  obtain ⟨p, o, _, _, _, hv, h⟩ := four_accounts_join sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c kS kM kD kA
    FLAGS signers ix rentMin hSM hSD hMD hSA hMA hDA sizeS sizeM sizeD sizeA ix10 ixSmall tag I L F hc
  rw [hv, hok] at h
  rcases h with ⟨code, custom, e⟩ | ⟨d', e, h⟩
  · cases e
  · cases e
    exact h sPost hpost k
""".replace("FLAGS", f))
use("P12", None)
use("P13", "true true")
PY
expect_pass P12 bash -c "cd model && lake env lean P12.lean"
expect_pass P13 bash -c "cd model && lake env lean P13.lean"
printf "'A.b' depends on axioms: [propext, Evil.table_ok._native.native_decide.ax_1_1]\n" > n.txt
expect_fail N11 python3 tool/axioms.py n.txt A.b
printf "'A.b' depends on axioms: [propext, Bytes.Witness.transfer_witness._native.native_decide.ax_1_1]\n" > n.txt
expect_fail N22 python3 tool/axioms.py n.txt A.b
printf "'Bytes.Witness.transfer_witness' depends on axioms: [propext, Bytes.Witness.transfer_witness._native.native_decide.ax_1_1, Bytes.Witness.other._native.native_decide.ax_1_1]\n" > n.txt
expect_fail N23 python3 tool/axioms.py n.txt Bytes.Witness.transfer_witness
expect_pass P6 python3 tool/reasons.py build/diff.txt model/DIFFERENCES.md
python3 - <<'PY'
import re
out = open("build/diff.txt").read()
first = re.search(r"^  \S+ #\[([^,\](]+)", out, re.M).group(1)
rows = open("model/DIFFERENCES.md").read().split("\n")
open("n.md", "w").write("\n".join(r for r in rows if not r.startswith("| `" + first + "`")))
PY
expect_fail N12 python3 tool/reasons.py build/diff.txt n.md
python3 ../f.py up0 build/token.so 8917 & fp=$!; sleep 2
expect_pass P7 bash -c "python3 tool/fetch.py X n.so http://127.0.0.1:8917 && cmp n.so build/token.so"
kill $fp 2>/dev/null; wait $fp 2>/dev/null
python3 ../f.py up1 build/token.so 8918 & fp=$!; sleep 2
rc=0; python3 tool/fetch.py X n.so http://127.0.0.1:8918 > n.out 2>&1 || rc=$?
kill $fp 2>/dev/null; wait $fp 2>/dev/null
if [ $rc = 2 ]; then echo "N13: fails as it must: $(tail -1 n.out | cut -c1-60)"; else echo "N13: exit code $rc (must be 2)"; bad=1; fi
exit $bad
