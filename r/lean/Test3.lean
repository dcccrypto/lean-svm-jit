import Bytes.TransferCheckedSpec
import Bytes.Elf

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.TransferChecked

def find (name : String) : IO ByteArray := do
  for l in ← IO.FS.lines "cases2.txt" do
    match l.splitOn "|" with
    | [n, hex, _, _, _] => if n == name then return hexBytes hex
    | _ => pure ()
  throw (IO.userError s!"no case {name}")

def rentMin : Nat := 2039280

def ZERO : UInt64 × UInt64 × UInt64 × UInt64 := (0, 0, 0, 0)
def INCINERATOR : UInt64 × UInt64 × UInt64 × UInt64 :=
  (0x6011348d72903300, 0xdb00ffbf11c9bd79, 0xa69cf7cccd2e4dd4, 0xe13800e1)

def unsignedLiveDst (a : ByteArray) : Bool :=
  guardB a && key a 20976 == TOKEN && (rd .b1 a 21132 == 1 || rd .b1 a 21132 == 2) &&
  key a 21056 != key a 31448 && rd .b4 a 21096 == 0 && rd .b4 a 21153 == 0 &&
  key a 21056 != ZERO && key a 21056 != INCINERATOR

def amt (a : ByteArray) : Nat := (rd .b8 a 21088).toNat
def lam (a : ByteArray) : Nat := (rd .b8 a 21008).toNat
def sent (a : ByteArray) : Nat := (amount a).toNat

def w1 (a : ByteArray) : Bool := rd .b4 a 21133 == 0 && decide (2 ^ 64 ≤ amt a + sent a)
def w2 (a : ByteArray) : Bool := rd .b1 a 205 == 1 && decide (2 ^ 64 ≤ lam a + sent a)
def w3 (a : ByteArray) : Bool :=
  rd .b4 a 21133 != 0 && rd .b1 a 205 != 1 && decide (amt a + rentMin ≤ lam a) &&
  decide (amt a + sent a < 2 ^ 64) && decide (lam a < amt a + sent a + rentMin)

def brokenClauses (a : ByteArray) : List String :=
  (if decide ((rd .b8 a 160).toNat + amt a < 2 ^ 64) then [] else ["i1"]) ++
  (if decide ((rd .b8 a 80).toNat + lam a < 2 ^ 64) then [] else ["i2"]) ++
  (if rd .b1 a 205 != 1 || decide ((rd .b8 a 160).toNat ≤ (rd .b8 a 80).toNat) then [] else ["i3"]) ++
  (if rd .b4 a 21133 == 0 || rd .b1 a 205 == 1 then [] else ["i4"])

def one (name way clause : String) (hyp : ByteArray → Bool) (broken : ByteArray → ByteArray → Bool)
    (say : ByteArray → ByteArray → String) : IO Unit := do
  let a ← find name
  match transferCheckedSpec a with
  | .ok r d =>
    unless r == 0 && unsignedLiveDst a && hyp a && broken a d && brokenClauses a == [clause] do
      throw (IO.userError s!"{name}: not as expected")
    IO.println s!"{name}: G({way}); {clause}; {say a d}"
  | _ => throw (IO.userError s!"{name}: not as expected")

def main : IO Unit := do
  let p ← find "plain"
  match transferCheckedSpec p with
  | .ok _ _ =>
    unless brokenClauses p == [] do throw (IO.userError "plain: not as expected")
    IO.println "plain: G0"
  | _ => throw (IO.userError "plain: not as expected")
  one "dst_wraps" "w1" "i1" w1 (fun a d => decide (amt d < amt a))
    (fun a d => s!"{amt a} -> {amt d}")
  one "native_dst_lamports_wrap" "w2" "i2" w2 (fun a d => decide (lam d < lam a))
    (fun a d => s!"{lam a} -> {lam d}")
  one "native_uncovered_src" "w2" "i3" w2 (fun a d => decide (lam d < lam a))
    (fun a d => s!"{lam a} -> {lam d}")
  one "native_dst_backed" "w3" "i4" w3 (fun _ d => !decide (amt d + rentMin ≤ lam d))
    (fun a d => s!"{decide (amt a + rentMin ≤ lam a)} -> {decide (amt d + rentMin ≤ lam d)}")

#eval main
