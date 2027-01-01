import Bytes.TransferCheckedSpec
import Bytes.Elf

open LeanSvmJit.Sbpf Bytes Bytes.TransferChecked

def find (name : String) : IO ByteArray := do
  for l in ← IO.FS.lines "cases2.txt" do
    match l.splitOn "|" with
    | [n, hex, _, _, _] => if n == name then return hexBytes hex
    | _ => pure ()
  throw (IO.userError s!"no case {name}")

def main : IO Unit := do
  let rentMin : Nat := 2039280
  let a ← find "dst_wraps"
  match transferCheckedSpec a with
  | .ok _ d =>
    let before := (rd .b8 a 21088).toNat
    let after := (rd .b8 d 21088).toNat
    let ownerSigned := key a 21056 == key a 31448
    IO.println s!"dst_wraps: G1 {before} -> {after} / {ownerSigned}"
    unless decide (after < before) && !ownerSigned do throw (IO.userError "dst_wraps: not as expected")
  | _ => throw (IO.userError "dst_wraps: not as expected")
  let b ← find "native_dst_backed"
  match transferCheckedSpec b with
  | .ok _ d =>
    let am0 := (rd .b8 b 21088).toNat
    let lam0 := (rd .b8 b 21008).toNat
    let am1 := (rd .b8 d 21088).toNat
    let lam1 := (rd .b8 d 21008).toNat
    let b0 := decide (am0 + rentMin ≤ lam0)
    let b1 := decide (am1 + rentMin ≤ lam1)
    IO.println s!"native_dst_backed: G2 {rd .b4 b 21133} / {b0} / {b1}"
    unless rd .b4 b 21133 != 0 && b0 && !b1 do throw (IO.userError "native_dst_backed: not as expected")
  | _ => throw (IO.userError "native_dst_backed: not as expected")

#eval main
