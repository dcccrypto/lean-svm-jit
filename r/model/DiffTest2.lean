import LeanSVM.Runtime
import Bytes.TransferCheckedSpec

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.TransferChecked

def INPUT : UInt64 := 0x400000000
def AUX : UInt64 := 0x300000000

def le64 (v : UInt64) : List UInt8 := (List.range 8).map (fun i => (v >>> (8 * i).toUInt64).toUInt8)

def accOffs : List Nat := [8, 10512, 20936, 31440]

def auxBytes (inp : ByteArray) : ByteArray := Id.run do
  let mut out := inp.extract (inp.size - 32) inp.size
  for acc in accOffs do
    out := out ++ ⟨(le64 (INPUT + (acc + 8).toUInt64)).toArray⟩
    out := out ++ ⟨#[inp.get! (acc + 2), inp.get! (acc + 1), 0, 0, 0, 0, 0, 0]⟩
  let ixOff := (pad inp).toNat + 41784
  let ixLen := (rd .b8 inp ((pad inp).toNat + 41776)).toNat
  out := out ++ inp.extract ixOff (ixOff + ixLen)
  return out

def memOf (inp aux : ByteArray) : UInt64 → UInt8 := fun a =>
  if a ≥ INPUT && (a - INPUT).toNat < inp.size then inp.get! (a - INPUT).toNat
  else if a ≥ AUX && (a - AUX).toNat < aux.size then aux.get! (a - AUX).toNat
  else 0

def invOf (inp : ByteArray) : LeanSVM.CpiInvocation :=
  { progKeyPtr := AUX, metasPtr := AUX + 32, metasLen := 4, dataPtr := AUX + 96
    dataLen := rd .b8 inp ((pad inp).toNat + 41776)
    infos := accOffs.map (fun acc =>
      { infoPtr := 0x300001000 + (acc * 56).toUInt64, keyPtr := INPUT + (acc + 8).toUInt64
        lamportsPtr := INPUT + (acc + 72).toUInt64, dataLen := rd .b8 inp (acc + 80)
        dataPtr := INPUT + (acc + 88).toUInt64, ownerPtr := INPUT + (acc + 40).toUInt64
        isSigner := inp.get! (acc + 1) != 0, isWritable := inp.get! (acc + 2) != 0 })
    seedsPtr := 0, seedsLen := 0 }

def model (inp : ByteArray) : UInt64 × ByteArray :=
  let (rc, mem') := LeanSVM.defaultCpiHandler (memOf inp (auxBytes inp)) (invOf inp)
  (rc, ⟨(Array.range inp.size).map (fun i => mem' (INPUT + i.toUInt64))⟩)

def why (inp : ByteArray) : Array String := Id.run do
  let amt := amount inp
  let mut w : Array String := #[]
  if rd .b8 inp 21088 + amt < amt then w := w.push "r1"
  if (rd .b4 inp 205 != 0) != (rd .b4 inp 21133 != 0) then w := w.push "r2"
  if rd .b1 inp 205 == 1 && rd .b8 inp 80 < amt then w := w.push "r3"
  if rd .b1 inp 205 == 1 && rd .b8 inp 21008 + amt < amt then w := w.push "r10"
  if (rd .b1 inp 205 == 1) != (rd .b4 inp 205 != 0) then w := w.push "r4"
  if (rd .b1 inp 168 == 1) != (rd .b4 inp 168 == 1) then w := w.push "r5"
  if key inp 48 != TOKEN || key inp 20976 != TOKEN then w := w.push "r6"
  if key inp 10552 != TOKEN then w := w.push "r8"
  if decide (isMultisig inp) then w := w.push s!"r7(m={rd .b1 inp 31528},init={rd .b1 inp 31530},signer={rd .b1 inp 31441})"
  if inp.get! 10 == 0 || inp.get! 20938 == 0 then w := w.push "r9"
  return w

def main : IO Unit := do
  let lines ← IO.FS.lines "../lean/cases2.txt"
  let mut agreeOk := 0
  let mut agreeErr := 0
  let mut sameRcOtherBytes : Array String := #[]
  let mut modelOnly : Array String := #[]
  let mut bytesOnly : Array String := #[]
  let mut unexplained : Array String := #[]
  for l in lines do
    match l.splitOn "|" with
    | [name, hex, _, _, _] =>
      let inp := hexBytes hex
      let (rc, out) := model inp
      match transferCheckedSpec inp with
      | .ok _ d =>
        if rc == 0 then
          if out.data == d.data then agreeOk := agreeOk + 1 else sameRcOtherBytes := sameRcOtherBytes.push name
        else
          if (why inp).isEmpty then unexplained := unexplained.push name
          bytesOnly := bytesOnly.push s!"{name} {why inp}"
      | _ =>
        if rc == 0 then
          if (why inp).isEmpty then unexplained := unexplained.push name
          modelOnly := modelOnly.push s!"{name} {why inp}"
        else agreeErr := agreeErr + 1
    | _ => unexplained := unexplained.push "(a line that is no case)"
  IO.println s!"T2 A: {agreeOk}; B: {agreeErr}"
  IO.println s!"C ({sameRcOtherBytes.size}): {sameRcOtherBytes}"
  IO.println s!"D ({bytesOnly.size}):"
  for x in bytesOnly do IO.println s!"  {x}"
  IO.println s!"E ({modelOnly.size}):"
  for x in modelOnly do IO.println s!"  {x}"
  unless sameRcOtherBytes.isEmpty && unexplained.isEmpty do
    throw (IO.userError s!"C {sameRcOtherBytes}; U {unexplained}")

#eval main
