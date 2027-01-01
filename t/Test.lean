import Bytes.TransferSpec

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Transfer

def errR0 (code custom : UInt64) : UInt64 := if code = 0 then custom else (code + 1) <<< 32

def applyDiff (b : ByteArray) (s : String) : ByteArray := Id.run do
  let mut out := b
  if s.isEmpty then return out
  for part in s.splitOn "," do
    match part.splitOn ":" with
    | [o, v] => out := out.set! o.toNat! v.toNat!.toUInt8
    | _ => pure ()
  return out

def mem0 (inp : ByteArray) : GuestMem :=
  { rodata := ⟨0x100000000, ByteArray.empty, false⟩
    stack := ⟨0x200000000, ⟨Array.replicate (4096 * 64) 0⟩, true⟩
    heap := ⟨0x300000000, ⟨Array.replicate 32768 0⟩, true⟩
    input := ⟨0x400000000, inp, true⟩ }

def main : IO Unit := do
  let lines ← IO.FS.lines "cases.txt"
  let .ok p := load elf | throw (IO.userError "the file does not load")
  let mut bad : Array String := #[]
  let mut nOk := 0
  let mut nErr := 0
  let mut hisErr : Array (Nat × Nat) := #[]
  for l in lines do
    match l.splitOn "|" with
    | [name, hex, res, cu, diff] =>
      let inp := hexBytes hex
      let exp := applyDiff inp diff
      let r0 := res.toNat!.toUInt64
      let st0 := mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 200000 #[] (mem0 inp)
      let his := runFuel p (fun _ st => .halt .syscallAbort st) 400 st0
      let pass : Bool :=
        guardB inp &&
        (match transferSpec inp with
        | .ok r d =>
          r == 0 && r0 == 0 && d.data == exp.data &&
          (match his with
           | .halt .ok st => st.getReg 0 == 0 && st.mem.input.data.data == exp.data &&
               st.cu == 200000 - Int64.ofNat cu.toNat!
           | _ => false)
        | .err c k =>
          r0 != 0 && errR0 c k == r0 &&
          (match his with
           | .halt .ok _ => false
           | _ => true)
        | .other _ => false)
      match transferSpec inp with
      | .ok _ _ => nOk := nOk + 1
      | _ => nErr := nErr + 1
      match his with
      | .halt .ok _ => pure ()
      | .halt c st => hisErr := hisErr.push (c.toUInt32.toNat, st.pc)
      | .cont st => hisErr := hisErr.push (99, st.pc)
      if !pass then bad := bad.push name
    | _ => pure ()
  IO.println s!"cases {lines.size}: spec ok {nOk}, spec err {nErr}; disagreements {bad.size} {bad}"
  IO.println s!"F: {hisErr.toList.eraseDups}"

#eval main
