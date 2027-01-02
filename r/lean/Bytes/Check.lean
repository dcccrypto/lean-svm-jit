import Bytes.View
import Bytes.Elf
import Bytes.TokenElf

open LeanSvmJit.Sbpf

namespace Bytes.Check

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

def sys0 : SyscallHandler := fun _ st => .halt .syscallAbort st

def sameSt (a b : VmState) : Bool :=
  a.regs == b.regs && a.pc == b.pc && a.cu == b.cu && a.mem.input.data.data == b.mem.input.data.data &&
    a.mem.stack.data.data == b.mem.stack.data.data

def reachesB (p : VerifiedProgram) (st0 : VmState) (o : Out) : Bool :=
  match o with
  | .halt s =>
    (match runFuel p sys0 400 st0 with
     | .halt .ok st => sameSt st s
     | _ => false)
  | .goes s =>
    (match runFuel p sys0 (st0.cu - s.cu).toInt.toNat st0 with
     | .halt .outOfCompute st => sameSt st s
     | _ => false)

def sameRes : Res → Res → Bool
  | .ok r d, .ok r' d' => r == r' && d.data == d'.data
  | .err c k, .err c' k' => c == c' && k == k'
  | _, _ => false

def run (file label : String) (guard : ByteArray → Bool) (gen : GuestMem → ByteArray → Out)
    (spec : ByteArray → Res) (vw : Out → Res := view) : IO Unit := do
  let f ← IO.FS.readBinFile "../build/token.so"
  unless f.data == Token.elf.data do
    throw (IO.userError "the Lean constant `elf` is not the file build/token.so")
  let lines ← IO.FS.lines file
  let .ok p := load Token.elf | throw (IO.userError "the file does not load")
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
      let m := mem0 inp
      let st0 := mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 200000 #[] m
      let o := gen m inp
      let s := spec inp
      let py : Bool :=
        match s, o with
        | .ok r d, .halt st =>
          r == 0 && r0 == 0 && d.data == exp.data && st.cu == 200000 - Int64.ofNat cu.toNat!
        | .err c k, .goes _ => r0 != 0 && errR0 c k == r0
        | _, _ => false
      let pass := guard inp && reachesB p st0 o && sameRes (vw o) s && py
      match s with
      | .ok _ _ => nOk := nOk + 1
      | _ =>
        nErr := nErr + 1
        match runFuel p sys0 400 st0 with
        | .halt c st => hisErr := hisErr.push (c.toUInt32.toNat, st.pc)
        | .cont st => hisErr := hisErr.push (99, st.pc)
      if !pass then bad := bad.push name
    | _ => bad := bad.push "(a line that is no case)"
  IO.println s!"{label} cases {lines.size}: spec ok {nOk}, spec err {nErr}; disagreements {bad.size} {bad}"
  IO.println s!"F: {hisErr.toList.eraseDups}"
  unless bad.isEmpty do throw (IO.userError s!"{label}: {bad.size} disagreements")

end Bytes.Check
