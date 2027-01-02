import JoinFour
import Bytes.Check

open LeanSvmJit.Sbpf Bytes Bytes.Rule Bytes.Join Bytes.JoinFour Bytes.TransferChecked
open LeanSVM (ACC_MEM_LO SvmState)
open LeanSVM.Verify (ChainAcct Pubkey Chain commitIx serializeTx splTokenProgId)

namespace Bytes.JoinFourTest

def acctAt (inp : ByteArray) (o len : Nat) : ChainAcct :=
  { key := pk inp (o + 8), owner := pk inp (o + 40), lamports := rd .b8 inp (o + 72),
    data := inp.extract (o + 88) (o + 88 + len), executable := false }

def chain4 (a1 a2 a3 a4 : ChainAcct) : Chain :=
  { accts := fun k => if k == a1.key then some a1 else if k == a2.key then some a2
      else if k == a3.key then some a3 else if k == a4.key then some a4 else none
    keysConsistent := by
      intro k a h
      try dsimp only at h
      split at h
      · rename_i e; cases h; exact (eq_of_beq e).symm
      · split at h
        · rename_i e; cases h; exact (eq_of_beq e).symm
        · split at h
          · rename_i e; cases h; exact (eq_of_beq e).symm
          · split at h
            · rename_i e; cases h; exact (eq_of_beq e).symm
            · cases h }

def canon (inp : ByteArray) : Bool :=
  guardB inp && inp.get! 10 == 1 && decide (inp.get! 10514 ≤ 1) && inp.get! 20938 == 1 &&
  decide (inp.get! 31442 ≤ 1) &&
  decide (inp.get! 9 ≤ 1) && decide (inp.get! 10513 ≤ 1) && decide (inp.get! 20937 ≤ 1) &&
  decide (inp.get! 31441 ≤ 1) &&
  inp.get! 11 == 0 && inp.get! 10515 == 0 && inp.get! 20939 == 0 && inp.get! 31443 == 0 &&
  pk inp 16 != pk inp 10520 && pk inp 16 != pk inp 20944 && pk inp 10520 != pk inp 20944 &&
  pk inp 16 != pk inp 31448 && pk inp 10520 != pk inp 31448 && pk inp 20944 != pk inp 31448

def rentPlace (p i : Nat) : Bool :=
  (10504 ≤ i && i < 10512) || (20928 ≤ i && i < 20936) || (31432 ≤ i && i < 31440) ||
  (p + 41768 ≤ i && i < p + 41776)

def withRegion (s : SvmState) (d : ByteArray) : SvmState :=
  { s with mem := fun a =>
      if ACC_MEM_LO ≤ a && (a - ACC_MEM_LO).toNat < d.size then d.get! (a - ACC_MEM_LO).toNat else 0 }

def outcome (b : ByteArray) : Res :=
  let m := Check.mem0 b
  view (blk225 m b 200000 m.stack.data 4096 0 0 0 0 0 0 0 0 0 0x200001000)

def run (file : String) (limit : Nat) : IO Unit := do
  let lines ← IO.FS.lines file
  let mut nCanon := 0
  let mut nRun := 0
  let mut nRet := 0
  let mut nBig := 0
  let mut nWA := 0
  let mut nWARet := 0
  let mut nWM := 0
  let mut bad : Array String := #[]
  for l in lines do
    match l.splitOn "|" with
    | [name, hex, _, _, _] =>
      let inp := hexBytes hex
      if canon inp then
        nCanon := nCanon + 1
        if nRun < limit then
          nRun := nRun + 1
          let n := (rd .b8 inp 31520).toNat
          let p := padOf n
          if n > 0 then nBig := nBig + 1
          let aS := acctAt inp 8 165
          let aM := acctAt inp 10512 82
          let aD := acctAt inp 20936 165
          let aA := acctAt inp 31440 n
          let c := chain4 aS aM aD aA
          let wM := inp.get! 10514 != 0
          let wA := inp.get! 31442 != 0
          let signers := (if inp.get! 9 != 0 then [aS.key] else []) ++
            (if inp.get! 10513 != 0 then [aM.key] else []) ++ (if inp.get! 20937 != 0 then [aD.key] else []) ++
            (if inp.get! 31441 != 0 then [aA.key] else [])
          let ix := inp.extract (p + 41784) (p + 41784 + (rd .b8 inp (p + 41776)).toNat)
          let r := fourRegion c aS.key aM.key aD.key aA.key wM wA signers ix
          let places := List.range inp.size
          let same := r.size == inp.size && places.all (fun i => rentPlace p i || r.get! i == inp.get! i)
          let zero := places.all (fun i => !rentPlace p i || r.get! i == 0)
          let o1 := outcome r
          let agree :=
            match o1, outcome inp with
            | .ok r1 d1, .ok r2 d2 => r1 == r2 && places.all (fun i => rentPlace p i || d1.get! i == d2.get! i)
            | .err a b, .err a' b' => a == a' && b == b'
            | _, _ => false
          let spec := Check.sameRes o1 (transferCheckedSpec r)
          let back :=
            match o1 with
            | .ok _ d =>
              let s := serializeTx c (fourMetas aS.key aM.key aD.key aA.key wM wA) signers ix splTokenProgId
              let c' := commitIx c (fourMetas aS.key aM.key aD.key aA.key wM wA) signers (withRegion s d)
              (match c'.accts aS.key, c'.accts aD.key, c'.accts aM.key, c'.accts aA.key with
               | some bS, some bD, some bM, some bA =>
                 bS.data.data == (d.extract 96 261).data && bS.lamports == rd .b8 d 80 && bS.owner == pk d 48 &&
                 bD.data.data == (d.extract 21024 21189).data && bD.lamports == rd .b8 d 21008 &&
                 bD.owner == pk d 20976 && bM.data.data == aM.data.data && bM.lamports == aM.lamports &&
                 bM.owner == aM.owner && bA.data.data == aA.data.data && bA.lamports == aA.lamports &&
                 bA.owner == aA.owner
               | _, _, _, _ => false)
            | _ => true
          if wA then nWA := nWA + 1
          if wM then nWM := nWM + 1
          match o1 with
          | .ok _ _ =>
            nRet := nRet + 1
            if wA then nWARet := nWARet + 1
          | _ => pure ()
          if !(same && zero && agree && spec && back) then
            bad := bad.push s!"{name}({same} {zero} {agree} {spec} {back})"
    | _ => bad := bad.push "(a line that is no case)"
  IO.println s!"J4: {lines.size} {nCanon} {nRun} {nBig} {nWA} {nWM} {nRet} {nWARet} {bad.size} {bad}"
  unless bad.isEmpty do throw (IO.userError s!"J4: {bad.size}")
  unless nRet > 0 && nRun > nRet && nBig > 0 && nWARet > 0 && nWA > nWARet && nWM > 0 do
    throw (IO.userError "J4: empty")

end Bytes.JoinFourTest

#eval Bytes.JoinFourTest.run "../lean/cases2.txt" 72
