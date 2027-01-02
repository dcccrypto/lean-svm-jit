import Field
import Bytes.Check

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.TransferChecked Bytes.Rule Bytes.Join Bytes.JoinFour Bytes.Field
open LeanSVM (ACC_MEM_LO SvmState)
open LeanSVM.Verify (ChainAcct Pubkey byteArrayRead splTokenProgId TokenProgramRule Chain serializeTx commitIx)

namespace Bytes.Witness

abbrev kSrc : Pubkey := ⟨11, 0, 0, 0⟩
abbrev kMint : Pubkey := ⟨12, 0, 0, 0⟩
abbrev kDst : Pubkey := ⟨13, 0, 0, 0⟩
abbrev kPayer : Pubkey := ⟨14, 0, 0, 0⟩

def bytesOf (n : Nat) (f : Nat → UInt8) : ByteArray := ByteArray.mk (Array.ofFn (n := n) fun i => f i.val)

def srcData : ByteArray := bytesOf 165 fun i =>
  if i == 0 then 12 else if i == 32 then 14 else if i == 64 then 232 else if i == 65 then 3
  else if i == 108 then 1 else 0

def dstData : ByteArray := bytesOf 165 fun i =>
  if i == 0 then 12 else if i == 32 then 15 else if i == 64 then 5 else if i == 108 then 1 else 0

def mintData : ByteArray := bytesOf 82 fun i =>
  if i == 36 then 237 else if i == 37 then 3 else if i == 44 then 6 else if i == 45 then 1 else 0

def aSrc : ChainAcct := { key := kSrc, owner := splTokenProgId, lamports := 2039280, data := srcData }
def aMint : ChainAcct := { key := kMint, owner := splTokenProgId, lamports := 1461600, data := mintData }
def aDst : ChainAcct := { key := kDst, owner := splTokenProgId, lamports := 2039280, data := dstData }
def aPayer : ChainAcct := { key := kPayer, owner := Pubkey.zero, lamports := 1000000, data := ByteArray.empty }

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

def chain : Chain := chain4 aSrc aMint aDst aPayer

def ixData : ByteArray := ByteArray.mk #[12, 250, 0, 0, 0, 0, 0, 0, 0, 6]

def input : ByteArray := fourRegion chain kSrc kMint kDst kPayer false true [kPayer] ixData

def isRet : Res → Bool
  | .ok _ d => rd .b8 d 160 == 750 && rd .b8 d 21088 == 255
  | _ => false

theorem stack_size (inp : ByteArray) : (Check.mem0 inp).stack.data.size = 262144 := by
  show (Array.replicate (4096 * 64) (0 : UInt8)).size = 262144
  first
    | exact Array.size_replicate ..
    | simp
    | rw [Array.size_replicate]

theorem layout0 (inp : ByteArray) : Layout (Check.mem0 inp) inp :=
  ⟨rfl, by rw [stack_size]; decide, rfl, rfl, rfl⟩

theorem frame0 (inp : ByteArray) : Frame (Check.mem0 inp) (Check.mem0 inp).stack.data 0x200001000 4096 :=
  ⟨rfl, rfl, by decide, by decide, by rw [stack_size]; decide⟩

theorem transfer_witness (sys : SyscallHandler) (rentMin : Nat) :
    ∃ prog o d, load elf = .ok prog ∧
      Reaches prog sys (mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 200000 #[] (Check.mem0 input)) o ∧
      view o = .ok 0 d ∧ rd .b8 d 160 = 750 ∧ rd .b8 d 21088 = 255 ∧
      ∀ k, TokenProgramRule chain.acctOrEmpty rentMin [kPayer] (chain.acctOrEmpty k)
        ((commitIx chain (fourMetas kSrc kMint kDst kPayer false true) [kPayer]
          (after (serializeTx chain (fourMetas kSrc kMint kDst kPayer false true) [kPayer] ixData splTokenProgId)
            d 41826)).accts k) := by
  have hN : padOf (chain.acctOrEmpty kPayer).data.size + 41816 + ixData.size = 41826 := by native_decide
  have hk : isRet (transferCheckedSpec input) = true := by native_decide
  obtain ⟨p, o, hp, _, hr, hv, h⟩ :=
    four_accounts_join sys (Check.mem0 input) 200000 (Check.mem0 input).stack.data 4096 0 0 0 0 0 0 0 0 0
      0x200001000 chain kSrc kMint kDst kPayer false true [kPayer] ixData rentMin
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide)
      ⟨by native_decide, by native_decide, by native_decide, by native_decide⟩
      (layout0 input) (frame0 input) (by native_decide)
  rcases h with ⟨code, custom, hE⟩ | ⟨d, hd, h⟩
  · have e : transferCheckedSpec input = .err code custom := hv.symm.trans hE
    rw [e] at hk
    have hk' : false = true := hk
    cases hk'
  · have e : transferCheckedSpec input = .ok 0 d := hv.symm.trans hd
    rw [e] at hk
    have hk' : (rd .b8 d 160 == 750 && rd .b8 d 21088 == 255) = true := hk
    have hk2 : (rd .b8 d 160 == 750) = true ∧ (rd .b8 d 21088 == 255) = true := by
      rw [Bool.and_eq_true] at hk'
      exact hk'
    refine ⟨p, o, d, hp, hr, hd, eq_of_beq hk2.1, eq_of_beq hk2.2, ?_⟩
    exact h
      (after (serializeTx chain (fourMetas kSrc kMint kDst kPayer false true) [kPayer] ixData splTokenProgId) d
        41826)
      (fun i hi => after_agree _ d 41826 (by omega) i (by omega))

end Bytes.Witness
