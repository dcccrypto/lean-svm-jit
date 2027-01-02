import Callee
import CalleeFour
import Ran
import LeanSVM.Svm.ElfStep
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.TransactionHandlerTransfer

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Join Bytes.JoinFour Bytes.Callee Bytes.CalleeFour
open Bytes.TransferCheckedSelf (viewS)
open LeanSVM (ACC_MEM_LO SvmState CpiInvocation CpiAccountInfo memReadU64)
open LeanSVM.Verify (Pubkey splTokenProgId splToken2022ProgId Chain ChainAcct TxAccMeta VerifyCpiHandler commitIx
  Transferred OnlyBytes AgaveTxBounds EndAccepted Presents Answered)
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)
open Bytes.Ran (TokenRan pays_out_ran_transferred pays_in_ran_transferred)

namespace Bytes.CalleeHis

theorem metasOf_is_his (accounts : List (Pubkey × Bool × Bool)) :
    Bytes.Callee.metasOf accounts = LeanSVM.Verify.metasOf accounts := rfl

theorem instrStart_is_his (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (data : ByteArray)
    (progId : Pubkey) (cpi : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) :
    Bytes.Callee.instrStart c metas signers data progId cpi linked returns =
      LeanSVM.Svm.instrStart c metas signers data progId cpi linked returns := rfl

theorem tcData_is_his (amt : UInt64) (dec : UInt8) :
    tcData amt dec = LeanSVM.Verify.CallRecord.transferCheckedData amt dec := rfl

theorem pays_out_callee_his (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (vault mint dest : Pubkey) (amt : UInt64) (dec : UInt8)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (tag01 : (c.acctOrEmpty vault).splDelegateOpt = 0 ∨ (c.acctOrEmpty vault).splDelegateOpt = 1)
    (inner : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (signers : List Pubkey) (ix : ByteArray)
    (hdata : ix.data.toList = LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
    (hsigners : ∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ paysOut vault mint dest)
    (L : Layout m (region (LeanSVM.Svm.instrStart c (LeanSVM.Verify.metasOf (paysOut vault mint dest)) signers ix
      splTokenProgId inner linked returns) (31488 + ix.size)))
    (F : Frame m stk x10 fp) (hc : (218 : Int) ≤ cu.toInt) :
    AgaveTxBounds c (LeanSVM.Verify.metasOf (paysOut vault mint dest)) signers ix ∧
    ∃ prog o d, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      viewS o = .ok 0 d ∧
      ∀ post : SvmState,
        (∀ i, i < 31488 + ix.size → post.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        post.cpiCalls = [] →
        EndAccepted c (LeanSVM.Verify.metasOf (paysOut vault mint dest)) signers splTokenProgId post ∧
        Transferred c (commitIx c (LeanSVM.Verify.metasOf (paysOut vault mint dest)) signers post) mint vault dest
          vault amt :=
  pays_out_callee sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c vault mint dest amt dec hVD facts tag01 inner
    linked returns signers ix hdata hsigners L F hc

theorem pays_in_callee_his (sys : SyscallHandler) (m : GuestMem) (cu : Int64) (stk : ByteArray) (fp : Nat)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64)
    (c : Chain) (source mint vault authority : Pubkey) (amt : UInt64) (dec : UInt8)
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (tag01 : (c.acctOrEmpty source).splDelegateOpt = 0 ∨ (c.acctOrEmpty source).splDelegateOpt = 1)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty authority).data.size = 355 →
      (c.acctOrEmpty authority).owner ≠ splTokenProgId ∧ (c.acctOrEmpty authority).owner ≠ splToken2022ProgId)
    (inner : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (signers : List Pubkey) (ix : ByteArray)
    (hdata : ix.data.toList = LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
    (hsigners : ∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ paysIn source mint vault authority)
    (L : Layout m (region (LeanSVM.Svm.instrStart c (LeanSVM.Verify.metasOf (paysIn source mint vault authority))
      signers ix splTokenProgId inner linked returns) (padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size)))
    (F : Frame m stk x10 fp) (hc : (153 : Int) ≤ cu.toInt) :
    AgaveTxBounds c (LeanSVM.Verify.metasOf (paysIn source mint vault authority)) signers ix ∧
    ∃ prog o d, load elf = .ok prog ∧ prog.entryPc = 225 ∧
      Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 225 cu #[] m) o ∧
      view o = .ok 0 d ∧
      ∀ post : SvmState,
        (∀ i, i < padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size →
          post.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →
        post.cpiCalls = [] →
        EndAccepted c (LeanSVM.Verify.metasOf (paysIn source mint vault authority)) signers splTokenProgId post ∧
        Transferred c (commitIx c (LeanSVM.Verify.metasOf (paysIn source mint vault authority)) signers post) mint
          source vault authority amt :=
  pays_in_callee sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c source mint vault authority amt dec hSV hSA hMA
    hVA facts tag01 sizeA notMs inner linked returns signers ix hdata hsigners L F hc

theorem tokenRan_in_his_names (budget : Int) (data : List UInt8) (accounts : List (Pubkey × Bool × Bool))
    (c c' : Chain) :
    TokenRan budget data accounts c c' ↔
      ∃ (inner : VerifyCpiHandler) (linked : List (List UInt8))
        (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
        (signers : List Pubkey) (ix : ByteArray) (post : SvmState),
        ix.data.toList = data ∧
        (∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ accounts) ∧
        AgaveTxBounds c (LeanSVM.Verify.metasOf accounts) signers ix ∧
        Bytes.Ran.MachineRan budget (Bytes.Ran.inputSize c (LeanSVM.Verify.metasOf accounts) signers ix)
          (LeanSVM.Svm.instrStart c (LeanSVM.Verify.metasOf accounts) signers ix splTokenProgId inner linked returns)
          post ∧
        EndAccepted c (LeanSVM.Verify.metasOf accounts) signers splTokenProgId post ∧
        c' = commitIx c (LeanSVM.Verify.metasOf accounts) signers post :=
  Iff.rfl

theorem parts_of_snapshot {a b : ChainAcct}
    (h : LeanSVM.Verify.CpiAccountSnapshot.of a = LeanSVM.Verify.CpiAccountSnapshot.of b) :
    a.lamports = b.lamports ∧ a.owner = b.owner ∧ a.data = b.data := by
  have hl : a.lamports = b.lamports := congrArg LeanSVM.CpiAccountSnapshot.lamports h
  have ho : LeanSVM.Verify.pubkeyToBytes a.owner = LeanSVM.Verify.pubkeyToBytes b.owner :=
    congrArg LeanSVM.CpiAccountSnapshot.owner h
  have hd : a.data.data.toList = b.data.data.toList := congrArg LeanSVM.CpiAccountSnapshot.data h
  exact ⟨hl, LeanSVM.Verify.pubkeyToBytes_injective ho, ByteArray.ext (Array.ext' hd)⟩

theorem onlyBytes_of_parts {lo hi : Nat} {x b b' : ChainAcct}
    (hl : b'.lamports = b.lamports) (ho : b'.owner = b.owner) (hd : b'.data = b.data)
    (h : OnlyBytes lo hi x b) : OnlyBytes lo hi x b' := by
  unfold LeanSVM.Verify.OnlyBytes at h ⊢
  first
    | (rw [hl, ho, hd]; exact h)
    | (obtain ⟨o, s, l, r⟩ := h
       exact ⟨ho.trans o, (congrArg ByteArray.size hd).trans s, fun n => hl.trans (l n),
         fun i hi' => (congrArg (fun d => LeanSVM.Verify.byteArrayRead d i) hd).trans (r i hi')⟩)

theorem transferred_of_shown {c c' c'' : Chain} {mint src dst auth : Pubkey} {amount : UInt64}
    (hs : LeanSVM.Verify.CpiAccountSnapshot.of (c''.acctOrEmpty src) =
      LeanSVM.Verify.CpiAccountSnapshot.of (c'.acctOrEmpty src))
    (hd : LeanSVM.Verify.CpiAccountSnapshot.of (c''.acctOrEmpty dst) =
      LeanSVM.Verify.CpiAccountSnapshot.of (c'.acctOrEmpty dst))
    (moved : Transferred c c' mint src dst auth amount) :
    Transferred c c'' mint src dst auth amount := by
  obtain ⟨sl, so, sd⟩ := parts_of_snapshot hs
  obtain ⟨dl, dow, dd⟩ := parts_of_snapshot hd
  have sAmt : (c''.acctOrEmpty src).splAmount = (c'.acctOrEmpty src).splAmount := by
    first
      | (unfold LeanSVM.Verify.ChainAcct.splAmount; rw [sd])
      | exact congrArg (fun d => LeanSVM.Verify.byteArrayReadU64 d 64) sd
  have dAmt : (c''.acctOrEmpty dst).splAmount = (c'.acctOrEmpty dst).splAmount := by
    first
      | (unfold LeanSVM.Verify.ChainAcct.splAmount; rw [dd])
      | exact congrArg (fun d => LeanSVM.Verify.byteArrayReadU64 d 64) dd
  have left : (c''.acctOrEmpty src).splAmount.toNat + amount.toNat = (c.acctOrEmpty src).splAmount.toNat := by
    rw [sAmt]
    exact moved.left
  have arrived : (c''.acctOrEmpty dst).splAmount.toNat = (c.acctOrEmpty dst).splAmount.toNat + amount.toNat := by
    rw [dAmt]
    exact moved.arrived
  have sourceBytes : OnlyBytes 64 129 (c.acctOrEmpty src) (c''.acctOrEmpty src) :=
    onlyBytes_of_parts sl so sd moved.sourceBytes
  have sourceByOwner : (c.acctOrEmpty src).splDelegateOpt = 0 →
      OnlyBytes 64 72 (c.acctOrEmpty src) (c''.acctOrEmpty src) :=
    fun h => onlyBytes_of_parts sl so sd (moved.sourceByOwner h)
  have destinationBytes : OnlyBytes 64 72 (c.acctOrEmpty dst) (c''.acctOrEmpty dst) :=
    onlyBytes_of_parts dl dow dd moved.destinationBytes
  have wrapped : (c.acctOrEmpty src).splIsNative ≠ 0 →
      (c''.acctOrEmpty src).lamports.toNat + amount.toNat = (c.acctOrEmpty src).lamports.toNat ∧
      (c''.acctOrEmpty dst).lamports.toNat = (c.acctOrEmpty dst).lamports.toNat + amount.toNat := by
    intro h
    rw [sl, dl]
    exact moved.wrapped h
  have unwrapped : (c.acctOrEmpty src).splIsNative = 0 →
      (c''.acctOrEmpty dst).lamports = (c.acctOrEmpty dst).lamports := by
    intro h
    rw [dl]
    exact moved.unwrapped h
  exact ⟨moved.source, moved.destination, moved.allowed, left, arrived, sourceBytes, sourceByOwner,
    destinationBytes, wrapped, unwrapped⟩

theorem pays_out_answered {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c c1 c' : Chain}
    {vault mint dest : Pubkey} {amt : UInt64} {dec : UInt8}
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysOut vault mint dest) c)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (tag01 : (c.acctOrEmpty vault).splDelegateOpt = 0 ∨ (c.acctOrEmpty vault).splDelegateOpt = 1)
    (ran : TokenRan 218 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysOut vault mint dest) c c1)
    (kept : ∀ (i : Nat) (info : CpiAccountInfo), inv.infos[i]? = some info →
      memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen)
    (returned : Answered mem' inv splTokenProgId (paysOut vault mint dest) c c1)
    (answered : Answered mem' inv splTokenProgId (paysOut vault mint dest) c c') :
    Transferred c c' mint vault dest vault amt := by
  have len : inv.infos.length = 4 := by
    have h := congrArg List.length presents.infos
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysOut, paysIn] at h; omega)
  have lt0 : 0 < inv.infos.length := by omega
  have lt2 : 2 < inv.infos.length := by omega
  have h0 := List.getElem?_eq_getElem lt0
  have h2 := List.getElem?_eq_getElem lt2
  have hs : LeanSVM.Verify.CpiAccountSnapshot.of (c'.acctOrEmpty vault) =
      LeanSVM.Verify.CpiAccountSnapshot.of (c1.acctOrEmpty vault) :=
    (answered 0 (vault, true, false) _ rfl h0 rfl facts.srcOwner (kept 0 _ h0)).trans
      (returned 0 (vault, true, false) _ rfl h0 rfl facts.srcOwner (kept 0 _ h0)).symm
  have hd : LeanSVM.Verify.CpiAccountSnapshot.of (c'.acctOrEmpty dest) =
      LeanSVM.Verify.CpiAccountSnapshot.of (c1.acctOrEmpty dest) :=
    (answered 2 (dest, true, false) _ rfl h2 rfl facts.dstOwner (kept 2 _ h2)).trans
      (returned 2 (dest, true, false) _ rfl h2 rfl facts.dstOwner (kept 2 _ h2)).symm
  exact transferred_of_shown hs hd (pays_out_ran_transferred c c1 vault mint dest amt dec hVD facts tag01 ran)

theorem pays_in_answered {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c c1 c' : Chain}
    {source mint vault authority : Pubkey} {amt : UInt64} {dec : UInt8}
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysIn source mint vault authority) c)
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (tag01 : (c.acctOrEmpty source).splDelegateOpt = 0 ∨ (c.acctOrEmpty source).splDelegateOpt = 1)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty authority).data.size = 355 →
      (c.acctOrEmpty authority).owner ≠ splTokenProgId ∧ (c.acctOrEmpty authority).owner ≠ splToken2022ProgId)
    (ran : TokenRan 153 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysIn source mint vault authority)
      c c1)
    (kept : ∀ (i : Nat) (info : CpiAccountInfo), inv.infos[i]? = some info →
      memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen)
    (returned : Answered mem' inv splTokenProgId (paysIn source mint vault authority) c c1)
    (answered : Answered mem' inv splTokenProgId (paysIn source mint vault authority) c c') :
    Transferred c c' mint source vault authority amt := by
  have len : inv.infos.length = 4 := by
    have h := congrArg List.length presents.infos
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysOut, paysIn] at h; omega)
  have lt0 : 0 < inv.infos.length := by omega
  have lt2 : 2 < inv.infos.length := by omega
  have h0 := List.getElem?_eq_getElem lt0
  have h2 := List.getElem?_eq_getElem lt2
  have hs : LeanSVM.Verify.CpiAccountSnapshot.of (c'.acctOrEmpty source) =
      LeanSVM.Verify.CpiAccountSnapshot.of (c1.acctOrEmpty source) :=
    (answered 0 (source, true, false) _ rfl h0 rfl facts.srcOwner (kept 0 _ h0)).trans
      (returned 0 (source, true, false) _ rfl h0 rfl facts.srcOwner (kept 0 _ h0)).symm
  have hd : LeanSVM.Verify.CpiAccountSnapshot.of (c'.acctOrEmpty vault) =
      LeanSVM.Verify.CpiAccountSnapshot.of (c1.acctOrEmpty vault) :=
    (answered 2 (vault, true, false) _ rfl h2 rfl facts.dstOwner (kept 2 _ h2)).trans
      (returned 2 (vault, true, false) _ rfl h2 rfl facts.dstOwner (kept 2 _ h2)).symm
  exact transferred_of_shown hs hd
    (pays_in_ran_transferred c c1 source mint vault authority amt dec hSV hSA hMA hVA facts tag01 sizeA notMs ran)

end Bytes.CalleeHis
