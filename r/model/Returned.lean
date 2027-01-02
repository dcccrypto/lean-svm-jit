import CalleeHis
import LeanSVM.Verify.TokenLayout
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.DslPdaSeedTable
import LeanSVM.Verify.HandlerCpiWriteback

open LeanSVM (CpiInvocation CpiAccountInfo memReadU64 memReadBytes cpiSnapshot)
open LeanSVM.Verify (Pubkey splTokenProgId splToken2022ProgId Chain ChainAcct Transferred OnlyBytes Presents Answered byteArrayRead
  pubkeyToBytes pubkeyToBytes_injective u64_add_toNat_noWrap inSpan)
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)
open LeanSVM.Verify.HandlerCpiWriteback (acctOrEmpty_key)
open Bytes.Callee (paysOut)
open Bytes.CalleeFour (paysIn)
open Bytes.Ran (TokenRan pays_out_ran pays_in_ran pays_out_ran_transferred pays_in_ran_transferred)

namespace Bytes.Returned

def written (accounts : List (Pubkey × Bool × Bool)) (left : Chain) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    UInt64 → UInt8 := fun x =>
  match (inv.infos.zip accounts).find? fun p =>
    decide (p.1.dataPtr.toNat ≤ x.toNat ∧ x.toNat < p.1.dataPtr.toNat + p.1.dataLen.toNat) && p.2.2.1 with
  | some p => byteArrayRead (left.acctOrEmpty p.2.1).data (x.toNat - p.1.dataPtr.toNat)
  | none => mem x

section Call
variable {program : Pubkey} {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {start left : Chain}
  {mem : UInt64 → UInt8} {inv : CpiInvocation}
  (shown : Presents mem inv program data accounts start)
include shown

theorem at_ {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : accounts[i]? = some a) (here : inv.infos[i]? = some info) :
    cpiSnapshot mem info = LeanSVM.Verify.CpiAccountSnapshot.of (start.acctOrEmpty a.1) := by
  have each := congrArg (fun l => l[i]?) shown.infos
  simp only [List.getElem?_map, here, declared, Option.map_some] at each
  exact Option.some.inj each

theorem size_at {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : accounts[i]? = some a) (here : inv.infos[i]? = some info) :
    (start.acctOrEmpty a.1).data.size = info.dataLen.toNat := by
  have length := congrArg (fun a => a.data.length) (at_ shown declared here)
  have read : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun p => congrArg Nat.succ (ih (p + 1))
  simp only [cpiSnapshot, LeanSVM.Verify.CpiAccountSnapshot.of, Array.length_toList] at length
  exact length.symm.trans (read _ _)

theorem key_at {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : accounts[i]? = some a) (here : inv.infos[i]? = some info) :
    memReadBytes mem info.keyPtr 32 = pubkeyToBytes a.1 := by
  have key := congrArg (·.key) (at_ shown declared here)
  simpa only [cpiSnapshot, LeanSVM.Verify.CpiAccountSnapshot.of, acctOrEmpty_key] using key

theorem header {info : CpiAccountInfo} (member : info ∈ inv.infos) {x : UInt64}
    (low : info.lamportsPtr.toNat ≤ x.toNat + 32) (high : x.toNat < info.lamportsPtr.toNat + 16) :
    written accounts left mem inv x = mem x := by
  unfold written
  rw [List.find?_eq_none.mpr fun p listed => ?_]
  have other : p.1 ∈ inv.infos := (List.of_mem_zip listed).1
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro within
  have placed := shown.placed other
  have := within.1
  have := within.2
  rw [placed.data] at *
  by_cases same : info.lamportsPtr = p.1.lamportsPtr
  · rw [same] at low high
    omega
  · have := shown.apart info member p.1 other same
    have := (shown.placed member).low
    omega

theorem word {info : CpiAccountInfo} (member : info ∈ inv.infos) {q : UInt64}
    (low : info.lamportsPtr.toNat ≤ q.toNat + 32) (high : q.toNat + 8 ≤ info.lamportsPtr.toNat + 16) :
    memReadU64 (written accounts left mem inv) q = memReadU64 mem q := by
  have bound := (shown.placed member).high
  refine LeanSVM.Verify.SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => ?_
  have := inside.1
  have := inside.2
  have size : (8 : UInt64).toNat = 8 := rfl
  exact header shown member (by omega) (by omega)

theorem data_at {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : accounts[i]? = some a) (here : inv.infos[i]? = some info) (writable : a.2.1 = true)
    (size : (left.acctOrEmpty a.1).data.size = (start.acctOrEmpty a.1).data.size) :
    memReadBytes (written accounts left mem inv) info.dataPtr info.dataLen.toNat =
      (left.acctOrEmpty a.1).data.data.toList := by
  have member : info ∈ inv.infos := List.mem_of_getElem? here
  have placed := shown.placed member
  have sizes : (left.acctOrEmpty a.1).data.size = info.dataLen.toNat :=
    size.trans (size_at shown declared here)
  have each : ∀ k : Nat, k < info.dataLen.toNat →
      written accounts left mem inv (info.dataPtr + UInt64.ofNat k) =
        byteArrayRead (left.acctOrEmpty a.1).data k := by
    intro k lt
    have bound := placed.high
    have address : (info.dataPtr + UInt64.ofNat k).toNat = info.dataPtr.toNat + k := by
      have data := placed.data
      have small : k < 2 ^ 64 := by omega
      rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]; omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    unfold written
    have found : ((inv.infos.zip accounts).find? fun p =>
        decide (p.1.dataPtr.toNat ≤ (info.dataPtr + UInt64.ofNat k).toNat ∧
          (info.dataPtr + UInt64.ofNat k).toNat < p.1.dataPtr.toNat + p.1.dataLen.toNat) && p.2.2.1).isSome := by
      rw [List.find?_isSome]
      refine ⟨(info, a), List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨here, declared⟩⟩, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, writable⟩
    obtain ⟨p, is⟩ := Option.isSome_iff_exists.mp found
    rw [is]
    have holds := List.find?_some is
    simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
    obtain ⟨j, both⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some is)
    obtain ⟨hereJ, declaredJ⟩ := List.getElem?_zip_eq_some.mp both
    have other : p.1 ∈ inv.infos := List.mem_of_getElem? hereJ
    have otherPlaced := shown.placed other
    have shared : p.1.lamportsPtr = info.lamportsPtr := by
      refine Classical.byContradiction fun differ => ?_
      have := shown.apart p.1 other info member differ
      have := holds.1.1
      have := holds.1.2
      have := otherPlaced.data
      have := placed.data
      omega
    have keys : p.2.1 = a.1 := by
      refine pubkeyToBytes_injective ?_
      rw [← key_at shown declaredJ hereJ, ← key_at shown declared here, (shown.slots p.1 other).key,
        (shown.slots info member).key, shared]
    have start' : p.1.dataPtr = info.dataPtr := by
      rw [(shown.slots p.1 other).data, (shown.slots info member).data, shared]
    simp only [keys, start', address, Nat.add_sub_cancel_left]
  refine List.ext_getElem ?_ fun k first second => ?_
  · have read : ∀ (n : Nat) (p : UInt64), (memReadBytes (written accounts left mem inv) p n).length = n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun p => congrArg Nat.succ (ih (p + 1))
    rw [read, Array.length_toList, ByteArray.size_data]
    exact sizes.symm
  · have at_k : ∀ (n : Nat) (p : UInt64) (k : Nat), k < n →
        (memReadBytes (written accounts left mem inv) p n)[k]? =
          some (written accounts left mem inv (p + UInt64.ofNat k)) := by
      intro n
      induction n with
      | zero => exact fun _ _ no => absurd no (Nat.not_lt_zero _)
      | succ n ih =>
        intro p k lt
        cases k with
        | zero => simp [memReadBytes]
        | succ k =>
          have next : p + 1 + UInt64.ofNat k = p + UInt64.ofNat (k + 1) := by
            rw [UInt64.add_assoc, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm]
          simp only [memReadBytes, List.getElem?_cons_succ]
          rw [ih (p + 1) k (Nat.lt_of_succ_lt_succ lt), next]
    have inside : k < info.dataLen.toNat := sizes ▸ (by simpa using second)
    have value := (at_k _ info.dataPtr k inside).symm.trans (List.getElem?_eq_getElem first)
    rw [← Option.some.inj value, each k inside]
    unfold LeanSVM.Verify.byteArrayRead
    rw [dite_eq_left (show k < (left.acctOrEmpty a.1).data.size by omega), Array.getElem_toList]
    rfl

theorem written_answers
    (kept : ∀ a ∈ accounts, a.2.1 = true →
      (left.acctOrEmpty a.1).owner = (start.acctOrEmpty a.1).owner ∧
      (left.acctOrEmpty a.1).lamports = (start.acctOrEmpty a.1).lamports ∧
      (left.acctOrEmpty a.1).data.size = (start.acctOrEmpty a.1).data.size) :
    (∀ (i : Nat) (info : CpiAccountInfo), inv.infos[i]? = some info →
      memReadU64 (written accounts left mem inv) (info.lamportsPtr + 8) = info.dataLen) ∧
    Answered (written accounts left mem inv) inv program accounts start left := by
  refine ⟨fun i info found => ?_, fun i a info declared found writable _ _ => ?_⟩
  · have member : info ∈ inv.infos := List.mem_of_getElem? found
    have placed := shown.placed member
    have high := placed.high
    have eight : (8 : UInt64).toNat = 8 := rfl
    have address : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), eight]
    have same : memReadU64 (written accounts left mem inv) (info.lamportsPtr + 8) =
        memReadU64 mem (info.lamportsPtr + 8) :=
      word shown member (by omega) (by omega)
    exact same.trans (shown.lengths info member).symm
  · have member : info ∈ inv.infos := List.mem_of_getElem? found
    have placed := shown.placed member
    have low := placed.low
    have high := placed.high
    have shape := at_ shown declared found
    have keeps := kept a (List.mem_of_getElem? declared) writable
    have lamports : memReadU64 (written accounts left mem inv) info.lamportsPtr =
        memReadU64 mem info.lamportsPtr :=
      word shown member (by omega) (by omega)
    have owner : memReadBytes (written accounts left mem inv) info.ownerPtr 32 =
        memReadBytes mem info.ownerPtr 32 := by
      refine LeanSVM.Verify.DslPdaExt.memReadBytes_congr 32 fun k lt => ?_
      have address : (info.ownerPtr + UInt64.ofNat k).toNat = info.ownerPtr.toNat + k := by
        have := placed.owner
        have small : k < 2 ^ 64 := by omega
        rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]; omega),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
      have := placed.owner
      exact header shown member (by omega) (by omega)
    show LeanSVM.Verify.CpiAccountSnapshot.of (left.acctOrEmpty a.1) = _
    have lamportsIs := congrArg (·.lamports) shape
    have ownerIs := congrArg (·.owner) shape
    simp only [cpiSnapshot, LeanSVM.Verify.CpiAccountSnapshot.of] at lamportsIs ownerIs
    simp only [LeanSVM.Verify.CpiAccountSnapshot.of, cpiSnapshot, LeanSVM.CpiAccountSnapshot.mk.injEq,
      acctOrEmpty_key, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [keeps.2.1, ← lamportsIs, lamports]
    · rw [keeps.1, ← ownerIs, owner]
    · exact (data_at shown declared found writable keeps.2.2).symm

end Call

theorem kept_of_onlyBytes {lo hi : Nat} {a b : ChainAcct} (h : OnlyBytes lo hi a b) (native : a.splIsNative = 0) :
    b.owner = a.owner ∧ b.lamports = a.lamports ∧ b.data.size = a.data.size := by
  unfold LeanSVM.Verify.OnlyBytes at h
  exact ⟨h.1, h.2.2.1 native, h.2.1⟩

theorem pays_out_returned {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain}
    {vault mint dest : Pubkey} {amt : UInt64} {dec : UInt8}
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysOut vault mint dest) c)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (tag01 : (c.acctOrEmpty vault).splDelegateOpt = 0 ∨ (c.acctOrEmpty vault).splDelegateOpt = 1) :
    ∃ (c1 : Chain) (mem' : UInt64 → UInt8),
      TokenRan 218 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysOut vault mint dest) c c1 ∧
      (∀ (i : Nat) (info : CpiAccountInfo), inv.infos[i]? = some info →
        memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen) ∧
      Answered mem' inv splTokenProgId (paysOut vault mint dest) c c1 := by
  obtain ⟨c1, ran⟩ := pays_out_ran c vault mint dest amt dec hVD facts tag01
  have moved := pays_out_ran_transferred c c1 vault mint dest amt dec hVD facts tag01 ran
  have kept : ∀ a ∈ paysOut vault mint dest, a.2.1 = true →
      (c1.acctOrEmpty a.1).owner = (c.acctOrEmpty a.1).owner ∧
      (c1.acctOrEmpty a.1).lamports = (c.acctOrEmpty a.1).lamports ∧
      (c1.acctOrEmpty a.1).data.size = (c.acctOrEmpty a.1).data.size := by
    intro a ha w
    simp only [paysOut, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact kept_of_onlyBytes moved.sourceBytes facts.srcNative
    · first | exact absurd w Bool.false_ne_true | exact absurd w (by simp)
    · exact kept_of_onlyBytes moved.destinationBytes facts.dstNative
    · first | exact absurd w Bool.false_ne_true | exact absurd w (by simp)
  obtain ⟨lengths, returned⟩ := written_answers (left := c1) presents kept
  exact ⟨c1, written (paysOut vault mint dest) c1 mem inv, ran, lengths, returned⟩

theorem pays_in_returned {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain}
    {source mint vault authority : Pubkey} {amt : UInt64} {dec : UInt8}
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysIn source mint vault authority) c)
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (tag01 : (c.acctOrEmpty source).splDelegateOpt = 0 ∨ (c.acctOrEmpty source).splDelegateOpt = 1)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty authority).data.size = 355 →
      (c.acctOrEmpty authority).owner ≠ splTokenProgId ∧ (c.acctOrEmpty authority).owner ≠ splToken2022ProgId) :
    ∃ (c1 : Chain) (mem' : UInt64 → UInt8),
      TokenRan 153 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysIn source mint vault authority)
        c c1 ∧
      (∀ (i : Nat) (info : CpiAccountInfo), inv.infos[i]? = some info →
        memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen) ∧
      Answered mem' inv splTokenProgId (paysIn source mint vault authority) c c1 := by
  obtain ⟨c1, ran⟩ := pays_in_ran c source mint vault authority amt dec hSV hSA hMA hVA facts tag01 sizeA notMs
  have moved := pays_in_ran_transferred c c1 source mint vault authority amt dec hSV hSA hMA hVA facts tag01
    sizeA notMs ran
  have kept : ∀ a ∈ paysIn source mint vault authority, a.2.1 = true →
      (c1.acctOrEmpty a.1).owner = (c.acctOrEmpty a.1).owner ∧
      (c1.acctOrEmpty a.1).lamports = (c.acctOrEmpty a.1).lamports ∧
      (c1.acctOrEmpty a.1).data.size = (c.acctOrEmpty a.1).data.size := by
    intro a ha w
    simp only [paysIn, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact kept_of_onlyBytes moved.sourceBytes facts.srcNative
    · first | exact absurd w Bool.false_ne_true | exact absurd w (by simp)
    · exact kept_of_onlyBytes moved.destinationBytes facts.dstNative
    · first | exact absurd w Bool.false_ne_true | exact absurd w (by simp)
  obtain ⟨lengths, returned⟩ := written_answers (left := c1) presents kept
  exact ⟨c1, written (paysIn source mint vault authority) c1 mem inv, ran, lengths, returned⟩

end Bytes.Returned
