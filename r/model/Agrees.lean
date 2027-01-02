import Returned
import LeanSVM.Verify.TransferAccepted

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)
open LeanSVM.Verify.SplMintTo (Of of_snapshot Shows pubkey_of_bytes bytes_length bytes_get)
open LeanSVM.Verify.HandlerCpiWriteback (acctOrEmpty_key)
open Bytes.Callee (paysOut)
open Bytes.CalleeFour (paysIn)
open Bytes.Ran (TokenRan pays_out_ran pays_in_ran pays_out_ran_transferred pays_in_ran_transferred)

namespace Bytes.Agrees

theorem four_of_length {α : Type} : ∀ (l : List α), l.length = 4 → ∃ a b c d, l = [a, b, c, d]
  | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩
  | [], h => by
    first
      | (simp at h <;> omega)
      | (simp only [List.length_cons, List.length_nil] at h <;> omega)
  | [_], h => by
    first
      | (simp at h <;> omega)
      | (simp only [List.length_cons, List.length_nil] at h <;> omega)
  | [_, _], h => by
    first
      | (simp at h <;> omega)
      | (simp only [List.length_cons, List.length_nil] at h <;> omega)
  | [_, _, _], h => by
    first
      | (simp at h <;> omega)
      | (simp only [List.length_cons, List.length_nil] at h <;> omega)
  | _ :: _ :: _ :: _ :: _ :: _, h => by
    first
      | (simp at h <;> omega)
      | (simp only [List.length_cons, List.length_nil] at h <;> omega)

theorem at_four {α : Type} {x0 x1 x2 x3 y : α} : ∀ (i : Nat), [x0, x1, x2, x3][i]? = some y →
    (i = 0 ∧ y = x0) ∨ (i = 1 ∧ y = x1) ∨ (i = 2 ∧ y = x2) ∨ (i = 3 ∧ y = x3)
  | 0, h => by
    first
      | exact .inl ⟨rfl, (Option.some.inj h).symm⟩
      | (simp at h; exact .inl ⟨rfl, h.symm⟩)
  | 1, h => by
    first
      | exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
      | (simp at h; exact .inr (.inl ⟨rfl, h.symm⟩))
  | 2, h => by
    first
      | exact .inr (.inr (.inl ⟨rfl, (Option.some.inj h).symm⟩))
      | (simp at h; exact .inr (.inr (.inl ⟨rfl, h.symm⟩)))
  | 3, h => by
    first
      | exact .inr (.inr (.inr ⟨rfl, (Option.some.inj h).symm⟩))
      | (simp at h; exact .inr (.inr (.inr ⟨rfl, h.symm⟩)))
  | n + 4, h => by
    first
      | (simp at h)
      | exact absurd h (by simp)

theorem ofNat_step (p : UInt64) (off k : Nat) :
    p + UInt64.ofNat off + UInt64.ofNat k = p + UInt64.ofNat (off + k) := by
  rw [UInt64.add_assoc, UInt64.ofNat_add]

def held (ba : ByteArray) : UInt64 → UInt8 := fun x => byteArrayRead ba x.toNat

theorem held_shows (ba : ByteArray) (small : ba.size < 2 ^ 64) : Shows (held ba) 0 ba := by
  refine fun i lt => ?_
  have fits : i < 2 ^ 64 := by omega
  have zero : (0 : UInt64).toNat = 0 := rfl
  have address : ((0 : UInt64) + UInt64.ofNat i).toNat = i := by
    rw [u64_add_toNat_noWrap (by rw [zero, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]; omega), zero,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits, Nat.zero_add]
  show byteArrayRead ba ((0 : UInt64) + UInt64.ofNat i).toNat = byteArrayRead ba i
  rw [address]

theorem shows_amount {mem' mem : UInt64 → UInt8} {p : UInt64} {before after : ByteArray}
    (shows : Shows mem p before) (size : before.size = 165) (same : after.size = before.size)
    (rest : ∀ i, i < 64 ∨ 72 ≤ i → byteArrayRead after i = byteArrayRead before i)
    (frame : ∀ k : Nat, k < 165 → k < 64 ∨ 72 ≤ k → mem' (p + UInt64.ofNat k) = mem (p + UInt64.ofNat k))
    (word : memReadU64 mem' (p + UInt64.ofNat 64) = byteArrayReadU64 after 64) (k : Nat) (lt : k < 165) :
    mem' (p + UInt64.ofNat k) = byteArrayRead after k := by
  by_cases out : k < 64 ∨ 72 ≤ k
  · rw [frame k lt out, shows k (by omega), rest k out]
  · obtain ⟨j, rfl⟩ : ∃ j, k = 64 + j := ⟨k - 64, by omega⟩
    have short : j < 8 := by omega
    have small : after.size < 2 ^ 64 := by omega
    have word1 : memReadU64 (held after) (0 + UInt64.ofNat 64) = byteArrayReadU64 after 64 :=
      (held_shows after small).read64 64 (by omega)
    have both : memReadBytes mem' (p + UInt64.ofNat 64) 8 = memReadBytes (held after) (0 + UInt64.ofNat 64) 8 := by
      rw [memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes, word, word1]
    have here := bytes_get mem' 8 (p + UInt64.ofNat 64) j short
    have there := bytes_get (held after) 8 (0 + UInt64.ofNat 64) j short
    rw [both, there] at here
    have value := Option.some.inj here
    rw [← ofNat_step p 64 j, ← value, ofNat_step 0 64 j]
    exact held_shows after small (64 + j) (by omega)

section Frame
variable {program : Pubkey} {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {start left : Chain}
  {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}

theorem answers_of_bytes (shown : Presents mem inv program data accounts start)
    (kept : ∀ a ∈ accounts, a.2.1 = true →
      (left.acctOrEmpty a.1).owner = (start.acctOrEmpty a.1).owner ∧
      (left.acctOrEmpty a.1).lamports = (start.acctOrEmpty a.1).lamports ∧
      (left.acctOrEmpty a.1).data.size = (start.acctOrEmpty a.1).data.size)
    (header : ∀ info ∈ inv.infos, ∀ x : UInt64, info.lamportsPtr.toNat ≤ x.toNat + 32 →
      x.toNat < info.lamportsPtr.toNat + 16 → mem' x = mem x)
    (bytes : ∀ (i : Nat) (a : Pubkey × Bool × Bool) (info : CpiAccountInfo), accounts[i]? = some a →
      inv.infos[i]? = some info → a.2.1 = true → ∀ k : Nat, k < info.dataLen.toNat →
        mem' (info.dataPtr + UInt64.ofNat k) = byteArrayRead (left.acctOrEmpty a.1).data k) :
    (∀ (i : Nat) (info : CpiAccountInfo), inv.infos[i]? = some info →
      memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen) ∧
    Answered mem' inv program accounts start left := by
  have word : ∀ info ∈ inv.infos, ∀ q : UInt64, info.lamportsPtr.toNat ≤ q.toNat + 32 →
      q.toNat + 8 ≤ info.lamportsPtr.toNat + 16 → memReadU64 mem' q = memReadU64 mem q := by
    intro info member q low high
    have bound := (shown.placed member).high
    refine LeanSVM.Verify.SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => ?_
    have := inside.1
    have := inside.2
    have size : (8 : UInt64).toNat = 8 := rfl
    exact header info member x (by omega) (by omega)
  refine ⟨fun i info found => ?_, fun i a info declared found writable _ _ => ?_⟩
  · have member : info ∈ inv.infos := List.mem_of_getElem? found
    have placed := shown.placed member
    have high := placed.high
    have eight : (8 : UInt64).toNat = 8 := rfl
    have address : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), eight]
    have same : memReadU64 mem' (info.lamportsPtr + 8) = memReadU64 mem (info.lamportsPtr + 8) :=
      word info member (info.lamportsPtr + 8) (by omega) (by omega)
    exact same.trans (shown.lengths info member).symm
  · have member : info ∈ inv.infos := List.mem_of_getElem? found
    have placed := shown.placed member
    have low := placed.low
    have high := placed.high
    have shape := Bytes.Returned.at_ shown declared found
    have keeps := kept a (List.mem_of_getElem? declared) writable
    have sizes : (left.acctOrEmpty a.1).data.size = info.dataLen.toNat :=
      keeps.2.2.trans (Bytes.Returned.size_at shown declared found)
    have lamports : memReadU64 mem' info.lamportsPtr = memReadU64 mem info.lamportsPtr :=
      word info member info.lamportsPtr (by omega) (by omega)
    have owner : memReadBytes mem' info.ownerPtr 32 = memReadBytes mem info.ownerPtr 32 := by
      refine LeanSVM.Verify.DslPdaExt.memReadBytes_congr 32 fun k lt => ?_
      have address : (info.ownerPtr + UInt64.ofNat k).toNat = info.ownerPtr.toNat + k := by
        have := placed.owner
        have small : k < 2 ^ 64 := by omega
        rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]; omega),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
      have := placed.owner
      exact header info member _ (by omega) (by omega)
    have bytesAt : memReadBytes mem' info.dataPtr info.dataLen.toNat = (left.acctOrEmpty a.1).data.data.toList := by
      refine List.ext_getElem ?_ fun k first second => ?_
      · have read : ∀ (n : Nat) (p : UInt64), (memReadBytes mem' p n).length = n := by
          intro n
          induction n with
          | zero => exact fun _ => rfl
          | succ n ih => exact fun p => congrArg Nat.succ (ih (p + 1))
        rw [read, Array.length_toList, ByteArray.size_data]
        exact sizes.symm
      · have at_k : ∀ (n : Nat) (p : UInt64) (k : Nat), k < n →
            (memReadBytes mem' p n)[k]? = some (mem' (p + UInt64.ofNat k)) := by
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
        rw [← Option.some.inj value, bytes i a info declared found writable k inside]
        unfold LeanSVM.Verify.byteArrayRead
        rw [dite_eq_left (show k < (left.acctOrEmpty a.1).data.size by omega), Array.getElem_toList]
        rfl
    show LeanSVM.Verify.CpiAccountSnapshot.of (left.acctOrEmpty a.1) = _
    have lamportsIs := congrArg (·.lamports) shape
    have ownerIs := congrArg (·.owner) shape
    simp only [cpiSnapshot, LeanSVM.Verify.CpiAccountSnapshot.of] at lamportsIs ownerIs
    simp only [LeanSVM.Verify.CpiAccountSnapshot.of, cpiSnapshot, LeanSVM.CpiAccountSnapshot.mk.injEq,
      acctOrEmpty_key, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [keeps.2.1, ← lamportsIs, lamports]
    · rw [keeps.1, ← ownerIs, owner]
    · exact bytesAt.symm

end Frame

theorem resolved_out {mem : UInt64 → UInt8} {inv : CpiInvocation} {program : Pubkey} {data : List UInt8}
    {c : Chain} {vault mint dest : Pubkey} {s m d a : CpiAccountInfo}
    (at_ : Presents mem inv program data (paysOut vault mint dest) c)
    (infos : inv.infos = [s, m, d, a])
    (keys : memReadPubkey mem s.keyPtr = vault ∧ memReadPubkey mem m.keyPtr = mint ∧
      memReadPubkey mem d.keyPtr = dest)
    (metas : ∃ m₀ m₁ m₂ m₃, decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat = [m₀, m₁, m₂, m₃] ∧
      memReadPubkey mem m₀.pubkeyPtr = vault ∧ memReadPubkey mem m₁.pubkeyPtr = mint ∧
      memReadPubkey mem m₂.pubkeyPtr = dest ∧ memReadPubkey mem m₃.pubkeyPtr = vault)
    (count : inv.metasLen = 4) (pointer : inv.metasPtr ≠ 0) (vm : vault ≠ mint) (vd : vault ≠ dest)
    (md : mint ≠ dest) :
    ∃ r, resolveDefaultCpiInfos mem inv = some [s, r, d, s] ∧
      ∃ infoPtr keyPtr, r = { m with infoPtr := infoPtr, keyPtr := keyPtr } ∧
        memReadBytes mem keyPtr 32 = memReadBytes mem m.keyPtr 32 := by
  obtain ⟨m₀, m₁, m₂, m₃, decoded, k₀, k₁, k₂, k₃⟩ := metas
  obtain ⟨ks, km, kd⟩ := keys
  have eq (p q : UInt64) (u v : Pubkey) (hp : memReadPubkey mem p = u) (hq : memReadPubkey mem q = v) :
      memEq32 mem p q = decide (u = v) := by
    rw [Bool.eq_iff_iff, memEq32_iff_memReadPubkey, hp, hq, decide_eq_true_iff]
  have bytes (p q : UInt64) (u : Pubkey) (hp : memReadPubkey mem p = u) (hq : memReadPubkey mem q = u) :
      memReadBytes mem p 32 = memReadBytes mem q 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, hp, hq]
  have srcFree : cpiNoProgramRecord mem inv.callerSlots s.keyPtr :=
    at_.written 0 _ s rfl (by rw [infos]; rfl) rfl
  have dstFree : cpiNoProgramRecord mem inv.callerSlots d.keyPtr :=
    at_.written 2 _ d rfl (by rw [infos]; rfl) rfl
  have first : cpiNoProgramRecord mem inv.callerSlots m₀.pubkeyPtr := by
    unfold cpiNoProgramRecord
    rw [bytes _ s.keyPtr vault k₀ ks]
    exact srcFree
  have third : cpiNoProgramRecord mem inv.callerSlots m₂.pubkeyPtr := by
    unfold cpiNoProgramRecord
    rw [bytes _ d.keyPtr dest k₂ kd]
    exact dstFree
  have fourth : cpiNoProgramRecord mem inv.callerSlots m₃.pubkeyPtr := by
    unfold cpiNoProgramRecord
    rw [bytes _ s.keyPtr vault k₃ ks]
    exact srcFree
  have found0 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m₀.pubkeyPtr) = some s := by
    simp only [infos, List.find?_cons, eq _ _ _ _ ks k₀, decide_true]
  have found1 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m₁.pubkeyPtr) = some m := by
    simp only [infos, List.find?_cons, eq _ _ _ _ ks k₁, eq _ _ _ _ km k₁, decide_true, decide_eq_false vm]
  have found2 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m₂.pubkeyPtr) = some d := by
    simp only [infos, List.find?_cons, eq _ _ _ _ ks k₂, eq _ _ _ _ km k₂, eq _ _ _ _ kd k₂, decide_true,
      decide_eq_false vd, decide_eq_false md]
  have found3 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m₃.pubkeyPtr) = some s := by
    simp only [infos, List.find?_cons, eq _ _ _ _ ks k₃, decide_true]
  obtain ⟨r₃, taken3, run3⟩ := resolveCpiMetaInfos_cons_taken (ms := []) (slots := inv.callerSlots) found3 rfl
  have is3 : r₃ = s := taken3.eq_of_noProgramRecord fourth
  rw [is3] at run3
  obtain ⟨r₂, taken2, run2⟩ := resolveCpiMetaInfos_cons_taken found2 run3
  have is2 : r₂ = d := taken2.eq_of_noProgramRecord third
  rw [is2] at run2
  obtain ⟨r₁, taken1, run1⟩ := resolveCpiMetaInfos_cons_taken found1 run2
  obtain ⟨r₀, taken0, run0⟩ := resolveCpiMetaInfos_cons_taken found0 run1
  have is0 : r₀ = s := taken0.eq_of_noProgramRecord first
  rw [is0] at run0
  refine ⟨r₁, ?_, taken1.of_records (at_.records m (by simp [infos])) (bytes _ m.keyPtr mint k₁ km)⟩
  unfold resolveDefaultCpiInfos
  rw [decoded, count]
  have no : (((4 : UInt64) != 0 && inv.metasPtr == 0) || decide ((4 : UInt64) > 255)) = false := by
    rw [beq_eq_false_iff_ne.mpr pointer]
    decide
  rw [no]
  exact run0

theorem ran_untouched {budget : Int} {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {c c' : Chain}
    (ran : TokenRan budget data accounts c c') (key : Pubkey)
    (free : ∀ signer, (key, true, signer) ∉ accounts) : c'.acctOrEmpty key = c.acctOrEmpty key := by
  obtain ⟨inner, linked, returns, signers, ix, post, -, -, -, -, -, rfl⟩ := ran
  have readonly : metaIsWritable (Bytes.Callee.metasOf accounts) key = false := by
    refine Bool.eq_false_iff.mpr fun writable => ?_
    unfold metaIsWritable Bytes.Callee.metasOf at writable
    rw [List.any_eq_true] at writable
    obtain ⟨m, member, both⟩ := writable
    obtain ⟨⟨k, w, sg⟩, among, rfl⟩ := List.mem_map.mp member
    simp only [Bool.and_eq_true, beq_iff_eq] at both
    obtain ⟨rfl, rfl⟩ := both
    exact free sg among
  unfold Chain.acctOrEmpty
  rw [commitIx_readOnly_eq c (Bytes.Callee.metasOf accounts) signers post readonly]

theorem data_length (amt : UInt64) (dec : UInt8) :
    (LeanSVM.Verify.CallRecord.transferCheckedData amt dec).length = 10 := by
  first
    | rfl
    | exact (congrArg List.length (Bytes.CalleeHis.tcData_is_his amt dec)).symm.trans rfl

theorem shows_op {mem : UInt64 → UInt8} {inv : CpiInvocation} {program : Pubkey}
    {accounts : List (Pubkey × Bool × Bool)} {c : Chain} {amt : UInt64} {dec : UInt8}
    (presents : Presents mem inv program (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) accounts c) :
    mem inv.dataPtr = 12 := by
  have length : inv.dataLen.toNat = 10 := by
    have h := congrArg List.length presents.data
    rw [bytes_length] at h
    exact h.trans (data_length amt dec)
  have bytes := presents.data
  rw [length] at bytes
  change mem inv.dataPtr :: memReadBytes mem (inv.dataPtr + 1) 9 =
    12 :: (LeanSVM.Verify.u64ToLeBytes amt ++ [dec]) at bytes
  injection bytes with op rest

theorem pays_out_agrees {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain}
    {vault mint dest : Pubkey} {amt : UInt64} {dec : UInt8}
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysOut vault mint dest) c)
    (accepted : defaultCpiHandler mem inv = (0, mem'))
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (plain : (c.acctOrEmpty vault).splDelegateOpt = 0) :
    ∃ c1 : Chain,
      TokenRan 218 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysOut vault mint dest) c c1 ∧
      (∀ (i : Nat) (info : CpiAccountInfo), inv.infos[i]? = some info →
        memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen) ∧
      Answered mem' inv splTokenProgId (paysOut vault mint dest) c c1 := by
  have hVM : vault ≠ mint := Bytes.Ran.keys_differ facts.srcSize facts.mintSize (by decide)
  have hMD : mint ≠ dest := Bytes.Ran.keys_differ facts.mintSize facts.dstSize (by decide)
  obtain ⟨c1, ran⟩ := pays_out_ran c vault mint dest amt dec hVD facts (Or.inl plain)
  have moved := pays_out_ran_transferred c c1 vault mint dest amt dec hVD facts (Or.inl plain) ran
  refine ⟨c1, ran, ?_⟩

  have len : inv.infos.length = 4 := by
    have h := congrArg List.length presents.infos
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysOut] at h; omega)
  obtain ⟨s, m, d, a, infos⟩ := four_of_length inv.infos len
  have shots := presents.infos
  rw [infos] at shots
  simp only [paysOut, List.map_cons, List.map_nil, List.cons.injEq, and_true] at shots
  have sAt : Of mem s c vault := of_snapshot shots.1
  have mAt : Of mem m c mint := of_snapshot shots.2.1
  have dAt : Of mem d c dest := of_snapshot shots.2.2.1

  have length : inv.dataLen.toNat = 10 := by
    have h := congrArg List.length presents.data
    rw [bytes_length] at h
    exact h.trans (data_length amt dec)
  have bytes := presents.data
  rw [length] at bytes
  change mem inv.dataPtr :: memReadBytes mem (inv.dataPtr + 1) 9 =
    12 :: (LeanSVM.Verify.u64ToLeBytes amt ++ [dec]) at bytes
  injection bytes with op rest
  have last : memReadBytes mem (inv.dataPtr + 1) 9 =
      memReadBytes mem (inv.dataPtr + 1) 8 ++ [mem (inv.dataPtr + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)] := rfl
  rw [last] at rest
  have first8 : memReadBytes mem (inv.dataPtr + 1) 8 = LeanSVM.Verify.u64ToLeBytes amt :=
    (List.append_inj' rest rfl).1
  have value : memReadU64 mem (inv.dataPtr + 1) = amt := by
    rw [memReadBytes_8_eq_u64ToLeBytes] at first8
    have both : pubkeyToBytes ⟨memReadU64 mem (inv.dataPtr + 1), 0, 0, 0⟩ = pubkeyToBytes ⟨amt, 0, 0, 0⟩ := by
      unfold pubkeyToBytes
      dsimp only
      rw [first8]
    exact congrArg Pubkey.w0 (pubkeyToBytes_injective both)
  have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := pubkey_of_bytes presents.program
  have token : isSplTokenV1Inv mem inv :=
    ⟨congrArg Pubkey.w0 program, congrArg Pubkey.w1 program, congrArg Pubkey.w2 program,
      congrArg Pubkey.w3 program⟩
  have long : inv.dataLen ≥ 10 := UInt64.le_iff_toNat_le.mpr (by
    rw [length]
    decide)

  have metas := presents.metas
  have metasLen : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = 4 := by
    have h := congrArg List.length metas
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysOut] at h; omega)
  obtain ⟨m₀, m₁, m₂, m₃, e⟩ := four_of_length _ metasLen
  rw [e] at metas
  simp only [paysOut, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at metas
  have count : inv.metasLen = 4 := by
    have size : ∀ (n : Nat) (p : UInt64), (decodeCpiMetas mem p n).length = n := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun p => congrArg (· + 1) (ih (p + 16))
    have h := size inv.metasLen.toNat inv.metasPtr
    rw [e] at h
    exact UInt64.toNat_inj.mp h.symm
  have writeSrc : cpiCalleeIsWritable mem inv 0 s = true :=
    (presents.privileges 0 _ s rfl (by rw [infos]; rfl)).1 rfl
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    unfold cpiCalleeIsWritable at writeSrc
    rw [zero] at writeSrc
    simp at writeSrc
  obtain ⟨r, resolved, -⟩ := resolved_out presents infos ⟨sAt.key, mAt.key, dAt.key⟩
    ⟨m₀, m₁, m₂, m₃, e, pubkey_of_bytes metas.1.1, pubkey_of_bytes metas.2.1.1, pubkey_of_bytes metas.2.2.1.1,
      pubkey_of_bytes metas.2.2.2.1⟩ count pointer hVM hVD hMD

  obtain ⟨w0, w2, s3, so, mo, do_, ss, ds, ms, mi, mdec, sst, dst_, smint, sdmint, bal, -, -⟩ :=
    defaultCpiHandler_splTransferChecked_ok mem mem' inv s r d s [] token long op resolved accepted

  have srcWords := LeanSVM.Verify.SplTransfer.words sAt facts.srcSize
  have dstWords := LeanSVM.Verify.SplTransfer.words dAt facts.dstSize
  have sMember : s ∈ inv.infos := infos ▸ List.mem_cons_self
  have dMember : d ∈ inv.infos := infos ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have keysDiffer : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [sAt.key, dAt.key]
    exact hVD
  have ps := presents.placed sMember
  have pd := presents.placed dMember
  have between := presents.disjoint sMember dMember keysDiffer
  have sLen : s.dataLen.toNat = 165 := sAt.size.trans facts.srcSize
  have dLen : d.dataLen.toNat = 165 := dAt.size.trans facts.dstSize
  have sHigh := ps.high
  have dHigh := pd.high
  have sData := ps.data
  have dData := pd.data
  have sixtyFour : (64 : UInt64).toNat = 64 := rfl
  have eight : (8 : UInt64).toNat = 8 := rfl
  have srcAt : (s.dataPtr + 64).toNat = s.dataPtr.toNat + 64 := by
    rw [u64_add_toNat_noWrap (by omega), sixtyFour]
  have dstAt : (d.dataPtr + 64).toNat = d.dataPtr.toNat + 64 := by
    rw [u64_add_toNat_noWrap (by omega), sixtyFour]
  have apart : spansDisjoint (s.dataPtr + 64) 8 (d.dataPtr + 64) 8 := by
    unfold spansDisjoint
    omega
  have srcFits : (s.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have dstFits : (d.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega

  have srcPlain : memReadU32 mem (s.dataPtr + 109) = 0 := srcWords.native.trans facts.srcNative
  have dstPlain : memReadU32 mem (d.dataPtr + 109) = 0 := dstWords.native.trans facts.dstNative
  have owns : memEq32 mem (s.dataPtr + 32) s.keyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [srcWords.owner, sAt.key]; exact facts.srcAuthority)
  have unmatched : (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) s.keyPtr) = false := by
    rw [srcWords.delegateOpt, plain] <;> first | rfl | simp | decide
  have notSelf : memEq32 mem s.keyPtr d.keyPtr = false := by
    rw [LeanSVM.Verify.SplTransfer.pubkey_eq sAt.key dAt.key]
    exact decide_eq_false hVD
  have room : (memReadU64 mem (d.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64 := by
    rw [dstWords.amount, value]
    exact facts.credit
  obtain ⟨run, srcWord, dstWord⟩ := defaultCpiHandler_splTransferChecked_succeeds mem inv s r d s [] token long op
    resolved w0 w2 s3 so mo do_ ss ds ms mi mdec sst dst_ smint sdmint srcPlain dstPlain owns unmatched notSelf apart
    srcFits dstFits bal room
  have is : mem' = memWriteU64 (memWriteU64 mem (s.dataPtr + 64)
      (memReadU64 mem (s.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1))) (d.dataPtr + 64)
      (memReadU64 mem (d.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1)) :=
    (Prod.mk.inj (accepted.symm.trans run)).2
  have frame : ∀ x : UInt64, ¬ inSpan (s.dataPtr + 64) 8 x → ¬ inSpan (d.dataPtr + 64) 8 x → mem' x = mem x := by
    intro x one two
    rw [is, memWriteU64_outside _ _ _ _ dstFits two, memWriteU64_outside _ _ _ _ srcFits one]
  have srcRead : memReadU64 mem' (s.dataPtr + 64) =
      memReadU64 mem (s.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1) := by
    rw [is]
    exact srcWord
  have dstRead : memReadU64 mem' (d.dataPtr + 64) =
      memReadU64 mem (d.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1) := by
    rw [is]
    exact dstWord

  have srcNow : memReadU64 mem' (s.dataPtr + 64) = (c1.acctOrEmpty vault).splAmount := by
    rw [srcRead, srcWords.amount, value]
    have left := moved.left
    refine UInt64.toNat_inj.mp ?_
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega
  have dstNow : memReadU64 mem' (d.dataPtr + 64) = (c1.acctOrEmpty dest).splAmount := by
    rw [dstRead, dstWords.amount, value]
    refine UInt64.toNat_inj.mp ?_
    rw [u64_add_toNat_noWrap facts.credit]
    exact moved.arrived.symm

  have place : ∀ (p : UInt64) (k : Nat), p.toNat + k < 2 ^ 64 → (p + UInt64.ofNat k).toNat = p.toNat + k :=
    fun p k fits => by
      have : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), this]
  have srcBytes : ∀ k : Nat, k < 165 →
      mem' (s.dataPtr + UInt64.ofNat k) = byteArrayRead (c1.acctOrEmpty vault).data k := by
    intro k lt
    refine shows_amount sAt.bytes facts.srcSize (moved.sourceByOwner plain).2.1
      (moved.sourceByOwner plain).2.2.2 (fun j small out => ?_) ?_ k lt
    · have address := place s.dataPtr j (by omega)
      refine frame _ (fun inside => ?_) (fun inside => ?_)
      · have one := inside.1
        have two := inside.2
        omega
      · have one := inside.1
        have two := inside.2
        omega
    · rw [show UInt64.ofNat 64 = (64 : UInt64) from rfl]
      exact srcNow
  have dstBytes : ∀ k : Nat, k < 165 →
      mem' (d.dataPtr + UInt64.ofNat k) = byteArrayRead (c1.acctOrEmpty dest).data k := by
    intro k lt
    refine shows_amount dAt.bytes facts.dstSize moved.destinationBytes.2.1
      moved.destinationBytes.2.2.2 (fun j small out => ?_) ?_ k lt
    · have address := place d.dataPtr j (by omega)
      refine frame _ (fun inside => ?_) (fun inside => ?_)
      · have one := inside.1
        have two := inside.2
        omega
      · have one := inside.1
        have two := inside.2
        omega
    · rw [show UInt64.ofNat 64 = (64 : UInt64) from rfl]
      exact dstNow

  have off : ∀ (w : CpiAccountInfo), w ∈ inv.infos → w.dataLen.toNat = 165 → ∀ info ∈ inv.infos, ∀ x : UInt64,
      info.lamportsPtr.toNat ≤ x.toNat + 32 → x.toNat < info.lamportsPtr.toNat + 16 →
      ¬ inSpan (w.dataPtr + 64) 8 x := by
    intro w listed size info member x low high inside
    have placed := presents.placed listed
    have data_ := placed.data
    have top := placed.high
    have at64 : (w.dataPtr + 64).toNat = w.dataPtr.toNat + 64 := by
      rw [u64_add_toNat_noWrap (by omega), sixtyFour]
    have one := inside.1
    have two := inside.2
    by_cases same : info.lamportsPtr = w.lamportsPtr
    · rw [same] at low high
      omega
    · have := presents.apart info member w listed same
      omega
  have kept : ∀ acct ∈ paysOut vault mint dest, acct.2.1 = true →
      (c1.acctOrEmpty acct.1).owner = (c.acctOrEmpty acct.1).owner ∧
      (c1.acctOrEmpty acct.1).lamports = (c.acctOrEmpty acct.1).lamports ∧
      (c1.acctOrEmpty acct.1).data.size = (c.acctOrEmpty acct.1).data.size := by
    intro acct ha w
    simp only [paysOut, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact Bytes.Returned.kept_of_onlyBytes moved.sourceBytes facts.srcNative
    · first | exact absurd w Bool.false_ne_true | exact absurd w (by simp)
    · exact Bytes.Returned.kept_of_onlyBytes moved.destinationBytes facts.dstNative
    · first | exact absurd w Bool.false_ne_true | exact absurd w (by simp)
  refine answers_of_bytes presents kept (fun info member x low high =>
    frame x (off s sMember sLen info member x low high) (off d dMember dLen info member x low high)) ?_
  intro i acct info declared here writable k lt
  rw [infos] at here
  have declared' : [(vault, true, false), (mint, false, false), (dest, true, false), (vault, false, true)][i]? =
      some acct := declared
  rcases at_four i declared' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : s = info := Option.some.inj here
    exact srcBytes k (by omega)
  · first | exact absurd writable Bool.false_ne_true | exact absurd writable (by simp)
  · obtain rfl : d = info := Option.some.inj here
    exact dstBytes k (by omega)
  · first | exact absurd writable Bool.false_ne_true | exact absurd writable (by simp)

theorem pays_out_after_call {pid : Pubkey} {cpi : VerifyCpiHandler}
    {c c2 : Chain} {vault mint dest : Pubkey} {amt : UInt64} {dec : UInt8}
    (policy : CpiPolicyNested pid cpi)
    (called : AfterCall cpi splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysOut vault mint dest) c c2)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (plain : (c.acctOrEmpty vault).splDelegateOpt = 0) :
    ∃ c1 : Chain,
      TokenRan 218 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysOut vault mint dest) c c1 ∧
      (∀ key : Pubkey, LeanSVM.Verify.CpiAccountSnapshot.of (c2.acctOrEmpty key) =
        LeanSVM.Verify.CpiAccountSnapshot.of (c1.acctOrEmpty key)) ∧
      Transferred c c2 mint vault dest vault amt := by
  obtain ⟨mem, inv, mem', shown, run, others, answered⟩ := called
  have run := (policy.token_call shown.program (by rw [shows_op shown]; decide)).symm.trans run
  obtain ⟨c1, ran, lengths, returned⟩ := pays_out_agrees shown run hVD facts plain
  have len : inv.infos.length = 4 := by
    have h := congrArg List.length shown.infos
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysOut] at h; omega)
  have lt0 : 0 < inv.infos.length := by omega
  have lt2 : 2 < inv.infos.length := by omega
  have h0 := List.getElem?_eq_getElem lt0
  have h2 := List.getElem?_eq_getElem lt2
  have atVault := (answered 0 (vault, true, false) _ rfl h0 rfl facts.srcOwner (lengths 0 _ h0)).trans
    (returned 0 (vault, true, false) _ rfl h0 rfl facts.srcOwner (lengths 0 _ h0)).symm
  have atDest := (answered 2 (dest, true, false) _ rfl h2 rfl facts.dstOwner (lengths 2 _ h2)).trans
    (returned 2 (dest, true, false) _ rfl h2 rfl facts.dstOwner (lengths 2 _ h2)).symm
  refine ⟨c1, ran, fun key => ?_,
    Bytes.CalleeHis.pays_out_answered shown hVD facts (Or.inl plain) ran lengths returned answered⟩
  by_cases hv : key = vault
  · rw [hv]
    exact atVault
  by_cases hd : key = dest
  · rw [hd]
    exact atDest
  have free : ∀ signer, (key, true, signer) ∉ paysOut vault mint dest := by
    intro signer member
    have listed : (key, true, signer) ∈
        [(vault, true, false), (mint, false, false), (dest, true, false), (vault, false, true)] := member
    rcases List.mem_cons.mp listed with h | listed
    · exact hv (congrArg Prod.fst h)
    rcases List.mem_cons.mp listed with h | listed
    · exact absurd (show true = false from congrArg (·.2.1) h) (by decide)
    rcases List.mem_cons.mp listed with h | listed
    · exact hd (congrArg Prod.fst h)
    rcases List.mem_cons.mp listed with h | listed
    · exact absurd (show true = false from congrArg (·.2.1) h) (by decide)
    · exact absurd listed List.not_mem_nil
  rw [others key free, ran_untouched ran key free]

theorem signs_of_same {mem : UInt64 → UInt8} {inv : CpiInvocation} {s a : CpiAccountInfo}
    (keys : memReadPubkey mem s.keyPtr = memReadPubkey mem a.keyPtr)
    (one : s.lamportsPtr = a.lamportsPtr ∨
      cpiSignedBySeeds mem inv.callerProgramId a.keyPtr inv.seedsPtr inv.seedsLen = true)
    (i : Nat) (signs : cpiCalleeIsSigner mem inv i a = true) : cpiCalleeIsSigner mem inv i s = true := by
  have same : memReadBytes mem s.keyPtr 32 = memReadBytes mem a.keyPtr 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, keys]
  have eq : ∀ p, memEq32 mem s.keyPtr p = memEq32 mem a.keyPtr p := fun p => by
    rw [Bool.eq_iff_iff, memEq32_iff_memReadPubkey, memEq32_iff_memReadPubkey, keys]
  have seeds : cpiSignedBySeeds mem inv.callerProgramId s.keyPtr inv.seedsPtr inv.seedsLen =
      cpiSignedBySeeds mem inv.callerProgramId a.keyPtr inv.seedsPtr inv.seedsLen :=
    cpiSignedBySeeds_of_same_key same
  rcases one with one | seeded
  · have privileges : cpiCallerPrivileges inv.callerSlotPrivileges mem s =
        cpiCallerPrivileges inv.callerSlotPrivileges mem a := by
      first
        | (unfold cpiCallerPrivileges; rw [one])
        | simp only [cpiCallerPrivileges, one]
    have both : cpiCalleeIsSigner mem inv i s = cpiCalleeIsSigner mem inv i a := by
      unfold cpiCalleeIsSigner
      simp only [eq, seeds, privileges]
    exact both.trans signs
  · unfold cpiCalleeIsSigner at signs ⊢
    simp only [eq, seeds, seeded, Bool.or_true] at signs ⊢
    first
      | exact signs
      | simpa using signs

theorem pays_out_accepts {pid : Pubkey} {cpi : VerifyCpiHandler}
    {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain}
    {vault mint dest : Pubkey} {amt : UInt64} {dec : UInt8}
    (policy : CpiPolicyNested pid cpi)
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysOut vault mint dest) c)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (once : ∀ s a : CpiAccountInfo, inv.infos[0]? = some s → inv.infos[3]? = some a →
      s.lamportsPtr = a.lamportsPtr ∨
        cpiSignedBySeeds mem inv.callerProgramId a.keyPtr inv.seedsPtr inv.seedsLen = true) :
    ∃ mem' : UInt64 → UInt8, cpi mem inv = (0, mem') ∧
      cpiDataLensValid mem mem' inv (cpiActiveInfos mem inv) = true ∧
      cpiLamportsBalanced mem mem' inv = true ∧
      (cpiTotalDataIncrease mem mem' inv (cpiActiveInfos mem inv)).toNat ≤ MAX_TX_DATA_ALLOC.toNat := by
  have hVM : vault ≠ mint := Bytes.Ran.keys_differ facts.srcSize facts.mintSize (by decide)
  have hMD : mint ≠ dest := Bytes.Ran.keys_differ facts.mintSize facts.dstSize (by decide)

  have len : inv.infos.length = 4 := by
    have h := congrArg List.length presents.infos
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysOut] at h; omega)
  obtain ⟨s, m, d, a, infos⟩ := four_of_length inv.infos len
  have shots := presents.infos
  rw [infos] at shots
  simp only [paysOut, List.map_cons, List.map_nil, List.cons.injEq, and_true] at shots
  have sAt : Of mem s c vault := of_snapshot shots.1
  have mAt : Of mem m c mint := of_snapshot shots.2.1
  have dAt : Of mem d c dest := of_snapshot shots.2.2.1
  have aAt : Of mem a c vault := of_snapshot shots.2.2.2

  have length : inv.dataLen.toNat = 10 := by
    have h := congrArg List.length presents.data
    rw [bytes_length] at h
    exact h.trans (data_length amt dec)
  have bytes := presents.data
  rw [length] at bytes
  change mem inv.dataPtr :: memReadBytes mem (inv.dataPtr + 1) 9 =
    12 :: (LeanSVM.Verify.u64ToLeBytes amt ++ [dec]) at bytes
  injection bytes with op rest
  have last : memReadBytes mem (inv.dataPtr + 1) 9 =
      memReadBytes mem (inv.dataPtr + 1) 8 ++ [mem (inv.dataPtr + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)] := rfl
  rw [last] at rest
  have first8 : memReadBytes mem (inv.dataPtr + 1) 8 = LeanSVM.Verify.u64ToLeBytes amt :=
    (List.append_inj' rest rfl).1
  have value : memReadU64 mem (inv.dataPtr + 1) = amt := by
    rw [memReadBytes_8_eq_u64ToLeBytes] at first8
    have both : pubkeyToBytes ⟨memReadU64 mem (inv.dataPtr + 1), 0, 0, 0⟩ = pubkeyToBytes ⟨amt, 0, 0, 0⟩ := by
      unfold pubkeyToBytes
      dsimp only
      rw [first8]
    exact congrArg Pubkey.w0 (pubkeyToBytes_injective both)
  have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := pubkey_of_bytes presents.program
  have token : isSplTokenV1Inv mem inv :=
    ⟨congrArg Pubkey.w0 program, congrArg Pubkey.w1 program, congrArg Pubkey.w2 program,
      congrArg Pubkey.w3 program⟩
  have long : inv.dataLen ≥ 10 := UInt64.le_iff_toNat_le.mpr (by
    rw [length]
    decide)

  have metas := presents.metas
  have metasLen : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = 4 := by
    have h := congrArg List.length metas
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysOut] at h; omega)
  obtain ⟨m₀, m₁, m₂, m₃, e⟩ := four_of_length _ metasLen
  rw [e] at metas
  simp only [paysOut, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at metas
  have count : inv.metasLen = 4 := by
    have size : ∀ (n : Nat) (p : UInt64), (decodeCpiMetas mem p n).length = n := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun p => congrArg (· + 1) (ih (p + 16))
    have h := size inv.metasLen.toNat inv.metasPtr
    rw [e] at h
    exact UInt64.toNat_inj.mp h.symm
  have writeSrc : cpiCalleeIsWritable mem inv 0 s = true :=
    (presents.privileges 0 _ s rfl (by rw [infos]; rfl)).1 rfl
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    unfold cpiCalleeIsWritable at writeSrc
    rw [zero] at writeSrc
    simp at writeSrc
  obtain ⟨r, resolved, infoPtr, keyPtr, rfl, sameKey⟩ := resolved_out presents infos ⟨sAt.key, mAt.key, dAt.key⟩
    ⟨m₀, m₁, m₂, m₃, e, pubkey_of_bytes metas.1.1, pubkey_of_bytes metas.2.1.1, pubkey_of_bytes metas.2.2.1.1,
      pubkey_of_bytes metas.2.2.2.1⟩ count pointer hVM hVD hMD
  have keyR : memReadPubkey mem keyPtr = mint := by
    have h := sameKey
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem] at h
    exact (pubkeyToBytes_injective h).trans mAt.key

  have writeDst : cpiCalleeIsWritable mem inv 2 d = true :=
    (presents.privileges 2 _ d rfl (by rw [infos]; rfl)).1 rfl
  have signsA : cpiCalleeIsSigner mem inv 3 a = true :=
    (presents.privileges 3 _ a rfl (by rw [infos]; rfl)).2 rfl
  have signs : cpiCalleeIsSigner mem inv 3 s = true :=
    signs_of_same (sAt.key.trans aAt.key.symm) (once s a (by rw [infos]; rfl) (by rw [infos]; rfl)) 3 signsA
  have so : memEq32 mem s.ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [sAt.owner, program, facts.srcOwner])
  have mo : memEq32 mem m.ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [mAt.owner, program, facts.mintOwner])
  have do_ : memEq32 mem d.ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [dAt.owner, program, facts.dstOwner])
  have ss : s.dataLen = 165 := UInt64.toNat_inj.mp (sAt.size.trans facts.srcSize)
  have ds : d.dataLen = 165 := UInt64.toNat_inj.mp (dAt.size.trans facts.dstSize)
  have ms : m.dataLen = 82 := UInt64.toNat_inj.mp (mAt.size.trans facts.mintSize)
  have mintSize := facts.mintSize
  have mi : mem (m.dataPtr + 45) = 1 := by
    have h := mAt.bytes.read 45 (by omega)
    rw [show UInt64.ofNat 45 = (45 : UInt64) from rfl] at h
    exact h.trans facts.mintInit
  have nine : mem (inv.dataPtr + 9) = dec := by
    have h := (List.cons.inj (List.append_inj' rest rfl).2).1
    have at9 : inv.dataPtr + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = inv.dataPtr + 9 := by
      first
        | (simp only [UInt64.add_assoc]; rfl)
        | (simp only [UInt64.add_assoc])
        | (simp only [UInt64.add_assoc]; decide)
    rw [at9] at h
    exact h
  have mdec : mem (m.dataPtr + 44) = mem (inv.dataPtr + 9) := by
    have h := mAt.bytes.read 44 (by omega)
    rw [show UInt64.ofNat 44 = (44 : UInt64) from rfl] at h
    rw [nine]
    exact h.trans facts.mintDecimals

  have srcWords := LeanSVM.Verify.SplTransfer.words sAt facts.srcSize
  have dstWords := LeanSVM.Verify.SplTransfer.words dAt facts.dstSize
  have sMember : s ∈ inv.infos := infos ▸ List.mem_cons_self
  have dMember : d ∈ inv.infos := infos ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have keysDiffer : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [sAt.key, dAt.key]
    exact hVD
  have ps := presents.placed sMember
  have pd := presents.placed dMember
  have between := presents.disjoint sMember dMember keysDiffer
  have sLen : s.dataLen.toNat = 165 := sAt.size.trans facts.srcSize
  have dLen : d.dataLen.toNat = 165 := dAt.size.trans facts.dstSize
  have sHigh := ps.high
  have dHigh := pd.high
  have sData := ps.data
  have dData := pd.data
  have sixtyFour : (64 : UInt64).toNat = 64 := rfl
  have eight : (8 : UInt64).toNat = 8 := rfl
  have srcAt : (s.dataPtr + 64).toNat = s.dataPtr.toNat + 64 := by
    rw [u64_add_toNat_noWrap (by omega), sixtyFour]
  have dstAt : (d.dataPtr + 64).toNat = d.dataPtr.toNat + 64 := by
    rw [u64_add_toNat_noWrap (by omega), sixtyFour]
  have apart : spansDisjoint (s.dataPtr + 64) 8 (d.dataPtr + 64) 8 := by
    unfold spansDisjoint
    omega
  have srcFits : (s.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have dstFits : (d.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega

  have srcPlain : memReadU32 mem (s.dataPtr + 109) = 0 := srcWords.native.trans facts.srcNative
  have dstPlain : memReadU32 mem (d.dataPtr + 109) = 0 := dstWords.native.trans facts.dstNative
  have owns : memEq32 mem (s.dataPtr + 32) s.keyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [srcWords.owner, sAt.key]; exact facts.srcAuthority)
  have sst : mem (s.dataPtr + 108) = 1 := srcWords.state.trans facts.srcInit
  have dst_ : mem (d.dataPtr + 108) = 1 := dstWords.state.trans facts.dstInit
  have smint : memEq32 mem s.dataPtr keyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [srcWords.mint, keyR]; exact facts.srcMint)
  have sdmint : memEq32 mem s.dataPtr d.dataPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [srcWords.mint, dstWords.mint, facts.dstMint]; exact facts.srcMint)
  have bal : (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (s.dataPtr + 64)).toNat := by
    rw [value, srcWords.amount]
    exact facts.debit
  have unmatched : (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) s.keyPtr) = false := by
    rcases facts.noMatchingDelegate with no | other
    · rw [srcWords.delegateOpt, beq_eq_false_iff_ne.mpr no, Bool.false_and]
    · rw [LeanSVM.Verify.SplTransfer.pubkey_eq srcWords.delegate sAt.key, decide_eq_false other, Bool.and_false]
  have notSelf : memEq32 mem s.keyPtr d.keyPtr = false := by
    rw [LeanSVM.Verify.SplTransfer.pubkey_eq sAt.key dAt.key]
    exact decide_eq_false hVD
  have room : (memReadU64 mem (d.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64 := by
    rw [dstWords.amount, value]
    exact facts.credit
  obtain ⟨run, -, -⟩ := defaultCpiHandler_splTransferChecked_succeeds mem inv s
    { m with infoPtr := infoPtr, keyPtr := keyPtr } d s [] token long op resolved writeSrc writeDst signs so mo do_ ss
    ds ms mi mdec sst dst_ smint sdmint srcPlain dstPlain owns unmatched notSelf apart srcFits dstFits bal room

  have small : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info.dataLen ≤ MAX_ACCOUNT_DATA_LEN :=
      fun info listed _ => by
    have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    have mLen : m.dataLen.toNat = 82 := mAt.size.trans facts.mintSize
    have aLen := aAt.size
    have srcSize := facts.srcSize
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [infos] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl <;> omega
  refine ⟨_, (policy.token_call presents.program (by rw [op]; decide)).trans run,
    presents.within_limits small fun x outside => ?_⟩
  have one : ¬ inSpan (s.dataPtr + 64) 8 x := fun inside => outside s sMember (by
    have low := inside.1
    have high := inside.2
    unfold inSpanNat
    omega)
  have two : ¬ inSpan (d.dataPtr + 64) 8 x := fun inside => outside d dMember (by
    have low := inside.1
    have high := inside.2
    unfold inSpanNat
    omega)
  show memWriteU64 (memWriteU64 mem (s.dataPtr + 64) _) (d.dataPtr + 64) _ x = mem x
  rw [memWriteU64_outside _ _ _ _ dstFits two, memWriteU64_outside _ _ _ _ srcFits one]

theorem pays_out_joins {pid : Pubkey} {cpi : VerifyCpiHandler}
    {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain}
    {vault mint dest : Pubkey} {amt : UInt64} {dec : UInt8}
    (policy : CpiPolicyNested pid cpi)
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysOut vault mint dest) c)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (plain : (c.acctOrEmpty vault).splDelegateOpt = 0)
    (once : ∀ s a : CpiAccountInfo, inv.infos[0]? = some s → inv.infos[3]? = some a →
      s.lamportsPtr = a.lamportsPtr ∨
        cpiSignedBySeeds mem inv.callerProgramId a.keyPtr inv.seedsPtr inv.seedsLen = true) :
    ∃ (mem' : UInt64 → UInt8) (c1 : Chain), cpi mem inv = (0, mem') ∧
      TokenRan 218 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysOut vault mint dest) c c1 ∧
      (∀ (i : Nat) (info : CpiAccountInfo), inv.infos[i]? = some info →
        memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen) ∧
      Answered mem' inv splTokenProgId (paysOut vault mint dest) c c1 := by
  obtain ⟨mem', accepted, -⟩ := pays_out_accepts policy presents hVD facts once
  have model := (policy.token_call presents.program (by rw [shows_op presents]; decide)).symm.trans accepted
  obtain ⟨c1, ran, rest⟩ := pays_out_agrees presents model hVD facts plain
  exact ⟨mem', c1, accepted, ran, rest⟩

theorem pays_out_is_call {pid : Pubkey} {cpi : VerifyCpiHandler}
    {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain}
    {vault mint dest : Pubkey} {amt : UInt64} {dec : UInt8}
    (policy : CpiPolicyNested pid cpi)
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysOut vault mint dest) c)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (plain : (c.acctOrEmpty vault).splDelegateOpt = 0)
    (once : ∀ s a : CpiAccountInfo, inv.infos[0]? = some s → inv.infos[3]? = some a →
      s.lamportsPtr = a.lamportsPtr ∨
        cpiSignedBySeeds mem inv.callerProgramId a.keyPtr inv.seedsPtr inv.seedsLen = true) :
    ∃ c1 : Chain,
      TokenRan 218 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysOut vault mint dest) c c1 ∧
      AfterCall cpi splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
        (paysOut vault mint dest) c c1 := by
  obtain ⟨mem', c1, accepted, ran, -, answered⟩ := pays_out_joins policy presents hVD facts plain once
  exact ⟨c1, ran, mem, inv, mem', presents, accepted, fun key free => ran_untouched ran key free, answered⟩

theorem resolved_in {mem : UInt64 → UInt8} {inv : CpiInvocation} {program : Pubkey} {data : List UInt8}
    {c : Chain} {source mint vault authority : Pubkey} {s m d a : CpiAccountInfo}
    (at_ : Presents mem inv program data (paysIn source mint vault authority) c)
    (infos : inv.infos = [s, m, d, a])
    (keys : memReadPubkey mem s.keyPtr = source ∧ memReadPubkey mem m.keyPtr = mint ∧
      memReadPubkey mem d.keyPtr = vault ∧ memReadPubkey mem a.keyPtr = authority)
    (metas : ∃ m₀ m₁ m₂ m₃, decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat = [m₀, m₁, m₂, m₃] ∧
      memReadPubkey mem m₀.pubkeyPtr = source ∧ memReadPubkey mem m₁.pubkeyPtr = mint ∧
      memReadPubkey mem m₂.pubkeyPtr = vault ∧ memReadPubkey mem m₃.pubkeyPtr = authority)
    (count : inv.metasLen = 4) (pointer : inv.metasPtr ≠ 0) (sm : source ≠ mint) (sv : source ≠ vault)
    (mv : mint ≠ vault) (sa : source ≠ authority) (ma : mint ≠ authority) (va : vault ≠ authority) :
    ∃ r q, resolveDefaultCpiInfos mem inv = some [s, r, d, q] ∧ memReadPubkey mem q.keyPtr = authority ∧
      (∀ i, cpiCalleeIsSigner mem inv i q = cpiCalleeIsSigner mem inv i a) ∧
      ∃ infoPtr keyPtr, r = { m with infoPtr := infoPtr, keyPtr := keyPtr } ∧
        memReadBytes mem keyPtr 32 = memReadBytes mem m.keyPtr 32 := by
  obtain ⟨m₀, m₁, m₂, m₃, decoded, k₀, k₁, k₂, k₃⟩ := metas
  obtain ⟨ks, km, kd, ka⟩ := keys
  have eq (p q : UInt64) (u v : Pubkey) (hp : memReadPubkey mem p = u) (hq : memReadPubkey mem q = v) :
      memEq32 mem p q = decide (u = v) := by
    rw [Bool.eq_iff_iff, memEq32_iff_memReadPubkey, hp, hq, decide_eq_true_iff]
  have bytes (p q : UInt64) (u : Pubkey) (hp : memReadPubkey mem p = u) (hq : memReadPubkey mem q = u) :
      memReadBytes mem p 32 = memReadBytes mem q 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, hp, hq]
  have srcFree : cpiNoProgramRecord mem inv.callerSlots s.keyPtr :=
    at_.written 0 _ s rfl (by rw [infos]; rfl) rfl
  have dstFree : cpiNoProgramRecord mem inv.callerSlots d.keyPtr :=
    at_.written 2 _ d rfl (by rw [infos]; rfl) rfl
  have first : cpiNoProgramRecord mem inv.callerSlots m₀.pubkeyPtr := by
    unfold cpiNoProgramRecord
    rw [bytes _ s.keyPtr source k₀ ks]
    exact srcFree
  have third : cpiNoProgramRecord mem inv.callerSlots m₂.pubkeyPtr := by
    unfold cpiNoProgramRecord
    rw [bytes _ d.keyPtr vault k₂ kd]
    exact dstFree
  have found0 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m₀.pubkeyPtr) = some s := by
    simp only [infos, List.find?_cons, eq _ _ _ _ ks k₀, decide_true]
  have found1 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m₁.pubkeyPtr) = some m := by
    simp only [infos, List.find?_cons, eq _ _ _ _ ks k₁, eq _ _ _ _ km k₁, decide_true, decide_eq_false sm]
  have found2 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m₂.pubkeyPtr) = some d := by
    simp only [infos, List.find?_cons, eq _ _ _ _ ks k₂, eq _ _ _ _ km k₂, eq _ _ _ _ kd k₂, decide_true,
      decide_eq_false sv, decide_eq_false mv]
  have found3 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m₃.pubkeyPtr) = some a := by
    simp only [infos, List.find?_cons, eq _ _ _ _ ks k₃, eq _ _ _ _ km k₃, eq _ _ _ _ kd k₃, eq _ _ _ _ ka k₃,
      decide_true, decide_eq_false sa, decide_eq_false ma, decide_eq_false va]
  obtain ⟨r₃, taken3, run3⟩ := resolveCpiMetaInfos_cons_taken (ms := []) (slots := inv.callerSlots) found3 rfl
  obtain ⟨key3, signs3⟩ := taken3.signs (at_.records a (by simp [infos])) (bytes _ a.keyPtr authority k₃ ka)
  have keyQ : memReadPubkey mem r₃.keyPtr = authority := by
    refine pubkeyToBytes_injective ?_
    rw [← memReadBytes_32_eq_pubkeyToBytes_mem, key3, memReadBytes_32_eq_pubkeyToBytes_mem, ka]
  obtain ⟨r₂, taken2, run2⟩ := resolveCpiMetaInfos_cons_taken found2 run3
  have is2 : r₂ = d := taken2.eq_of_noProgramRecord third
  rw [is2] at run2
  obtain ⟨r₁, taken1, run1⟩ := resolveCpiMetaInfos_cons_taken found1 run2
  obtain ⟨r₀, taken0, run0⟩ := resolveCpiMetaInfos_cons_taken found0 run1
  have is0 : r₀ = s := taken0.eq_of_noProgramRecord first
  rw [is0] at run0
  refine ⟨r₁, r₃, ?_, keyQ, signs3,
    taken1.of_records (at_.records m (by simp [infos])) (bytes _ m.keyPtr mint k₁ km)⟩
  unfold resolveDefaultCpiInfos
  rw [decoded, count]
  have no : (((4 : UInt64) != 0 && inv.metasPtr == 0) || decide ((4 : UInt64) > 255)) = false := by
    rw [beq_eq_false_iff_ne.mpr pointer]
    decide
  rw [no]
  exact run0

theorem pays_in_agrees {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain}
    {source mint vault authority : Pubkey} {amt : UInt64} {dec : UInt8}
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysIn source mint vault authority) c)
    (accepted : defaultCpiHandler mem inv = (0, mem'))
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (plain : (c.acctOrEmpty source).splDelegateOpt = 0)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty authority).data.size = 355 →
      (c.acctOrEmpty authority).owner ≠ splTokenProgId ∧ (c.acctOrEmpty authority).owner ≠ splToken2022ProgId) :
    ∃ c1 : Chain,
      TokenRan 153 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysIn source mint vault authority)
        c c1 ∧
      (∀ (i : Nat) (info : CpiAccountInfo), inv.infos[i]? = some info →
        memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen) ∧
      Answered mem' inv splTokenProgId (paysIn source mint vault authority) c c1 := by
  have hSM : source ≠ mint := Bytes.Ran.keys_differ facts.srcSize facts.mintSize (by decide)
  have hMV : mint ≠ vault := Bytes.Ran.keys_differ facts.mintSize facts.dstSize (by decide)
  obtain ⟨c1, ran⟩ := pays_in_ran c source mint vault authority amt dec hSV hSA hMA hVA facts (Or.inl plain)
    sizeA notMs
  have moved := pays_in_ran_transferred c c1 source mint vault authority amt dec hSV hSA hMA hVA facts
    (Or.inl plain) sizeA notMs ran
  refine ⟨c1, ran, ?_⟩

  have len : inv.infos.length = 4 := by
    have h := congrArg List.length presents.infos
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysIn] at h; omega)
  obtain ⟨s, m, d, a, infos⟩ := four_of_length inv.infos len
  have shots := presents.infos
  rw [infos] at shots
  simp only [paysIn, List.map_cons, List.map_nil, List.cons.injEq, and_true] at shots
  have sAt : Of mem s c source := of_snapshot shots.1
  have mAt : Of mem m c mint := of_snapshot shots.2.1
  have dAt : Of mem d c vault := of_snapshot shots.2.2.1
  have aAt : Of mem a c authority := of_snapshot shots.2.2.2

  have length : inv.dataLen.toNat = 10 := by
    have h := congrArg List.length presents.data
    rw [bytes_length] at h
    exact h.trans (data_length amt dec)
  have bytes := presents.data
  rw [length] at bytes
  change mem inv.dataPtr :: memReadBytes mem (inv.dataPtr + 1) 9 =
    12 :: (LeanSVM.Verify.u64ToLeBytes amt ++ [dec]) at bytes
  injection bytes with op rest
  have last : memReadBytes mem (inv.dataPtr + 1) 9 =
      memReadBytes mem (inv.dataPtr + 1) 8 ++ [mem (inv.dataPtr + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)] := rfl
  rw [last] at rest
  have first8 : memReadBytes mem (inv.dataPtr + 1) 8 = LeanSVM.Verify.u64ToLeBytes amt :=
    (List.append_inj' rest rfl).1
  have value : memReadU64 mem (inv.dataPtr + 1) = amt := by
    rw [memReadBytes_8_eq_u64ToLeBytes] at first8
    have both : pubkeyToBytes ⟨memReadU64 mem (inv.dataPtr + 1), 0, 0, 0⟩ = pubkeyToBytes ⟨amt, 0, 0, 0⟩ := by
      unfold pubkeyToBytes
      dsimp only
      rw [first8]
    exact congrArg Pubkey.w0 (pubkeyToBytes_injective both)
  have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := pubkey_of_bytes presents.program
  have token : isSplTokenV1Inv mem inv :=
    ⟨congrArg Pubkey.w0 program, congrArg Pubkey.w1 program, congrArg Pubkey.w2 program,
      congrArg Pubkey.w3 program⟩
  have long : inv.dataLen ≥ 10 := UInt64.le_iff_toNat_le.mpr (by
    rw [length]
    decide)

  have metas := presents.metas
  have metasLen : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = 4 := by
    have h := congrArg List.length metas
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysIn] at h; omega)
  obtain ⟨m₀, m₁, m₂, m₃, e⟩ := four_of_length _ metasLen
  rw [e] at metas
  simp only [paysIn, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at metas
  have count : inv.metasLen = 4 := by
    have size : ∀ (n : Nat) (p : UInt64), (decodeCpiMetas mem p n).length = n := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun p => congrArg (· + 1) (ih (p + 16))
    have h := size inv.metasLen.toNat inv.metasPtr
    rw [e] at h
    exact UInt64.toNat_inj.mp h.symm
  have writeSrc : cpiCalleeIsWritable mem inv 0 s = true :=
    (presents.privileges 0 _ s rfl (by rw [infos]; rfl)).1 rfl
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    unfold cpiCalleeIsWritable at writeSrc
    rw [zero] at writeSrc
    simp at writeSrc
  obtain ⟨r, q, resolved, keyQ, -, -⟩ := resolved_in presents infos ⟨sAt.key, mAt.key, dAt.key, aAt.key⟩
    ⟨m₀, m₁, m₂, m₃, e, pubkey_of_bytes metas.1.1, pubkey_of_bytes metas.2.1.1, pubkey_of_bytes metas.2.2.1.1,
      pubkey_of_bytes metas.2.2.2.1⟩ count pointer hSM hSV hMV hSA hMA hVA

  obtain ⟨w0, w2, s3, so, mo, do_, ss, ds, ms, mi, mdec, sst, dst_, smint, sdmint, bal, -, -⟩ :=
    defaultCpiHandler_splTransferChecked_ok mem mem' inv s r d q [] token long op resolved accepted

  have srcWords := LeanSVM.Verify.SplTransfer.words sAt facts.srcSize
  have dstWords := LeanSVM.Verify.SplTransfer.words dAt facts.dstSize
  have sMember : s ∈ inv.infos := infos ▸ List.mem_cons_self
  have dMember : d ∈ inv.infos := infos ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have keysDiffer : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [sAt.key, dAt.key]
    exact hSV
  have ps := presents.placed sMember
  have pd := presents.placed dMember
  have between := presents.disjoint sMember dMember keysDiffer
  have sLen : s.dataLen.toNat = 165 := sAt.size.trans facts.srcSize
  have dLen : d.dataLen.toNat = 165 := dAt.size.trans facts.dstSize
  have sHigh := ps.high
  have dHigh := pd.high
  have sData := ps.data
  have dData := pd.data
  have sixtyFour : (64 : UInt64).toNat = 64 := rfl
  have eight : (8 : UInt64).toNat = 8 := rfl
  have srcAt : (s.dataPtr + 64).toNat = s.dataPtr.toNat + 64 := by
    rw [u64_add_toNat_noWrap (by omega), sixtyFour]
  have dstAt : (d.dataPtr + 64).toNat = d.dataPtr.toNat + 64 := by
    rw [u64_add_toNat_noWrap (by omega), sixtyFour]
  have apart : spansDisjoint (s.dataPtr + 64) 8 (d.dataPtr + 64) 8 := by
    unfold spansDisjoint
    omega
  have srcFits : (s.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have dstFits : (d.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega

  have srcPlain : memReadU32 mem (s.dataPtr + 109) = 0 := srcWords.native.trans facts.srcNative
  have dstPlain : memReadU32 mem (d.dataPtr + 109) = 0 := dstWords.native.trans facts.dstNative
  have owns : memEq32 mem (s.dataPtr + 32) q.keyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [srcWords.owner, keyQ]; exact facts.srcAuthority)
  have unmatched : (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) q.keyPtr) = false := by
    rw [srcWords.delegateOpt, plain] <;> first | rfl | simp | decide
  have notSelf : memEq32 mem s.keyPtr d.keyPtr = false := by
    rw [LeanSVM.Verify.SplTransfer.pubkey_eq sAt.key dAt.key]
    exact decide_eq_false hSV
  have room : (memReadU64 mem (d.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64 := by
    rw [dstWords.amount, value]
    exact facts.credit
  obtain ⟨run, srcWord, dstWord⟩ := defaultCpiHandler_splTransferChecked_succeeds mem inv s r d q [] token long op
    resolved w0 w2 s3 so mo do_ ss ds ms mi mdec sst dst_ smint sdmint srcPlain dstPlain owns unmatched notSelf apart
    srcFits dstFits bal room
  have is : mem' = memWriteU64 (memWriteU64 mem (s.dataPtr + 64)
      (memReadU64 mem (s.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1))) (d.dataPtr + 64)
      (memReadU64 mem (d.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1)) :=
    (Prod.mk.inj (accepted.symm.trans run)).2
  have frame : ∀ x : UInt64, ¬ inSpan (s.dataPtr + 64) 8 x → ¬ inSpan (d.dataPtr + 64) 8 x → mem' x = mem x := by
    intro x one two
    rw [is, memWriteU64_outside _ _ _ _ dstFits two, memWriteU64_outside _ _ _ _ srcFits one]
  have srcRead : memReadU64 mem' (s.dataPtr + 64) =
      memReadU64 mem (s.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1) := by
    rw [is]
    exact srcWord
  have dstRead : memReadU64 mem' (d.dataPtr + 64) =
      memReadU64 mem (d.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1) := by
    rw [is]
    exact dstWord

  have srcNow : memReadU64 mem' (s.dataPtr + 64) = (c1.acctOrEmpty source).splAmount := by
    rw [srcRead, srcWords.amount, value]
    have left := moved.left
    refine UInt64.toNat_inj.mp ?_
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega
  have dstNow : memReadU64 mem' (d.dataPtr + 64) = (c1.acctOrEmpty vault).splAmount := by
    rw [dstRead, dstWords.amount, value]
    refine UInt64.toNat_inj.mp ?_
    rw [u64_add_toNat_noWrap facts.credit]
    exact moved.arrived.symm

  have place : ∀ (p : UInt64) (k : Nat), p.toNat + k < 2 ^ 64 → (p + UInt64.ofNat k).toNat = p.toNat + k :=
    fun p k fits => by
      have : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), this]
  have srcBytes : ∀ k : Nat, k < 165 →
      mem' (s.dataPtr + UInt64.ofNat k) = byteArrayRead (c1.acctOrEmpty source).data k := by
    intro k lt
    refine shows_amount sAt.bytes facts.srcSize (moved.sourceByOwner plain).2.1
      (moved.sourceByOwner plain).2.2.2 (fun j small out => ?_) ?_ k lt
    · have address := place s.dataPtr j (by omega)
      refine frame _ (fun inside => ?_) (fun inside => ?_)
      · have one := inside.1
        have two := inside.2
        omega
      · have one := inside.1
        have two := inside.2
        omega
    · rw [show UInt64.ofNat 64 = (64 : UInt64) from rfl]
      exact srcNow
  have dstBytes : ∀ k : Nat, k < 165 →
      mem' (d.dataPtr + UInt64.ofNat k) = byteArrayRead (c1.acctOrEmpty vault).data k := by
    intro k lt
    refine shows_amount dAt.bytes facts.dstSize moved.destinationBytes.2.1
      moved.destinationBytes.2.2.2 (fun j small out => ?_) ?_ k lt
    · have address := place d.dataPtr j (by omega)
      refine frame _ (fun inside => ?_) (fun inside => ?_)
      · have one := inside.1
        have two := inside.2
        omega
      · have one := inside.1
        have two := inside.2
        omega
    · rw [show UInt64.ofNat 64 = (64 : UInt64) from rfl]
      exact dstNow

  have off : ∀ (w : CpiAccountInfo), w ∈ inv.infos → w.dataLen.toNat = 165 → ∀ info ∈ inv.infos, ∀ x : UInt64,
      info.lamportsPtr.toNat ≤ x.toNat + 32 → x.toNat < info.lamportsPtr.toNat + 16 →
      ¬ inSpan (w.dataPtr + 64) 8 x := by
    intro w listed size info member x low high inside
    have placed := presents.placed listed
    have data_ := placed.data
    have top := placed.high
    have at64 : (w.dataPtr + 64).toNat = w.dataPtr.toNat + 64 := by
      rw [u64_add_toNat_noWrap (by omega), sixtyFour]
    have one := inside.1
    have two := inside.2
    by_cases same : info.lamportsPtr = w.lamportsPtr
    · rw [same] at low high
      omega
    · have := presents.apart info member w listed same
      omega
  have kept : ∀ acct ∈ paysIn source mint vault authority, acct.2.1 = true →
      (c1.acctOrEmpty acct.1).owner = (c.acctOrEmpty acct.1).owner ∧
      (c1.acctOrEmpty acct.1).lamports = (c.acctOrEmpty acct.1).lamports ∧
      (c1.acctOrEmpty acct.1).data.size = (c.acctOrEmpty acct.1).data.size := by
    intro acct ha w
    simp only [paysIn, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact Bytes.Returned.kept_of_onlyBytes moved.sourceBytes facts.srcNative
    · first | exact absurd w Bool.false_ne_true | exact absurd w (by simp)
    · exact Bytes.Returned.kept_of_onlyBytes moved.destinationBytes facts.dstNative
    · first | exact absurd w Bool.false_ne_true | exact absurd w (by simp)
  refine answers_of_bytes presents kept (fun info member x low high =>
    frame x (off s sMember sLen info member x low high) (off d dMember dLen info member x low high)) ?_
  intro i acct info declared here writable k lt
  rw [infos] at here
  have declared' : [(source, true, false), (mint, false, false), (vault, true, false), (authority, false, true)][i]? =
      some acct := declared
  rcases at_four i declared' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : s = info := Option.some.inj here
    exact srcBytes k (by omega)
  · first | exact absurd writable Bool.false_ne_true | exact absurd writable (by simp)
  · obtain rfl : d = info := Option.some.inj here
    exact dstBytes k (by omega)
  · first | exact absurd writable Bool.false_ne_true | exact absurd writable (by simp)

theorem pays_in_after_call {pid : Pubkey} {cpi : VerifyCpiHandler}
    {c c2 : Chain} {source mint vault authority : Pubkey} {amt : UInt64} {dec : UInt8}
    (policy : CpiPolicyNested pid cpi)
    (called : AfterCall cpi splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysIn source mint vault authority) c c2)
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (plain : (c.acctOrEmpty source).splDelegateOpt = 0)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty authority).data.size = 355 →
      (c.acctOrEmpty authority).owner ≠ splTokenProgId ∧ (c.acctOrEmpty authority).owner ≠ splToken2022ProgId) :
    ∃ c1 : Chain,
      TokenRan 153 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysIn source mint vault authority)
        c c1 ∧
      (∀ key : Pubkey, LeanSVM.Verify.CpiAccountSnapshot.of (c2.acctOrEmpty key) =
        LeanSVM.Verify.CpiAccountSnapshot.of (c1.acctOrEmpty key)) ∧
      Transferred c c2 mint source vault authority amt := by
  obtain ⟨mem, inv, mem', shown, run, others, answered⟩ := called
  have run := (policy.token_call shown.program (by rw [shows_op shown]; decide)).symm.trans run
  obtain ⟨c1, ran, lengths, returned⟩ := pays_in_agrees shown run hSV hSA hMA hVA facts plain sizeA notMs
  have len : inv.infos.length = 4 := by
    have h := congrArg List.length shown.infos
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysIn] at h; omega)
  have lt0 : 0 < inv.infos.length := by omega
  have lt2 : 2 < inv.infos.length := by omega
  have h0 := List.getElem?_eq_getElem lt0
  have h2 := List.getElem?_eq_getElem lt2
  have atSource := (answered 0 (source, true, false) _ rfl h0 rfl facts.srcOwner (lengths 0 _ h0)).trans
    (returned 0 (source, true, false) _ rfl h0 rfl facts.srcOwner (lengths 0 _ h0)).symm
  have atVault := (answered 2 (vault, true, false) _ rfl h2 rfl facts.dstOwner (lengths 2 _ h2)).trans
    (returned 2 (vault, true, false) _ rfl h2 rfl facts.dstOwner (lengths 2 _ h2)).symm
  refine ⟨c1, ran, fun key => ?_,
    Bytes.CalleeHis.pays_in_answered shown hSV hSA hMA hVA facts (Or.inl plain) sizeA notMs ran lengths returned
      answered⟩
  by_cases hs : key = source
  · rw [hs]
    exact atSource
  by_cases hv : key = vault
  · rw [hv]
    exact atVault
  have free : ∀ signer, (key, true, signer) ∉ paysIn source mint vault authority := by
    intro signer member
    have listed : (key, true, signer) ∈
        [(source, true, false), (mint, false, false), (vault, true, false), (authority, false, true)] := member
    rcases List.mem_cons.mp listed with h | listed
    · exact hs (congrArg Prod.fst h)
    rcases List.mem_cons.mp listed with h | listed
    · exact absurd (show true = false from congrArg (·.2.1) h) (by decide)
    rcases List.mem_cons.mp listed with h | listed
    · exact hv (congrArg Prod.fst h)
    rcases List.mem_cons.mp listed with h | listed
    · exact absurd (show true = false from congrArg (·.2.1) h) (by decide)
    · exact absurd listed List.not_mem_nil
  rw [others key free, ran_untouched ran key free]

theorem pays_in_accepts {pid : Pubkey} {cpi : VerifyCpiHandler}
    {c : Chain} {source mint vault authority : Pubkey} {amt : UInt64} {dec : UInt8}
    (policy : CpiPolicyNested pid cpi)
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760) :
    Accepts cpi splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysIn source mint vault authority) c := by
  intro mem inv presents
  have hSM : source ≠ mint := Bytes.Ran.keys_differ facts.srcSize facts.mintSize (by decide)
  have hMV : mint ≠ vault := Bytes.Ran.keys_differ facts.mintSize facts.dstSize (by decide)

  have len : inv.infos.length = 4 := by
    have h := congrArg List.length presents.infos
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysIn] at h; omega)
  obtain ⟨s, m, d, a, infos⟩ := four_of_length inv.infos len
  have shots := presents.infos
  rw [infos] at shots
  simp only [paysIn, List.map_cons, List.map_nil, List.cons.injEq, and_true] at shots
  have sAt : Of mem s c source := of_snapshot shots.1
  have mAt : Of mem m c mint := of_snapshot shots.2.1
  have dAt : Of mem d c vault := of_snapshot shots.2.2.1
  have aAt : Of mem a c authority := of_snapshot shots.2.2.2

  have length : inv.dataLen.toNat = 10 := by
    have h := congrArg List.length presents.data
    rw [bytes_length] at h
    exact h.trans (data_length amt dec)
  have bytes := presents.data
  rw [length] at bytes
  change mem inv.dataPtr :: memReadBytes mem (inv.dataPtr + 1) 9 =
    12 :: (LeanSVM.Verify.u64ToLeBytes amt ++ [dec]) at bytes
  injection bytes with op rest
  have last : memReadBytes mem (inv.dataPtr + 1) 9 =
      memReadBytes mem (inv.dataPtr + 1) 8 ++ [mem (inv.dataPtr + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)] := rfl
  rw [last] at rest
  have first8 : memReadBytes mem (inv.dataPtr + 1) 8 = LeanSVM.Verify.u64ToLeBytes amt :=
    (List.append_inj' rest rfl).1
  have value : memReadU64 mem (inv.dataPtr + 1) = amt := by
    rw [memReadBytes_8_eq_u64ToLeBytes] at first8
    have both : pubkeyToBytes ⟨memReadU64 mem (inv.dataPtr + 1), 0, 0, 0⟩ = pubkeyToBytes ⟨amt, 0, 0, 0⟩ := by
      unfold pubkeyToBytes
      dsimp only
      rw [first8]
    exact congrArg Pubkey.w0 (pubkeyToBytes_injective both)
  have program : memReadPubkey mem inv.progKeyPtr = splTokenProgId := pubkey_of_bytes presents.program
  have token : isSplTokenV1Inv mem inv :=
    ⟨congrArg Pubkey.w0 program, congrArg Pubkey.w1 program, congrArg Pubkey.w2 program,
      congrArg Pubkey.w3 program⟩
  have long : inv.dataLen ≥ 10 := UInt64.le_iff_toNat_le.mpr (by
    rw [length]
    decide)

  have metas := presents.metas
  have metasLen : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = 4 := by
    have h := congrArg List.length metas
    first
      | (rw [List.length_map, List.length_map] at h; exact h)
      | (simp only [List.length_map] at h; exact h)
      | (simp [paysIn] at h; omega)
  obtain ⟨m₀, m₁, m₂, m₃, e⟩ := four_of_length _ metasLen
  rw [e] at metas
  simp only [paysIn, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at metas
  have count : inv.metasLen = 4 := by
    have size : ∀ (n : Nat) (p : UInt64), (decodeCpiMetas mem p n).length = n := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun p => congrArg (· + 1) (ih (p + 16))
    have h := size inv.metasLen.toNat inv.metasPtr
    rw [e] at h
    exact UInt64.toNat_inj.mp h.symm
  have writeSrc : cpiCalleeIsWritable mem inv 0 s = true :=
    (presents.privileges 0 _ s rfl (by rw [infos]; rfl)).1 rfl
  have pointer : inv.metasPtr ≠ 0 := fun zero => by
    unfold cpiCalleeIsWritable at writeSrc
    rw [zero] at writeSrc
    simp at writeSrc
  obtain ⟨r, q, resolved, keyQ, signsQ, infoPtr, keyPtr, rfl, sameKey⟩ := resolved_in presents infos
    ⟨sAt.key, mAt.key, dAt.key, aAt.key⟩
    ⟨m₀, m₁, m₂, m₃, e, pubkey_of_bytes metas.1.1, pubkey_of_bytes metas.2.1.1, pubkey_of_bytes metas.2.2.1.1,
      pubkey_of_bytes metas.2.2.2.1⟩ count pointer hSM hSV hMV hSA hMA hVA
  have keyR : memReadPubkey mem keyPtr = mint := by
    have h := sameKey
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem] at h
    exact (pubkeyToBytes_injective h).trans mAt.key

  have writeDst : cpiCalleeIsWritable mem inv 2 d = true :=
    (presents.privileges 2 _ d rfl (by rw [infos]; rfl)).1 rfl
  have signsA : cpiCalleeIsSigner mem inv 3 a = true :=
    (presents.privileges 3 _ a rfl (by rw [infos]; rfl)).2 rfl
  have signs : cpiCalleeIsSigner mem inv 3 q = true := (signsQ 3).trans signsA
  have so : memEq32 mem s.ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [sAt.owner, program, facts.srcOwner])
  have mo : memEq32 mem m.ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [mAt.owner, program, facts.mintOwner])
  have do_ : memEq32 mem d.ownerPtr inv.progKeyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [dAt.owner, program, facts.dstOwner])
  have ss : s.dataLen = 165 := UInt64.toNat_inj.mp (sAt.size.trans facts.srcSize)
  have ds : d.dataLen = 165 := UInt64.toNat_inj.mp (dAt.size.trans facts.dstSize)
  have ms : m.dataLen = 82 := UInt64.toNat_inj.mp (mAt.size.trans facts.mintSize)
  have mintSize := facts.mintSize
  have mi : mem (m.dataPtr + 45) = 1 := by
    have h := mAt.bytes.read 45 (by omega)
    rw [show UInt64.ofNat 45 = (45 : UInt64) from rfl] at h
    exact h.trans facts.mintInit
  have nine : mem (inv.dataPtr + 9) = dec := by
    have h := (List.cons.inj (List.append_inj' rest rfl).2).1
    have at9 : inv.dataPtr + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = inv.dataPtr + 9 := by
      first
        | (simp only [UInt64.add_assoc]; rfl)
        | (simp only [UInt64.add_assoc])
        | (simp only [UInt64.add_assoc]; decide)
    rw [at9] at h
    exact h
  have mdec : mem (m.dataPtr + 44) = mem (inv.dataPtr + 9) := by
    have h := mAt.bytes.read 44 (by omega)
    rw [show UInt64.ofNat 44 = (44 : UInt64) from rfl] at h
    rw [nine]
    exact h.trans facts.mintDecimals

  have srcWords := LeanSVM.Verify.SplTransfer.words sAt facts.srcSize
  have dstWords := LeanSVM.Verify.SplTransfer.words dAt facts.dstSize
  have sMember : s ∈ inv.infos := infos ▸ List.mem_cons_self
  have dMember : d ∈ inv.infos := infos ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have keysDiffer : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [sAt.key, dAt.key]
    exact hSV
  have ps := presents.placed sMember
  have pd := presents.placed dMember
  have between := presents.disjoint sMember dMember keysDiffer
  have sLen : s.dataLen.toNat = 165 := sAt.size.trans facts.srcSize
  have dLen : d.dataLen.toNat = 165 := dAt.size.trans facts.dstSize
  have sHigh := ps.high
  have dHigh := pd.high
  have sData := ps.data
  have dData := pd.data
  have sixtyFour : (64 : UInt64).toNat = 64 := rfl
  have eight : (8 : UInt64).toNat = 8 := rfl
  have srcAt : (s.dataPtr + 64).toNat = s.dataPtr.toNat + 64 := by
    rw [u64_add_toNat_noWrap (by omega), sixtyFour]
  have dstAt : (d.dataPtr + 64).toNat = d.dataPtr.toNat + 64 := by
    rw [u64_add_toNat_noWrap (by omega), sixtyFour]
  have apart : spansDisjoint (s.dataPtr + 64) 8 (d.dataPtr + 64) 8 := by
    unfold spansDisjoint
    omega
  have srcFits : (s.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega
  have dstFits : (d.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by omega

  have srcPlain : memReadU32 mem (s.dataPtr + 109) = 0 := srcWords.native.trans facts.srcNative
  have dstPlain : memReadU32 mem (d.dataPtr + 109) = 0 := dstWords.native.trans facts.dstNative
  have owns : memEq32 mem (s.dataPtr + 32) q.keyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [srcWords.owner, keyQ]; exact facts.srcAuthority)
  have sst : mem (s.dataPtr + 108) = 1 := srcWords.state.trans facts.srcInit
  have dst_ : mem (d.dataPtr + 108) = 1 := dstWords.state.trans facts.dstInit
  have smint : memEq32 mem s.dataPtr keyPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [srcWords.mint, keyR]; exact facts.srcMint)
  have sdmint : memEq32 mem s.dataPtr d.dataPtr = true :=
    (memEq32_iff_memReadPubkey ..).mpr (by rw [srcWords.mint, dstWords.mint, facts.dstMint]; exact facts.srcMint)
  have bal : (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (s.dataPtr + 64)).toNat := by
    rw [value, srcWords.amount]
    exact facts.debit
  have unmatched : (memReadU32 mem (s.dataPtr + 72) == 1 && memEq32 mem (s.dataPtr + 76) q.keyPtr) = false := by
    rcases facts.noMatchingDelegate with no | other
    · rw [srcWords.delegateOpt, beq_eq_false_iff_ne.mpr no, Bool.false_and]
    · rw [LeanSVM.Verify.SplTransfer.pubkey_eq srcWords.delegate keyQ, decide_eq_false other, Bool.and_false]
  have notSelf : memEq32 mem s.keyPtr d.keyPtr = false := by
    rw [LeanSVM.Verify.SplTransfer.pubkey_eq sAt.key dAt.key]
    exact decide_eq_false hSV
  have room : (memReadU64 mem (d.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64 := by
    rw [dstWords.amount, value]
    exact facts.credit
  obtain ⟨run, -, -⟩ := defaultCpiHandler_splTransferChecked_succeeds mem inv s
    { m with infoPtr := infoPtr, keyPtr := keyPtr } d q [] token long op resolved writeSrc writeDst signs so mo do_ ss
    ds ms mi mdec sst dst_ smint sdmint srcPlain dstPlain owns unmatched notSelf apart srcFits dstFits bal room

  have small : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true → info.dataLen ≤ MAX_ACCOUNT_DATA_LEN :=
      fun info listed _ => by
    have max : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
    have mLen : m.dataLen.toNat = 82 := mAt.size.trans facts.mintSize
    have aLen := aAt.size
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [infos] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl <;> omega
  refine ⟨_, (policy.token_call presents.program (by rw [op]; decide)).trans run,
    presents.within_limits small fun x outside => ?_⟩
  have one : ¬ inSpan (s.dataPtr + 64) 8 x := fun inside => outside s sMember (by
    have low := inside.1
    have high := inside.2
    unfold inSpanNat
    omega)
  have two : ¬ inSpan (d.dataPtr + 64) 8 x := fun inside => outside d dMember (by
    have low := inside.1
    have high := inside.2
    unfold inSpanNat
    omega)
  show memWriteU64 (memWriteU64 mem (s.dataPtr + 64) _) (d.dataPtr + 64) _ x = mem x
  rw [memWriteU64_outside _ _ _ _ dstFits two, memWriteU64_outside _ _ _ _ srcFits one]

theorem pays_in_joins {pid : Pubkey} {cpi : VerifyCpiHandler} {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain}
    {source mint vault authority : Pubkey} {amt : UInt64} {dec : UInt8}
    (policy : CpiPolicyNested pid cpi)
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysIn source mint vault authority) c)
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (plain : (c.acctOrEmpty source).splDelegateOpt = 0)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty authority).data.size = 355 →
      (c.acctOrEmpty authority).owner ≠ splTokenProgId ∧ (c.acctOrEmpty authority).owner ≠ splToken2022ProgId) :
    ∃ (mem' : UInt64 → UInt8) (c1 : Chain), cpi mem inv = (0, mem') ∧
      TokenRan 153 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysIn source mint vault authority)
        c c1 ∧
      (∀ (i : Nat) (info : CpiAccountInfo), inv.infos[i]? = some info →
        memReadU64 mem' (info.lamportsPtr + 8) = info.dataLen) ∧
      Answered mem' inv splTokenProgId (paysIn source mint vault authority) c c1 := by
  obtain ⟨mem', accepted, -⟩ := pays_in_accepts policy hSV hSA hMA hVA facts sizeA mem inv presents
  have model := (policy.token_call presents.program (by rw [shows_op presents]; decide)).symm.trans accepted
  obtain ⟨c1, ran, rest⟩ := pays_in_agrees presents model hSV hSA hMA hVA facts plain sizeA notMs
  exact ⟨mem', c1, accepted, ran, rest⟩

theorem pays_in_is_call {pid : Pubkey} {cpi : VerifyCpiHandler}
    {mem : UInt64 → UInt8} {inv : CpiInvocation} {c : Chain}
    {source mint vault authority : Pubkey} {amt : UInt64} {dec : UInt8}
    (policy : CpiPolicyNested pid cpi)
    (presents : Presents mem inv splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
      (paysIn source mint vault authority) c)
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (plain : (c.acctOrEmpty source).splDelegateOpt = 0)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty authority).data.size = 355 →
      (c.acctOrEmpty authority).owner ≠ splTokenProgId ∧ (c.acctOrEmpty authority).owner ≠ splToken2022ProgId) :
    ∃ c1 : Chain,
      TokenRan 153 (LeanSVM.Verify.CallRecord.transferCheckedData amt dec) (paysIn source mint vault authority)
        c c1 ∧
      AfterCall cpi splTokenProgId (LeanSVM.Verify.CallRecord.transferCheckedData amt dec)
        (paysIn source mint vault authority) c c1 := by
  obtain ⟨mem', c1, accepted, ran, -, answered⟩ :=
    pays_in_joins policy presents hSV hSA hMA hVA facts plain sizeA notMs
  exact ⟨c1, ran, mem, inv, mem', presents, accepted, fun key free => ran_untouched ran key free, answered⟩

end Bytes.Agrees
