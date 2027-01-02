import Callee
import CalleeFour
import Witness

open LeanSvmJit.Sbpf Bytes Bytes.Token Bytes.Join Bytes.JoinFour Bytes.Callee Bytes.CalleeFour
open Bytes.TransferCheckedSelf (viewS)
open Bytes.Witness (layout0 frame0)
open Bytes.Field (after after_agree)
open LeanSVM (ACC_MEM_LO SvmState CpiInvocation)
open LeanSVM.Verify (Pubkey splTokenProgId splToken2022ProgId Chain TxAccMeta txAccSpecs VerifyCpiHandler
  totalAccsBytes commitIx Transferred AgaveTxBounds EndAccepted)
open LeanSVM.Verify.ConstructiveChainAuto (SplTransferFacts)

namespace Bytes.Ran

set_option maxRecDepth 65536

theorem halt_unique {prog : VerifiedProgram} {sys : SyscallHandler} {st a b : VmState}
    (ha : Reaches prog sys st (.halt a)) (hb : Reaches prog sys st (.halt b)) : a = b := by
  have ha' : ∃ j, ∀ f, runFuel prog sys (f + j) st = .halt .ok a := ha
  have hb' : ∃ j, ∀ f, runFuel prog sys (f + j) st = .halt .ok b := hb
  obtain ⟨j, hj⟩ := ha'
  obtain ⟨k, hk⟩ := hb'
  have h1 := hj k
  have h2 := hk j
  rw [Nat.add_comm k j] at h1
  have h3 := h1.symm.trans h2
  first
    | (cases h3; rfl)
    | (injection h3 with _ h; exact h)
    | (injection h3 with h; exact h)

theorem viewS_ok {o : Out} {r : UInt64} {d : ByteArray} (h : viewS o = .ok r d) :
    ∃ st, o = .halt st ∧ st.getReg 0 = r ∧ st.mem.input.data = d := by
  cases o with
  | halt st =>
    have h' : Res.ok (st.getReg 0) st.mem.input.data = Res.ok r d := h
    injection h' with h1 h2
    exact ⟨st, rfl, h1, h2⟩
  | goes st =>
    exfalso
    first
      | (cases hb : (st.pc == 3794) <;> simp [viewS, hb] at h; done)
      | (unfold viewS at h; cases hb : (st.pc == 3794) <;> rw [hb] at h <;> cases h; done)
      | (unfold viewS at h; split at h <;> cases h; done)

theorem view_ok {o : Out} {r : UInt64} {d : ByteArray} (h : view o = .ok r d) :
    ∃ st, o = .halt st ∧ st.getReg 0 = r ∧ st.mem.input.data = d := by
  cases o with
  | halt st =>
    have h' : Res.ok (st.getReg 0) st.mem.input.data = Res.ok r d := h
    injection h' with h1 h2
    exact ⟨st, rfl, h1, h2⟩
  | goes st =>
    exfalso
    first
      | (cases hb : (st.pc == 5080) <;> simp [view, hb] at h; done)
      | (unfold view at h; cases hb : (st.pc == 5080) <;> rw [hb] at h <;> cases h; done)
      | (unfold view at h; split at h <;> cases h; done)

def inputSize (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Nat :=
  8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32

def MachineRan (budget : Int) (n : Nat) (start post : SvmState) : Prop :=
  ∃ (prog : VerifiedProgram) (sys : SyscallHandler) (m : GuestMem) (stk : ByteArray) (fp : Nat) (cu : Int64)
    (x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 : UInt64) (st : VmState),
    load elf = .ok prog ∧ Layout m (region start n) ∧ Frame m stk x10 fp ∧ budget ≤ cu.toInt ∧
    Reaches prog sys (mkSt x0 0x400000000 x2 x3 x4 x5 x6 x7 x8 x9 x10 prog.entryPc cu #[] m) (.halt st) ∧
    st.getReg 0 = 0 ∧
    (∀ i, i < n → post.mem (ACC_MEM_LO + UInt64.ofNat i) = st.mem.input.data.get! i) ∧
    post.cpiCalls = []

def TokenRan (budget : Int) (data : List UInt8) (accounts : List (Pubkey × Bool × Bool)) (c c' : Chain) : Prop :=
  ∃ (inner : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (signers : List Pubkey) (ix : ByteArray) (post : SvmState),
    ix.data.toList = data ∧
    (∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ accounts) ∧
    AgaveTxBounds c (metasOf accounts) signers ix ∧
    MachineRan budget (inputSize c (metasOf accounts) signers ix)
      (instrStart c (metasOf accounts) signers ix splTokenProgId inner linked returns) post ∧
    EndAccepted c (metasOf accounts) signers splTokenProgId post ∧
    c' = commitIx c (metasOf accounts) signers post

theorem keys_differ {c : Chain} {a b : Pubkey} {n k : Nat} (ha : (c.acctOrEmpty a).data.size = n)
    (hb : (c.acctOrEmpty b).data.size = k) (hne : n ≠ k) : a ≠ b := by
  intro h
  rw [h] at ha
  exact hne (ha.symm.trans hb)

theorem start_no_call (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (inner : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)) :
    (instrStart c metas signers ix splTokenProgId inner linked returns).cpiCalls = [] := by
  first
    | rfl
    | simp [instrStart, LeanSVM.Verify.serializeTxWithCpi, LeanSVM.Verify.serializeTx]

theorem budget_ok : (218 : Int) ≤ (Int64.ofNat 200000).toInt := by
  rw [Int64.toInt_ofNat_of_lt (n := 200000) (by omega)]
  first
    | omega
    | decide

theorem input_pay (c : Chain) (vault mint dest : Pubkey) (signers : List Pubkey) (ix : ByteArray)
    (hSM : vault ≠ mint) (hSD : vault ≠ dest) (hMD : mint ≠ dest)
    (sizeS : (c.acctOrEmpty vault).data.size = 165) (sizeM : (c.acctOrEmpty mint).data.size = 82)
    (sizeD : (c.acctOrEmpty dest).data.size = 165) :
    inputSize c (metasOf (paysOut vault mint dest)) signers ix = 31488 + ix.size := by
  have hspecs := pay_specs c vault mint dest false false signers hSM hSD hMD
  obtain ⟨_, _, _, o4⟩ := off_pay c vault mint dest false false signers sizeS sizeM sizeD
  have hTot : totalAccsBytes (paySpecs c vault mint dest false false signers) = 31440 := o4
  show 8 + totalAccsBytes (txAccSpecs c (payMetas vault mint dest false false) signers) + 8 + ix.size + 32 =
    31488 + ix.size
  rw [hspecs, hTot]
  omega

theorem input_four (c : Chain) (source mint vault authority : Pubkey) (signers : List Pubkey) (ix : ByteArray)
    (hSM : source ≠ mint) (hSV : source ≠ vault) (hMV : mint ≠ vault) (hSA : source ≠ authority)
    (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (sizeS : (c.acctOrEmpty source).data.size = 165) (sizeM : (c.acctOrEmpty mint).data.size = 82)
    (sizeV : (c.acctOrEmpty vault).data.size = 165) (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760) :
    inputSize c (metasOf (paysIn source mint vault authority)) signers ix =
      padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size := by
  have hspecs := four_specs c source mint vault authority false false signers hSM hSV hMV hSA hMA hVA
  obtain ⟨_, _, _, o4⟩ := off_four c source mint vault authority false false signers sizeS sizeM sizeV sizeA
  have hTot : totalAccsBytes (fourSpecs c source mint vault authority false false signers) =
      padOf (c.acctOrEmpty authority).data.size + 41768 := o4
  show 8 + totalAccsBytes (txAccSpecs c (fourMetas source mint vault authority false false) signers) + 8 + ix.size
    + 32 = padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size
  rw [hspecs, hTot]
  omega

def quiet : VerifyCpiHandler := fun mem _ => (0, mem)

theorem signers_out (vault mint dest : Pubkey) :
    ∀ k, k ∈ [vault] ↔ ∃ w, (k, w, true) ∈ paysOut vault mint dest := by
  intro k
  constructor
  · intro hk
    have e : k = vault := List.mem_singleton.mp hk
    rw [e]
    exact ⟨false, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · intro h
    obtain ⟨w, hw⟩ := h
    have hw' : (k, w, true) ∈ [(vault, true, false), (mint, false, false), (dest, true, false),
        (vault, false, true)] := hw
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have ek : k = vault := congrArg (fun t => t.1) e
      rw [ek]
      exact List.mem_cons_self
    · cases hw'

theorem signers_in (source mint vault authority : Pubkey) :
    ∀ k, k ∈ [authority] ↔ ∃ w, (k, w, true) ∈ paysIn source mint vault authority := by
  intro k
  constructor
  · intro hk
    have e : k = authority := List.mem_singleton.mp hk
    rw [e]
    exact ⟨false, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · intro h
    obtain ⟨w, hw⟩ := h
    have hw' : (k, w, true) ∈ [(source, true, false), (mint, false, false), (vault, true, false),
        (authority, false, true)] := hw
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have e2 : true = false := congrArg (fun t => t.2.2) e
      exact absurd e2 (by decide)
    rcases List.mem_cons.mp hw' with e | hw'
    · have ek : k = authority := congrArg (fun t => t.1) e
      rw [ek]
      exact List.mem_cons_self
    · cases hw'

theorem data_of (amt : UInt64) (dec : UInt8) :
    (ByteArray.mk (tcData amt dec).toArray).data.toList = tcData amt dec := by
  first
    | rfl
    | simp

theorem machineRan_mem0 (budget : Int) (n : Nat) (start : SvmState) (prog : VerifiedProgram) (st : VmState)
    (hn : n < 2 ^ 40) (hcalls : start.cpiCalls = [])
    (hload : load elf = .ok prog) (hentry : prog.entryPc = 225)
    (hb : budget ≤ (Int64.ofNat 200000).toInt)
    (hreach : Reaches prog Check.sys0 (mkSt 0 0x400000000 0 0 0 0 0 0 0 0 0x200001000 225 (Int64.ofNat 200000) #[]
      (Check.mem0 (region start n))) (.halt st))
    (hr0 : st.getReg 0 = 0) :
    MachineRan budget n start (after start st.mem.input.data n) := by
  unfold MachineRan
  refine ⟨prog, Check.sys0, Check.mem0 (region start n), (Check.mem0 (region start n)).stack.data, 4096,
    Int64.ofNat 200000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000, st, hload, layout0 _, frame0 _, hb, ?_, hr0,
    after_agree start _ n hn, hcalls⟩
  rw [hentry]
  exact hreach

theorem pays_out_ran_of (c : Chain) (vault mint dest : Pubkey) (amt : UInt64) (dec : UInt8)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (tag01 : (c.acctOrEmpty vault).splDelegateOpt = 0 ∨ (c.acctOrEmpty vault).splDelegateOpt = 1)
    (inner : VerifyCpiHandler) (linked : List (List UInt8))
    (returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8))
    (signers : List Pubkey) (ix : ByteArray)
    (hdata : ix.data.toList = tcData amt dec)
    (hsigners : ∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ paysOut vault mint dest) :
    ∃ post : SvmState,
      MachineRan 218 (31488 + ix.size)
        (instrStart c (metasOf (paysOut vault mint dest)) signers ix splTokenProgId inner linked returns) post ∧
      AgaveTxBounds c (metasOf (paysOut vault mint dest)) signers ix ∧
      EndAccepted c (metasOf (paysOut vault mint dest)) signers splTokenProgId post ∧
      Transferred c (commitIx c (metasOf (paysOut vault mint dest)) signers post) mint vault dest vault amt := by
  obtain ⟨hB, prog, o, d, hload, hentry, hreach, hv, h⟩ :=
    pays_out_callee Check.sys0
      (Check.mem0 (region (instrStart c (metasOf (paysOut vault mint dest)) signers ix splTokenProgId inner linked
        returns) (31488 + ix.size)))
      (Int64.ofNat 200000) _ 4096 0 0 0 0 0 0 0 0 0 0x200001000 c vault mint dest amt dec hVD facts tag01 inner
      linked returns signers ix hdata hsigners (layout0 _) (frame0 _) budget_ok
  obtain ⟨st, ho, hr0, hd⟩ := viewS_ok hv
  subst ho
  subst hd
  have hsize : ix.size = 10 := (ix_reads hdata).1
  have run := machineRan_mem0 218 (31488 + ix.size)
    (instrStart c (metasOf (paysOut vault mint dest)) signers ix splTokenProgId inner linked returns) prog st
    (by omega) (start_no_call c (metasOf (paysOut vault mint dest)) signers ix inner linked returns) hload hentry
    budget_ok hreach hr0
  obtain ⟨hE, hT⟩ := h
    (after (instrStart c (metasOf (paysOut vault mint dest)) signers ix splTokenProgId inner linked returns)
      st.mem.input.data (31488 + ix.size))
    (after_agree _ _ _ (by omega))
    (start_no_call c (metasOf (paysOut vault mint dest)) signers ix inner linked returns)
  exact ⟨_, run, hB, hE, hT⟩

theorem pays_out_ran (c : Chain) (vault mint dest : Pubkey) (amt : UInt64) (dec : UInt8)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (tag01 : (c.acctOrEmpty vault).splDelegateOpt = 0 ∨ (c.acctOrEmpty vault).splDelegateOpt = 1) :
    ∃ c', TokenRan 218 (tcData amt dec) (paysOut vault mint dest) c c' := by
  have hSM : vault ≠ mint := keys_differ facts.srcSize facts.mintSize (by decide)
  have hMD : mint ≠ dest := keys_differ facts.mintSize facts.dstSize (by decide)
  obtain ⟨post, run, hB, hE, _⟩ :=
    pays_out_ran_of c vault mint dest amt dec hVD facts tag01 quiet [] (fun _ _ => none) [vault]
      (ByteArray.mk (tcData amt dec).toArray) (data_of amt dec) (signers_out vault mint dest)
  have hsz := input_pay c vault mint dest [vault] (ByteArray.mk (tcData amt dec).toArray) hSM hVD hMD
    facts.srcSize facts.mintSize facts.dstSize
  refine ⟨commitIx c (metasOf (paysOut vault mint dest)) [vault] post, ?_⟩
  unfold TokenRan
  refine ⟨quiet, [], (fun _ _ => none), [vault], ByteArray.mk (tcData amt dec).toArray, post, data_of amt dec,
    signers_out vault mint dest, hB, ?_, hE, rfl⟩
  rw [hsz]
  exact run

theorem pays_out_ran_transferred (c c' : Chain) (vault mint dest : Pubkey) (amt : UInt64) (dec : UInt8)
    (hVD : vault ≠ dest)
    (facts : SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty dest) mint vault amt dec)
    (tag01 : (c.acctOrEmpty vault).splDelegateOpt = 0 ∨ (c.acctOrEmpty vault).splDelegateOpt = 1)
    (ran : TokenRan 218 (tcData amt dec) (paysOut vault mint dest) c c') :
    Transferred c c' mint vault dest vault amt := by
  have hSM : vault ≠ mint := keys_differ facts.srcSize facts.mintSize (by decide)
  have hMD : mint ≠ dest := keys_differ facts.mintSize facts.dstSize (by decide)
  obtain ⟨inner, linked, returns, signers, ix, post, hdata, hsigners, _, run, _, rfl⟩ := ran
  obtain ⟨prog, sys, m, stk, fp, cu, x0, x2, x3, x4, x5, x6, x7, x8, x9, x10, st, hload, L, F, hc, hreach, _,
    hpost, calls⟩ := run
  rw [input_pay c vault mint dest signers ix hSM hVD hMD facts.srcSize facts.mintSize facts.dstSize] at L hpost
  obtain ⟨_, prog', o, d, hload', hentry, hreach', hv, h⟩ :=
    pays_out_callee sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c vault mint dest amt dec hVD facts tag01 inner
      linked returns signers ix hdata hsigners L F hc
  have hp : prog' = prog := by
    have e := hload'.symm.trans hload
    first
      | (injection e with e'; exact e')
      | (cases e; rfl)
  subst hp
  obtain ⟨st', ho, _, hd⟩ := viewS_ok hv
  subst ho
  rw [hentry] at hreach
  have e : st' = st := halt_unique hreach' hreach
  rw [e] at hd
  exact (h post (fun i hi => (hpost i hi).trans (by rw [hd])) calls).2

theorem budget_ok_four : (153 : Int) ≤ (Int64.ofNat 200000).toInt := by
  rw [Int64.toInt_ofNat_of_lt (n := 200000) (by omega)]
  first
    | omega
    | decide

theorem pays_in_ran_of (c : Chain) (source mint vault authority : Pubkey) (amt : UInt64) (dec : UInt8)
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
    (hdata : ix.data.toList = tcData amt dec)
    (hsigners : ∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ paysIn source mint vault authority) :
    ∃ post : SvmState,
      MachineRan 153 (padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size)
        (instrStart c (metasOf (paysIn source mint vault authority)) signers ix splTokenProgId inner linked returns)
        post ∧
      AgaveTxBounds c (metasOf (paysIn source mint vault authority)) signers ix ∧
      EndAccepted c (metasOf (paysIn source mint vault authority)) signers splTokenProgId post ∧
      Transferred c (commitIx c (metasOf (paysIn source mint vault authority)) signers post) mint source vault
        authority amt := by
  obtain ⟨hB, prog, o, d, hload, hentry, hreach, hv, h⟩ :=
    pays_in_callee Check.sys0
      (Check.mem0 (region (instrStart c (metasOf (paysIn source mint vault authority)) signers ix splTokenProgId
        inner linked returns) (padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size)))
      (Int64.ofNat 200000) _ 4096 0 0 0 0 0 0 0 0 0 0x200001000 c source mint vault authority amt dec hSV hSA hMA
      hVA facts tag01 sizeA notMs inner linked returns signers ix hdata hsigners (layout0 _) (frame0 _)
      budget_ok_four
  obtain ⟨st, ho, hr0, hd⟩ := view_ok hv
  subst ho
  subst hd
  have hsize : ix.size = 10 := (ix_reads hdata).1
  have hPle : padOf (c.acctOrEmpty authority).data.size ≤ (c.acctOrEmpty authority).data.size + 7 := by
    unfold padOf
    omega
  have run := machineRan_mem0 153 (padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size)
    (instrStart c (metasOf (paysIn source mint vault authority)) signers ix splTokenProgId inner linked returns)
    prog st (by omega)
    (start_no_call c (metasOf (paysIn source mint vault authority)) signers ix inner linked returns) hload hentry
    budget_ok_four hreach hr0
  obtain ⟨hE, hT⟩ := h
    (after (instrStart c (metasOf (paysIn source mint vault authority)) signers ix splTokenProgId inner linked
      returns) st.mem.input.data (padOf (c.acctOrEmpty authority).data.size + 41816 + ix.size))
    (after_agree _ _ _ (by omega))
    (start_no_call c (metasOf (paysIn source mint vault authority)) signers ix inner linked returns)
  exact ⟨_, run, hB, hE, hT⟩

theorem pays_in_ran (c : Chain) (source mint vault authority : Pubkey) (amt : UInt64) (dec : UInt8)
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (tag01 : (c.acctOrEmpty source).splDelegateOpt = 0 ∨ (c.acctOrEmpty source).splDelegateOpt = 1)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty authority).data.size = 355 →
      (c.acctOrEmpty authority).owner ≠ splTokenProgId ∧ (c.acctOrEmpty authority).owner ≠ splToken2022ProgId) :
    ∃ c', TokenRan 153 (tcData amt dec) (paysIn source mint vault authority) c c' := by
  have hSM : source ≠ mint := keys_differ facts.srcSize facts.mintSize (by decide)
  have hMV : mint ≠ vault := keys_differ facts.mintSize facts.dstSize (by decide)
  obtain ⟨post, run, hB, hE, _⟩ :=
    pays_in_ran_of c source mint vault authority amt dec hSV hSA hMA hVA facts tag01 sizeA notMs quiet []
      (fun _ _ => none) [authority] (ByteArray.mk (tcData amt dec).toArray) (data_of amt dec)
      (signers_in source mint vault authority)
  have hsz := input_four c source mint vault authority [authority] (ByteArray.mk (tcData amt dec).toArray) hSM hSV
    hMV hSA hMA hVA facts.srcSize facts.mintSize facts.dstSize sizeA
  refine ⟨commitIx c (metasOf (paysIn source mint vault authority)) [authority] post, ?_⟩
  unfold TokenRan
  refine ⟨quiet, [], (fun _ _ => none), [authority], ByteArray.mk (tcData amt dec).toArray, post, data_of amt dec,
    signers_in source mint vault authority, hB, ?_, hE, rfl⟩
  rw [hsz]
  exact run

theorem pays_in_ran_transferred (c c' : Chain) (source mint vault authority : Pubkey) (amt : UInt64) (dec : UInt8)
    (hSV : source ≠ vault) (hSA : source ≠ authority) (hMA : mint ≠ authority) (hVA : vault ≠ authority)
    (facts : SplTransferFacts (c.acctOrEmpty source) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint authority
      amt dec)
    (tag01 : (c.acctOrEmpty source).splDelegateOpt = 0 ∨ (c.acctOrEmpty source).splDelegateOpt = 1)
    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)
    (notMs : (c.acctOrEmpty authority).data.size = 355 →
      (c.acctOrEmpty authority).owner ≠ splTokenProgId ∧ (c.acctOrEmpty authority).owner ≠ splToken2022ProgId)
    (ran : TokenRan 153 (tcData amt dec) (paysIn source mint vault authority) c c') :
    Transferred c c' mint source vault authority amt := by
  have hSM : source ≠ mint := keys_differ facts.srcSize facts.mintSize (by decide)
  have hMV : mint ≠ vault := keys_differ facts.mintSize facts.dstSize (by decide)
  obtain ⟨inner, linked, returns, signers, ix, post, hdata, hsigners, _, run, _, rfl⟩ := ran
  obtain ⟨prog, sys, m, stk, fp, cu, x0, x2, x3, x4, x5, x6, x7, x8, x9, x10, st, hload, L, F, hc, hreach, _,
    hpost, calls⟩ := run
  rw [input_four c source mint vault authority signers ix hSM hSV hMV hSA hMA hVA facts.srcSize facts.mintSize
    facts.dstSize sizeA] at L hpost
  obtain ⟨_, prog', o, d, hload', hentry, hreach', hv, h⟩ :=
    pays_in_callee sys m cu stk fp x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 c source mint vault authority amt dec hSV hSA hMA
      hVA facts tag01 sizeA notMs inner linked returns signers ix hdata hsigners L F hc
  have hp : prog' = prog := by
    have e := hload'.symm.trans hload
    first
      | (injection e with e'; exact e')
      | (cases e; rfl)
  subst hp
  obtain ⟨st', ho, _, hd⟩ := view_ok hv
  subst ho
  rw [hentry] at hreach
  have e : st' = st := halt_unique hreach' hreach
  rw [e] at hd
  exact (h post (fun i hi => (hpost i hi).trans (by rw [hd])) calls).2

end Bytes.Ran
