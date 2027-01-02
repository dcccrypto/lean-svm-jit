#!/bin/bash
bad=0
run() {
  f=$1; n=0
  cp "$f" M.lean
  if lake env lean M.lean > M.out 2>&1; then echo "$f M0: unchanged copy accepted"; else echo "$f M0: unchanged copy REJECTED"; head -5 M.out | cut -c1-300; bad=1; return; fi
  while IFS= read -r m; do
    n=$((n+1))
    sed "$m" "$f" > M.lean
    if cmp -s M.lean "$f"; then echo "$f M$n: no change made"; bad=1; continue; fi
    if lake env lean M.lean > M.out 2>&1; then echo "$f M$n: ACCEPTED"; bad=1; else echo "$f M$n: rejected ($(grep -c error M.out) errors)"; fi
  done
}
if [ "${1:-specs}" = specs ]; then
run Bytes/TransferSpec.lean <<'LIST'
s/else if rd .b1 inp 204 = 2 then .err 0 17/else if rd .b1 inp 204 = 2 then .err 0 16/
s/let d2 := writeBytesLE d1 10664 .b8 (rd .b8 d1 10664 + amount inp)/let d2 := writeBytesLE d1 10664 .b8 (rd .b8 d1 10664 + amount inp + 1)/
s/else if rd .b1 inp 21104 = 0 then k else .err 7 0/else if rd .b1 inp 21104 = 1 then k else .err 7 0/
s/if key inp 128 ≠ key inp 21024 then .err 0 4 else withAuthority inp (finish inp inp)/if key inp 128 ≠ key inp 21032 then .err 0 4 else withAuthority inp (finish inp inp)/
LIST
run Bytes/TransferCheckedSpec.lean <<'LIST'
s/else if decimals inp ≠ rd .b1 inp 10644 then .err 0 18/else if decimals inp ≠ rd .b1 inp 10644 then .err 0 3/
s/let d2 := writeBytesLE d1 21088 .b8 (rd .b8 d1 21088 + amount inp)/let d2 := writeBytesLE d1 21088 .b8 (rd .b8 d1 21088 + amount inp + 1)/
s/else if key inp 10520 ≠ key inp 96 then .err 0 3/else if key inp 10528 ≠ key inp 96 then .err 0 3/
s/def decimals (inp : ByteArray) : UInt64 := rd .b1 inp ((pad inp).toNat + 41793)/def decimals (inp : ByteArray) : UInt64 := rd .b1 inp ((pad inp).toNat + 41794)/
s/if rd .b8 inp 217 < amount inp then .err 0 1 else finish inp (delegateUsed inp)/if rd .b8 inp 217 < amount inp then .err 0 1 else finish inp inp/
LIST
run Bytes/TransferCheckedSelfSpec.lean <<'LIST'
s/else if decimals inp ≠ rd .b1 inp 10644 then .err 0 18/else if decimals inp ≠ rd .b1 inp 10644 then .err 0 3/
s/def amount (inp : ByteArray) : UInt64 := rd .b8 inp 31457/def amount (inp : ByteArray) : UInt64 := rd .b8 inp 31458/
s/def signed (inp : ByteArray) (k : Res) : Res := if rd .b1 inp 9 = 0 then .err 7 0 else k/def signed (inp : ByteArray) (k : Res) : Res := if rd .b1 inp 10 = 0 then .err 7 0 else k/
s/if key inp 128 ≠ key inp 16 then .err 0 4 else signed inp (finish (amount inp) inp inp)/if key inp 128 ≠ key inp 16 then .err 0 4 else finish (amount inp) inp inp/
s/if rd .b8 inp 31448 + 0xffffffffffffffff < 9 then .err 0 12/if rd .b8 inp 31448 + 0xffffffffffffffff < 8 then .err 0 12/
s/def delegatePath (inp : ByteArray) : Res := signed inp (delegateSpend (amount inp) inp)/def delegatePath (inp : ByteArray) : Res := signed inp (finish (amount inp) inp inp)/
s/else if rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 16 then delegatePath inp/else if rd .b1 inp 168 = 1 ∧ key inp 172 = key inp 128 then delegatePath inp/
LIST
else
run Join.lean <<'LIST'
s/  \[⟨kS, true⟩, ⟨kM, wM⟩, ⟨kD, true⟩, ⟨kS, wA⟩\]/  [⟨kS, true⟩, ⟨kM, wM⟩, ⟨kD, false⟩, ⟨kS, wA⟩]/
s/(hSM : kS ≠ kM) (hSD : kS ≠ kD) (hMD : kM ≠ kD)/(hSM : kS ≠ kM) (hSD : kS = kS) (hMD : kM ≠ kD)/
s/(tag : byteArrayRead ix 0 = 12)/(tag : byteArrayRead ix 0 = 3)/
s/  covered : byteArrayRead aS.data 109 = 1 → aS.splAmount.toNat ≤ aS.lamports.toNat/  covered : byteArrayRead aS.data 109 = 1 → True/
s/(∃ d, viewS o = .ok 0 d ∧ ∀ sPost : SvmState,/(∃ d, viewS o = .ok 1 d ∧ ∀ sPost : SvmState,/
s/          (∀ i, i < 31488 + ix.size → sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →/          True →/
s/      if k == kD then some (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD)/      if k == kD then some (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20944) eD)/
s/(F : Frame m stk x10 fp) (hc : (218 : Int) ≤ cu.toInt)/(F : Frame m stk x10 fp) (hc : (217 : Int) ≤ cu.toInt)/
s/    (sizeD : (c.acctOrEmpty kD).data.size = 165)$/    (sizeD : 165 ≤ (c.acctOrEmpty kD).data.size)/
s/  mint : Slot inp 10512 (c.acctOrEmpty kM)/  mint : Slot inp 10512 (c.acctOrEmpty kD)/
LIST
run JoinFour.lean <<'LIST'
s/^  \[⟨kS, true⟩, ⟨kM, wM⟩, ⟨kD, true⟩, ⟨kA, wA⟩\]$/  [⟨kS, true⟩, ⟨kM, wM⟩, ⟨kD, false⟩, ⟨kA, wA⟩]/
s/(hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD ≠ kA)/(hSA : kS ≠ kA) (hMA : kM ≠ kA) (hDA : kD = kD)/
s/(ix10 : 10 ≤ ix.size)/(ix10 : 9 ≤ ix.size)/
s/(sizeA : (c.acctOrEmpty kA).data.size ≤ 10485760)/(sizeA : True)/
s/(∃ d, view o = .ok 0 d ∧ ∀ sPost : SvmState,/(∃ d, view o = .ok 1 d ∧ ∀ sPost : SvmState,/
s/            sPost.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →/            True) →/
s/else if k == kD then some (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20936) eD)/else if k == kD then some (readChainAcctFromSlot sPost kD (ACC_MEM_LO + UInt64.ofNat 20944) eD)/
s/(F : Frame m stk x10 fp) (hc : (153 : Int) ≤ cu.toInt)/(F : Frame m stk x10 fp) (hc : (152 : Int) ≤ cu.toInt)/
s/  signed : rd .b1 inp 31441 ≠ 0 → pk inp 31448 ∈ signers/  signed : rd .b1 inp 31441 ≠ 0 → pk inp 16 ∈ signers/
s/  auth : Slot inp 31440 (c.acctOrEmpty kA)/  auth : Slot inp 31440 (c.acctOrEmpty kS)/
s/if wA && k == kA then some (readChainAcctFromSlot sPost kA (ACC_MEM_LO + UInt64.ofNat 31440) eA)/if wA \&\& k == kA then some (readChainAcctFromSlot sPost kA (ACC_MEM_LO + UInt64.ofNat 31448) eA)/
LIST
run Field.lean <<'LIST'
s/(hc : (153 : Int) ≤ cu.toInt) :/(hc : (152 : Int) ≤ cu.toInt) :/
s/ExternalSignersValid isOffCurve isProgPda allowedSigners signers ∧/ExternalSignersValid isOffCurve isProgPda allowedSigners (kS :: signers) ∧/
s/then d.get! (a.toNat - ACC_MEM_LO.toNat)$/then d.get! (a.toNat - ACC_MEM_LO.toNat + 1)/
s/(hIn : ix ∈ msg.instructions)/(hIn : True)/
LIST
run Witness.lean <<'LIST'
s/view o = .ok 0 d ∧ rd .b8 d 160 = 750 ∧ rd .b8 d 21088 = 255 ∧/view o = .ok 0 d ∧ rd .b8 d 160 = 750 ∧ rd .b8 d 21088 = 256 ∧/
s/^def ixData : ByteArray := ByteArray.mk #\[12, 250, 0, 0, 0, 0, 0, 0, 0, 6\]/def ixData : ByteArray := ByteArray.mk #[12, 250, 0, 0, 0, 0, 0, 0, 0, 5]/
s/  if i == 0 then 12 else if i == 32 then 11 else if i == 64 then 232/  if i == 0 then 12 else if i == 32 then 14 else if i == 64 then 232/
s/^  { numRequiredSignatures := 2, numReadonlySigned := 0,/  { numRequiredSignatures := 1, numReadonlySigned := 0,/
s/^      kMint kSrc 250 6 :=$/      kMint kSrc 251 6 :=/
LIST
run Works.lean <<'LIST'
s/^    (hsig : kS ∈ signers)$/    (hsig : True)/
s/^    (tag01 : (c.acctOrEmpty kS).splDelegateOpt = 0 ∨ (c.acctOrEmpty kS).splDelegateOpt = 1)$/    (tag01 : True)/
s/(ixDec : byteArrayRead ix 9 = dec) :$/(ixDec : True) :/
s/^      viewS o = .ok 0 d ∧$/      viewS o = .ok 1 d ∧/
s/  debit : (c'.acctOrEmpty kS).splAmount.toNat + amt.toNat = (c.acctOrEmpty kS).splAmount.toNat/  debit : (c'.acctOrEmpty kS).splAmount.toNat = (c.acctOrEmpty kS).splAmount.toNat/
s/^    (credit : (c.acctOrEmpty kD).splAmount.toNat + amt.toNat < 2 ^ 64)$/    (credit : True)/
s/(c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kS amt dec)/(c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kD amt dec)/
s/  others : ∀ k, k ≠ kS → k ≠ kM → k ≠ kD → c'.accts k = c.accts k/  others : ∀ k, k ≠ kM → k ≠ kD → c'.accts k = c.accts k/
s/^        Transferred c (commitIx c (payMetas kS kM kD wM wA) signers sPost) kM kS kD kS amt := by$/        Transferred c (commitIx c (payMetas kS kM kD wM wA) signers sPost) kM kS kD kD amt := by/
s/^    (hlo : lo ≤ 64) (hhi : 72 ≤ hi) : OnlyBytes lo hi a a' := by$/    (hlo : lo ≤ 64) (hhi : 71 ≤ hi) : OnlyBytes lo hi a a' := by/
LIST
run WorksFour.lean <<'LIST'
s/^    (hsig : kA ∈ signers)$/    (hsig : True)/
s/^    (notMs : (c.acctOrEmpty kA).data.size = 355 →$/    (notMs : (c.acctOrEmpty kA).data.size = 356 →/
s/^      view o = .ok 0 d ∧$/      view o = .ok 1 d ∧/
s/(c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kA amt dec)/(c.acctOrEmpty kM) (c.acctOrEmpty kD) kM kS amt dec)/
s/  others : ∀ k, k ≠ kS → k ≠ kM → k ≠ kD → k ≠ kA → c'.accts k = c.accts k/  others : ∀ k, k ≠ kS → k ≠ kM → k ≠ kD → c'.accts k = c.accts k/
s/^        Transferred c (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost) kM kS kD kA amt := by$/        Transferred c (commitIx c (fourMetas kS kM kD kA wM wA) signers sPost) kM kD kS kA amt := by/
LIST
run Callee.lean <<'LIST'
s/^    (hsigners : ∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ paysOut vault mint dest)$/    (hsigners : True)/
s/^        post.cpiCalls = \[\] →$/        True →/
s/signers post) mint vault dest vault amt := by$/signers post) mint dest vault vault amt := by/
s/^  \[(vault, true, false), (mint, false, false), (dest, true, false), (vault, false, true)\]$/  [(vault, true, false), (mint, false, false), (dest, true, false), (vault, false, false)]/
s/^  12 :: (LeanSVM.Verify.u64ToLeBytes amt ++ \[dec\])$/  3 :: (LeanSVM.Verify.u64ToLeBytes amt ++ [dec])/
s/(F : Frame m stk x10 fp) (hc : (218 : Int) ≤ cu.toInt) :$/(F : Frame m stk x10 fp) (hc : (217 : Int) ≤ cu.toInt) :/
s/^    (hVD : vault ≠ dest)$/    (hVD : True)/
s/^    (hs : a'.data.size = a.data.size) :$/    (hs : True) :/
s/^      viewS o = .ok 0 d ∧$/      viewS o = .ok 1 d ∧/
s/^        (∀ i, i < 31488 + ix.size → post.mem (ACC_MEM_LO + UInt64.ofNat i) = d.get! i) →$/        True →/
LIST
run CalleeFour.lean <<'LIST'
s/^    (hsigners : ∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ paysIn source mint vault authority)$/    (hsigners : True)/
s/^        post.cpiCalls = \[\] →$/        True →/
s/signers post) mint source vault$/signers post) mint vault source/
s/^  \[(source, true, false), (mint, false, false), (vault, true, false), (authority, false, true)\]$/  [(source, true, false), (mint, false, false), (vault, true, false), (authority, false, false)]/
s/(F : Frame m stk x10 fp) (hc : (153 : Int) ≤ cu.toInt) :$/(F : Frame m stk x10 fp) (hc : (152 : Int) ≤ cu.toInt) :/
s/ (hVA : vault ≠ authority)$/ (hVA : True)/
s/^    (sizeA : (c.acctOrEmpty authority).data.size ≤ 10485760)$/    (sizeA : True)/
s/^    (notMs : (c.acctOrEmpty authority).data.size = 355 →$/    (notMs : (c.acctOrEmpty authority).data.size = 356 →/
LIST
run CalleeWitness.lean <<'LIST'
s/^theorem flags_out (k : Pubkey) : k ∈ \[kSrc\] ↔/theorem flags_out (k : Pubkey) : k ∈ [kDst] ↔/
s/^theorem flags_in (k : Pubkey) : k ∈ \[kPayer\] ↔/theorem flags_in (k : Pubkey) : k ∈ [kSrc] ↔/
s/ \[kSrc\] post) kMint kSrc kDst kSrc$/ [kSrc] post) kMint kDst kSrc kSrc/
s/^          250 := by$/          251 := by/
s/^          kPayer 250 := by$/          kSrc 250 := by/
LIST
run Ran.lean <<'LIST'
s/^    post.cpiCalls = \[\]$/    True/
s/^    st.getReg 0 = 0 ∧$/    st.getReg 0 = 1 ∧/
s/^    (ran : TokenRan 218 (tcData amt dec) (paysOut vault mint dest) c c') :$/    (ran : TokenRan 217 (tcData amt dec) (paysOut vault mint dest) c c') :/
s/^    Transferred c c' mint vault dest vault amt := by$/    Transferred c c' mint dest vault vault amt := by/
s/^    Transferred c c' mint source vault authority amt := by$/    Transferred c c' mint vault source authority amt := by/
s/^    (∀ k, k ∈ signers ↔ ∃ w, (k, w, true) ∈ accounts) ∧$/    True ∧/
s/^    ∃ c', TokenRan 218 (tcData amt dec) (paysOut vault mint dest) c c' := by$/    ∃ c', TokenRan 218 (tcData amt dec) (paysOut dest mint vault) c c' := by/
LIST
run RuleSelf.lean <<'LIST'
s/(∃ d, viewS o = .ok 0 d ∧/(∃ d, viewS o = .ok 1 d ∧/
s/    (signed : rd .b1 inp 9 ≠ 0 → pk inp 16 ∈ signers)/    (signed : rd .b1 inp 9 ≠ 0 → pk inp 128 ∈ signers)/
s/          (∀ k, k ≠ kS → k ≠ kD → ch'.accts k = ch.accts k) →/          True →/
s/    (nat : aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → a = 0)/    (nat : aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → a = a)/
s/(hc : (218 : Int) ≤ c.toInt)/(hc : (217 : Int) ≤ c.toInt)/
LIST
run Rule.lean <<'LIST'
s/(∃ d, view o = .ok 0 d ∧/(∃ d, view o = .ok 1 d ∧/
s/(noWrap : (rd .b8 inp 21088).toNat + (amount inp).toNat < 2 ^ 64)/(noWrap : (rd .b8 inp 21088).toNat + (amount inp).toNat < 2 ^ 65)/
s/(lamNoWrap : rd .b1 inp 205 = 1 → (rd .b8 inp 21008).toNat + (amount inp).toNat < 2 ^ 64)/(lamNoWrap : rd .b1 inp 205 = 1 → (rd .b8 inp 21008).toNat + (amount inp).toNat < 2 ^ 65)/
s/(nat : aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → amount inp = 0)/(nat : aD.splIsNative ≠ 0 → rd .b1 inp 205 ≠ 1 → amount inp = amount inp)/
s/(wrap : 2 ^ 64 ≤ (rd .b8 inp 21088).toNat + (amount inp).toNat)/(wrap : 2 ^ 63 ≤ (rd .b8 inp 21088).toNat + (amount inp).toNat)/
s/  owner : ¬ Authorizes look signers a.splOwner/  owner : True/
s/  covered : rd .b1 inp 205 = 1 → (rd .b8 inp 160).toNat ≤ (rd .b8 inp 80).toNat/  covered : True/
s/          (∀ k, k ≠ kS → k ≠ kD → ch'.accts k = ch.accts k) →/          True →/
LIST
fi
exit $bad
