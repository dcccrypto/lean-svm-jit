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
else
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
