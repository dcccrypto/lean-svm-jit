#!/bin/bash
n=0; bad=0
cp Bytes/TransferSpec.lean M.lean
if lake env lean M.lean > M.out 2>&1; then echo "M0: unchanged copy accepted"; else echo "M0: unchanged copy REJECTED"; head -5 M.out | cut -c1-300; exit 1; fi
while IFS= read -r m; do
  n=$((n+1))
  sed "$m" Bytes/TransferSpec.lean > M.lean
  if cmp -s M.lean Bytes/TransferSpec.lean; then echo "M$n: no change made"; bad=1; continue; fi
  if lake env lean M.lean > M.out 2>&1; then echo "M$n: ACCEPTED"; bad=1; else echo "M$n: rejected ($(grep -c error M.out) errors)"; fi
done <<'LIST'
s/else if rd .b1 inp 204 = 2 then .err 0 17/else if rd .b1 inp 204 = 2 then .err 0 16/
s/let d2 := writeBytesLE d1 10664 .b8 (rd .b8 d1 10664 + amount inp)/let d2 := writeBytesLE d1 10664 .b8 (rd .b8 d1 10664 + amount inp + 1)/
s/else if rd .b1 inp 21104 = 0 then k else .err 7 0/else if rd .b1 inp 21104 = 1 then k else .err 7 0/
s/if key inp 128 ≠ key inp 21024 then .err 0 4 else withAuthority inp (finish inp inp)/if key inp 128 ≠ key inp 21032 then .err 0 4 else withAuthority inp (finish inp inp)/
LIST
exit $bad
