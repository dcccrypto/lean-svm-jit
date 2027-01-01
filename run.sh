#!/bin/bash
# run.sh PART NAME: four processes, MINS minutes each, seeds apart from each other; results are encrypted for us
part=$1; name=$2; . ./plan.sh
mkdir -p res; ulimit -c 0
work() {
  w=$1; from=$(( (EPOCH * 1000 + part * 10 + w) * 1000000000 )); end=$(( $(date +%s) + MINS * 60 ))
  while [ "$(date +%s)" -lt $end ]; do
    timeout 120 ./jd --from $from --n $CHUNK --out res/out-$w.txt --last last-$w --max 12 $ARGS >/dev/null 2>&1; rc=$?
    if [ $rc -ne 0 ]; then s=$(tr -d ' ' < last-$w); echo "CRASH rc $rc seed $s" >> res/out-$w.txt; from=$(( s + 1 )); else from=$(( from + CHUNK )); fi
  done
}
for w in 0 1 2 3; do work $w & done; wait
cat res/out-*.txt | awk '/^TOTAL/{n+=$5} END{print "programs", n}'
tar czf - res | openssl cms -encrypt -binary -aes256 -outform DER -out res.cms cert.pem
