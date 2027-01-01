#!/bin/bash
# run.sh PART NAME: four processes, MINS minutes each, seeds apart from each other; results are encrypted for us
part=$1; name=$2; . ./plan.sh
mkdir -p res; ulimit -c 0
case $part in 2|3) ARGS="$ARGS --real programs"; CHUNK=2000;; 4) ARGS="--real programs --whole"; CHUNK=300;; esac
if [ $part = 5 ]; then
  ./jd --asm small/cases.list > res/cases.txt 2>&1
  mkdir -p sb sa; cp small/b_* sb; cp small/a_* sa
  T=10,20,30,40,50,60,70,80,90,100,110,120,130,140,150,160
  for s in 50 55; do ./jd --real sb --words $T,7,$s,1000,2000,3000,4000,16,1,0 --show 18,19 >> res/cases.txt 2>&1; done
  timeout 120 ./jd --real sa --whole --n 600 --out res/a.txt --last last-a >/dev/null 2>&1
  timeout 240 ./jd --real programs --each 3 --eng 1 > res/each.txt 2>&1
fi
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
