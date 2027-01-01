#!/bin/bash
# run.sh NAME PART
name=$1; part=$2; mkdir -p res; ulimit -c 0; J=./jd; E=$(cat mt/epoch)
step() { l=$1; shift; echo "== $l: $*" >> res/out.txt; timeout 400 env "$@" >> res/out.txt 2>> res/err.txt; rc=$?; [ $rc -ne 0 ] && echo "EXIT $rc" >> res/out.txt; }
case $part in
  real) for cap in 30000 50000 100000 4194304; do step r$cap CAP=$cap $J --real programs --threads 4 --rounds 600 --n 12 --from ${E}00000000; done;;
  many) for cap in 40000 4194304; do step m$cap CAP=$cap $J --real programs --threads 12 --rounds 400 --n 6 --from ${E}10000000; done;;
  gen) for cap in 14000 20000 4194304; do step g$cap CAP=$cap $J --gen --threads 4 --rounds 40000 --n 8 --from ${E}20000000; done;;
  caches) for a in 200000 600000 16777216; do step c$a X=1 $J --real programs --caches $a --n 6000 --from ${E}30000000; step d$a X=1 $J --caches $a --n 60000 --from ${E}40000000; done;;
  one) for cap in 20000 30000 50000; do step w$cap CAP=$cap $J --real programs --whole --n 20000 --eng 1 --from ${E}50000000 --out res/w$cap.txt --last last; done;;
  long|long2) k=6; [ $part = long2 ] && k=7
    for i in 0 1 2 3; do (timeout 1500 $J --stretch --n 250000 --from $E$k${i}0000000 --out res/l$i.txt --last last$i; echo "long $i EXIT $?" >> res/out.txt) & done; wait;;
  arm) for e in 7 8; do
      (timeout 900 $J --real programs --whole --n 15000 --eng $e --from ${E}80000000 --out res/w$e.txt --last lw$e; echo "whole $e EXIT $?" >> res/out.txt) &
      (timeout 900 $J --stretch --n 150000 --eng $e --from ${E}90000000 --out res/s$e.txt --last ls$e; echo "long $e EXIT $?" >> res/out.txt) & done; wait;;
esac
head -c 20000 res/err.txt > res/e && mv res/e res/err.txt
tar czf - res | openssl cms -encrypt -binary -aes256 -outform DER -out res.cms cert.pem
