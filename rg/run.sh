#!/bin/bash
# run.sh NAME
mkdir -p res; ulimit -c 0; E=$(cat rg/epoch); n=60000; [ $1 = ctl ] && n=3000
for i in 0 1 2 3; do (timeout 1500 ./regfuzz ${E}0${i}000000 $n > res/o$i.txt 2>&1; echo "EXIT $?" >> res/o$i.txt) & done; wait
for f in res/o*.txt; do head -c 200000 $f > t && mv t $f; done
tar czf - res | openssl cms -encrypt -binary -aes256 -outform DER -out res.cms cert.pem
