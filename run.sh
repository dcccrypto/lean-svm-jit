#!/bin/bash
# run.sh PART: four processes with seeds apart from each other; results are encrypted for us
mkdir -p res
for w in 0 1 2 3; do ( for k in $(seq 0 23); do timeout 120 ./diffrun $(( (EPOCH * 1000 + $1 * 10 + w) * 1000000000 + k * 10000000 )) 30 > res/o-$w-$k.txt 2>&1 || echo "rc $?" >> res/o-$w-$k.txt; done ) & done; wait
tar czf - res | openssl cms -encrypt -binary -aes256 -outform DER -out res.cms cert.pem
