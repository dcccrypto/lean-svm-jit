#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
PIN=8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697
for t in python3 git lake; do
  command -v $t > /dev/null || { echo "$t is not installed (lake comes with elan: https://lean-lang.org/install)"; exit 1; }
done
mkdir -p build

echo "== 1"
if [ "${OFFLINE:-}" = 1 ]; then
  echo "copy used (offline)"
  cp data/token.so build/token.so
elif python3 tool/fetch.py TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA build/token.so "${RPC_URL:-https://api.mainnet-beta.solana.com}"; then
  echo "read"
else
  echo "copy used"
  cp data/token.so build/token.so
fi
GOT=$(python3 -c "import hashlib,sys;print(hashlib.sha256(open('build/token.so','rb').read()).hexdigest())")
if [ "$GOT" != "$PIN" ]; then
  echo "sha256 $GOT is not $PIN, the file this was written for."
  echo "Either the node answered wrongly or the program on chain has changed. Stopping: the proofs are about that file."
  echo "Another node: RPC_URL=... ./run.sh    The stored copy: OFFLINE=1 ./run.sh"
  exit 1
fi

echo "== 2"
python3 tool/lift.py build/token.so Transfer transfer 4291 lean 4307,4319,4333 | { grep -v "^  blk" || true; }
python3 tool/lift.py build/token.so TransferChecked transfer_checked 254 lean 272,295,301,315 | { grep -v "^  blk" || true; }

echo "== 3"
(cd lean && { lake build Bytes > ../build/lake.log 2>&1 || { grep -A30 "error" ../build/lake.log | head -${ERR_LINES:-80}; exit 1; }; } && tail -1 ../build/lake.log)

echo "== 4"
(cd lean && lake env lean Ax.lean && lake env lean Ax2.lean) | tr '\n' ' ' | sed "s/'Bytes\./\n'Bytes./g"; echo

echo "== 5"
python3 tool/make_cases.py build/token.so lean/cases.txt 300
python3 tool/make_cases.py build/token.so lean/cases2.txt 300 checked
(cd lean && lake env lean Test.lean | tail -2)
(cd lean && lake env lean Test2.lean | tail -1 && lake env lean Test3.lean | tail -1)

if [ "${1:-}" != "--no-model" ]; then
  echo "== 6"
  (cd model && { lake build Diff > ../build/model.log 2>&1 || { grep -A30 "error" ../build/model.log | head -${ERR_LINES:-80}; exit 1; }; } && tail -1 ../build/model.log && lake env lean DiffTest.lean && lake env lean DiffTest2.lean)
fi
if [ "${1:-}" != "--no-model" ]; then
  echo "== 7"
  (cd lean && bash ../tool/mutants.sh)
fi
echo "== done"
