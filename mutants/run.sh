#!/bin/bash
# run.sh SEED...: for each change that compiles: does the recorded exchange notice it, does the rest of the suite?
cd "$(git rev-parse --show-toplevel)"; T=crates/lean-svm-jit
for s in "$@"; do
  git checkout -q -- $T/src; what=$(python3 mutants/mutate.py $s)
  if ! (cd $T && cargo build --release --tests > /tmp/b 2>&1); then echo "RESULT $s does not compile | $what"; continue; fi
  (cd $T && timeout 120 cargo test --release --test devnet_replay > /tmp/c 2>&1); c=$?
  all=$(cd $T/tests && ls *.rs | sed 's/.rs$//' | grep -v devnet_replay | sed 's/^/--test /')
  (cd $T && timeout 700 cargo test --release --lib $all > /tmp/r 2>&1); r=$?
  echo "RESULT $s recording $([ $c = 0 ] && echo blind || echo SEES) suite $([ $r = 0 ] && echo blind || echo SEES) | $what | $(grep -m1 -E 'FAILED$|panicked' /tmp/r | cut -c1-110)"
done
