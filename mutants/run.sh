#!/bin/bash
# run.sh SEED...: for each change that compiles: does the recorded exchange notice it, does the rest of the suite?
cd "$(git rev-parse --show-toplevel)"; T=crates/lean-svm-jit
all=$(cd $T/tests && ls *.rs | sed 's/.rs$//' | grep -vE 'devnet_replay|self_compiled_so|bench_' | sed 's/^/--test /')
suite() { (cd $T && timeout 700 cargo test --release --no-fail-fast --lib $all > /tmp/r 2>&1); grep -E '^test .* FAILED$|^error: test failed|SIG' /tmp/r | sort -u; }
(cd $T && cargo build --release --tests > /tmp/b 2>&1); t=$SECONDS; suite > /tmp/base; echo "BASE fails: $(grep -c FAILED /tmp/base), suite $((SECONDS-t)) s"
(cd $T && cargo test --release --test devnet_replay 2>&1 | grep "^test result")
for s in "$@"; do
  git checkout -q -- $T/src; what=$(python3 mutants/mutate.py $s)
  if ! (cd $T && timeout 600 cargo build --release --tests > /tmp/b 2>&1); then echo "RESULT $s does not compile | $what"; continue; fi
  (cd $T && timeout 120 cargo test --release --test devnet_replay > /tmp/c 2>&1); c=$?
  suite > /tmp/now; n=$(comm -13 /tmp/base /tmp/now | wc -l)
  echo "RESULT $s recording $([ $c = 0 ] && echo blind || echo SEES) suite $([ $n = 0 ] && echo blind || echo SEES) | $what | $(comm -13 /tmp/base /tmp/now | head -2 | tr '\n' ' ' | cut -c1-160)"
done
