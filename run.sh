#!/bin/bash
# run.sh TREE WHAT: TREE is a pull request number, "base" or "all". Everything printed goes into res/, encrypted for us.
set -u; top=$PWD; tree=$1; what=$2; mkdir -p res
git clone -q https://github.com/aeyakovenko/lean-svm-jit repo && cd repo || exit 1
git config user.name lane; git config user.email lane@localhost
git checkout -q --detach 3fadd19c66da1c635b949f6ded6639f69e94f50d || exit 1
heads="69:82c1f6a8c67e978af143c9b94166c63c291b45eb 70:9e71ae6d798c09224929a4def119fc0974917dd6 73:fe0a1b856586bfaa8db426f665ed75afb112728a 74:c9251d8548f18c544c61272d8bbfb43736221600"
for h in $heads; do
  n=${h%:*}; sha=${h#*:}
  [ "$tree" = all ] || [ "$tree" = "$n" ] || continue
  git fetch -q origin "pull/$n/head" || exit 1
  if [ "$tree" = all ]; then git merge -q --no-edit "$sha" || exit 1; else git checkout -q --detach "$sha" || exit 1; fi
done
git log --oneline -6 > $top/res/tree.txt
c=crates/lean-svm-jit
git apply --include=$c/Cargo.lock $top/files/litesvm.patch || exit 1
sed -i 's/^litesvm = "0.18.2"$/litesvm = "=0.18.5"/' $c/Cargo.toml; grep -q '^litesvm = "=0.18.5"' $c/Cargo.toml || exit 1
[ "$tree" = base ] || { cp -r $top/files/tests/. $c/tests/; }
cd $c
case $what in
  suite) timeout 50m cargo test --release --no-fail-fast -- --nocapture > $top/res/suite.txt 2>&1; echo "rc $?" >> $top/res/suite.txt ;;
  head)
    case $tree in
      69) t="--test ours_lazy_loop_exit --test extra_lazy" ;;
      70) t="--test ours_v0_frames --test extra_frames" ;;
      73) t="--test ours_curve_points --test extra_points --test curve_points" ;;
      74) t="--test ours_many_instructions --test reentrancy" ;;
    esac
    # only the files of this pull request are built
    SECONDS_LAZY=600 SECONDS_RANDOM=300 SEED=9000000 timeout 50m cargo test --release --no-fail-fast $t -- --nocapture > $top/res/head.txt 2>&1; echo "rc $?" >> $top/res/head.txt ;;
  fuzz)
    mkdir -p examples; cp $top/files/examples/* examples/
    timeout 20m cargo build --release --example diffrun --example bnfuzz > $top/res/build.txt 2>&1 || exit 0
    b=target/release/examples
    for w in 1 2 3; do ( for k in $(seq 0 29); do timeout 150 $b/diffrun $(( 8000000000000 + w * 1000000000 + k * 10000000 )) 40 > $top/res/rt-$w-$k.txt 2>&1 || echo "rc $?" >> $top/res/rt-$w-$k.txt; done ) & done
    $b/bnfuzz 99001 1100 > $top/res/bn.txt 2>&1; echo "rc $?" >> $top/res/bn.txt
    wait ;;
esac
cd $top; exit 0
