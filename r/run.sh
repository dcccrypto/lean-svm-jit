#!/bin/bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
PIN=8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697
for t in python3 git lake; do
  command -v $t > /dev/null || { echo "$t is not installed (lake comes with elan: https://lean-lang.org/install)"; exit 1; }
done
mkdir -p build
rm -f build/reloc.txt build/step5.txt build/diff.txt build/join.txt build/mutants.txt build/axioms-model.txt build/axioms-his.txt
build() { # build DIR TARGET LOG
  (cd "$1" && { lake build "$2" > "../build/$3" 2>&1 || { grep -A${ERR_AFTER:-30} "error" "../build/$3" | head -${ERR_LINES:-80}; exit 1; }; } && tail -1 "../build/$3")
}

echo "== 1"
if [ "${OFFLINE:-}" = 1 ]; then
  echo "copy used (offline)"
  cp data/token.so build/token.so
else
  rc=0
  python3 tool/fetch.py TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA build/token.so "${RPC_URL:-https://api.mainnet-beta.solana.com}" || rc=$?
  if [ $rc = 0 ]; then
    echo "read"
  elif [ $rc = 2 ]; then
    exit 1
  else
    echo "copy used"
    cp data/token.so build/token.so
  fi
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
python3 tool/lift.py build/token.so TransferCheckedSelf transfer_checked_self 3883 lean 5237,5268,6351 \
  b1@0=4,b8@0=4,b8@88=165,b1@10512=255,b8@10592=82,b1@20936=255,b8@21016=165,b1@31440=0,b1@31456=12 | { grep -v "^  blk" || true; }

echo "== 3"
build lean Bytes lake.log

echo "== 4"
(cd lean && lake env lean Ax.lean && lake env lean Ax2.lean) > build/axioms.txt
python3 tool/axioms.py build/axioms.txt Bytes.Transfer.transfer_on_mainnet Bytes.Transfer.blk225_is_transfer \
  Bytes.Transfer.blk225_ok Bytes.TransferChecked.entry_ok Bytes.TransferChecked.blk225_ok Bytes.rd8_write8 \
  Bytes.TransferChecked.transfer_checked_on_mainnet Bytes.TransferChecked.blk225_is_transfer_checked \
  Bytes.TransferCheckedSelf.entry_ok Bytes.TransferCheckedSelf.blk225_ok \
  Bytes.TransferCheckedSelf.transfer_checked_self_on_mainnet Bytes.TransferCheckedSelf.blk225_is_transfer_checked_self

echo "== 5"
python3 tool/make_cases.py build/token.so lean/cases.txt 300
python3 tool/make_cases.py build/token.so lean/cases2.txt 300 checked
python3 tool/make_cases.py build/token.so lean/cases3.txt 300 self
(cd lean && lake env lean Test.lean && lake env lean Test2.lean && lake env lean Test4.lean) | tee build/step5.txt

if [ "${1:-}" != "--no-model" ]; then
  echo "== 6"
  build model Model model.log
  (cd model && lake env lean DiffTest.lean && lake env lean DiffTest2.lean) | tee build/diff.txt
  python3 tool/reasons.py build/diff.txt model/DIFFERENCES.md

  echo "== 7"
  (cd model && lake env lean Ax.lean) > build/axioms2.txt
  python3 tool/axioms.py build/axioms2.txt Bytes.Rule.token_rule_on_mainnet Bytes.Rule.token_rule_on_mainnet_of_invariant \
    Bytes.Rule.token_rule_all_accounts \
    Bytes.Rule.t_f_m Bytes.Rule.token_rule_of_spec Bytes.Rule.t_f_s \
    Bytes.Rule.hyps_of_invariant Bytes.TransferChecked.spec_ends \
    Bytes.RuleSelf.token_rule_all_accounts Bytes.RuleSelf.token_rule_on_mainnet_of_invariant \
    Bytes.RuleSelf.token_rule_of_spec Bytes.RuleSelf.hyps_of_invariant Bytes.TransferCheckedSelf.spec_ends \
    Bytes.Join.pay_out_joins Bytes.Join.serialized_pay Bytes.Join.commit_pay Bytes.Join.pay_specs \
    Bytes.JoinFour.four_accounts_join Bytes.JoinFour.serialized_four Bytes.JoinFour.commit_four Bytes.JoinFour.four_specs \
    Bytes.Field.four_accounts_field Bytes.Field.pay_out_field Bytes.Field.after_agree Bytes.Field.step_of_rule \
    Bytes.Witness.transfer_witness Bytes.Witness.field_witness Bytes.Witness.pay_out_witness \
    Bytes.Join.serialized_pay_both Bytes.Works.pay_out_works Bytes.Works.region_accepts Bytes.Works.paid_of_region \
    Bytes.Witness.pay_out_works_witness \
    Bytes.JoinFour.serialized_four_both Bytes.WorksFour.four_accounts_works Bytes.WorksFour.region_accepts \
    Bytes.WorksFour.paid_of_region Bytes.Witness.four_accounts_works_witness \
    Bytes.Works.transferred_of Bytes.Works.pay_out_transferred Bytes.WorksFour.four_accounts_transferred \
    Bytes.Callee.pays_out_callee Bytes.Callee.accepted_of_region Bytes.Callee.bounds_pay Bytes.Callee.ix_reads \
    Bytes.CalleeFour.pays_in_callee Bytes.CalleeFour.accepted_of_region Bytes.CalleeFour.bounds_four \
    Bytes.CalleeWitness.pays_out_callee_witness Bytes.CalleeWitness.pays_in_callee_witness \
    Bytes.Ran.pays_out_ran Bytes.Ran.pays_out_ran_transferred Bytes.Ran.pays_in_ran Bytes.Ran.pays_in_ran_transferred \
    Bytes.Ran.halt_unique | tee build/axioms-model.txt
  echo "--"
  (cd lean && lake env lean Test3.lean)
  (cd model && lake env lean JoinTest.lean && lake env lean JoinFourTest.lean) | tee build/join.txt

  echo "== 8"
  { (cd lean && bash ../tool/mutants.sh specs) && (cd model && bash ../tool/mutants.sh rule); } | tee build/mutants.txt
fi


if [ "${HIS:-1}" = 1 ] && [ "${1:-}" != "--no-model" ]; then
  echo "== 10"
  build model His his.log
  (cd model && lake env lean AxHis.lean) > build/axioms3.txt
  python3 tool/axioms.py build/axioms3.txt Bytes.CalleeHis.pays_out_callee_his Bytes.CalleeHis.pays_in_callee_his \
    Bytes.CalleeHis.metasOf_is_his Bytes.CalleeHis.instrStart_is_his Bytes.CalleeHis.tcData_is_his \
    Bytes.CalleeHis.transferred_of_shown Bytes.CalleeHis.pays_out_answered Bytes.CalleeHis.pays_in_answered \
    Bytes.CalleeHis.tokenRan_in_his_names Bytes.Returned.written_answers Bytes.Returned.pays_out_returned \
    Bytes.Returned.pays_in_returned Bytes.ReturnedWitness.presents \
    Bytes.ReturnedWitness.pays_out_answered_witness Bytes.ReturnedWitnessIn.presents \
    Bytes.ReturnedWitnessIn.pays_in_answered_witness Bytes.Agrees.answers_of_bytes Bytes.Agrees.shows_amount \
    Bytes.Agrees.resolved_out \
    Bytes.Agrees.ran_untouched Bytes.Agrees.pays_out_agrees Bytes.Agrees.pays_out_after_call \
    Bytes.Agrees.signs_of_same Bytes.Agrees.pays_out_accepts Bytes.Agrees.pays_out_joins \
    Bytes.Agrees.pays_out_is_call Bytes.Agrees.resolved_in Bytes.Agrees.pays_in_agrees \
    Bytes.Agrees.pays_in_after_call Bytes.Agrees.pays_in_accepts Bytes.Agrees.pays_in_joins \
    Bytes.Agrees.pays_in_is_call Bytes.AgreesWitness.pays_out_joins_witness \
    Bytes.AgreesWitness.pays_out_is_call_witness Bytes.AgreesWitnessIn.pays_in_joins_witness \
    Bytes.AgreesWitnessIn.pays_in_is_call_witness | tee build/axioms-his.txt
fi
if [ "${1:-}" != "--no-model" ]; then
  echo "== done"
else
  echo "== done"
fi
