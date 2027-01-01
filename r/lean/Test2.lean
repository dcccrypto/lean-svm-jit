import Bytes.TransferCheckedSpec
import Bytes.Check

open LeanSvmJit.Sbpf Bytes

#eval Check.run "cases2.txt" "TransferChecked" TransferChecked.guardB
  (fun m inp => TransferChecked.blk225 m inp 200000 m.stack.data 4096 0 0 0 0 0 0 0 0 0 0x200001000)
  TransferChecked.transferCheckedSpec
