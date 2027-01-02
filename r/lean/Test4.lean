import Bytes.TransferCheckedSelfSpec
import Bytes.Check

open LeanSvmJit.Sbpf Bytes

#eval Check.run "cases3.txt" "T3" TransferCheckedSelf.guardB
  (fun m inp => TransferCheckedSelf.blk225 m inp 200000 m.stack.data 4096 0 0 0 0 0 0 0 0 0 0x200001000)
  TransferCheckedSelf.transferCheckedSelfSpec TransferCheckedSelf.viewS
