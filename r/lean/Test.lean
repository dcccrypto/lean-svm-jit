import Bytes.TransferSpec
import Bytes.Check

open LeanSvmJit.Sbpf Bytes

#eval Check.run "cases.txt" "Transfer" Transfer.guardB
  (fun m inp => Transfer.blk225 m inp 200000 0 0 0 0 0 0 0 0 0 0x200001000) Transfer.transferSpec
