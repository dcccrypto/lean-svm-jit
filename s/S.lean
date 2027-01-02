import Percolator.Core.Audit.WithdrawCollateral

set_option autoImplicit false

namespace S
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core
open Percolator.Core.Audit.Positions
open Percolator.Core.Impl
open Percolator.Core.Audit.Withdraw

structure Says (d : Call) (n : UInt64) : Prop where
  pays : d.pfl.after.capital = d.pfl.before.capital - n
  arrives : FundedTransfer d.vault.old d.dest.old n →
    Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key n
  only : d.OnlyChanges [d.pfl.key, d.dest.key, d.vault.key]

theorem says (P : Promises) (d : Call) (n : UInt64)
    (word : byteArrayReadU64 d.ix 1 = n) (notAll : n ≠ Percolator.Core.Impl.Withdraw.ALL) (h : d.ok) :
    Says d n := by
  obtain ⟨_, _, _, pays, arrives, only, _, _⟩ := P
  have e : d.amount =
      (if d.word = Percolator.Core.Impl.Withdraw.ALL then d.pfl.before.capital else d.word) := rfl
  have w : d.word = n := word
  have ha : d.amount = n := by
    rw [e, w]
    exact if_neg notAll
  subst ha
  exact ⟨by first
            | (rw [(pays d h).1]; done)
            | exact congrArg (fun r => r.capital) (pays d h).1
            | simp [(pays d h).1],
         arrives d h, (only d h).1⟩

end S
