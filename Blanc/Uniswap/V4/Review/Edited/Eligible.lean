import Blanc.Uniswap.V4.Withdrawal

/-!
# EDITED COPY of `Blanc.V4.Lp.Eligible`, without its `placed` field

For the Uniswap v4 restatement (2026-12-05). The withdrawal draft read the position manager's
code at the moment the request is sent (`Lp.Eligible.placed`), as the fallback of its goal row
I1: there was then no account proof for the position manager. There is one now (Plans
`evidence/blanc-uniswap-line-v1/account-proof-20261203/`, block 21,689,089), so the restated
withdrawal headline takes the position manager's code at a block's end
(`PosmPlacedAtBlockEnd`), like the manager's, and that its code is still there at the moment is
proved, not assumed: under the manager's forks a contract's code cannot be removed or replaced
(EIP-6780 removes code only for a contract created in the same transaction; EIP-7702 does not
write over an account that has code).

Only the `placed` field is dropped; every other field is the original's, with its comments.

**To adopt**: drop `placed` from `Lp.Eligible` in `Blanc/Uniswap/V4/Withdrawal.lean` and drop
this file.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4

/-- **Eligibility**: the premises of a withdrawal about the moment `w`, the token `t`, the sender
`a`, the amount `x` and the recipient `r`. -/
structure Eligible (w : World) (t : U256) (a : Address) (x : Nat) (r : Address) : Prop where
  /-- The sender is on the token's holder's side: the token exists, and the sender is its holder,
  the address approved for it, or an operator of the holder. -/
  side : Lp.OnHolderSide w a t
  /-- The token's position holds liquidity. -/
  holds : 0 < Lp.liquidity w t
  /-- The amount is at most the token's liquidity. -/
  part : x ≤ Lp.liquidity w t
  /-- The recipient is neither contract, nor one of the two values the position manager rewrites. -/
  admits : Lp.Admits r
  /-- The pool's hook has no removal-time callback. -/
  quiet : Lp.NoRemovalHook (Lp.poolKey w t)
  /-- If the token has a subscriber, the position manager can call it. -/
  sub : Lp.hasSubscriber w t = true → Lp.SubscriberCallable w t
  /-- Neither currency is one of the two contracts. -/
  cur : ∀ i, Lp.currency w t i ≠ manager ∧ Lp.currency w t i ≠ Posm.addr
  /-- What is owed on each side fits the manager's signed 128-bit amounts. -/
  fits : ∀ i, Lp.owed w t x i < 2 ^ 127

/-- The copy is the original without `placed`. -/
theorem eligible_iff {w : World} {t : U256} {a : Address} {x : Nat} {r : Address} :
    Lp.Eligible w t a x r ↔ w.state.getCode Posm.addr = Posm.code ∧ Eligible w t a x r :=
  ⟨fun h => ⟨h.placed, h.side, h.holds, h.part, h.admits, h.quiet, h.sub, h.cur, h.fits⟩,
    fun ⟨placed, h⟩ => ⟨placed, h.side, h.holds, h.part, h.admits, h.quiet, h.sub, h.cur, h.fits⟩⟩

end Blanc.V4.Headline
