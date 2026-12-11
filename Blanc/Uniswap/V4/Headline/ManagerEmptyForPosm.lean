import Blanc.Uniswap.V4.Headline.Withdrawal

/-!
# The state premise of a minting: the manager holds nothing under the position manager

User decision of 2026-12-11 (goal `blanc-uniswap-line-v1`): the additions headline may take a state
premise read at the end of block `posmFreshAt`, the block that creates the position manager. This
file states it, in the style of `FreshAtBlockEnd` and `PosmFreshAtBlockEnd`. It is not yet a premise
of `v4_adds_as_asked_headline`; that edit is reviewed separately.

Why a premise is needed at all: in Jaune's model the manager's lock is global and a creation's code
runs as the address it creates, so a creation code other than the position manager's could add
liquidity under its address inside another account's unlock and then install the position
manager's code. Nothing read of the position manager's own account rules that out.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4

/-- **At the end of block `posmFreshAt` the manager holds no liquidity under the position
manager's address**: in the world at that block's end, every position whose owner in the manager's
books is the position manager (any pool key, any range, any salt) has liquidity zero.

How it is settled: read, by an account proof of the manager at that block's end. On mainnet the
manager's whole storage at the end of block 21,689,089 is two words, its owner and one pool's
`slot0` (Plans `evidence/blanc-uniswap-line-v1/mint-base-20261211/`), so no position holds
liquidity there. -/
def ManagerEmptyForPosmAt (hist : History) (posmFreshAt : Nat) : Prop :=
  ∃ inHist : posmFreshAt < hist.runs.length,
    ∀ (key : PoolKey) (lo hi : TickIndex) (salt : U256),
      positionLiquidity (stateWorld hist.runs[posmFreshAt].post.state) ⟨key, Posm.addr, lo, hi, salt⟩ = 0

end Blanc.V4.Headline
