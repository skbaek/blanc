import Blanc.Composition.Uniswap.V4.Proof.WithdrawalBooksZero
import Blanc.Uniswap.V4.Proof.SolvencyInProgressCall

/-!
# The walk's accounting conditions, at a locked world the invariant covers

The solvency proofs carry `Headline.CoveredAt` to every world a call starts in (the lock facts, a
ghost the stored pools refine, a balance that covers the book). At such a world that is locked,
this module states the walk's accounting conditions of a withdrawal from that alone:
`Lp.owed_lt_of_covered` for the `2^127` bound on what the token is owed,
`Lp.negativeModifyCore_of_covered` for a removal and `Lp.zeroModifyBooks_of_covered` for a
zero-amount removal.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager.GasModify
open Blanc.Lift.UniswapV4.PositionManager.GasCallback

/-- **What the token is owed is below `2^127` on both sides at a locked world the invariant
covers** in the pool's two currencies, with nothing left unposted, balances below `2^127`, and
positions that list the token's. -/
theorem Lp.owed_lt_of_covered {W : World} {t : U256} {x : Nat} {S : Fin 2 → List Bytes}
    {U : Fin 2 → Int} {K balance : Fin 2 → Nat} {holders : Finset Address}
    {positions : Finset Pos}
    (covered : ∀ i : Fin 2,
      Headline.CoveredAt (S i) (Lp.currency W t i) (U i) (K i) W (balance i))
    (unposted : ∀ i : Fin 2, 0 ≤ U i) (locked : Locked W)
    (listed : ∀ i : Fin 2, ∀ pre ∈ listedPre (Lp.currency W t i) holders positions, pre ∈ S i)
    (limit : ∀ i : Fin 2, balance i < 2 ^ 127)
    (member : Lp.position W t ∈ positions)
    (distinct : (Lp.poolKey W t).currency0 ≠ (Lp.poolKey W t).currency1)
    (part : x ≤ Lp.liquidity W t) : ∀ i : Fin 2, Lp.owed W t x i < 2 ^ 127 :=
  Lp.owed_lt_of_solvent
    (fun i => (covered i).solvent_of_locked (unposted i) locked (listed i)) limit member distinct
    part

/-- The fees owed to the token are at most what it is owed for any amount. -/
theorem Lp.feesOwed_le_owed (W : World) (t : U256) (x : Nat) (i : Fin 2) :
    Lp.feesOwed W t i ≤ Lp.owed W t x i := by
  unfold Lp.owed
  exact Nat.le_add_left _ _

/-- **The walk's accounting conditions for a removal, at a locked world the invariant covers.**
As `Lp.negativeModifyCore_of_books`, with the lock facts and the ghost those of
`Headline.CoveredAt`. -/
theorem Lp.negativeModifyCore_of_covered
    {S : List Bytes} {c : Address} {U : Int} {K balance : Nat} {W : World} {a : Address}
    {t : U256} {x min0 min1 : Nat} {recipient : Address} {site : Frame.Running} {access : Nat}
    (hx : 0 < x) (part : x ≤ Lp.liquidity W t)
    (covered : Headline.CoveredAt S c U K W balance) (locked : Locked W)
    (listed : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S)
    (fits : ∀ i : Fin 2, Lp.owed W t x i < 2 ^ 127)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (apart : Lp.WordsApart W t)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    Lp.NegativeModifyCore W a t x min0 min1 site access fun _ _ _ _ => True := by
  obtain ⟨facts, G, related, -⟩ := covered
  exact Lp.negativeModifyCore_of_books
      (by decide +kernel : Posm.addr ≠ manager) hx part related listed fits facts locked preApart tracked0
    tracked1 apart sitePacket

/-- **The walk's book conditions for a zero-amount removal, at a locked world the invariant
covers.** As `Lp.zeroModifyBooks_of_books`, with the lock facts and the ghost those of
`Headline.CoveredAt`. -/
theorem Lp.zeroModifyBooks_of_covered
    {S : List Bytes} {c : Address} {U : Int} {K balance : Nat} {W : World} {a : Address}
    {t : U256} {recipient : Address} {site : Frame.Running} {access : Nat}
    (holds : 0 < Lp.liquidity W t)
    (covered : Headline.CoveredAt S c U K W balance) (locked : Locked W)
    (listed : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S)
    (fits : ∀ i : Fin 2, Lp.feesOwed W t i < 2 ^ 127)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.vals W a t 0) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t 0 →
    child.checkpoint.world = Lp.callbackWorld W a →
    Lp.ZeroModifyBooks W a t site access := by
  obtain ⟨facts, G, related, -⟩ := covered
  exact Lp.zeroModifyBooks_of_books
      (by decide +kernel : Posm.addr ≠ manager) holds related listed fits facts locked preApart tracked0
    tracked1 sitePacket

end Blanc.V4
