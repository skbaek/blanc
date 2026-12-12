import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinPayments
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTakeFigure
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallBooks

/-!
# What a withdrawal call's removal site owes the takes, and the tariff of its ether send

`Lp.removalPaymentSiteKept_of_execution` gives the `payments` premise of the transaction's join.
`Lp.removalPaymentSiteAt_of_books` gives the `payments` premise of the call's join
(`withdrawal_join_of_call_frame`): at the removal site of the actual callback of the frame the call
ran, the site's facts from the books (`Lp.removalPaymentSite_of_books`, with what the frame tried
being what the call tried and the call's seeds listing what the manager hashed in it,
`Lp.callSeeds_hashed`), and the first take's ether send charged at most the tariff read where the
call starts (`Lp.etherTariffIn`, by `Lp.pairTariffs_of_landing` with the call's starting world as
`landing`): every account but the manager's is where the removal returns as where the call
started, and the owner, when the recipient, is warm at the site, being warm where the call started.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof
open PositionManager.GasCallback
open PoolManager.GasModify (cw)

/-- **The call's seeds list what the manager hashed in what the call tried.** -/
theorem Lp.callSeeds_hashed {hist : History} (landing : BlockInProgress hist) (c : CallTried)
    (w : World) (t : U256) :
    ∀ pre ∈ hashedBy manager [c.made.attempt], pre ∈ Lp.callSeeds landing c w t := by
  intro pre member
  obtain ⟨item, seen, hashedIt⟩ := List.mem_filterMap.mp member
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨item, ?_, hashedIt⟩))
  unfold callHashed
  exact CallView.mem_everywhere_append.mpr (.inr seen)

/-- **What each actual removal site of a call's frame owes the two takes, with the first take's
send charged at most the tariff read where the call starts**: the `payments` premise of
`withdrawal_join_of_call_frame`, for a frame run `run` from the call's first instruction in state
`s` with the entry facts, whose run tried what the call tried (`inside`). The site's facts are
`Lp.removalPaymentSite_of_books`; the tariff is `Lp.pairTariffs_of_landing` at `s.world`, the
recipient being neither the manager (`writer`) nor, unless warm where the call starts (`hot`),
the owner. -/
theorem Lp.removalPaymentSiteAt_of_books {root : CallMade} {ctx : CallContext} {s : Frame.State}
    {e : Except Fault Frame.Exit} {run : Frame.Run ⟨0, ctx, s⟩ (.exit e)}
    {held : Holding} {ask : Ask} {t : U256} {x min0 min1 g0 g1 : Nat} {rword c0 : Address}
    {B0 B : RuleBook} {S : List Bytes} {Gh : Proof.Ghost} {M : Nat}
    (facts : FrameEntryFacts ⟨_, e, run⟩) (inside : root.inside = tried run)
    (hashed : ∀ pre ∈ hashedBy manager [root.attempt], pre ∈ S)
    (hfork : ctx.block.fork ∈ managerForks)
    (hmgr : s.world.state.getCode manager = managerCode)
    (hposm : s.world.state.getCode Posm.addr = Posm.code)
    (quiet : Lp.NoRemovalHook (Lp.poolKey s.world t)) (holds : 0 < Lp.liquidity s.world t)
    (hpart : x ≤ Lp.liquidity s.world t)
    (minima : min0 ≤ Lp.principal s.world t x 0 ∧ min1 ≤ Lp.principal s.world t x 1)
    (within : Lp.ModifyWithin s.world ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey s.world t).currency0
      (Lp.etherTariffIn s.world held ask) g0 g1) ≤ s.machine.gasLeft)
    (related : Proof.RelOn S s.world Gh)
    (positionListed : ∀ pre ∈ (Lp.position s.world t).readPre, pre ∈ S)
    (owedFits : ∀ i : Fin 2, Lp.owed s.world t x i < 2 ^ 127)
    (lockFacts : LockFactsOn S s.world) (hlocked : Locked s.world)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey s.world t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey s.world t).currency1 ∈ S)
    (apart : Lp.WordsApart s.world t)
    (paid : Lp.RecipientResolves (· = ctx.caller) rword ask.recipient)
    (currency0 : Lp.currency s.world t 0 = c0) (currency1 : Lp.currency s.world t 1 = B.token.addr)
    (book0 : c0 ≠ 0 → B0.token.addr = c0)
    (seedsApart : Proof.PreApart (S ++ [deltaPre Posm.addr c0, deltaPre Posm.addr B.token.addr] ++
      constantPres))
    (coded1 : (s.world.state.getCode B.token.addr).size ≠ 0)
    (plain1 : getDelegatedCodeAddress (s.world.state.getCode B.token.addr) = none)
    (coded0 : c0 ≠ 0 → (s.world.state.getCode c0).size ≠ 0)
    (plain0 : c0 ≠ 0 → getDelegatedCodeAddress (s.world.state.getCode c0) = none)
    (etherAt : c0 = 0 →
      EtherState (S ++ [deltaPre Posm.addr c0, deltaPre Posm.addr B.token.addr]) 0
        (Lp.callbackWorld s.world ctx.caller) 0 ∧
        totalEther (Lp.callbackWorld s.world ctx.caller).state < 2 ^ 256)
    (writer : ask.recipient ≠ manager)
    (hot : ask.recipient = held.owner → ask.recipient ∈ s.accessedAddresses) :
    ∀ callback state site access after,
      Lp.NegativeRemovalSite s.world ctx s.machine.gasLeft t x min0 min1 rword callback state site
        access →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld s.world ctx.caller) site.state
          (Lp.valsWith s.world ctx.caller t x min0 min1) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSiteAt (Lp.etherTariffIn s.world held ask) root s.world ctx.caller t x min0
        min1 ask.recipient B0 B S site access after := by
  intro callback state site access after atSite actual receipt
  obtain ⟨owes, others, recipient, fork⟩ := Lp.removalPaymentSite_of_books facts
    (fun _ member => by rw [inside]; exact member) hashed hfork hmgr hposm quiet holds hpart minima
    within hgas related positionListed owedFits lockFacts hlocked preApart tracked0 tracked1 apart paid
    currency0 currency1 book0 seedsApart coded1 plain1 coded0 plain0 etherAt atSite actual receipt
  have account : after.state.get ask.recipient = s.world.state.get ask.recipient := by
    rw [others _ writer, Lp.callbackWorld_state]
  refine ⟨owes, Lp.pairTariffs_of_landing fork recipient (by rw [account]) (by rw [account]; exact id) ?_⟩
  intro owner cut take ⟨path⟩ _ spawn _ running r entered ⟨path'⟩ _
  exact path'.warm (step_spawn_child_warm spawn entered
    (path.warm (Lp.warm_at_removalSite atSite actual (hot owner))))

/-- **The removal's need is within the modification the walks' figure reads where the call
starts** (`Lp.ModifyWithin` at `Lp.modifyNeed W held ask`), the books holding the position at `W`:
for a zero amount the costliest branch (`Lp.modifyWithin_max`), otherwise the branch figure at `W`
(`Lp.modifyWithin_figure`). -/
theorem Lp.modifyWithin_needAt {W : World} {held : Holding} {ask : Ask} {S : List Bytes}
    {Gh : Proof.Ghost} (a : Address) (related : Proof.RelOn S W Gh)
    (listed : ∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) (holds : 0 < Lp.liquidity W held.t)
    (part : ask.amount ≤ Lp.liquidity W held.t) (apart : Lp.WordsApart W held.t) :
    Lp.ModifyWithin W a held.t ask.amount (Lp.modifyNeed W held ask) := by
  unfold Lp.modifyNeed
  split
  · exact Lp.modifyWithin_max _ _ _ _
  · rename_i nonzero
    exact Lp.modifyWithin_figure (positionBooked_of_relOn related listed holds)
      (Nat.pos_of_ne_zero nonzero) part apart

/-- **A call given at least the walks' figure read where it starts covers the joins' floor** at
the modification and the tariff read there, for a position with no subscriber
(`Lp.tightFloor_le`). -/
theorem Lp.floor_le_of_walkFigure {fork : Fork} {W : World} {held : Holding} {ask : Ask} {g : Nat}
    (unsubscribed : held.subscribed = false) (gas : Lp.walkFigure fork W held ask ≤ g) :
    Lp.withdrawGasFloorAt (Lp.modifyNeed W held ask)
        (Lp.pairNeed (Lp.poolKey W held.t).currency0 (Lp.etherTariffIn W held ask)
          (ask.gas.forSide .token0) (ask.gas.forSide .token1)) ≤ g :=
  (Lp.tightFloor_le fork W held ask unsubscribed).trans gas

end Blanc.V4
