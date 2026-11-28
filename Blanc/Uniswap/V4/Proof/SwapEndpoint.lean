import Blanc.Lift.UniswapV4.PoolManager.SwapTailStorage
import Blanc.Uniswap.V4.Proof.SegmentCollectProtocolFees

/-! # Agreement of the actual swap update endpoint with the internal pool result -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

private theorem segPreN_subset {F n m : Frame.Run.Node} (hn : n ∈ Frame.Run.spine F.run)
    (hm : m ∈ Frame.Run.spine n.run) : segPreN n m ⊆ segPreN F m := by
  obtain ⟨pre, eq⟩ := Keys.spine_split_of_mem hn
  obtain ⟨tail, eqM⟩ := Keys.spine_split_of_mem hm
  have le : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine n.run).length := by
    rw [eqM, List.length_append]; omega
  unfold segPreN segNodes
  rw [eq, List.length_append, show pre.length + (Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1 =
    pre.length + ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1) by omega,
    List.take_length_add_append, List.filterMap_append]
  exact List.subset_append_right _ _

private theorem swapCredit_view {S seg : List Bytes} {ctx : CallContext} {currency amount : U256}
    {w w' : World} {key : V4.PoolKey} (credit : SwapProtocolCredit ctx currency amount w w')
    (recipient : ctx.recipient = manager) (apart : PreApart (S ++ seg ++ constantPres))
    (base : poolPre key ∈ S ++ seg) (hashed : amount ≠ 0 → feesPre currency.toAddress ∈ S ++ seg) :
    viewOn (S ++ seg) w' key = viewOn (S ++ seg) w key := by
  by_cases zero : amount = 0
  · rw [credit.unchanged zero]
  · refine collectFees_viewOn_eq apart (hashed zero) ?_ base
    intro k lt ne
    have kept := credit.frame.storage k.toU256 (by
      intro hit
      have eq := congrArg U256.toNat (List.mem_singleton.mp hit)
      rw [U256.toNat_toU256_of_lt lt, feesSlot_eq] at eq
      exact ne eq)
    rw [recipient] at kept
    exact congrArg U256.toNat kept

private theorem viewAgrees_of_mask_eq {S : List Bytes} {w w' : World} {key : V4.PoolKey}
    {v : Blanc.CL.PoolView} (base : poolPre key ∈ S) (eq : viewOn S w' key = viewOn S w key)
    (prior : ViewAgreesOn S key (poolView w key) v) : ViewAgreesOn S key (poolView w' key) v := by
  have records (t : Int) (seen : tickPre key t ∈ S) : tickInfo w' key t = tickInfo w key t := by
    have te := congrArg (fun v : Blanc.CL.PoolView => v.ticks t) eq
    change (viewOn S w' key).ticks t = (viewOn S w key).ticks t at te
    rwa [viewOn_ticks seen, viewOn_ticks seen] at te
  simp only [viewOn, base, ↓reduceIte, Blanc.CL.PoolView.mk.injEq] at eq
  obtain ⟨price, tick, _, _, liq, g0, g1, _, _, _⟩ := eq
  simp only [ViewAgreesOn, poolView] at prior ⊢
  obtain ⟨p, t, l, f0, f1, ts⟩ := prior
  exact ⟨price.trans p, tick.trans t, liq.trans l, g0.trans f0, g1.trans f1,
    fun i bound seen => (records i seen).trans (ts i bound seen)⟩

/-- The actual caller return either skips or posts its protocol share, then reaches the
specified segment boundary with the model's pool view on every required word and tick. -/
theorem swapReturn_viewAtEnd {F n mid m : Frame.Run.Node} {S : List Bytes} {a : SwapCallerResult}
    {ctx : CallContext} {key : V4.PoolKey} {v : Blanc.CL.PoolView}
    (hs : SFunc.RunSpine cert mid t_06db_c236 none) (hc : mid.start.context = ctx)
    (stack : mid.start.state.stack = a.stack) (recipient : ctx.recipient = manager)
    (nInFrame : n ∈ Frame.Run.spine F.run) (start : mid ∈ Frame.Run.spine n.run)
    (seg : SegEndN n m) (ahead : m ∈ Frame.Run.spine mid.run)
    (apart : PreApart (S ++ segPreN F m ++ constantPres)) (base : poolPre key ∈ S ++ segPreN F m)
    (view : ViewAgreesOn (S ++ segPreN F m) key (poolView mid.start.state.world key) v) :
    ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) v := by
  obtain ⟨pre, eq⟩ := Keys.spine_split_of_mem start
  refine swapProtocol_record (F := n) (m := m) hs hc stack (Memory.ByteEq.refl _) rfl ?_
    ⟨pre, eq.symm⟩ ahead seg.2.1
  intro event _ _ _ run _ _ _ _ credit hash pos later _
  have atEvent := pos.subset (spine_self_mem event)
  have equal := swapCredit_view credit recipient apart base (fun nz =>
    List.mem_append_right _ (segPreN_subset nInFrame seg.1 (hash nz)))
  change ViewAgreesOn _ _ (poolView m.start.state.world key) _
  rw [swapTail_poolView seg atEvent later run]
  exact viewAgrees_of_mask_eq base equal view

end Blanc.V4.Proof
