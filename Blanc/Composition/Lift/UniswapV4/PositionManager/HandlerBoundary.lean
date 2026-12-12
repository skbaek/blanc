import Blanc.Composition.Lift.UniswapV4.PositionManager.TailKit
import Blanc.Composition.Lift.UniswapV4.PositionManager.SubscribeWalk

/-! Keep a handler's earlier guard and its next boundary together across a run of stores. -/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerKit

open Jaune Blanc.Lift Blanc.Chain TailKit SubscribeWalk

/-- A finished frame reaches a node satisfying Q via only static calls. -/
def ReachesBoundary (F : Frame.Run.Node) (Q : Frame.Run.Node → Prop) (nd : Frame.Run.Node) : Prop :=
  Frame.rawFinished F.exit = true → ∃ y, StaticPrefix nd y ∧ Q y

/-- The handler obligations together with the next boundary on every finishing path. -/
def ToBoundary (F g : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (Q : Frame.Run.Node → Prop) (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) : Prop :=
  Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g nd →
    Ahead F S C nd ek ∧ ReachesBoundary F Q nd

namespace ToBoundary

variable {F g nd nx : Frame.Run.Node} {S Q : Frame.Run.Node → Prop}
  {C : Frame.Run.Node → Spawn → Prop} {ek : Option Frame.Run.Node} {f : SFunc}

theorem ahead (h : ToBoundary F g S C Q nd ek) : SAhead F g S C nd ek :=
  fun loc pre => (h loc pre).1

theorem done (h : SAhead F g S C nd ek) (here : Q nd) : ToBoundary F g S C Q nd ek :=
  fun loc pre => ⟨h loc pre, fun _ => ⟨nd, .refl _, here⟩⟩

private theorem back (edge : StaticPrefix nd nx) (h : ReachesBoundary F Q nx) :
    ReachesBoundary F Q nd := by
  intro fin
  obtain ⟨y, reached, hy⟩ := h fin
  exact ⟨y, edge.trans reached, hy⟩

instance : SpineStep (ToBoundary F g S C Q) where
  step hop quiet free next k := by
    intro loc pre
    have step := StaticPrefix.step next (nodeSpawn_none_of_op hop (by intro m h; subst h; cases quiet))
    obtain ⟨tail, reached⟩ := k loc (pre.trans step)
    exact ⟨SpineStep.step (R := Ahead F S C) hop quiet free next tail, back step reached⟩

instance : SpineCut (ToBoundary F g S C Q) where
  cut hop quiet free last := by
    intro loc pre
    exact ⟨SpineCut.cut (R := Ahead F S C) hop quiet free last,
      SpineCut.cut (R := Ends F _) hop quiet free last (pre.suffix.trans loc)⟩

theorem closed (hs : SFunc.RunPrefix cert nd f ek) (h : Closed f) : ToBoundary F g S C Q nd ek := by
  intro loc pre
  obtain ⟨_, _, hq, hent, hf⟩ := h.1
  exact ⟨hs.ahead_of_closed hq hent hf,
    TailWalk.closed (R := Ends F (∃ y, StaticPrefix nd y ∧ Q y)) hs h (pre.suffix.trans loc)⟩

theorem store (run : SFunc.RunPrefix cert nd (.next (.plain .sstore) f) ek)
    (atNode : Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g nd →
      ReachesBoundary F Q nd → IsSStoreNode nd → S nd)
    (k : ∀ nx, nd.parentNext = some nx →
      NextOp.Run nd.start.context nd.start.state (.plain .sstore) nx.start.state →
      SFunc.RunPrefix cert nx f ek → ToBoundary F g S C Q nx ek) : ToBoundary F g S C Q nd ek := by
  intro loc pre
  have hop : nd.start.getOp = some (.next (.plain .sstore)) := by
    cases run with
    | cut op _ => exact op
    | next op _ _ _ _ => exact op
  have future : ReachesBoundary F Q nd := by
    cases run with
    | cut op last =>
      exact Ends.last (e := none) last (not_finish_of_op op (fun _ h => by cases h)) (pre.suffix.trans loc)
    | next _ step next _ tail =>
      have edge := StaticPrefix.step next (nodeSpawn_none_of_op hop (by intro m h; cases h))
      exact back edge ((k _ next step tail) loc (pre.trans edge)).2
  exact ⟨SAhead.store run (fun l p => atNode l p future)
    (fun _ next step tail => (k _ next step tail).ahead) loc pre, future⟩

/-- The frame records this mapping hash before the boundary. -/
theorem mappingHash {ctx : CallContext} {mem : Memory} {W : World}
    {key base : U256} {rest : List U256}
    (run : SFunc.RunPrefix cert nd (.next (.plain .keccak256) f) ek)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunPrefix cert nx f ek → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → key.toBytes ++ base.toBytes ∈ hashed F →
      ToBoundary F g S C Q nx ek) : ToBoundary F g S C Q nd ek := by
  intro loc pre
  have seen : key.toBytes ++ base.toBytes ∈ hashed F := by
    refine List.mem_filterMap.mpr ⟨nd, loc.subset pre.mem, ?_⟩
    have hop : (bare nd).node.start.getOp = some (.next (.plain .keccak256)) := by
      cases run with
      | cut op _ => exact op
      | next op _ _ _ _ => exact op
    have stack : (bare nd).node.start.state.machine.stack = 0 :: 64 :: rest := hst
    unfold hashedAt?
    rw [hop, stack]
    exact congrArg some ((Memory.read_eq_of_agreeOn (hm.agreeOn 0 64)).trans input)
  refine cpsPre_keccak256 (R := ToBoundary F g S C Q) run hc hst hm hw ?_ loc pre
  intro nx hs hc hst hm hw
  change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at hst
  rw [input] at hst
  exact k nx hs hc hst hm hw seen

end ToBoundary
end Blanc.Lift.UniswapV4.PositionManager.HandlerKit
