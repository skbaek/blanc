import Blanc.Composition.Lift.UniswapV4.PositionManager.SubscribeWalk
import Blanc.Lift.UniswapV4.PoolManager.DispatchPrefix

/-! # The deployed dispatcher, to the `subscribe` and `unsubscribe` walks

From the frame's first instruction, the actual dispatcher reaches the selected entry's wrapper
with the free-memory pointer at `0x80`, or ends on a short input without a store or a call. -/

namespace Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk

open Jaune Blanc.Lift Blanc.Chain
open SubscribeSites
open PoolManager (SelectorRoute findSelector)

section

variable {F : Frame.Run.Node}

private def wrapper : SubscribeEntry → Nat
  | .subscribe => 343
  | .unsubscribe => 362

private def body : SubscribeEntry → SFunc
  | .subscribe => t_0254_c343
  | .unsubscribe => t_01f5_c362

private theorem routeExists (e : SubscribeEntry) :
    Nonempty (SelectorRoute e.selector t_0032_c0 (wrapper e)) := by
  have found : (findSelector e.selector 60 t_0032_c0).map Subtype.val = some (wrapper e) := by
    cases e <;> decide +kernel
  cases routeEq : findSelector e.selector 60 t_0032_c0 with
  | none => rw [routeEq] at found; cases found
  | some route =>
    have eq : route.val = (wrapper e) := by
      rw [routeEq, Option.map_some, Option.some.injEq] at found
      exact found
    exact ⟨eq ▸ route.property⟩

private theorem wrapperChecked (e : SubscribeEntry) : cert.prog[(wrapper e)]? = some (body e) := by
  cases e <;> rfl

private theorem ne_first (e : SubscribeEntry) : e.selector ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a] := by
  cases e <;> decide

/-- The dispatcher's free-memory pointer. -/
private theorem fmp_entry (mem : Memory) : FmpOk (mem.write 64 (Bytes.toU256 [0x80]).toBytes) := by
  unfold FmpOk
  rw [show (0x40 : Nat) = 64 from rfl, Memory.wordAt_write_self]
  decide

/-- The selected wrapper pushes the body's return point and jumps into the entry. -/
private theorem wrapperWalk (e : SubscribeEntry) {nd : Frame.Run.Node} {mem : Memory} {W : World}
    {st : List U256} (hn : F.start.context.block.rules.stateGas = none) (fmp : FmpOk mem)
    (hs : SFunc.RunPrefix cert nd (body e) none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Walk F nd none := by
  cases e with
  | subscribe =>
    dsimp only [body, t_0254_c343] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[84]? = some t_0e72_c84 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    exact subscribeEntry hn fmp hs hc hst hm hw
  | unsubscribe =>
    dsimp only [body, t_01f5_c362] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[103]? = some t_1c28_c103 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    exact unsubscribeEntry hn fmp hs hc hst hm hw

/-- **Either subscription entry, from the frame's first instruction**: every store ahead is a
`SubWrite` and every call a `SubCall`. A short input ends without either. -/
theorem dispatchWalk (e : SubscribeEntry) {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hn : F.start.context.block.rules.stateGas = none)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = e.selector)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Walk F nd none := by
  obtain ⟨route⟩ := routeExists e
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  · intro nx _ short _ _ _ _
    exact short.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0022_c0] at hs
    repeat step_spine_input
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc stack hm hw
      exact route.enterPrefix (wrapperChecked e) hs hc stack hm hw
        (fun _ hs hc hst hm hw => wrapperWalk e hn (fmp_entry mem) hs hc hst hm hw)
    · intro _ nonzero _ _ _ _ _
      exact (ne_first e (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim

end

end Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk
