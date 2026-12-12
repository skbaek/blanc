import Blanc.Composition.Lift.UniswapV4.PositionManager.PermitForAllWalk
import Blanc.Lift.UniswapV4.PositionManager.PermitSites
import Blanc.Lift.UniswapV4.PoolManager.DispatchPrefix

/-! # The deployed dispatcher, to the `permit` and `permitForAll` walks

From the frame's first instruction, the actual dispatcher reaches the selected entry's wrapper, or
ends on a short input without a store or a call. -/

namespace Blanc.Lift.UniswapV4.PositionManager.PermitWalk

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk PermitSites
open PoolManager (SelectorRoute findSelector)

/-- What one walk of an entry proves of every store. -/
def EntryWrite : PermitEntry → Frame.Run.Node → Frame.Run.Node → Prop
  | .permit, F, w => NonceWrite F w ∨ ApproveWrite F w
  | .permitForAll, F, w => NonceWrite F w ∨ OperatorPermitWrite F w

section

variable {F : Frame.Run.Node}

private def wrapper : PermitEntry → Nat
  | .permit => 337
  | .permitForAll => 345

private def body : PermitEntry → SFunc
  | .permit => t_0272_c337
  | .permitForAll => t_024a_c345

private theorem routeExists (e : PermitEntry) :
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

private theorem wrapperChecked (e : PermitEntry) : cert.prog[(wrapper e)]? = some (body e) := by
  cases e <;> rfl

private theorem ne_first (e : PermitEntry) : e.selector ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a] := by
  cases e <;> decide

private theorem wrapperWalk (e : PermitEntry) {nd : Frame.Run.Node} {mem : Memory} {W : World}
    {sel : U256} (hn : F.start.context.block.rules.stateGas = none) (start : W = F.start.state.world)
    (hs : SFunc.RunPrefix cert nd (body e) none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F (EntryWrite e F) PermitCall nd none := by
  cases e with
  | permit => exact (permitBody hn hs hc hst hm hw : PWalk F nd none)
  | permitForAll => exact (permitForAllBody hn start hs hc hst hm hw : OWalk F nd none)

/-- **Either permit entry, from the frame's first instruction**: every store ahead is the entry's
`EntryWrite` and every call a `PermitCall`, whatever the frame's exit. A short input ends without
either. -/
theorem dispatchWalk (e : PermitEntry) {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hn : F.start.context.block.rules.stateGas = none) (start : W = F.start.state.world)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = e.selector)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F (EntryWrite e F) PermitCall nd none := by
  obtain ⟨route⟩ := routeExists e
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := fun n e' => Ahead F (EntryWrite e F) PermitCall n e') hs hc hst hm hw ?_ ?_
  · intro nx _ short _ _ _ _
    exact short.ahead_of_closed SubscribeWalk.quiet_checked SubscribeWalk.closed_checked (by decide +kernel)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0022_c0] at hs
    repeat step_spine_input
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    refine cpsPre_branch (R := fun n e' => Ahead F (EntryWrite e F) PermitCall n e') hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc stack hm hw
      exact route.enterPrefix (wrapperChecked e) hs hc stack hm hw
        (fun _ hs hc hst hm hw => wrapperWalk e hn start hs hc hst hm hw)
    · intro _ nonzero _ _ _ _ _
      exact (ne_first e (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim

end

end Blanc.Lift.UniswapV4.PositionManager.PermitWalk
