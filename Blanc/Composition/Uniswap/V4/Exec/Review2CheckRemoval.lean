import Blanc.Composition.Uniswap.V4.Headline.IntegrityRemovals
import Blanc.Composition.Uniswap.V4.Exec.AdditionsCheck

/-! # Executable checks of the removal request and its outcome -/

namespace Blanc.V4.Witness.Review2

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
open Blanc.V4.Witness.Additions

private instance decideSides (p : Side → Prop) [DecidablePred p] : Decidable (∀ s, p s) :=
  decidable_of_iff (p .token0 ∧ p .token1) ⟨fun ⟨a, b⟩ s => by cases s <;> assumption,
    fun h => ⟨h _, h _⟩⟩

private instance (ask : RemoveAsk) (p : Pos) (w : World) (out : Bytes) :
    Decidable (Credited ask p w out) := by unfold Credited; infer_instance

private instance (t : U256) (p : Pos) (ask : RemoveAsk) (c : CallMade) (out : Bytes)
    (start after : World) : Decidable (FeesSettledOnRemoval t p ask c out start after) := by
  unfold FeesSettledOnRemoval
  infer_instance

def carriesRemovalB (entry : Entry) (t : U256) (ask : RemoveAsk) (pay : Payment) (c : Call) :
    Bool :=
  runsPosmB c.message.context && decide (c.message.context.calldata = removalRequest entry t ask pay)
    && succeeded c.result

theorem carriesRemovalB_iff (entry : Entry) (t : U256) (ask : RemoveAsk) (pay : Payment) (c : Call) :
    carriesRemovalB entry t ask pay c = true ↔ CarriesRemoval entry t ask pay c := by
  simp only [carriesRemovalB, CarriesRemoval, Bool.and_eq_true, runsPosmB_iff, decide_eq_true_eq,
    and_assoc]

/-- Select the unique liquidity call and its successful reply, then decide the properties of
that reply and of the position's two worlds directly. -/
def removedAsAskedB (t : U256) (ask : RemoveAsk) (made : Call) (inside : List Item)
    (after : World) : Bool :=
  let p := Lp.position made.start t
  match liquidityCallsC (.call made inside after) with
  | [liq] =>
    match liq.call.result with
    | .ok (.success out ..) =>
      decide (liq.call.message.context.calldata = removeCalldata p ask ∧
        Credited ask p (readsPoolIn liq.call liq.inside) out ∧
        FeesSettledOnRemoval t p ask liq out made.start after ∧
        Lp.position after t = p ∧
        Lp.liquidity made.start t = Lp.liquidity after t + ask.liquidity.val ∧
        Lp.owner after t = Lp.owner made.start t ∧ Lp.owner made.start t ≠ 0)
    | _ => false
  | _ => false

theorem removedAsAsked_of_check {t : U256} {ask : RemoveAsk} {made : Call} {inside : List Item}
    {after : World} (h : removedAsAskedB t ask made inside after = true) :
    RemovedAsAsked t ask made inside after := by
  unfold removedAsAskedB at h
  dsimp only at h
  split at h
  · rename_i liq hl
    split at h
    · rename_i out gl sg w' sub tr hr
      obtain ⟨hcd, hrest⟩ := of_decide_eq_true h
      exact ⟨liq, out, ⟨(liquidityCallsC_eq _).symm.trans hl, hcd, gl, sg, w', sub, tr, hr⟩, hrest⟩
    · cases h
  · cases h

theorem removedAsAskedB_iff (t : U256) (ask : RemoveAsk) (made : Call) (inside : List Item)
    (after : World) : removedAsAskedB t ask made inside after = true ↔
    RemovedAsAsked t ask made inside after := by
  refine ⟨removedAsAsked_of_check, ?_⟩
  rintro ⟨liq, out, ⟨unique, calldata, gl, sg, w', sub, tr, result⟩, rest⟩
  unfold removedAsAskedB
  simp only [liquidityCallsC_eq, unique, result, decide_eq_true_eq]
  exact ⟨calldata, rest⟩

end Blanc.V4.Witness.Review2
