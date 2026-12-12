import Blanc.Lift.SolcStringStore
import Blanc.Lift.StorePrefixStack

/-! # The clear loop after a Solidity calldata string write -/

namespace Blanc.Lift.SolcStringStore

open Jaune Blanc.Chain

variable {t : Tags} {c : Cert} {P : Frame.Run.Node → Prop} {slot old len : U256}
    {x : Frame.Run.Node} {e : Option Frame.Run.Node} {mask : List Bool}

/-- The loop continues only on a strict unsigned comparison. -/
theorem continue_lt {cur stop : U256}
    (zero : (stop.gtCheck cur).eqCheck 0 = 0) : cur.toNat < stop.toNat :=
  U256.lt_iff_toNat_lt_toNat.mp (U256.gtCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp zero))

theorem inc_eq {cur : U256} (fits : cur.toNat + 1 < 2 ^ 256) :
    ((1 : U256) + cur).toNat = cur.toNat + 1 := by
  rw [U256.toNat_add, show (1 : U256).toNat = 1 from rfl, Nat.add_comm,
    Nat.lowBits_eq_of_lt fits]

private theorem clear (entries : Entries t c)
    (quiet : entriesNoSStore c.prog mask = true)
    (cover : ∀ y, Write slot old len y → P y) (fuel : Nat)
    {cur stop : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c x (clearHead t) e)
    (hst : x.start.state.stack = cur :: stop :: rest)
    (start : slot.toBytes.keccak.toNat ≤ cur.toNat)
    (limit : stop.toNat ≤ slot.toBytes.keccak.toNat + (oldCount old).toNat)
    (left : stop.toNat - cur.toNat < fuel) : StoresToReturn P x e := by
  have : SpineStep (fun n e => StoresToReturn P n e) := inferInstanceAs (SpineStep (StoresToReturn P))
  have : SpineCut (fun n e => StoresToReturn P n e) := inferInstanceAs (SpineCut (StoresToReturn P))
  induction fuel generalizing cur x with
  | zero => omega
  | succ fuel ih =>
    have hc : x.start.context = x.start.context := rfl
    have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
    have hw : x.start.state.world = x.start.state.world := rfl
    unfold clearHead at hs
    step_spine_all
    refine cpsPre_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => .quiet quiet run rfl)
    intro y zero hs hc hst hm hw
    have below : cur.toNat < stop.toNat := continue_lt zero
    unfold clearBody at hs
    step_spine_all
    refine StoresToReturn.storeStack hs hst ?_ ?_
    · intro key value
      apply cover
      refine .clear (cur.toNat - slot.toBytes.keccak.toNat) (by omega) ?_ value
      rw [key]
      omega
    intro z hs hst
    have hc : z.start.context = z.start.context := rfl
    have hm : z.start.state.memory.ByteEq z.start.state.memory := fun _ => rfl
    have hw : z.start.state.world = z.start.state.world := rfl
    step_spine_all
    refine cpsPre_jump entries.clrLoop hs hc hst hm hw ?_
    intro nx run _ stack _ _
    have inc : ((1 : U256) + cur).toNat = cur.toNat + 1 :=
      inc_eq (by have := U256.toNat_lt stop; omega)
    exact ih (cur := 1 + cur) run stack (by omega) (by omega)

/-- The exit calls the clearing loop with the first unused key and the
old endpoint. Even if the endpoint wraps, a store requires a strict bound. -/
theorem exitStores (entries : Entries t c)
    (quiet : entriesNoSStore c.prog mask = true)
    (cover : ∀ y, Write slot old len y → P y)
    {a cur b stop : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c x (exitTree t) e)
    (hst : x.start.state.stack = a :: cur :: b :: stop :: rest)
    (start : slot.toBytes.keccak.toNat ≤ cur.toNat)
    (limit : stop.toNat ≤ slot.toBytes.keccak.toNat + (oldCount old).toNat) :
    StoresToReturn P x e := by
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  have : SpineStep (fun n e => StoresToReturn P n e) := inferInstanceAs (SpineStep (StoresToReturn P))
  have : SpineCut (fun n e => StoresToReturn P n e) := inferInstanceAs (SpineCut (StoresToReturn P))
  unfold exitTree at hs
  step_spine_all
  refine StoresToReturn.callStack entries.clr hs hst ?_ (fun _ run => .quiet quiet run rfl)
  intro y _ hs hst hw hc
  have hm : y.start.state.memory.ByteEq y.start.state.memory := fun _ => rfl
  step_spine
  exact clear entries quiet cover _ hs hst start limit (Nat.lt_succ_self _)

end Blanc.Lift.SolcStringStore
