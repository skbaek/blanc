import Blanc.Lift.SolcStringClear

/-! # The calldata copy loop of a Solidity storage string

The storage key advances by one word per 32 calldata bytes. The last
iteration can read a partial word. The exit retains the next free key
for the separate old-tail clearing loop. -/

namespace Blanc.Lift.SolcStringStore

open Jaune Blanc.Chain

variable {t : Tags} {c : Cert} {P : Frame.Run.Node → Prop} {slot old len : U256}
    {x : Frame.Run.Node} {e : Option Frame.Run.Node} {mask : List Bool}

theorem copyStores (entries : Entries t c)
    (quiet : entriesNoSStore c.prog mask = true)
    (cover : ∀ y, Write slot old len y → P y)
    (large : 32 ≤ len.toNat)
    (room : slot.toBytes.keccak.toNat + (len.toNat + 31) / 32 < 2 ^ 256)
    (fuel i : Nat) {fin key cur stop : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c x (copyHead t) e)
    (hst : x.start.state.stack = fin :: key :: cur :: stop :: rest)
    (atKey : key.toNat = slot.toBytes.keccak.toNat + i)
    (limit : stop.toNat ≤ slot.toBytes.keccak.toNat + (oldCount old).toNat)
    (bytes : fin.toNat + 32 * i ≤ cur.toNat + len.toNat)
    (safe : fin.toNat + 31 < 2 ^ 256)
    (left : fin.toNat - cur.toNat < fuel) : StoresToReturn P x e := by
  have : SpineStep (fun n e => StoresToReturn P n e) := inferInstanceAs (SpineStep (StoresToReturn P))
  have : SpineCut (fun n e => StoresToReturn P n e) := inferInstanceAs (SpineCut (StoresToReturn P))
  induction fuel generalizing cur key i x with
  | zero => omega
  | succ fuel ih =>
    have hc : x.start.context = x.start.context := rfl
    have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
    have hw : x.start.state.world = x.start.state.world := rfl
    unfold copyHead at hs
    step_spine_all
    refine cpsPre_branchTo hs hc hst hm hw ?_ ?_
    case refine_2 =>
      intro y g _ found run _ stack _ _
      cases Option.some.inj (found.symm.trans entries.exit)
      exact exitStores entries quiet cover run stack (by omega) limit
    intro y zero hs hc hst hm hw
    have below : cur.toNat < fin.toNat := continue_lt zero
    have bound : i < (len.toNat + 31) / 32 := by omega
    unfold copyBody at hs
    repeat step_spine_input
    refine StoresToReturn.storeStack hs hst ?_ ?_
    · intro eq _
      exact cover _ (.copy large i bound (by rw [eq, atKey]))
    intro z hs hst
    have hc : z.start.context = z.start.context := rfl
    have hm : z.start.state.memory.ByteEq z.start.state.memory := fun _ => rfl
    have hw : z.start.state.world = z.start.state.world := rfl
    step_spine_all
    refine cpsPre_jump entries.loop hs hc hst hm hw ?_
    intro nx run _ stack _ _
    have nextKey : (1 + key).toNat = key.toNat + 1 := inc_eq (by omega)
    have nextByte : (32 + cur).toNat = 32 + cur.toNat := by
      rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, Nat.lowBits_eq_of_lt (by omega)]
    exact ih (cur := 32 + cur) (key := 1 + key) (i + 1) run stack
      (by omega) (by omega) (by omega)

end Blanc.Lift.SolcStringStore
