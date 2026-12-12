import Blanc.Lift.SolcStringCopy

/-! # Classifying every store of a calldata string assignment on a prefix run -/

namespace Blanc.Lift.SolcStringStore

open Jaune Blanc.Chain

variable {t : Tags} {c : Cert} {P : Frame.Run.Node → Prop} {slot old len ptr stop : U256}
    {x : Frame.Run.Node} {e : Option Frame.Run.Node} {mask : List Bool} {rest : List U256}

private theorem shortStores (entries : Entries t c)
    (quiet : entriesNoSStore c.prog mask = true)
    (cover : ∀ y, Write slot old len y → P y) (small : len.toNat < 32)
    (hs : SFunc.RunPrefix c x (shortArm t) e)
    (hst : x.start.state.stack = ptr :: slot.toBytes.keccak :: len :: stop :: slot :: rest)
    (limit : stop.toNat ≤ slot.toBytes.keccak.toNat + (oldCount old).toNat) :
    StoresToReturn P x e := by
  have : SpineStep (fun n e => StoresToReturn P n e) := inferInstanceAs (SpineStep (StoresToReturn P))
  have : SpineCut (fun n e => StoresToReturn P n e) := inferInstanceAs (SpineCut (StoresToReturn P))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold shortArm at hs
  repeat step_spine_input
  refine StoresToReturn.storeStack hs hst ?_ ?_
  · intro key value
    exact cover _ (.short small key _ value)
  intro z hs hst
  have hc : z.start.context = z.start.context := rfl
  have hm : z.start.state.memory.ByteEq z.start.state.memory := fun _ => rfl
  have hw : z.start.state.world = z.start.state.world := rfl
  step_spine_all
  refine cpsPre_jump entries.exit hs hc hst hm hw ?_
  intro nx run _ stack _ _
  exact exitStores entries quiet cover run stack (Nat.le_refl _) limit

def LongHeader (root : Frame.Run.Node) (slot len : U256) : Prop :=
  ∃ h ∈ Frame.Run.spine root.run, IsSStoreNode h ∧ SStoreKey h = slot ∧ SStoreVal h = 1 + (len + len)

private theorem longStores {root : Frame.Run.Node} (entries : Entries t c)
    (quiet : entriesNoSStore c.prog mask = true)
    (cover : ∀ y, Write slot old len y → LongHeader root slot len → P y) (large : 32 ≤ len.toNat)
    (room : slot.toBytes.keccak.toNat + (len.toNat + 31) / 32 < 2 ^ 256)
    (safe : ptr.toNat + len.toNat + 31 < 2 ^ 256)
    (hs : SFunc.RunPrefix c x (longArm t) e)
    (hst : x.start.state.stack = ptr :: slot.toBytes.keccak :: len :: stop :: slot :: rest)
    (limit : stop.toNat ≤ slot.toBytes.keccak.toNat + (oldCount old).toNat) :
    LocatedStores ⟨some root⟩ P x e := by
  have : SpineStep (fun n e => LocatedStores ⟨some root⟩ P n e) :=
    inferInstanceAs (SpineStep (LocatedStores ⟨some root⟩ P))
  have : SpineCut (fun n e => LocatedStores ⟨some root⟩ P n e) :=
    inferInstanceAs (SpineCut (LocatedStores ⟨some root⟩ P))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold longArm at hs
  step_spine_all
  intro loc
  have witnessed : ∀ {h}, (⟨some root⟩ : SpineOrigin).At h → IsSStoreNode h →
      SStoreKey h = slot → SStoreVal h = 1 + (len + len) → LongHeader root slot len :=
    fun {h} here st key value => ⟨h, (here root rfl).subset (spine_self_mem h), st, key, value⟩
  refine StoresToReturn.storeStackAfter hs hst
    (fun st key value => cover _ (.long large key value) (witnessed loc st key value)) ?_
  intro st key value z hs hst
  have header := witnessed loc st key value
  have : SpineStep (fun n e => StoresToReturn P n e) := inferInstanceAs (SpineStep (StoresToReturn P))
  have : SpineCut (fun n e => StoresToReturn P n e) := inferInstanceAs (SpineCut (StoresToReturn P))
  have hc : z.start.context = z.start.context := rfl
  have hm : z.start.state.memory.ByteEq z.start.state.memory := fun _ => rfl
  have hw : z.start.state.world = z.start.state.world := rfl
  step_spine_all
  refine cpsPre_branchTo hs hc hst hm hw ?_ ?_
  · intro _ _ hs hc hst hm hw
    iterate 3 step_spine
    have sum : (ptr + len).toNat = ptr.toNat + len.toNat := by
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
    exact copyStores entries quiet (fun a h => cover a h header) large room _ 0 hs hst rfl limit
      (by omega) (by omega) (Nat.lt_succ_self _)
  · intro _ _ nz _ _ _ _ _ _
    have eq : len = 0 := U256.eqCheck_ne_zero_iff.mp nz
    rw [eq, U256.toNat_zero] at large
    omega

/-- A long assignment reaches its header before any copy or clear. -/
theorem storesWithHeader (entries : Entries t c)
    (quiet : entriesNoSStore c.prog mask = true)
    (hs : SFunc.RunPrefix c x (helper t) e)
    (hst : x.start.state.stack = len :: ptr :: slot :: rest)
    (room : slot.toBytes.keccak.toNat + (len.toNat + 31) / 32 < 2 ^ 256)
    (safe : ptr.toNat + len.toNat + 31 < 2 ^ 256)
    (cover : ∀ y, Write slot
      ((x.start.state.world.state.get x.start.context.recipient).storage.get slot) len y →
      (32 ≤ len.toNat → LongHeader x slot len) → P y) :
    StoresToReturn P x e := by
  let root := x
  suffices walk : LocatedStores ⟨some root⟩ P x e from
    walk fun _ h => by cases Option.some.inj h; exact List.suffix_rfl
  have : SpineStep (fun n e => LocatedStores ⟨some root⟩ P n e) :=
    inferInstanceAs (SpineStep (LocatedStores ⟨some root⟩ P))
  have : SpineCut (fun n e => LocatedStores ⟨some root⟩ P n e) :=
    inferInstanceAs (SpineCut (LocatedStores ⟨some root⟩ P))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold helper at hs
  step_spine_all
  let prev := (x.start.state.world.state.get x.start.context.recipient).storage.get slot
  let bound := slot.toBytes.keccak + oldCount prev
  have limit : bound.toNat ≤ slot.toBytes.keccak.toNat + (oldCount prev).toNat := by
    rw [show bound = slot.toBytes.keccak + oldCount prev from rfl, U256.toNat_add, Nat.lowBits]
    exact Nat.mod_le _ _
  have input := Memory.read_write_exact x.start.state.memory 0 slot.toBytes
  rw [U256.length_toBytes] at input
  have read : ((x.start.state.memory.write (Bytes.toU256 [0]).toNat slot.toBytes).read
      (Bytes.toU256 [0]).toNat (Bytes.toU256 [32]).toNat).1 = slot.toBytes := input
  rw [read] at hst
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro y zero run _ stack _ _
    have small : len.toNat < 32 := by
      have n := U256.ltCheck_eq_zero_iff.mp zero
      rw [U256.lt_iff_toNat_lt_toNat] at n
      change ¬ 31 < len.toNat at n
      omega
    intro _
    refine shortStores (rest := rest) entries quiet (fun a h => cover a h (by omega)) small run (ptr := ptr) ?_ limit
    exact stack
  · intro y nz run _ stack _ _
    have large : 32 ≤ len.toNat := U256.lt_iff_toNat_lt_toNat.mp (U256.ltCheck_ne_zero_iff.mp nz)
    refine longStores (rest := rest) entries quiet (fun a h hit => cover a h (fun _ => hit)) large room safe run ?_ limit
    exact stack

/-- Classify every write using the actual old word, the source length and
the destination slot. No assumption on success or the old encoding is needed. -/
theorem stores (entries : Entries t c)
    (quiet : entriesNoSStore c.prog mask = true)
    (hs : SFunc.RunPrefix c x (helper t) e)
    (hst : x.start.state.stack = len :: ptr :: slot :: rest)
    (room : slot.toBytes.keccak.toNat + (len.toNat + 31) / 32 < 2 ^ 256)
    (safe : ptr.toNat + len.toNat + 31 < 2 ^ 256)
    (cover : ∀ y, Write slot
      ((x.start.state.world.state.get x.start.context.recipient).storage.get slot) len y → P y) :
    StoresToReturn P x e := by
  exact storesWithHeader entries quiet hs hst room safe (fun y write _ => cover y write)

end Blanc.Lift.SolcStringStore
