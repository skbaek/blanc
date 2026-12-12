import Blanc.Chain.PlaceCarry
import Blanc.Composition.Uniswap.V4.Usdc.StringTail

/-! # USDC storage rules before an implementation frame returns

A plain field, a one-word mapping entry and a word of a long string have different
separation arguments. The same classification supplies both facts needed at a nested call.
-/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline

/-- Classification of a single store by its actual key and value. A write to slot 8
may change the master minter while retaining the initialized byte. -/
inductive UsdcStoreKind (F x : Frame.Run.Node) : Prop where
  | plain (small : (SStoreKey x).toNat < usdcPlainSlots)
      (init : (SStoreKey x).toNat = 8 → UsdcFrameWellFormed x.start.state.world →
        (SStoreVal x).toNat / 2 ^ 160 % 2 ^ 8 ≠ 0)
      (string : (SStoreKey x).toNat ∈ usdcStringSlots → StringWordOk (SStoreVal x).toNat)
  | mapping (pre : Bytes) (size : pre.length = 64) (seen : (pre, 0) ∈ usdcFrameRefs F)
      (key : (SStoreKey x).toNat = hashSlot pre 0)
  | tail (p i : Nat) (header : U256) (field : p ∈ usdcStringSlots)
      (index : i < tailWords header.toNat) (key : (SStoreKey x).toNat = hashSlot (wordOf p) i)

variable {F x : Frame.Run.Node}

private theorem UsdcStoreKind.separation (kind : UsdcStoreKind F x)
    (apart : UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)]) :
    (SStoreKey x).toNat ≠ usdcImplSlot ∧ (SStoreKey x).toNat ≠ usdcAdminSlot := by
  cases kind with
  | plain small _ _ =>
    exact ⟨Nat.ne_of_lt (lt_trans small (by decide)), Nat.ne_of_lt (lt_trans small (by decide))⟩
  | mapping pre size seen key =>
    have disjoint (name : Bytes) (len : name.length ≠ 64)
        (mem : (name, 0) ∈ [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)]) :
        hashSlot pre 0 ≠ hashSlot name 0 := by
      intro eq
      have same : pre = name := congrArg Prod.fst
        (apart.1 _ (List.mem_append_left _ seen) _ (List.mem_append_right _ mem) eq)
      exact len (same ▸ size)
    rw [key, ← usdcWiringSlots.1, ← usdcWiringSlots.2]
    exact ⟨disjoint _ (by decide +kernel) List.mem_cons_self,
      disjoint _ (by decide +kernel) (List.Mem.tail _ (List.mem_singleton_self _))⟩
  | tail _ _ _ field index key =>
    rw [key]
    exact (stringTail_slot_bounds field index).2

private theorem UsdcStoreKind.plainFields (kind : UsdcStoreKind F x)
    (apart : UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)])
    (small : (SStoreKey x).toNat < usdcPlainSlots) :
    ((SStoreKey x).toNat = 8 → UsdcFrameWellFormed x.start.state.world →
      (SStoreVal x).toNat / 2 ^ 160 % 2 ^ 8 ≠ 0) ∧
    ((SStoreKey x).toNat ∈ usdcStringSlots → StringWordOk (SStoreVal x).toNat) := by
  cases kind with
  | plain _ init string => exact ⟨init, string⟩
  | mapping _ _ seen key =>
    exact (apart.2 _ (List.mem_append_left _ seen) _ small key.symm).elim
  | tail _ _ _ field index key =>
    rw [key] at small
    exact (Nat.not_lt_of_ge (stringTail_slot_bounds field index).1 small).elim

/-- The initialized byte and the three header encodings survive each individual store. -/
theorem UsdcStoreKind.keeps {y : Frame.Run.Node} (kind : UsdcStoreKind F x)
    (apart : UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)])
    (store : IsSStoreNode x) (next : x.parentNext = some y)
    (recipient : x.start.context.recipient = usdc) (formed : UsdcFrameWellFormed x.start.state.world) :
    UsdcFrameWellFormed y.start.state.world := by
  obtain ⟨written, other⟩ := PlaceCarry.sstore_post_world store next recipient
  have field (n : Nat) (hn : n < usdcPlainSlots) (P : Nat → Prop)
      (prior : P (sload usdc x.start.state.world n))
      (updated : (SStoreKey x).toNat = n → P (SStoreVal x).toNat) :
      P (sload usdc y.start.state.world n) := by
    have bound := lt_trans hn (by decide : usdcPlainSlots < 2 ^ 256)
    by_cases eq : n.toU256 = SStoreKey x
    · unfold sload
      rw [eq, written]
      apply updated
      rw [← eq, U256.toNat_toU256_of_lt bound]
    · unfold sload
      rw [other _ eq]
      exact prior
  have string (n : Nat) (hn : n < usdcPlainSlots) (hs : n ∈ usdcStringSlots)
      (prior : StringWordOk (sload usdc x.start.state.world n)) :
      StringWordOk (sload usdc y.start.state.world n) := by
    refine field n hn _ prior fun eq => ?_
    exact (kind.plainFields apart (eq.symm ▸ hn)).2 (eq.symm ▸ hs)
  refine ⟨field 8 (by decide) (fun v => v / 2 ^ 160 % 2 ^ 8 ≠ 0) formed.1 ?_,
    string 4 (by decide) (by decide) formed.2.1, string 5 (by decide) (by decide) formed.2.2.1,
    string 7 (by decide) (by decide) formed.2.2.2⟩
  intro eq
  exact (kind.plainFields apart (by rw [eq]; decide)).1 eq formed

/-- The common obligation for a version's deployed storage walk, including interrupted runs. -/
def UsdcStoresClassified (codes : UsdcCodes) (I : UsdcVersion) : Prop :=
  ∀ fork F, UsdcForkScope fork → UsdcRuns codes I fork F →
    UsdcFrameWellFormed F.start.state.world →
    UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)] →
    SpineSStoreP F (UsdcStoreKind F)

/-- Each classified implementation supplies both per-store obligations for the history. -/
theorem UsdcStoresClassified.proxy {codes : UsdcCodes} {I : UsdcVersion}
    (walk : UsdcStoresClassified codes I) :
    UsdcSlotsUntouched codes I ∧ UsdcStoresKeepWellFormed codes I := by
  constructor
  · intro fork F scope runs start apart x member store
    obtain ⟨impl, admin⟩ := (walk fork F scope runs start apart x member store).separation apart
    constructor
    · intro same
      exact impl (by rw [same, U256.toNat_toU256_of_lt (by decide)])
    · intro same
      exact admin (by rw [same, U256.toNat_toU256_of_lt (by decide)])
  · intro fork F scope runs start apart x member store formed y next
    have recipient : F.start.context.recipient = usdc := beq_iff_eq.mp runs.runsAs
    exact (walk fork F scope runs start apart x member store).keeps apart store next
      ((congrArg CallContext.recipient (spine_context F.run x member)).trans recipient) formed

end Blanc.V4.Usdc
