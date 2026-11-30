import Blanc.Uniswap.V4.Proof.SolvencyStatements
import Blanc.Uniswap.V4.Proof.OwedEncoding
import Blanc.Uniswap.V4.CreationCodeEq
import Blanc.Chain.SiteFacts
import Mathlib.Order.Interval.Finset.Nat

/-!
# The solvency induction, conditional on the interface: what is proved (history parts D, D3)

Goal `blanc-uniswap-line-v1`. Statements in `SolvencyStatements.lean`. Proved here, over the seeded
preimages and the strengthened invariant:

* the base (`solvBase_token`, `solvBase_ether`, `ghostBase`): at the root every word of a seed is
  zero (the storage holds the owner alone at a plain slot, the transient storage is empty), so the
  book over the seeds is zero and the empty ghost is related; the stack's lock facts hold (no
  manager site is open, and an entry opened at the root, by a frame not running as the manager, is
  entered on the root's locked transient storage: `checkpoint_locked_of_site`);
* the step from its three cases (`step_token_of_cases`, `step_ether_of_cases`);
* the induction from base and step (`induction_token_of_step`, `induction_ether_of_step`,
  `induction_ghost_of_step`);
* the ghost at every boundary in fee accrual's order (`ghostAt_of_induction`);
* the targets from the induction and H4 (`solvent_of_induction`, `solvent_ether_of_induction`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-! ## Facts at the root -/

/-- At a rooted place every transient word of the manager below `2^256` reads zero. -/
theorem tload_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) {k : Nat}
    (hk : k < 2 ^ 256) : tload manager (hist.world p) k = 0 := hr.1.2.2 k hk

theorem hashSlot_lt (x : Bytes) (j : Nat) : hashSlot x j < 2 ^ 256 := Nat.mod_lt _ (by norm_num only)

/-- At a rooted place the manager is locked. -/
theorem locked_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) : Locked (hist.world p) :=
  tload_root hr (Nat.mod_lt _ (by norm_num only))

/-- The deployed runtime is not empty. -/
theorem managerCode_size_ne : managerCode.size ≠ 0 := by
  rw [managerCode_eq_returned]
  show returnedRuntime.length ≠ 0
  unfold returnedRuntime
  rw [List.length_append, List.length_append, show (addrWord manager).length = 32 from U256.length_toBytes _]
  omega

/-- At a rooted place the manager's account is protected (it holds code). -/
theorem protected_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) :
    (hist.world p).state.Protected manager := by
  refine Or.inr ?_
  have hc : (hist.world p).state.getCode manager = managerCode := hr.1.1
  unfold State.getCode at hc
  rw [hc]
  exact managerCode_size_ne

/-- Where the manager's code persists, it is nonempty. -/
theorem ManagerCoded.size_ne {hist : History} {q : hist.Place} (h : ManagerCoded hist q) :
    ((hist.world q).state.get manager).code.size ≠ 0 := by
  have hc : (hist.world q).state.getCode manager = managerCode := h
  unfold State.getCode at hc
  rw [hc]
  exact managerCode_size_ne

/-- Where the manager's code persists, its account is protected. -/
theorem ManagerCoded.prot {hist : History} {q : hist.Place} (h : ManagerCoded hist q) :
    (hist.world q).state.Protected manager := Or.inr h.size_ne

/-- The manager's code persists across two places whose worlds agree on its code. -/
theorem ManagerCoded.of_code {hist : History} {a b : hist.Place} (h : ManagerCoded hist a)
    (he : ((hist.world b).state.get manager).code = ((hist.world a).state.get manager).code) :
    ManagerCoded hist b := by
  unfold ManagerCoded State.getCode at h ⊢
  rw [he, h]

/-- The seeds are off the plain slots. -/
theorem seed_ne_plain {hist : History} {p q : hist.Place} {L : Finset Bytes} (hs : HashesApart hist p q L)
    {x : Bytes} (hx : x ∈ L.toList) {i : Nat} (hi : i ∈ slotOffsets) {n : Nat} (hn : n < plainSlots) :
    hashSlot x i ≠ n :=
  hs.2 x (List.mem_append_left _ (List.mem_append_right _ hx)) i hi n hn

/-- **At the root every word of a seed is zero**, persistent and transient. -/
theorem seed_zero_root {hist : History} {p q : hist.Place} {L : Finset Bytes} (hr : ManagerRooted hist p)
    (hs : HashesApart hist p q L) {x : Bytes} (hx : x ∈ L.toList) {i : Nat} (hi : i ∈ slotOffsets) :
    sload manager (hist.world p) (hashSlot x i) = 0 ∧ tload manager (hist.world p) (hashSlot x i) = 0 := by
  refine ⟨?_, tload_root hr (hashSlot_lt x i)⟩
  rcases hr.1.2.1 (hashSlot x i) (hashSlot_lt x i) with h | h
  · exact absurd h (seed_ne_plain hs hx hi (by unfold ownerSlot plainSlots; omega))
  · exact h

theorem mem_slotOffsets {i : Nat} (hi : i < 8) : i ∈ slotOffsets :=
  List.mem_append_left _ (List.mem_range.mpr hi)

theorem bits_zero (lo n : Nat) : bits 0 lo n = 0 := by
  unfold bits
  rw [Nat.zero_div, Nat.zero_mod]

/-- At a rooted place the seeded preimages are the seeds. -/
theorem seeded_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) (L : Finset Bytes) :
    seeded hist p L p = L.toList := by
  unfold seeded
  rw [spanPre_root hr, List.append_nil]

/-- The empty ghost has no potential. -/
theorem emptyGhost_potential (key : PoolKey) (i : Fin 2) : (emptyGhost key).potential i = 0 := by
  unfold emptyGhost Blanc.CL.Model.Pool.potential
  exact Finset.sum_empty

/-- **The book over the seeds is zero at the root.** -/
theorem book_root {hist : History} {p q : hist.Place} {L : Finset Bytes} (hr : ManagerRooted hist p)
    (hs : HashesApart hist p q L) (c : Address) : book L.toList (hist.world p) emptyGhost c = 0 := by
  unfold book
  have h1 : ((claimHoldersOf L.toList).map fun h =>
      if claimOuterPre h c ∈ L.toList then (claimBalance (hist.world p) c h : ℚ) else 0).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hy
    by_cases hm : claimOuterPre h c ∈ L.toList
    · rw [ite_eq_left hm]
      unfold claimBalance
      rw [(seed_zero_root hr hs hm (mem_slotOffsets (by omega))).1, Nat.cast_zero]
    · rw [ite_eq_right hm]
  have h2 : (if feesPre c ∈ L.toList then (protocolFeesAccrued (hist.world p) c : ℚ) else 0) = 0 := by
    by_cases hm : feesPre c ∈ L.toList
    · rw [ite_eq_left hm]
      unfold protocolFeesAccrued
      rw [(seed_zero_root hr hs hm (mem_slotOffsets (by omega))).1, Nat.cast_zero]
    · rw [ite_eq_right hm]
  have h4 : ((deltaAccountsOf L.toList c).map fun a => (delta (hist.world p) a c : ℚ)).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    unfold delta
    rw [tload_root hr (hashSlot_lt _ _)]
    rfl
  rw [h1, h2, h4, zero_add, zero_add, add_zero]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨key, -, rfl⟩ := List.mem_map.mp hy
  rcases key.side c with _ | i
  · rfl
  · exact emptyGhost_potential key i

theorem wrapI_zero (n : Nat) : Blanc.CL.wrapI n 0 = 0 := by
  unfold Blanc.CL.wrapI
  rw [Int.zero_emod, ite_eq_left (by positivity)]

theorem poolBase_add (key : PoolKey) (j : Nat) : (poolBase key + j) % 2 ^ 256 = hashSlot (poolPre key) j := by
  unfold poolBase hashSlot
  rw [Nat.mod_add_mod, Nat.add_zero]

/-- **An uninitialised pool from zero words**: the masked words of a pool read zero when every
word of each of its masked records (base, ticks, bitmap words, positions) reads zero. -/
theorem poolUninit_of_zero {S : List Bytes} {w : World} {key : PoolKey}
    (hpool : poolPre key ∈ S → ∀ j < 8, sload manager w (hashSlot (poolPre key) j) = 0)
    (htick : ∀ t, tickPre key t ∈ S → ∀ j < 8, sload manager w (hashSlot (tickPre key t) j) = 0)
    (hbitmap : ∀ pos, bitmapPre key pos ∈ S → sload manager w (hashSlot (bitmapPre key pos) 0) = 0)
    (hposition : ∀ k, positionPre (posOf key k) ∈ S →
      ∀ j < 8, sload manager w (hashSlot (positionPre (posOf key k)) j) = 0) :
    PoolUninit (viewOn S w key) (poolStoreOn S w key).positions where
  sqrtPrice := by
    show (if poolPre key ∈ S then sqrtPrice w key else 0) = 0
    split
    · rename_i hm
      unfold sqrtPrice slot0 poolBase
      rw [hpool hm 0 (by omega)]
      exact bits_zero _ _
    · rfl
  liquidity := by
    show (if poolPre key ∈ S then liquidity w key else 0) = 0
    split
    · rename_i hm
      unfold liquidity
      rw [poolBase_add, hpool hm 3 (by omega)]
      exact bits_zero _ _
    · rfl
  global0 := by
    show (if poolPre key ∈ S then feeGrowthGlobal w key 0 else 0) = 0
    split
    · rename_i hm
      unfold feeGrowthGlobal
      rw [Nat.add_assoc, poolBase_add]
      exact hpool hm _ (by decide)
    · rfl
  global1 := by
    show (if poolPre key ∈ S then feeGrowthGlobal w key 1 else 0) = 0
    split
    · rename_i hm
      unfold feeGrowthGlobal
      rw [Nat.add_assoc, poolBase_add]
      exact hpool hm _ (by decide)
    · rfl
  ticks := fun t => by
    show (if tickPre key t ∈ S then tickInfo w key t else ⟨0, 0, 0, 0⟩) = ⟨0, 0, 0, 0⟩
    split
    · rename_i hm
      unfold tickInfo
      dsimp only
      rw [htick t hm 0 (by omega), htick t hm 1 (by omega), htick t hm 2 (by omega), bits_zero,
        bits_zero, Nat.cast_zero, wrapI_zero]
    · rfl
  bitmap := fun pos => by
    show (if bitmapPre key pos ∈ S then bitmapWord w key pos else 0) = 0
    split
    · rename_i hm
      exact hbitmap pos hm
    · rfl
  positions := fun k => by
    unfold poolStoreOn
    dsimp only
    split
    · rename_i hm
      unfold positionLiquidity positionLast
      rw [hposition k hm.1 0 (by omega), bits_zero,
        show (1 + (0 : Fin 2).val) = 1 from rfl, show (1 + (1 : Fin 2).val) = 2 from rfl,
        hposition k hm.1 1 (by omega), hposition k hm.1 2 (by omega)]
    · rfl

/-- **The empty ghost is related to the root's world over the seeds** (every pool uninitialised). -/
theorem relOn_root {hist : History} {p q : hist.Place} {L : Finset Bytes} (hr : ManagerRooted hist p)
    (hs : HashesApart hist p q L) : RelOn L.toList (hist.world p) emptyGhost := by
  intro key _
  have z {x : Bytes} (hm : x ∈ L.toList) (j : Nat) (hj : j < 8) :
      sload manager (hist.world p) (hashSlot x j) = 0 :=
    (seed_zero_root hr hs hm (mem_slotOffsets hj)).1
  exact Or.inr ⟨poolUninit_of_zero (fun hm => z hm) (fun _ hm => z hm) (fun _ hm => z hm 0 (by omega))
    (fun _ hm => z hm), emptyGhost_potential key⟩

/-- The lock facts at a rooted place: the count and every delta word read zero. -/
theorem lockFacts_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) (L : Finset Bytes) :
    LockFacts hist p L p where
  count := by
    have h1 : deltaCount (hist.world p) = 0 := tload_root hr (Nat.mod_lt _ (by norm_num only))
    rw [h1]
    unfold nonzeroDeltas
    rw [List.filter_eq_nil_iff.mpr fun x _ => by
      rw [tload_root hr (hashSlot_lt x 0)]; exact fun h => (of_decide_eq_true h) rfl]
    rfl
  lockedZero := fun _ x _ => tload_root hr (hashSlot_lt x 0)

/-! ## The stack's lock facts -/

/-- An entry sited in a frame not running as the manager has no pending amount. -/
theorem pendingAmount_of_not_manager {e : Open} (h : RunsAs manager e.siteCtx = false) (c : Address) :
    pendingAmount c e = 0 := by
  unfold pendingAmount
  dsimp only
  rw [ite_eq_left h]

theorem mem_counted {s : Scan} {e : Open} (he : e ∈ counted s) : e ∈ s.stack ++ s.closed := by
  rcases List.mem_append.mp he with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_of_mem_filter h)

/-- **While locked nothing counted is unposted** (part D's `lockedQuiet`, from clause (i)). -/
theorem effUnposted_locked {hist : History} {tok : Address} {bal : World → Nat} {p q : hist.Place}
    (h : StackLocks hist tok bal p q) (hl : Locked (hist.world q)) (c : Address) :
    effUnposted hist tok bal p q c = 0 := by
  unfold effUnposted
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact h.lockedPending hl e he c

/-- **A call sited at a locked place, in a frame not running as the manager, is entered locked**:
the spawning step keeps the protected manager's transient storage (J1's step form). -/
theorem checkpoint_locked_of_site {hist : History} {j : hist.Place} {v : Frame.Run.Visit} {sp : Spawn}
    (hv : (hist.pt j).visit = some v) (hsp : spawnOf v = some sp)
    (hrun : RunsAs manager v.node.start.context = false) (hp : (hist.world j).state.Protected manager)
    (hl : Locked (hist.world j)) : Locked sp.child.checkpoint.world := by
  have hw : hist.world j = v.node.start.state.world :=
    visit_world hist j.val (hist.pt j) v (getElem?_pt hist j) hv
  have hne : v.node.start.context.recipient ≠ manager := fun h => by
    unfold RunsAs at hrun; rw [h, beq_self_eq_true] at hrun; cases hrun
  rw [hw] at hp hl
  have hk := site_keeps manager hsp hne hp
  unfold Locked
  rw [hk.tload_eq]
  exact hl

/-- **The stack's lock facts at the root.** -/
theorem stackLocks_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) (tok : Address)
    (bal : World → Nat) : StackLocks hist tok bal p p where
  lockedPending := fun _ e he c =>
    pendingAmount_of_not_manager (scanQuietRoot hist tok bal p hr e (mem_counted he)) c
  belowLocked := fun _ _ _ _ e' he' c =>
    pendingAmount_of_not_manager
      (scanQuietRoot hist tok bal p hr e' (List.mem_append_left _ (List.mem_of_mem_drop he'))) c
  noFrameLocked := fun _ => locked_root hr
  outermostLocked := by
    intro i e hi hpe _ hbelow
    have hmem : e ∈ (scan hist tok bal p p).stack := List.mem_of_getElem? hi
    have hself : e ∈ (scan hist tok bal p p).stack.drop i := by
      rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hi).1]
      rw [(List.getElem?_eq_some_iff.mp hi).2]
      exact List.mem_cons_self ..
    obtain ⟨-, -, hprov, -⟩ := scan_frames manager tok bal p.val hist p
    obtain ⟨hle, pt, v, hpt, hv, hsp, hctx⟩ := hprov e (List.mem_append_left _ hmem)
    have hsite : e.site = p.val := le_antisymm hle hpe
    rw [hsite, getElem?_pt hist p, Option.some.injEq] at hpt
    subst hpt
    refine checkpoint_locked_of_site hv hsp ?_ (protected_root hr) (locked_root hr)
    rw [← hctx]
    exact hbelow e hself

/-! ## The base -/

/-- At a rooted place nothing counted is unposted. -/
theorem effUnposted_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) (tok : Address)
    (bal : World → Nat) (c : Address) : effUnposted hist tok bal p p c = 0 :=
  effUnposted_locked (stackLocks_root hr tok bal) (locked_root hr) c

/-- **The base for a token** (`SolvBaseTokenStatement`). -/
theorem solvBase_token : SolvBaseTokenStatement := by
  intro hist c p q L hr hs
  refine ⟨hr.1.1, fun _ _ _ => ⟨rfl, rfl⟩, .root hr, lockFacts_root hr L, stackLocks_root hr _ _, emptyGhost, ?_, ?_, ?_⟩
  · rw [seeded_root hr]; exact relOn_root hr hs
  · unfold lhsToken
    rw [seeded_root hr, book_root hr hs, effUnposted_root hr, inProgress_root hr]
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    exact Nat.cast_nonneg _
  · intro hsy
    rw [synced_root hr] at hsy
    exact absurd hsy.symm c.addr_ne_zero

/-- **The base for ether** (`SolvBaseEtherStatement`). -/
theorem solvBase_ether : SolvBaseEtherStatement := by
  intro hist p q L hr hs
  have hfl : etherInFlight hist p = 0 := by
    unfold etherInFlight
    rcases hv : (hist.pt p).visit with _ | v
    · rfl
    · dsimp only
      rw [root_not_manager hr hv]
      rfl
  have hsl : etherSlack hist p = 0 := by
    unfold etherSlack
    rcases hv : (hist.pt p).visit with _ | v
    · rfl
    · dsimp only
      rw [root_not_manager hr hv]
      exact ite_eq_right (fun h => absurd h.2 Bool.false_ne_true)
  refine ⟨hr.1.1, fun _ _ _ => ⟨rfl, rfl⟩, .root hr, lockFacts_root hr L, stackLocks_root hr _ _, emptyGhost, ?_, ?_⟩
  · rw [seeded_root hr]; exact relOn_root hr hs
  · unfold lhsEther
    rw [seeded_root hr, book_root hr hs, effUnposted_root hr, hfl, hsl]
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    exact Nat.cast_nonneg _

/-- **The base for the ghost** (`GhostBaseStatement`). -/
theorem ghostBase : GhostBaseStatement := by
  intro hist p q L hr hs
  refine ⟨hr.1.1, fun _ _ _ => ⟨rfl, rfl⟩, .root hr, emptyGhost, ?_⟩
  rw [seeded_root hr]
  exact relOn_root hr hs

/-! ## The step from its cases -/

/-- The token step, from its three cases. -/
theorem step_token_of_cases {rules : Prop} (hs : StepSegmentTokenStatement rules) (hu : StepUndoTokenStatement rules)
    (ho : StepOtherTokenStatement rules) : StepTokenStatement rules := by
  intro hI hO hist hcov c p q a b L
  by_cases hm : SameManagerFrame hist a b
  · exact hs hI hO hist hcov c p q a b L hm
  · cases hr : (hist.pt b).restored
    · exact ho hI hO hist hcov c p q a b L hm hr
    · exact hu hI hO hist c p q a b L hm hr

/-- The ether step, from its three cases. -/
theorem step_ether_of_cases {rules : Prop} (hs : StepSegmentEtherStatement rules) (hu : StepUndoEtherStatement rules)
    (ho : StepOtherEtherStatement rules) : StepEtherStatement rules := by
  intro hI hO hist hcov p q a b L
  by_cases hm : SameManagerFrame hist a b
  · exact hs hI hO hist hcov p q a b L hm
  · cases hr : (hist.pt b).restored
    · exact ho hI hO hist hcov p q a b L hm hr
    · exact hu hI hO hist p q a b L hm hr

/-! ## The induction -/

/-- Below a boundary `b` after `p`, the greatest boundary at or after `p` is followed by `b`. -/
theorem exists_prev_boundary {hist : History} {p b : hist.Place} (hpb : p < b) (hb : Boundary hist p b) :
    ∃ a : hist.Place, p ≤ a ∧ a < b ∧ Boundary hist p a ∧ NextBoundary hist p a b := by
  let A : Finset hist.Place := Finset.univ.filter fun j => p ≤ j ∧ j < b ∧ Boundary hist p j
  have hpA : p ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl p, hpb, Or.inl rfl⟩
  have hne : A.Nonempty := ⟨p, hpA⟩
  have haA := (Finset.mem_filter.mp (A.max'_mem hne)).2
  refine ⟨A.max' hne, haA.1, haA.2.1, haA.2.2, haA.2.1, hb, fun j hj hjb hbj => ?_⟩
  have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans haA.1 (le_of_lt hj), hjb, hbj⟩
  exact absurd (A.le_max' j hjA) (not_le.mpr hj)

/-- **Induction over the boundaries**, for any invariant: from the invariant at `p` and the step
from each boundary to the next, the invariant at every boundary from `p` to `q`. -/
theorem boundary_induction {hist : History} {p q : hist.Place} (I : hist.Place → Prop) (h0 : I p)
    (hs : ∀ a b : hist.Place, p ≤ a → Boundary hist p a → NextBoundary hist p a b → b ≤ q → I a → I b) :
    ∀ b : hist.Place, p ≤ b → b ≤ q → Boundary hist p b → I b := by
  intro b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    intro hpb hbq hbd
    rcases eq_or_lt_of_le hpb with heq | hlt
    · rw [← heq]; exact h0
    · obtain ⟨a, hpa, hab, had, hnext⟩ := exists_prev_boundary hlt hbd
      exact hs a b hpa had hnext hbq (ih a hab hpa (le_trans (le_of_lt hab) hbq) had)

/-- **The token induction** from the base and the step. -/
theorem induction_token_of_step {rules : Prop} (hb : SolvBaseTokenStatement) (hs : StepTokenStatement rules) :
    SolvInductionTokenStatement rules := by
  intro hI hO hist hcov c p q L hr _hpq hhon hsep
  exact boundary_induction _ (hb hist c p q L hr hsep) fun a b hpa had hnext hbq ha =>
    hs hI hO hist hcov c p q a b L hr hpa had hnext hbq hhon hsep ha

/-- **The ether induction** from the base and the step. -/
theorem induction_ether_of_step {rules : Prop} (hb : SolvBaseEtherStatement) (hs : StepEtherStatement rules) :
    SolvInductionEtherStatement rules := by
  intro hI hO hist hcov p q L hr _hpq heth hsep
  exact boundary_induction _ (hb hist p q L hr hsep) fun a b hpa had hnext hbq ha =>
    hs hI hO hist hcov p q a b L hr hpa had hnext hbq heth hsep ha

/-- **The ghost induction** from the base and the step. -/
theorem induction_ghost_of_step {rules : Prop} (hb : GhostBaseStatement) (hs : StepGhostStatement rules) :
    GhostInductionStatement rules := by
  intro hI hO hist hcov p q L hr _hpq hsep
  exact boundary_induction _ (hb hist p q L hr hsep) fun a b hpa had hnext hbq ha =>
    hs hI hO hist hcov p q a b L hr hpa had hnext hbq hsep ha

/-! ## The ghost in fee accrual's order -/

theorem mem_poolKeysOf_congr {S S' : List Bytes} (h : ∀ x, x ∈ S ↔ x ∈ S') (key : PoolKey) :
    key ∈ poolKeysOf S ↔ key ∈ poolKeysOf S' := by
  rw [mem_poolKeysOf_iff, mem_poolKeysOf_iff, h key.idPre, h (poolPre key)]

/-- **The relation reads its preimages by membership only.** -/
theorem relOn_congr {S S' : List Bytes} (h : ∀ x, x ∈ S ↔ x ∈ S') {w : World} {G : Ghost}
    (hS : RelOn S w G) : RelOn S' w G := by
  have he : ∀ x, (x ∈ S) = (x ∈ S') := fun x => propext (h x)
  have hv : ∀ key, viewOn S w key = viewOn S' w key := fun key => by
    unfold viewOn
    simp only [he]
  have hp : ∀ key, poolStoreOn S w key = poolStoreOn S' w key := fun key => by
    unfold poolStoreOn
    simp only [he, hv]
  intro key hk
  rw [← hv key, ← hp key]
  exact hS key ((mem_poolKeysOf_congr h key).mpr hk)

/-- **The ghost at every boundary, in fee accrual's order** (`GhostAtBoundaryStatement`). -/
theorem ghostAt_of_induction {rules : Prop} (hg : GhostInductionStatement rules) : GhostAtBoundaryStatement rules := by
  intro hI hO hist hcov p q L hr hs a hpa haq had
  have hpq : p ≤ q := le_trans hpa haq
  obtain ⟨G, hG⟩ := (hg hI hO hist hcov p q L hr hpq hs a hpa haq had).ghost
  refine ⟨G, relOn_congr (fun x => ?_) hG⟩
  unfold seeded
  rw [List.mem_append, List.mem_append]
  exact Or.comm

/-- **The kept words at every boundary** (`UnattributedAtBoundaryStatement`). -/
theorem unattributedAt_of_induction {rules : Prop} (hg : GhostInductionStatement rules) : UnattributedAtBoundaryStatement rules := by
  intro hI hO hist hcov p q L hr hs a hpa haq had
  exact (hg hI hO hist hcov p q L hr (le_trans hpa haq) hs a hpa haq had).kept

/-! ## The targets -/

/-- **`v4_solvent` from the induction and H4**: at an observed locked `q` nothing is unposted and
every touched delta is zero, so the obligations are within the book, the book within the left side,
and the left side within the balance. -/
theorem solvent_of_induction {rules : Prop} (hI : SolvInductionTokenStatement rules) (h4 : ObligationsLeBookStatement) :
    SolventOfInterfaceStatement rules := by
  intro hif hO hist hcov c p q hr hpq hobs hlock hhon holders positions hs
  have inv := hI hif hO hist hcov c p q _ hr hpq hhon hs q hpq (le_refl q) (Or.inr (Or.inr hobs))
  obtain ⟨G, hrel, hle, -⟩ := inv.backed
  have hob := h4 hist c.addr p q holders positions G hr hpq hs inv.kept hrel (inv.lock.lockedZero hlock)
  have hu := effUnposted_locked inv.locks hlock c.addr
  unfold lhsToken at hle
  rw [hu, Int.cast_zero, add_zero] at hle
  have h0 : (0 : ℚ) ≤ (inProgress hist c.addr (fun w => c.balance w manager) p q : ℚ) := Nat.cast_nonneg _
  have hq : (obligations (hist.world q) c.addr holders positions : ℚ) ≤ (c.balance (hist.world q) manager : ℚ) := by
    linarith
  exact_mod_cast hq

/-- **`v4_solvent_ether` from the induction and H4.** -/
theorem solvent_ether_of_induction {rules : Prop} (hI : SolvInductionEtherStatement rules) (h4 : ObligationsLeBookStatement) :
    SolventEtherOfInterfaceStatement rules := by
  intro hif hO hist hcov p q hr hpq hobs hlock heth holders positions hs
  have inv := hI hif hO hist hcov p q _ hr hpq heth hs q hpq (le_refl q) (Or.inr (Or.inr hobs))
  obtain ⟨G, hrel, hle⟩ := inv.backed
  have hob := h4 hist 0 p q holders positions G hr hpq hs inv.kept hrel (inv.lock.lockedZero hlock)
  have hu := effUnposted_locked inv.locks hlock 0
  unfold lhsEther at hle
  rw [hu, Int.cast_zero, add_zero] at hle
  have h0 : (0 : ℚ) ≤ (etherInFlight hist q : ℚ) := Nat.cast_nonneg _
  have h1 : (0 : ℚ) ≤ (etherSlack hist q : ℚ) := Nat.cast_nonneg _
  have hq : (obligations (hist.world q) 0 holders positions : ℚ) ≤ (etherBalance (hist.world q) : ℚ) := by
    linarith
  exact_mod_cast hq

/-- **The token target from its parts**: base proved; the three step cases and H4 owed. -/
theorem solvent_of_parts {rules : Prop} (hs : StepSegmentTokenStatement rules) (hu : StepUndoTokenStatement rules)
    (ho : StepOtherTokenStatement rules) (h4 : ObligationsLeBookStatement) : SolventOfInterfaceStatement rules :=
  solvent_of_induction (induction_token_of_step solvBase_token (step_token_of_cases hs hu ho)) h4

/-- **The ether target from its parts.** -/
theorem solvent_ether_of_parts {rules : Prop} (hs : StepSegmentEtherStatement rules) (hu : StepUndoEtherStatement rules)
    (ho : StepOtherEtherStatement rules) (h4 : ObligationsLeBookStatement) : SolventEtherOfInterfaceStatement rules :=
  solvent_ether_of_induction (induction_ether_of_step solvBase_ether (step_ether_of_cases hs hu ho)) h4

end Blanc.V4.Proof

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-! ## H6, the count fits its word -/

theorem mem_deltaPresOf {S : List Bytes} {x : Bytes} (h : x ∈ deltaPresOf S) : x ∈ S := by
  unfold deltaPresOf at h
  exact List.mem_of_mem_filter (List.mem_dedup.mp h)

/-- **H6** (`CountFitsStatement`): the touched delta words of hash-separated preimages are distinct
words off the plain slots, so fewer than `2^256` of them are nonzero. -/
theorem count_fits : CountFitsStatement := by
  intro S w hS
  unfold nonzeroDeltas
  let T := (deltaPresOf S).filter fun x => decide (tload manager w (hashSlot x 0) ≠ 0)
  have hnd : T.Nodup := (List.nodup_dedup _).filter _
  have h0 : (0 : Nat) ∈ slotOffsets := mem_slotOffsets (by omega)
  have hinj : ∀ x ∈ T, ∀ y ∈ T, hashSlot x 0 = hashSlot y 0 → x = y := fun x hx y hy he =>
    (hS.1 x (mem_deltaPresOf (List.mem_of_mem_filter hx)) y (mem_deltaPresOf (List.mem_of_mem_filter hy))
      0 h0 0 h0 he).1
  have hnd' : (T.map fun x => hashSlot x 0).Nodup := hnd.map_on hinj
  have hsub : (T.map fun x => hashSlot x 0).toFinset ⊆ Finset.Ico plainSlots (2 ^ 256) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    refine Finset.mem_Ico.mpr ⟨?_, hashSlot_lt x 0⟩
    by_contra hlt
    exact hS.2 x (mem_deltaPresOf (List.mem_of_mem_filter hx)) 0 h0 _ (Nat.lt_of_not_le hlt) rfl
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd', List.length_map, Nat.card_Ico] at hc
  show T.length < 2 ^ 256
  unfold plainSlots at hc
  omega

end Blanc.V4.Proof
