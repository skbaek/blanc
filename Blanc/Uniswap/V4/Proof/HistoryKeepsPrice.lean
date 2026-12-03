import Blanc.Uniswap.V4.Proof.NextWorldsHistory
import Blanc.Uniswap.V4.Proof.SolvencyStepAssembly

/-!
# History discharge of `PriorKeepsPrice`

A hashed pool's nonzero stored price stays nonzero from every boundary to every later one. The
boundary induction carries the ghost invariant together with that relation: a manager segment keeps
the price by `SegmentEffectStatic.priceKept` (the segment rules, applied with the relation's own
instance of `PriorKeepsPrice` at the segment's start), and every other step, an undone child's
return, a rollback, and every step outside manager segments, keeps the manager's persistent words.

At a located segment's start `a` the relation from the frame's entry gives `PriorKeepsPrice`: the
entry is a boundary, the frame's pool base preimage is in the entry's list because the nonzero
`slot0` word there has a typed origin, and the entry's world is the frame's start world
(`priorKeepsPrice_of_rules`).

The relation also keeps the ghost invariant at every earlier boundary, so each earlier segment start
of a located segment's frame, a boundary by `LocatedSegment.priorStart`, carries a related ghost
(`PriorStartsRelated`, `LocatedSegment.priorStartsRelated_of_inv`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- A pool hashed by `t` with a nonzero stored price at `t` has a nonzero stored price at `b`. -/
def PriceKeptTo (hist : History) (p : hist.Place) (L : Finset Bytes) (t b : hist.Place) : Prop :=
  ∀ key, poolPre key ∈ seeded hist p L t → sqrtPrice (hist.world t) key ≠ 0 →
    sqrtPrice (hist.world b) key ≠ 0

/-- Every boundary from `p` up to `t` keeps its prices to `t`. -/
def PricesKeptTo (hist : History) (p : hist.Place) (L : Finset Bytes) (t : hist.Place) : Prop :=
  ∀ t' : hist.Place, p ≤ t' → t' ≤ t → Boundary hist p t' → PriceKeptTo hist p L t' t

/-- The ghost invariant at `b`, with, at every earlier boundary `t`, the ghost invariant there, the
price relation from `t` to `b`, and the price relation from every boundary before `t` to `t`. -/
structure PriceInv (hist : History) (p : hist.Place) (L : Finset Bytes) (b : hist.Place) : Prop where
  ghost : GhostInv hist p L b
  earlier : ∀ t : hist.Place, p ≤ t → t ≤ b → Boundary hist p t →
    GhostInv hist p L t ∧ PriceKeptTo hist p L t b ∧ PricesKeptTo hist p L t

theorem PriceKeptTo.refl (hist : History) (p : hist.Place) (L : Finset Bytes) (t : hist.Place) :
    PriceKeptTo hist p L t t :=
  fun _ _ h => h

theorem PriceKeptTo.trans {hist : History} {p : hist.Place} {L : Finset Bytes} {t a b : hist.Place}
    (hta : t ≤ a) (h1 : PriceKeptTo hist p L t a) (h2 : PriceKeptTo hist p L a b) :
    PriceKeptTo hist p L t b :=
  fun key hk hne => h2 key (seeded_mono L hta _ hk) (h1 key hk hne)

/-- Equal persistent words keep every price. -/
theorem PriceKeptTo.of_sload {hist : History} {p : hist.Place} {L : Finset Bytes} {a b : hist.Place}
    (hw : ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k) :
    PriceKeptTo hist p L a b :=
  fun key _ hne => by
    unfold sqrtPrice slot0 at hne ⊢
    rwa [hw]

/-- **`PriorKeepsPrice` at a place of a located segment's frame**, from the origins at the frame's
entry and the price relation from the entry to the place. -/
theorem LocatedSegment.priorKeepsPrice_at {hist : History} {p q a b entry t : hist.Place}
    {L : Finset Bytes} {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m x : Frame.Run.Node}
    (seg : LocatedSegment hist p a b entry v prev n m) (hap : HashesApart hist p q L)
    (het : entry ≤ t) (htq : t ≤ q) (hw : hist.world t = nodeWorldN x)
    (orig : PersistentOriginsKept hist p entry) (kept : PriceKeptTo hist p L entry t) :
    PriorKeepsPrice v.node x (seeded hist p L t) := by
  intro hpre hentry
  have wE : hist.world entry = v.node.start.state.world :=
    visit_world hist entry.val (hist.pt entry) v (getElem?_pt hist entry) seg.entryVisit
  have apart : PreApart (seeded hist p L t ++ constantPres) := preApart_seeded hap htq
  have memP : poolPre (frameKey v.node) ∈ seeded hist p L t ++ constantPres := List.mem_append_left _ hpre
  have hz : sload manager (hist.world entry) (hashSlot (poolPre (frameKey v.node)) 0) ≠ 0 := by
    intro h0
    apply hentry
    rw [← wE]
    change bits (sload manager (hist.world entry) (hashSlot (poolPre (frameKey v.node)) 0)) 0 160 = 0
    rw [h0]
    exact bits_zero _ _
  have hentrySeeded : poolPre (frameKey v.node) ∈ seeded hist p L entry := by
    rcases orig _ (hashSlot_lt _ _) hz with low | ⟨x, hx, off, hoff, heq, _⟩
    · exact absurd rfl (apart.2 _ memP 0 (mem_slotOffsets (by decide)) _ low)
    · have memX : x ∈ seeded hist p L t ++ constantPres :=
        List.mem_append_left _ (seeded_mono L het _ (List.mem_append_right _ hx))
      obtain ⟨rfl, -⟩ := apart.1 _ memP _ memX 0 (mem_slotOffsets (by decide)) off (mem_slotOffsets hoff) heq
      exact List.mem_append_right _ hx
  have := kept _ hentrySeeded (by rw [wE]; exact hentry)
  rwa [hw] at this

/-- **`PriorKeepsPrice` at a located segment from the price relation at its start.** -/
theorem LocatedSegment.priorKeepsPrice_of_inv {hist : History} {p q a b entry : hist.Place}
    {L : Finset Bytes} {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (seg : LocatedSegment hist p a b entry v prev n m) (hap : HashesApart hist p q L) (hbq : b ≤ q)
    (inv : PriceInv hist p L a) : PriorKeepsPrice v.node n (seeded hist p L a) := by
  obtain ⟨ghost, kept, -⟩ := inv.earlier entry seg.fromRoot seg.entry_le seg.entryBoundary
  exact seg.priorKeepsPrice_at hap seg.entry_le (le_trans seg.link.le hbq) seg.link.worldA ghost.origins kept

/-- **`PriorStartsRelated` at a located segment from the price relation at its start.** Each earlier
segment start of the frame sits at a boundary `t` (`LocatedSegment.priorStart`), where the relation
holds the ghost invariant and the price relation from the frame's entry; the list is `t`'s seeded
list. -/
theorem LocatedSegment.priorStartsRelated_of_inv {hist : History} {p q a b entry : hist.Place}
    {L : Finset Bytes} {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (seg : LocatedSegment hist p a b entry v prev n m) (hap : HashesApart hist p q L) (hbq : b ≤ q)
    (ha : Boundary hist p a) (inv : PriceInv hist p L a) : PriorStartsRelated v.node n := by
  intro prev₀ n₀ start before
  obtain ⟨t, het, hta, ht, hw, hashes⟩ := seg.priorStart ha start before
  obtain ⟨ghost, -, keptTo⟩ := inv.earlier t (le_trans seg.fromRoot het) hta ht
  obtain ⟨ghostE, -, -⟩ := inv.earlier entry seg.fromRoot seg.entry_le seg.entryBoundary
  obtain ⟨G₀, hrel⟩ := ghost.ghost
  have haq : a ≤ q := le_trans seg.link.le hbq
  refine ⟨seeded hist p L t, G₀, fun P hP x hx => List.mem_append_right _ (hashes P hP x hx),
    seg.priorKeepsPrice_at hap het (le_trans hta haq) hw ghostE.origins
      (keptTo entry seg.fromRoot het seg.entryBoundary), by rw [← hw]; exact hrel, ?_⟩
  intro hashedN hprice
  obtain ⟨hk, hp⟩ := mem_poolKeysOf_iff.mp (hashedN _ (seg.priorSpineHashes_seeded L))
  have apart : PreApart (seeded hist p L a ++ constantPres) := preApart_seeded hap haq
  have hz : sload manager (hist.world t) (hashSlot (poolPre (frameKey v.node)) 0) ≠ 0 := by
    intro h0
    apply hprice
    rw [← hw]
    change bits (sload manager (hist.world t) (hashSlot (poolPre (frameKey v.node)) 0)) 0 160 = 0
    rw [h0]
    exact bits_zero _ _
  have hsub : ∀ x ∈ spanPre manager hist p t, x ∈ seeded hist p L a ++ constantPres := fun x hx =>
    List.mem_append_left _ (seeded_mono L hta _ (List.mem_append_right _ hx))
  obtain ⟨hk₀, hp₀⟩ := (ghost.origins _ (hashSlot_lt _ _) hz).poolId_mem_at apart hsub
    (List.mem_append_left _ hp) (List.mem_append_left _ hk) (mem_slotOffsets (by decide))
  exact mem_poolKeysOf_iff.mpr ⟨List.mem_append_right _ hk₀, List.mem_append_right _ hp₀⟩

/-- The relation across one step, given the price kept from `a` to `b`. -/
private theorem PriceInv.step {hist : History} {p a b : hist.Place} {L : Finset Bytes}
    (inv : PriceInv hist p L a) (hnext : NextBoundary hist p a b) (ghost : GhostInv hist p L b)
    (price : PriceKeptTo hist p L a b) : PriceInv hist p L b := by
  have before : ∀ t : hist.Place, t < b → Boundary hist p t → t ≤ a := fun t hlt ht => by
    by_contra hn
    exact hnext.2.2 t (lt_of_not_ge hn) hlt ht
  have keptB : PricesKeptTo hist p L b := fun t hpt htb ht => by
    rcases eq_or_lt_of_le htb with rfl | hlt
    · exact PriceKeptTo.refl _ _ _ _
    · exact (inv.earlier t hpt (before t hlt ht) ht).2.1.trans (before t hlt ht) price
  refine ⟨ghost, fun t hpt htb ht => ?_⟩
  rcases eq_or_lt_of_le htb with rfl | hlt
  · exact ⟨ghost, PriceKeptTo.refl _ _ _ _, keptB⟩
  · obtain ⟨g, k, kk⟩ := inv.earlier t hpt (before t hlt ht) ht
    exact ⟨g, k.trans (before t hlt ht) price, kk⟩

/-- An undone step keeps the manager's persistent words. -/
private theorem undo_price {hist : History} {p a b : hist.Place} {L : Finset Bytes}
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (ha : Boundary hist p a) (hnext : NextBoundary hist p a b)
    (hres : (hist.pt b).restored = true) : PriceKeptTo hist p L a b := by
  cases hc : (hist.pt b).closes
  · obtain ⟨-, -, hw⟩ := rollback_site hr hpa ha hnext hc hres
    exact PriceKeptTo.of_sload (fun k => by rw [hw])
  · obtain ⟨w, f, cr, raw, pc, st, hva, hhead, hcom, hka, hwa, hwb, -, -⟩ := undo_site hr hpa ha hnext hc hres
    obtain ⟨ht, hacc⟩ := undo_accounts_all hist a b w f cr raw pc st hva hhead hcom hka hwa hwb
    exact PriceKeptTo.of_sload (wordsEq_of_accounts ht (hacc manager).1).1

/-- **The joint step**: the ghost invariant and the price relation across one boundary step. -/
private theorem priceInv_step (hrules : SegmentRulesDone) {hist : History} (hcov : UnderManagerForks hist)
    {p q a b : hist.Place}
    {L : Finset Bytes} (rooted : ManagerRooted hist p) (hap : HashesApart hist p q L) (hpa : p ≤ a)
    (bound : Boundary hist p a) (next : NextBoundary hist p a b) (hbq : b ≤ q)
    (inv : PriceInv hist p L a) : PriceInv hist p L b := by
  have hwalk := solvency_owed_facts.1
  cases restored : (hist.pt b).restored with
  | true =>
    exact inv.step next (stepUndo_ghost restored rooted hpa bound next hbq hap inv.ghost)
      (undo_price rooted hpa bound next restored)
  | false =>
    by_cases same : SameManagerFrame hist a b
    · obtain ⟨entry, v, prev, n, m, located⟩ := segLink_of_same_manager hcov rooted hpa bound next restored same
        (Owed.manager_frames hwalk.1) hwalk.2.1 hwalk.2.2
      obtain ⟨hframe, hfin, hstatic, hsize⟩ := located.frameFacts hcov rooted hwalk.1
      have keepPrice := located.priorKeepsPrice_of_inv hap hbq inv
      have starts := located.priorStartsRelated_of_inv hap hbq bound inv
      have recipients := history_recipients hist entry v located.entryVisit
      have codeB := Owed.manager_stored_code_statement hist hcov p b rooted (le_trans hpa located.link.le)
      have ghost := segment_ghost hrules hframe hfin hstatic hsize located.start located.finish rooted hpa hbq hap
        located.link located.priorSpineHashes (located.priorCallsKeepUnlocked hcov rooted hap hbq) keepPrice
        starts recipients inv.ghost codeB
      obtain ⟨G, hrel⟩ := inv.ghost.ghost
      obtain ⟨hpS, hfS, -, -⟩ := located.link.antecedents rooted hpa hbq hap inv.ghost.kept
      have codeN : ((nodeWorldN n).state.get manager).code.size ≠ 0 :=
        located.link.worldA ▸ inv.ghost.code.size_ne
      have parseS := (located.link.parseInputs hbq hap inv.ghost.origins).1
      have hrelA : RelOn (seeded hist p L a) (nodeWorldN n) G := by rw [← located.link.worldA]; exact hrel
      obtain ⟨_, _, eff⟩ := hrules v.node (seeded hist p L a) prev n m G hframe hfin hstatic hsize located.start
        located.finish (PriorFrameHashes.prepend (F := v.node) (n := n) located.priorSpineHashes _) (located.priorCallsKeepUnlocked hcov rooted hap hbq)
        keepPrice starts recipients codeN hpS hfS parseS hrelA
      refine inv.step next ghost (fun key hk hne => ?_)
      rw [located.link.worldB]
      rw [located.link.worldA] at hne
      exact eff.priceKept key hk hne
    · have cfg : OtherConfig hist p a b :=
        ⟨hcov, rooted, hpa, bound, next_boundary_succ rooted next restored same, restored, same⟩
      have hab := le_of_lt next.1
      rcases nextWorlds_history hist p a b cfg inv.ghost.code with ⟨hw, hc⟩ | ⟨_, _, hs, ht, hc⟩
      · exact inv.step next (stepNext_ghost rooted hpa hab hbq hap inv.ghost hw hc)
          (PriceKeptTo.of_sload hw.1)
      · exact inv.step next (ghostInv_drop rooted hpa hab hbq hap
          (parseZero_seeded hab hbq hap inv.ghost.origins) inv.ghost hs ht hc) (PriceKeptTo.of_sload hs)

/-- **The price relation at every boundary**, with the ghost invariant, from the segment rules. -/
theorem priceInv_of_rules (hrules : SegmentRulesDone) {hist : History} (hcov : UnderManagerForks hist)
    {p q : hist.Place}
    {L : Finset Bytes} (rooted : ManagerRooted hist p) (hap : HashesApart hist p q L) :
    ∀ b : hist.Place, p ≤ b → b ≤ q → Boundary hist p b → PriceInv hist p L b := by
  have base : PriceInv hist p L p := by
    have g := ghostBase hist p q L rooted hap
    refine ⟨g, fun t hpt htp _ => ?_⟩
    obtain rfl := le_antisymm htp hpt
    refine ⟨g, PriceKeptTo.refl _ _ _ _, fun t' hpt' ht't _ => ?_⟩
    obtain rfl := le_antisymm ht't hpt'
    exact PriceKeptTo.refl _ _ _ _
  exact boundary_induction (q := q) _ base fun a b hpa had hnext hbq ha =>
    priceInv_step hrules hcov rooted hap hpa had hnext hbq ha

/-- **`PriorKeepsPriceStatement` from the segment rules.** -/
theorem priorKeepsPrice_of_rules (hrules : SegmentRulesDone) : PriorKeepsPriceStatement := by
  intro hist hcov p q a b entry L v prev n m seg rooted hap hbq hba hpa
  have inv := priceInv_of_rules hrules hcov rooted hap a hpa (le_trans seg.link.le hbq) hba
  exact ⟨seg.priorKeepsPrice_of_inv hap hbq inv, seg.priorStartsRelated_of_inv hap hbq hba inv⟩

end Blanc.V4.Proof
