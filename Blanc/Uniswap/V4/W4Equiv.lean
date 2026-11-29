import AxiomAudit
import Jaune.Run.History
import Blanc.Uniswap.V4.Solvency
import Blanc.Uniswap.V4.FeeAccrual

/-!
# W4 shared-history equivalence rehearsal (dual-history anchor `10c38c78b`)

Temporarily bridges Blanc's frozen Uniswap v4 headline theorems (`Blanc.V4.v4_solvent`,
`Blanc.V4.v4_solvent_ether`, `Blanc.V4.v4_fees_accrue`) stated over `Blanc.Chain.History`
(`KeptHistory`) to their equivalent statements directly over Jaune's `Jaune.History`
(`Block.Run.IsHistory`) plus `Covered hist := ∀ r ∈ hist.runs, r.fork ∈ Blanc.Chain.forks`.

Both directions (`↔`) are proved at Jaune `10c38c78b` before cutting to `eadc6fcf1` and
retiring `Blanc.Chain.History`.
-/

namespace Blanc.V4.W4Equiv

/-! ### 1. Carrier conversion between `Jaune.History` + `Covered` and `Blanc.Chain.History` -/

/-- The covered-fork predicate moved to `Jaune.History`: every run's selected fork is covered. -/
def Covered (hist : Jaune.History) : Prop :=
  ∀ r ∈ hist.runs, r.fork ∈ Blanc.Chain.forks

/-- View a covered `Jaune.History` as a legacy `Blanc.Chain.History`. -/
def toLegacy (hist : Jaune.History) (hcov : Covered hist) : Blanc.Chain.History where
  cfg := hist.cfg
  start := hist.start
  blocks := hist.runs.map Jaune.Block.Run.toKept
  now := hist.now
  kept := hist.isHistory.toKept
  covered := fun kb hkb => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hkb
    exact hcov r hr

private theorem exists_ofKept {cfg : Jaune.ChainConfig} {start now : Jaune.BlockChain}
    {blocks : List Jaune.KeptBlock} (h : Jaune.IsHistory cfg start blocks now) :
    ∃ runs : List (Jaune.Block.Run cfg),
      runs.map Jaune.Block.Run.toKept = blocks ∧ Jaune.Block.Run.IsHistory cfg start runs now := by
  induction h with
  | refl => exact ⟨[], rfl, .refl⟩
  | @step blocks last _ checked ih =>
    obtain ⟨runs, mapEq, linked⟩ := ih
    let recd := Jaune.Block.Run.ofKept last checked
    refine ⟨runs ++ [recd], ?_, .step linked⟩
    simp only [List.map_append, List.map_singleton, mapEq, recd, Jaune.Block.Run.toKept_ofKept]

private theorem legacy_eq_of_blocks {cfg : Jaune.ChainConfig} {start now : Jaune.BlockChain}
    {b₁ b₂ : List Jaune.KeptBlock}
    {k₁ : Jaune.IsHistory cfg start b₁ now} {k₂ : Jaune.IsHistory cfg start b₂ now}
    {c₁ : ∀ b ∈ b₁, b.fork ∈ Blanc.Chain.forks} {c₂ : ∀ b ∈ b₂, b.fork ∈ Blanc.Chain.forks}
    (hb : b₁ = b₂) :
    (⟨cfg, start, b₁, now, k₁, c₁⟩ : Blanc.Chain.History) =
      ⟨cfg, start, b₂, now, k₂, c₂⟩ := by
  subst hb
  rfl

/-- Every legacy `Blanc.Chain.History` is the image of a covered `Jaune.History`. -/
theorem ofLegacy (h : Blanc.Chain.History) :
    ∃ (hist : Jaune.History) (hcov : Covered hist), toLegacy hist hcov = h := by
  obtain ⟨cfg, start, blocks, now, kept, covered⟩ := h
  obtain ⟨runs, mapEq, linked⟩ := exists_ofKept kept
  let hist : Jaune.History := ⟨cfg, start, runs, now, linked⟩
  have hcov : Covered hist := fun r hr => by
    have hmem : r.toKept ∈ blocks := mapEq ▸ List.mem_map_of_mem hr
    exact covered r.toKept hmem
  refine ⟨hist, hcov, legacy_eq_of_blocks mapEq⟩

/-! ### 2. Native point list & frozen predicates directly over `Jaune.History` -/

/-- Points of a `Jaune.History`, matching `Blanc.Chain.History.points` block by block. -/
def newPoints (hist : Jaune.History) : List Blanc.Chain.Point :=
  Blanc.Chain.tipPoint 0 hist.start.state ::
    hist.runs.zipIdx.flatMap fun (r, i) =>
      Blanc.Chain.opsPoints i r.parent.state r.body.operationResults ++
        [Blanc.Chain.tipPoint (i + 1) r.post.state]

abbrev NewPlace (hist : Jaune.History) := Fin (newPoints hist).length

def newPt (hist : Jaune.History) (q : NewPlace hist) : Blanc.Chain.Point :=
  (newPoints hist).get q

def newWorld (hist : Jaune.History) (q : NewPlace hist) : Jaune.World :=
  (newPt hist q).world

def NewObserved (hist : Jaune.History) (q : NewPlace hist) : Prop :=
  (newPt hist q).tip = true ∨
    ∃ v, (newPt hist q).visit = some v ∧ v.frameStart = true ∧ v.kept = true ∧
      (newPt hist q).rootCommits = true

def NewRooted (a : Jaune.Address) (code : ByteArray) (store : Nat → Nat → Prop)
    (hist : Jaune.History) (p : NewPlace hist) : Prop :=
  Blanc.Chain.Fresh a code store (newWorld hist p) ∧ Blanc.Chain.Quiet a (newPt hist p)

def NewManagerRooted (hist : Jaune.History) (p : NewPlace hist) : Prop :=
  NewRooted Blanc.V4.manager Blanc.V4.managerCode Blanc.V4.OwnerOnly hist p

def NewEtherBelowFrom (hist : Jaune.History) (p : NewPlace hist) : Prop :=
  ∀ (i : Nat) (_h : i < hist.runs.length), (newPt hist p).block ≤ i →
    Blanc.Chain.totalEther hist.runs[i].parent.state +
      Blanc.Chain.withdrawalTotal hist.runs[i].block.withdrawals < 2 ^ 256

def NewHonestOn (m : Jaune.Address) (c : Blanc.Chain.Token) (hist : Jaune.History)
    (p q : NewPlace hist) : Prop :=
  ∀ j : NewPlace hist, p < j → j ≤ q →
    Blanc.Chain.HonestArrival m c p.val
      (Blanc.Chain.scanBefore m c.addr (fun w => c.balance w m) p.val (newPoints hist) j.val)
      (newPt hist j)

def newSpanPre (m : Jaune.Address) (hist : Jaune.History) (p q : NewPlace hist) : List Jaune.Bytes :=
  (((newPoints hist).zipIdx).filter fun (_, j) => p.val ≤ j ∧ j ≤ q.val).filterMap fun (pt, _) =>
    match pt.visit with
    | some v => if Blanc.Chain.RunsAs m v.node.start.context = true then Blanc.Chain.hashedAt? v else none
    | none => none

def NewSlotsApart (m : Jaune.Address) (consts : List Jaune.Bytes) (fixed : Nat)
    (hist : Jaune.History) (p q : NewPlace hist) (listed : List Jaune.Bytes) : Prop :=
  let P := newSpanPre m hist p q ++ listed ++ consts
  (∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ Blanc.Chain.slotOffsets, ∀ j ∈ Blanc.Chain.slotOffsets,
      Blanc.Chain.hashSlot x i = Blanc.Chain.hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ P, ∀ i ∈ Blanc.Chain.slotOffsets, ∀ n < fixed, Blanc.Chain.hashSlot x i ≠ n

def NewHashesApart (hist : Jaune.History) (p q : NewPlace hist)
    (listed : Finset Jaune.Bytes) : Prop :=
  NewSlotsApart Blanc.V4.manager Blanc.V4.constantPres Blanc.V4.plainSlots hist p q listed.toList

def NewTicksInitialisedBetween (hist : Jaune.History) (key : Blanc.V4.PoolKey)
    (r : Blanc.V4.TickRange) (r₁ r₂ : NewPlace hist) : Prop :=
  ∀ t : NewPlace hist, r₁ ≤ t → t ≤ r₂ → (newPt hist t).kept = true →
    0 < (Blanc.V4.tickInfo (newWorld hist t) key r.lo).liquidityGross ∧
      0 < (Blanc.V4.tickInfo (newWorld hist t) key r.hi).liquidityGross

def newCredits (hist : Jaune.History) (key : Blanc.V4.PoolKey) (side : Blanc.V4.Side)
    (p r₁ r₂ : NewPlace hist) : Blanc.CL.Outcome (List Blanc.V4.Credit) :=
  Blanc.V4.seqOutcomes ((((newPoints hist).zipIdx).filter fun (pt, j) =>
      decide (p.val ≤ j) && decide (Blanc.V4.UpdatesBetween (newPoints hist) r₁.val r₂.val j pt)).map
    fun (pt, j) => Blanc.V4.frameCredits (newPoints hist) key side j pt)

/-! ### 3. New statements over `Jaune.History` + `Covered` -/

def v4_solvent_new : Prop :=
  ∀ (hist : Jaune.History), Covered hist →
    ∀ (c : Blanc.Chain.Token) (p q : NewPlace hist),
      NewManagerRooted hist p → p ≤ q → NewObserved hist q → Blanc.V4.Locked (newWorld hist q) →
      NewHonestOn Blanc.V4.manager c hist p q →
      ∀ (holders : Finset Jaune.Address) (positions : Finset Blanc.V4.Pos),
        NewHashesApart hist p q (Blanc.V4.listedPre c.addr holders positions) →
        Blanc.V4.obligations (newWorld hist q) c.addr holders positions ≤
          c.balance (newWorld hist q) Blanc.V4.manager

def v4_solvent_ether_new : Prop :=
  ∀ (hist : Jaune.History), Covered hist →
    ∀ (p q : NewPlace hist), NewManagerRooted hist p → p ≤ q →
      NewObserved hist q → Blanc.V4.Locked (newWorld hist q) → NewEtherBelowFrom hist p →
      ∀ (holders : Finset Jaune.Address) (positions : Finset Blanc.V4.Pos),
        NewHashesApart hist p q (Blanc.V4.listedPre 0 holders positions) →
        Blanc.V4.obligations (newWorld hist q) 0 holders positions ≤
          Blanc.V4.etherBalance (newWorld hist q)

def v4_fees_accrue_new : Prop :=
  ∀ (hist : Jaune.History), Covered hist →
    ∀ (key : Blanc.V4.PoolKey) (r : Blanc.V4.TickRange) (side : Blanc.V4.Side)
      (p r₁ r₂ : NewPlace hist),
      NewManagerRooted hist p → p ≤ r₁ → r₁ ≤ r₂ →
      NewObserved hist r₁ → NewObserved hist r₂ →
      NewTicksInitialisedBetween hist key r r₁ r₂ →
      NewHashesApart hist p r₂
        {key.idPre, Blanc.V4.poolPre key, Blanc.V4.tickPre key r.lo, Blanc.V4.tickPre key r.hi} →
      ∃ cs, newCredits hist key side p r₁ r₂ = .ok cs ∧
        Blanc.V4.feeGrowthInside (newWorld hist r₂) key side r =
          Blanc.V4.feeGrowthInside (newWorld hist r₁) key side r +
            Jaune.Nat.toU256 ((cs.filter fun c => decide (r.Contains c.tick)).map (·.growth)).sum

/-! ### 4. Point-list equality & predicate transport lemmas -/

private theorem zipIdx_map_fst {α β : Type _} (f : α → β) (xs : List α) (k : Nat) :
    (xs.map f).zipIdx k = (xs.zipIdx k).map fun (a, i) => (f a, i) := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.cons.injEq, true_and]
    exact ih (k + 1)

theorem newPoints_eq (hist : Jaune.History) (hcov : Covered hist) :
    newPoints hist = (toLegacy hist hcov).points := by
  unfold newPoints Blanc.Chain.History.points toLegacy
  dsimp only
  rw [zipIdx_map_fst, List.flatMap_map]
  rfl

section Transport

private theorem get_cast {α : Type _} {l₁ l₂ : List α} (h : l₁ = l₂) (q : Fin l₁.length) :
    l₁.get q = l₂.get (q.cast (congrArg List.length h)) := by
  subst h
  rfl

private theorem pt_cast_eq {hist : Jaune.History} {L : Blanc.Chain.History}
    (hpts : newPoints hist = L.points) (q : NewPlace hist) :
    newPt hist q = L.pt (q.cast (congrArg List.length hpts)) :=
  get_cast hpts q

private theorem pt_cast_symm_eq {hist : Jaune.History} {L : Blanc.Chain.History}
    (hpts : newPoints hist = L.points) (q : L.Place) :
    L.pt q = newPt hist (q.cast (congrArg List.length hpts.symm)) :=
  get_cast hpts.symm q

private theorem world_cast_eq {hist : Jaune.History} {L : Blanc.Chain.History}
    (hpts : newPoints hist = L.points) (q : NewPlace hist) :
    newWorld hist q = L.world (q.cast (congrArg List.length hpts)) :=
  congrArg Blanc.Chain.Point.world (pt_cast_eq hpts q)

private theorem world_cast_symm_eq {hist : Jaune.History} {L : Blanc.Chain.History}
    (hpts : newPoints hist = L.points) (q : L.Place) :
    L.world q = newWorld hist (q.cast (congrArg List.length hpts.symm)) :=
  congrArg Blanc.Chain.Point.world (pt_cast_symm_eq hpts q)

private theorem observed_iff_cast {hist : Jaune.History} {L : Blanc.Chain.History}
    (hpts : newPoints hist = L.points) (q : NewPlace hist) :
    NewObserved hist q ↔ L.Observed (q.cast (congrArg List.length hpts)) := by
  unfold NewObserved Blanc.Chain.History.Observed
  rw [pt_cast_eq hpts q]

private theorem rooted_iff_cast {hist : Jaune.History} {L : Blanc.Chain.History}
    (hpts : newPoints hist = L.points) (p : NewPlace hist) :
    NewManagerRooted hist p ↔ Blanc.V4.ManagerRooted L (p.cast (congrArg List.length hpts)) := by
  unfold NewManagerRooted NewRooted Blanc.V4.ManagerRooted Blanc.Chain.Rooted
  rw [world_cast_eq hpts p, pt_cast_eq hpts p]

private theorem filterMap_span_congr (m : Jaune.Address) {l₁ l₂ : List Blanc.Chain.Point}
    (h : l₁ = l₂) (a b : Nat) :
    (((l₁.zipIdx).filter fun (_, j) => a ≤ j ∧ j ≤ b).filterMap fun (pt, _) =>
      match pt.visit with
      | some v => if Blanc.Chain.RunsAs m v.node.start.context = true then Blanc.Chain.hashedAt? v else none
      | none => none) =
    (((l₂.zipIdx).filter fun (_, j) => a ≤ j ∧ j ≤ b).filterMap fun (pt, _) =>
      match pt.visit with
      | some v => if Blanc.Chain.RunsAs m v.node.start.context = true then Blanc.Chain.hashedAt? v else none
      | none => none) := by
  subst h
  rfl

private theorem spanPre_eq_cast (m : Jaune.Address) {hist : Jaune.History} {L : Blanc.Chain.History}
    (hpts : newPoints hist = L.points) (p q : NewPlace hist) :
    newSpanPre m hist p q =
      Blanc.Chain.spanPre m L (p.cast (congrArg List.length hpts))
        (q.cast (congrArg List.length hpts)) := by
  unfold newSpanPre Blanc.Chain.spanPre
  simp only [Fin.val_cast]
  exact filterMap_span_congr m hpts p.val q.val

private theorem hashesApart_iff_cast {hist : Jaune.History} {L : Blanc.Chain.History}
    (hpts : newPoints hist = L.points) (p q : NewPlace hist) (listed : Finset Jaune.Bytes) :
    NewHashesApart hist p q listed ↔
      Blanc.V4.HashesApart L (p.cast (congrArg List.length hpts))
        (q.cast (congrArg List.length hpts)) listed := by
  unfold NewHashesApart NewSlotsApart Blanc.V4.HashesApart Blanc.Chain.SlotsApart
  rw [spanPre_eq_cast Blanc.V4.manager hpts p q]

private theorem honestArrival_congr (m : Jaune.Address) (c : Blanc.Chain.Token) (a b : Nat)
    {l₁ l₂ : List Blanc.Chain.Point} (h : l₁ = l₂) (pt : Blanc.Chain.Point) :
    Blanc.Chain.HonestArrival m c a
        (Blanc.Chain.scanBefore m c.addr (fun w => c.balance w m) a l₁ b) pt =
      Blanc.Chain.HonestArrival m c a
        (Blanc.Chain.scanBefore m c.addr (fun w => c.balance w m) a l₂ b) pt := by
  subst h
  rfl

private theorem honestOn_iff_cast (c : Blanc.Chain.Token) {hist : Jaune.History}
    {L : Blanc.Chain.History} (hpts : newPoints hist = L.points) (p q : NewPlace hist) :
    NewHonestOn Blanc.V4.manager c hist p q ↔
      Blanc.Chain.Token.HonestOn Blanc.V4.manager c L (p.cast (congrArg List.length hpts))
        (q.cast (congrArg List.length hpts)) := by
  let hlen : (newPoints hist).length = L.points.length := congrArg List.length hpts
  constructor
  · intro h j hpj hjq
    let j' : NewPlace hist := j.cast hlen.symm
    have hp' : p < j' := Fin.lt_def.mpr (Fin.lt_def.mp hpj)
    have hq' : j' ≤ q := Fin.le_def.mpr (Fin.le_def.mp hjq)
    have hstep := h j' hp' hq'
    rw [pt_cast_symm_eq hpts j]
    change Blanc.Chain.HonestArrival Blanc.V4.manager c p.val
      (Blanc.Chain.scanBefore Blanc.V4.manager c.addr (fun w => c.balance w Blanc.V4.manager)
        p.val L.points j'.val) (newPt hist j')
    rw [← honestArrival_congr Blanc.V4.manager c p.val j'.val hpts]
    exact hstep
  · intro h j hpj hjq
    have hp' : p.cast hlen < j.cast hlen := Fin.lt_def.mpr (Fin.lt_def.mp hpj)
    have hq' : j.cast hlen ≤ q.cast hlen := Fin.le_def.mpr (Fin.le_def.mp hjq)
    have hstep := h (j.cast hlen) hp' hq'
    rw [pt_cast_eq hpts j]
    simp only [Fin.val_cast] at hstep ⊢
    rw [honestArrival_congr Blanc.V4.manager c p.val j.val hpts]
    exact hstep

private theorem ticksInitialised_iff_cast {hist : Jaune.History} {L : Blanc.Chain.History}
    (hpts : newPoints hist = L.points) (key : Blanc.V4.PoolKey) (r : Blanc.V4.TickRange)
    (r₁ r₂ : NewPlace hist) :
    NewTicksInitialisedBetween hist key r r₁ r₂ ↔
      Blanc.V4.TicksInitialisedBetween L key r
        (r₁.cast (congrArg List.length hpts)) (r₂.cast (congrArg List.length hpts)) := by
  let hlen : (newPoints hist).length = L.points.length := congrArg List.length hpts
  constructor
  · intro h t hr₁ ht₂ hk
    let t' : NewPlace hist := t.cast hlen.symm
    have h1 : r₁ ≤ t' := Fin.le_def.mpr (Fin.le_def.mp hr₁)
    have h2 : t' ≤ r₂ := Fin.le_def.mpr (Fin.le_def.mp ht₂)
    have hk' : (newPt hist t').kept = true := by
      rwa [← pt_cast_symm_eq hpts t]
    have res := h t' h1 h2 hk'
    rwa [← world_cast_symm_eq hpts t] at res
  · intro h t hr₁ ht₂ hk
    have h1 : r₁.cast hlen ≤ t.cast hlen := Fin.le_def.mpr (Fin.le_def.mp hr₁)
    have h2 : t.cast hlen ≤ r₂.cast hlen := Fin.le_def.mpr (Fin.le_def.mp ht₂)
    have hk' : (L.pt (t.cast hlen)).kept = true := by
      rwa [← pt_cast_eq hpts t]
    have res := h (t.cast hlen) h1 h2 hk'
    rwa [← world_cast_eq hpts t] at res

private theorem credits_list_congr (key : Blanc.V4.PoolKey) (side : Blanc.V4.Side)
    {l₁ l₂ : List Blanc.Chain.Point} (h : l₁ = l₂) (a b c : Nat) :
    Blanc.V4.seqOutcomes (((l₁.zipIdx).filter fun (pt, j) =>
        decide (a ≤ j) && decide (Blanc.V4.UpdatesBetween l₁ b c j pt)).map
      fun (pt, j) => Blanc.V4.frameCredits l₁ key side j pt) =
    Blanc.V4.seqOutcomes (((l₂.zipIdx).filter fun (pt, j) =>
        decide (a ≤ j) && decide (Blanc.V4.UpdatesBetween l₂ b c j pt)).map
      fun (pt, j) => Blanc.V4.frameCredits l₂ key side j pt) := by
  subst h
  rfl

private theorem credits_eq_cast {hist : Jaune.History} {L : Blanc.Chain.History}
    (hpts : newPoints hist = L.points) (key : Blanc.V4.PoolKey) (side : Blanc.V4.Side)
    (p r₁ r₂ : NewPlace hist) :
    newCredits hist key side p r₁ r₂ =
      Blanc.V4.credits L key side (p.cast (congrArg List.length hpts))
        (r₁.cast (congrArg List.length hpts)) (r₂.cast (congrArg List.length hpts)) := by
  unfold newCredits Blanc.V4.credits
  simp only [Fin.val_cast]
  exact credits_list_congr key side hpts p.val r₁.val r₂.val

private theorem etherBelowFrom_iff_cast (hist : Jaune.History) (hcov : Covered hist)
    (p : NewPlace hist) :
    NewEtherBelowFrom hist p ↔
      (toLegacy hist hcov).EtherBelowFrom
        (p.cast (congrArg List.length (newPoints_eq hist hcov))) := by
  have hpts := newPoints_eq hist hcov
  unfold NewEtherBelowFrom Blanc.Chain.History.EtherBelowFrom
  simp only [toLegacy, List.length_map, pt_cast_eq hpts p]
  constructor
  · intro h i hi hle
    have hspec := h i hi hle
    simpa only [List.getElem_map, Jaune.Block.Run.toKept_parent, Jaune.Block.Run.toKept_block] using hspec
  · intro h i hi hle
    have hspec := h i hi hle
    simpa only [List.getElem_map, Jaune.Block.Run.toKept_parent, Jaune.Block.Run.toKept_block] using hspec

end Transport

/-! ### 5. Exact equivalence theorems for the three frozen Uniswap v4 headlines -/

theorem v4_solvent_equiv : Blanc.V4.v4_solvent ↔ v4_solvent_new := by
  constructor
  · intro hOld hist hcov c p q hroot hpq hobs hlock hhon holders positions hhash
    let L := toLegacy hist hcov
    have hpts := newPoints_eq hist hcov
    have hlen := congrArg List.length hpts
    have hres := hOld L c (p.cast hlen) (q.cast hlen)
      ((rooted_iff_cast hpts p).mp hroot)
      (Fin.le_def.mpr (Fin.le_def.mp hpq))
      ((observed_iff_cast hpts q).mp hobs)
      (by rwa [← world_cast_eq hpts q])
      ((honestOn_iff_cast c hpts p q).mp hhon)
      holders positions
      ((hashesApart_iff_cast hpts p q _).mp hhash)
    simpa only [world_cast_eq hpts q] using hres
  · intro hNew L c p q hroot hpq hobs hlock hhon holders positions hhash
    obtain ⟨hist, hcov, rfl⟩ := ofLegacy L
    have hpts := newPoints_eq hist hcov
    have hlen := congrArg List.length hpts.symm
    let p' : NewPlace hist := p.cast hlen
    let q' : NewPlace hist := q.cast hlen
    have hpcast : p'.cast (congrArg List.length hpts) = p := Fin.ext rfl
    have hqcast : q'.cast (congrArg List.length hpts) = q := Fin.ext rfl
    have hres := hNew hist hcov c p' q'
      ((rooted_iff_cast hpts p').mpr (by rwa [hpcast]))
      (Fin.le_def.mpr (Fin.le_def.mp hpq))
      ((observed_iff_cast hpts q').mpr (by rwa [hqcast]))
      (by rw [world_cast_eq hpts q', hqcast]; exact hlock)
      ((honestOn_iff_cast c hpts p' q').mpr (by rwa [hpcast, hqcast]))
      holders positions
      ((hashesApart_iff_cast hpts p' q' _).mpr (by rwa [hpcast, hqcast]))
    rwa [world_cast_eq hpts q', hqcast] at hres

theorem v4_solvent_ether_equiv : Blanc.V4.v4_solvent_ether ↔ v4_solvent_ether_new := by
  constructor
  · intro hOld hist hcov p q hroot hpq hobs hlock heth holders positions hhash
    let L := toLegacy hist hcov
    have hpts := newPoints_eq hist hcov
    have hlen := congrArg List.length hpts
    have hres := hOld L (p.cast hlen) (q.cast hlen)
      ((rooted_iff_cast hpts p).mp hroot)
      (Fin.le_def.mpr (Fin.le_def.mp hpq))
      ((observed_iff_cast hpts q).mp hobs)
      (by rwa [← world_cast_eq hpts q])
      ((etherBelowFrom_iff_cast hist hcov p).mp heth)
      holders positions
      ((hashesApart_iff_cast hpts p q _).mp hhash)
    simpa only [world_cast_eq hpts q] using hres
  · intro hNew L p q hroot hpq hobs hlock heth holders positions hhash
    obtain ⟨hist, hcov, rfl⟩ := ofLegacy L
    have hpts := newPoints_eq hist hcov
    have hlen := congrArg List.length hpts.symm
    let p' : NewPlace hist := p.cast hlen
    let q' : NewPlace hist := q.cast hlen
    have hpcast : p'.cast (congrArg List.length hpts) = p := Fin.ext rfl
    have hqcast : q'.cast (congrArg List.length hpts) = q := Fin.ext rfl
    have hres := hNew hist hcov p' q'
      ((rooted_iff_cast hpts p').mpr (by rwa [hpcast]))
      (Fin.le_def.mpr (Fin.le_def.mp hpq))
      ((observed_iff_cast hpts q').mpr (by rwa [hqcast]))
      (by rw [world_cast_eq hpts q', hqcast]; exact hlock)
      ((etherBelowFrom_iff_cast hist hcov p').mpr (by rwa [hpcast]))
      holders positions
      ((hashesApart_iff_cast hpts p' q' _).mpr (by rwa [hpcast, hqcast]))
    rwa [world_cast_eq hpts q', hqcast] at hres

theorem v4_fees_accrue_equiv : Blanc.V4.v4_fees_accrue ↔ v4_fees_accrue_new := by
  constructor
  · intro hOld hist hcov key r side p r₁ r₂ hroot hpr₁ hr₁₂ hobs₁ hobs₂ hticks hhash
    let L := toLegacy hist hcov
    have hpts := newPoints_eq hist hcov
    have hlen := congrArg List.length hpts
    obtain ⟨cs, hcred, hfg⟩ := hOld L key r side (p.cast hlen) (r₁.cast hlen) (r₂.cast hlen)
      ((rooted_iff_cast hpts p).mp hroot)
      (Fin.le_def.mpr (Fin.le_def.mp hpr₁))
      (Fin.le_def.mpr (Fin.le_def.mp hr₁₂))
      ((observed_iff_cast hpts r₁).mp hobs₁)
      ((observed_iff_cast hpts r₂).mp hobs₂)
      ((ticksInitialised_iff_cast hpts key r r₁ r₂).mp hticks)
      ((hashesApart_iff_cast hpts p r₂ _).mp hhash)
    refine ⟨cs, ?_, ?_⟩
    · rwa [credits_eq_cast hpts key side p r₁ r₂]
    · simpa only [world_cast_eq hpts r₁, world_cast_eq hpts r₂] using hfg
  · intro hNew L key r side p r₁ r₂ hroot hpr₁ hr₁₂ hobs₁ hobs₂ hticks hhash
    obtain ⟨hist, hcov, rfl⟩ := ofLegacy L
    have hpts := newPoints_eq hist hcov
    have hlen := congrArg List.length hpts.symm
    let p' : NewPlace hist := p.cast hlen
    let r₁' : NewPlace hist := r₁.cast hlen
    let r₂' : NewPlace hist := r₂.cast hlen
    have hpcast : p'.cast (congrArg List.length hpts) = p := Fin.ext rfl
    have h1cast : r₁'.cast (congrArg List.length hpts) = r₁ := Fin.ext rfl
    have h2cast : r₂'.cast (congrArg List.length hpts) = r₂ := Fin.ext rfl
    obtain ⟨cs, hcred, hfg⟩ := hNew hist hcov key r side p' r₁' r₂'
      ((rooted_iff_cast hpts p').mpr (by rwa [hpcast]))
      (Fin.le_def.mpr (Fin.le_def.mp hpr₁))
      (Fin.le_def.mpr (Fin.le_def.mp hr₁₂))
      ((observed_iff_cast hpts r₁').mpr (by rwa [h1cast]))
      ((observed_iff_cast hpts r₂').mpr (by rwa [h2cast]))
      ((ticksInitialised_iff_cast hpts key r r₁' r₂').mpr (by rwa [h1cast, h2cast]))
      ((hashesApart_iff_cast hpts p' r₂' _).mpr (by rwa [hpcast, h2cast]))
    refine ⟨cs, ?_, ?_⟩
    · rw [← h1cast, ← h2cast, ← hpcast, ← credits_eq_cast hpts key side p' r₁' r₂']
      exact hcred
    · rwa [world_cast_eq hpts r₁', world_cast_eq hpts r₂', h1cast, h2cast] at hfg

end Blanc.V4.W4Equiv

#expect_axioms Blanc.V4.W4Equiv.v4_solvent_equiv [Classical.choice, Quot.sound, propext]
#expect_axioms Blanc.V4.W4Equiv.v4_solvent_ether_equiv [Classical.choice, Quot.sound, propext]
#expect_axioms Blanc.V4.W4Equiv.v4_fees_accrue_equiv [Classical.choice, Quot.sound, propext]
