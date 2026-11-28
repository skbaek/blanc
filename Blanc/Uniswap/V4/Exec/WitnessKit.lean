import Blanc.Uniswap.V4.Creation
import Blanc.Uniswap.V4.Solvency
import Blanc.Uniswap.V4.FeeAccrual

/-!
# The witness kit: a history built by evaluation, and checkers with proved soundness

Contract-neutral machinery for the full witness (episode mac-uni-witness-20261128, design note
`witness/design.md` in the Plans evidence):

* `Built.extend?` appends a block to a kept history by running Jaune's transition; in its `.ok`
  branch the equations of the match are the proof fields of the `KeptBlock` and the `KeptStep`.
  The kernel checks the function once; the compiled program evaluates the runs and takes the
  branch. No axiom, no `native_decide`.
* `History.pointsT`, a tagged copy of `History.points`: each point of a root's event carries the
  block index, the root's commitment, the open sites' stack and the event, so a place can be shown
  to be `(eventPoint b commits outer e).1` (`pointsT_map`, `pointsT_sound`, proved).
* Checkers: a Boolean test over the computed list of points with a lemma that it implies the
  premise for the history (`…_of_check`, proved for every history).
-/

namespace Blanc.V4.Witness

open Jaune Blanc.Chain Blanc.V4

/-! ### A kept history built by evaluation -/

/-- A kept history under `cfg` from `start`, still growing. -/
structure Built (cfg : ChainConfig) (start : BlockChain) where
  blocks : List KeptBlock
  now : BlockChain
  kept : KeptHistory cfg start blocks now

/-- The empty history at its start. -/
def Built.init (cfg : ChainConfig) (start : BlockChain) : Built cfg start := ⟨[], start, .refl⟩

theorem finalState_of_run {fork : Fork} {parent post : BlockChain} {block : Block} {run : BlockRun}
    {ε : Type} {embed : TransitionError → ε} {ommers : Unit → Except ε Unit}
    (ha : stateTransitionCoreTyped embed fork parent block ommers = .ok post)
    (hr : BlockRun.run fork parent block = .ok run) : run.final.state = post.state := by
  obtain ⟨run', h1, h2⟩ := exists_blockRun ha
  rw [hr] at h1
  cases h1
  exact h2

/-- Append a block: run the configured transition and the recorded block run; their equations are
the kept step. -/
def Built.extend? {cfg : ChainConfig} {start : BlockChain} (c : Built cfg start) (b : Block) :
    Except String (Built cfg start) :=
  match hc : cfg.checkChainId c.now with
  | .error _ => .error "chain id"
  | .ok u =>
  match hf : cfg.forkAt b.header.number b.header.timestamp with
  | .error _ => .error "fork lookup"
  | .ok fork =>
  match ha : stateTransitionCoreTyped (Sum.inr (α := RulesLookupError)) fork c.now b
      (fun _ => checkBlockOmmersScheduledTyped cfg fork.ruleSet c.now b.header b.ommers) with
  | .error (.inl _) => .error "rules lookup"
  | .error (.inr e) => .error s!"transition: {repr e |>.pretty}"
  | .ok post =>
  match hr : BlockRun.run fork c.now b with
  | .error _ => .error "block run"
  | .ok run =>
    let kb : KeptBlock := ⟨fork, c.now, b, post, run, hr, finalState_of_run ha hr⟩
    .ok ⟨c.blocks ++ [kb], post, .step (last := kb) c.kept ⟨by cases u; exact hc, hf, ha⟩⟩

/-- The history, once every block's fork is covered (decided). -/
def Built.history? {cfg : ChainConfig} {start : BlockChain} (c : Built cfg start) :
    Except String History :=
  if h : ∀ b ∈ c.blocks, b.fork ∈ forks then .ok ⟨cfg, start, c.blocks, c.now, c.kept, h⟩
  else .error "a block outside the covered forks"

/-! ### Tagged points -/

/-- The origin of a point of a root's run: block index, root commitment, open-site stack, event. -/
abbrev Tag := Option (Nat × Bool × List (List Address) × Frame.Run.Event)

/-- A tagged point is the point its tag names. -/
def TagOK (y : Point × Tag) : Prop :=
  ∀ b c o e, y.2 = some (b, c, o, e) → y.1 = (eventPoint b c o e).1

def untagged (l : List Point) : List (Point × Tag) := l.map (·, none)

theorem untagged_map (l : List Point) : (untagged l).map Prod.fst = l := by
  simp only [untagged, List.map_map]; exact List.map_id' l

theorem untagged_ok (l : List Point) : ∀ y ∈ untagged l, TagOK y := by
  intro y hy b c o e h
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
  cases h

def eventPointsT (b : Nat) (commits : Bool) :
    List (List Address) → List Frame.Run.Event → List (Point × Tag)
  | _, [] => []
  | outer, e :: es => ((eventPoint b commits outer e).1, some (b, commits, outer, e)) ::
      eventPointsT b commits (eventPoint b commits outer e).2 es

theorem eventPointsT_map (b : Nat) (commits : Bool) (outer : List (List Address))
    (es : List Frame.Run.Event) :
    (eventPointsT b commits outer es).map Prod.fst = eventPoints b commits outer es := by
  induction es generalizing outer with
  | nil => rfl
  | cons e es ih => simp only [eventPointsT, eventPoints, List.map_cons, ih]

theorem eventPointsT_ok (b : Nat) (commits : Bool) (outer : List (List Address))
    (es : List Frame.Run.Event) : ∀ y ∈ eventPointsT b commits outer es, TagOK y := by
  induction es generalizing outer with
  | nil => intro y hy; cases hy
  | cons e es ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · intro b' c' o' e' h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    · exact ih _ y hy

def rootPointsT (b : Nat) (root : Root) : List (Point × Tag) :=
  let commits := Frame.settlementCommits root.frame root.outcome
  eventPointsT b commits [] (Frame.Run.events root.run) ++
    untagged
      [{ world := (exitWorld? root.outcome).getD root.running.state.world, block := b, kept := commits,
         deleting := ((exitState? root.outcome).map selfDestructsOf).getD [] },
       { world := settledWorld root, block := b, restored := !commits, deleting := settledDeleting root }]

theorem rootPointsT_map (b : Nat) (root : Root) : (rootPointsT b root).map Prod.fst = rootPoints b root := by
  simp only [rootPointsT, rootPoints, List.map_append, eventPointsT_map, untagged_map]

theorem rootPointsT_ok (b : Nat) (root : Root) : ∀ y ∈ rootPointsT b root, TagOK y := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · exact eventPointsT_ok _ _ _ _ y h
  · exact untagged_ok _ y h

def topPointsT (b : Nat) : TopLevel.Run → List (Point × Tag)
  | .refused _ => []
  | .frame f _ top =>
    ({ world := f.checkpoint.world, block := b }, none) ::
      match top.root with
      | some r => rootPointsT b (Root.ofEntry f r)
      | none => untagged [{ world := resultWorld f top.result, block := b, restored := top.result.failed }]

theorem topPointsT_map (b : Nat) (t : TopLevel.Run) : (topPointsT b t).map Prod.fst = topPoints b t := by
  cases t with
  | refused => rfl
  | frame f _ top =>
    cases h : top.root <;> simp only [topPointsT, topPoints, h, List.map_cons, rootPointsT_map, untagged_map]

theorem topPointsT_ok (b : Nat) (t : TopLevel.Run) : ∀ y ∈ topPointsT b t, TagOK y := by
  cases t with
  | refused => intro y hy; cases hy
  | frame f _ top =>
    intro y hy
    simp only [topPointsT] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · intro _ _ _ _ h; cases h
    · cases h : top.root with
      | none => rw [h] at hy; exact untagged_ok _ y hy
      | some r => rw [h] at hy; exact rootPointsT_ok _ _ y hy

def txPointsT (b : Nat) (run : TransactionRun) : List (Point × Tag) :=
  untagged ((txPoints b run).take 2) ++ topPointsT b run.message ++
    untagged ((txPoints b run).drop (2 + (topPoints b run.message).length))

theorem txPointsT_map (b : Nat) (run : TransactionRun) : (txPointsT b run).map Prod.fst = txPoints b run := by
  simp only [txPointsT, List.map_append, untagged_map, topPointsT_map]
  unfold txPoints
  simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.drop_succ_cons,
    List.append_assoc, Nat.add_comm 2, List.drop_left', List.nil_append, List.singleton_append]

theorem txPointsT_ok (b : Nat) (run : TransactionRun) : ∀ y ∈ txPointsT b run, TagOK y := by
  intro y hy
  rcases List.mem_append.mp hy with h | h
  · rcases List.mem_append.mp h with h | h
    · exact untagged_ok _ y h
    · exact topPointsT_ok _ _ y h
  · exact untagged_ok _ y h

def sysPointsT (b : Nat) (sr : SystemRun) : List (Point × Tag) :=
  ({ world := sr.input.checkpoint.world, block := b }, none) :: topPointsT b sr.message

theorem sysPointsT_map (b : Nat) (sr : SystemRun) : (sysPointsT b sr).map Prod.fst = sysPoints b sr := by
  simp only [sysPointsT, sysPoints, List.map_cons, topPointsT_map]

theorem sysPointsT_ok (b : Nat) (sr : SystemRun) : ∀ y ∈ sysPointsT b sr, TagOK y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · intro _ _ _ _ h; cases h
  · exact topPointsT_ok _ _ y hy

def opPointsT (b : Nat) (σ : State) : BodyOperationRun → List (Point × Tag)
  | .systemCall _ _ sr => sysPointsT b sr
  | .requestCall _ _ _ sr => sysPointsT b sr
  | .transaction run => txPointsT b run
  | op => untagged (opPoints b σ op)

theorem opPointsT_map (b : Nat) (σ : State) (op : BodyOperationRun) :
    (opPointsT b σ op).map Prod.fst = opPoints b σ op := by
  cases op <;> simp only [opPointsT, opPoints, sysPointsT_map, txPointsT_map, untagged_map]

theorem opPointsT_ok (b : Nat) (σ : State) (op : BodyOperationRun) : ∀ y ∈ opPointsT b σ op, TagOK y := by
  cases op <;> first
    | exact sysPointsT_ok _ _ | exact txPointsT_ok _ _ | exact untagged_ok _

def opsPointsT (b : Nat) : State → List BodyOperationRun → List (Point × Tag)
  | _, [] => []
  | σ, op :: ops => opPointsT b σ op ++ opsPointsT b (opAfter σ op) ops

theorem opsPointsT_map (b : Nat) (σ : State) (ops : List BodyOperationRun) :
    (opsPointsT b σ ops).map Prod.fst = opsPoints b σ ops := by
  induction ops generalizing σ with
  | nil => rfl
  | cons op ops ih => simp only [opsPointsT, opsPoints, List.map_append, opPointsT_map, ih]

theorem opsPointsT_ok (b : Nat) (σ : State) (ops : List BodyOperationRun) :
    ∀ y ∈ opsPointsT b σ ops, TagOK y := by
  induction ops generalizing σ with
  | nil => intro y hy; cases hy
  | cons op ops ih =>
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact opPointsT_ok _ _ _ y h
    · exact ih _ y h

/-- **The tagged points of a history**. -/
def pointsT (hist : History) : List (Point × Tag) :=
  (tipPoint 0 hist.start.state, none) ::
    hist.blocks.zipIdx.flatMap fun (kb, i) =>
      opsPointsT i kb.parent.state kb.run.operationRuns ++ untagged [tipPoint (i + 1) kb.post.state]

theorem pointsT_map (hist : History) : (pointsT hist).map Prod.fst = hist.points := by
  simp only [pointsT, History.points, List.map_cons, List.map_flatMap, List.map_append,
    opsPointsT_map, untagged_map]

theorem pointsT_ok (hist : History) : ∀ y ∈ pointsT hist, TagOK y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · intro _ _ _ _ h; cases h
  · obtain ⟨⟨kb, i⟩, _, hy⟩ := List.mem_flatMap.mp hy
    rcases List.mem_append.mp hy with h | h
    · exact opsPointsT_ok _ _ _ y h
    · exact untagged_ok _ y h

/-- The point at a place is the computed list's. -/
theorem pt_eq {hist : History} {pts : List Point} (hpts : hist.points = pts) (q : hist.Place) :
    hist.pt q = pts[q.val]'(hpts ▸ q.isLt) := by
  unfold History.pt
  subst hpts
  rfl


theorem world_eq {hist : History} {pts : List Point} (hpts : hist.points = pts) (q : hist.Place) :
    hist.world q = (pts[q.val]'(hpts ▸ q.isLt)).world := by
  unfold History.world; rw [pt_eq hpts]

/-! ### The root, from the storage maps -/

/-- Every stored key is slot 0 or holds zero. -/
def ownerOnlyB (s : Storage) : Bool := s.toList.all fun kv => kv.1.toNat == 0 || kv.2.toNat == 0

theorem ownerOnly_of_check {s : Storage} (h : ownerOnlyB s = true) {k : Nat} (hk : k < 2 ^ 256) :
    OwnerOnly k (s.get k.toU256).toNat := by
  unfold OwnerOnly ownerSlot Storage.get
  let t : Std.TreeMap U256 U256 compare := s
  change k = 0 ∨ (t.getD k.toU256 0).toNat = 0
  rw [Std.TreeMap.getD_eq_getD_getElem?]
  cases hv : t[k.toU256]? with
  | none => exact Or.inr rfl
  | some v =>
    have hm : (k.toU256, v) ∈ t.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv
    have := List.all_eq_true.mp h _ hm
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h0 | h0
    · left; rw [U256.toNat_toU256_of_lt hk] at h0; exact h0
    · right; simpa only [Option.getD_some] using h0

theorem tload_zero_of_empty {a : Address} {w : World}
    (h : (w.transientStorage.getD a Storage.empty).isEmpty = true) (k : Nat) : tload a w k = 0 := by
  unfold tload Storage.get
  rw [Std.TreeMap.getD_of_isEmpty h]
  rfl

instance (a : Address) (pt : Point) : Decidable (Quiet a pt) := by unfold Quiet; infer_instance

/-- The fresh-and-quiet test at a point. -/
def rootedB (pt : Point) : Bool :=
  decide (pt.world.state.getCode manager = managerCode) &&
    ownerOnlyB (pt.world.state.get manager).storage &&
    (pt.world.transientStorage.getD manager Storage.empty).isEmpty &&
    decide (Quiet manager pt)

theorem rooted_of_check {hist : History} {pts : List Point} (hpts : hist.points = pts) (p : hist.Place)
    (h : rootedB (pts[p.val]'(hpts ▸ p.isLt)) = true) : Rooted manager managerCode OwnerOnly hist p := by
  simp only [rootedB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hs⟩, ht⟩, hq⟩ := h
  refine ⟨⟨?_, fun k hk => ?_, fun k _ => ?_⟩, ?_⟩
  · rw [world_eq hpts]; exact hc
  · rw [world_eq hpts]; exact ownerOnly_of_check hs hk
  · rw [world_eq hpts]; exact tload_zero_of_empty ht k
  · rw [pt_eq hpts]; exact hq

/-! ### Observed, locked -/

def observedB (pt : Point) : Bool :=
  pt.tip || match pt.visit with
    | some v => v.frameStart && v.kept && pt.rootCommits
    | none => false

theorem observed_of_check {hist : History} {pts : List Point} (hpts : hist.points = pts) (q : hist.Place)
    (h : observedB (pts[q.val]'(hpts ▸ q.isLt)) = true) : hist.Observed q := by
  unfold History.Observed
  rw [pt_eq hpts]
  revert h
  generalize pts[q.val]'(hpts ▸ q.isLt) = pt
  intro h
  unfold observedB at h
  cases ht : pt.tip
  · rw [ht, Bool.false_or] at h
    right
    cases hv : pt.visit with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      simp only [Bool.and_eq_true] at h
      exact ⟨v, rfl, h.1.1, h.1.2, h.2⟩
  · exact Or.inl rfl

/-! ### The hash premise, by a table of words -/

/-- Each distinct preimage with its nine record words. -/
def wordTable (P : List Bytes) : List (Bytes × Nat × Nat) :=
  P.dedup.flatMap fun x => let k := keccakN x; slotOffsets.map fun i => (x, i, (k + i) % 2 ^ 256)

/-- The words of a table are pairwise distinct across entries, and none is a plain slot. -/
def tableApartB (T : List (Bytes × Nat × Nat)) (fixed : Nat) : Bool :=
  T.all (fun a => T.all fun b => a.2.2 != b.2.2 || (a.1 == b.1 && a.2.1 == b.2.1)) &&
    T.all fun a => decide (fixed ≤ a.2.2)

theorem mem_wordTable {P : List Bytes} {x : Bytes} (hx : x ∈ P) {i : Nat} (hi : i ∈ slotOffsets) :
    (x, i, hashSlot x i) ∈ wordTable P :=
  List.mem_flatMap.mpr ⟨x, List.mem_dedup.mpr hx, List.mem_map.mpr ⟨i, hi, rfl⟩⟩

theorem slotsApart_of_check {m : Address} {consts : List Bytes} {fixed : Nat} {hist : History}
    {p q : hist.Place} {listed : List Bytes}
    (h : tableApartB (wordTable (spanPre m hist p q ++ listed ++ consts)) fixed = true) :
    SlotsApart m consts fixed hist p q listed := by
  simp only [tableApartB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx y hy i hi j hj he => ?_, fun x hx i hi n hn => ?_⟩
  · have := h1 _ (mem_wordTable hx hi) _ (mem_wordTable hy hj)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd he h
    · exact h
  · have := h2 _ (mem_wordTable hx hi)
    simp only [decide_eq_true_eq] at this
    omega

/-- `spanPre` over a computed list of points. -/
def spanPreOn (m : Address) (pts : List Point) (a b : Nat) : List Bytes :=
  ((pts.zipIdx).filter fun (_, j) => a ≤ j ∧ j ≤ b).filterMap fun (pt, _) =>
    match pt.visit with
    | some v => if RunsAs m v.node.start.context = true then hashedAt? v else none
    | none => none

theorem spanPre_eq {hist : History} {pts : List Point} (hpts : hist.points = pts) (m : Address)
    (p q : hist.Place) : spanPre m hist p q = spanPreOn m pts p.val q.val := by
  show spanPreOn m hist.points p.val q.val = _
  generalize p.val = a; generalize q.val = b; rw [hpts]

/-! ### The token premise, by one scan -/

instance (m tok : Address) (ctx : CallContext) (sp : Spawn) : Decidable (IsBalanceQuery m tok ctx sp) := by
  unfold IsBalanceQuery; infer_instance

/-- The arrival test of `HonestArrival`, as a Boolean. -/
def honestArrivalB (m : Address) (tk : Token) (start : Nat) (s : Scan)
    (pt : Point) : Bool :=
  let bal := fun w => tk.balance w m
  (match s.prev with
   | some w =>
     !(decide (pt.restored = false) && decide (bal pt.world < bal w)) ||
       match innermostAllow s.stack with
       | some a => decide (bal w - bal pt.world ≤ a)
       | none => false
   | none => true) &&
  (arrive m tk.addr bal start s pt).closed.all fun e =>
    !(decide (start ≤ e.site) && decide (IsBalanceQuery m tk.addr e.siteCtx e.sp)) ||
      match decodedWord? e.sp.result with
      | some x => decide (x = bal e.sp.child.enteredWorld)
      | none => true

theorem honestArrival_of_check {m : Address} {tk : Token} {start : Nat} {s : Scan}
    {pt : Point} (h : honestArrivalB m tk start s pt = true) : HonestArrival m tk start s pt := by
  unfold honestArrivalB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun w hw hr hlt => ?_, fun e he hs hq x hx => ?_⟩
  · rw [hw] at h1
    simp only [hr, hlt, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h1
    cases ha : innermostAllow s.stack with
    | none => rw [ha] at h1; cases h1
    | some a => rw [ha] at h1; exact ⟨a, rfl, of_decide_eq_true h1⟩
  · have := h2 e he
    simp only [hs, hq, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, hx] at this
    exact of_decide_eq_true this

/-- Check every arrival from position `j` on, the scan before `j` being `s`. -/
def honestLoop (m : Address) (tk : Token) (start stop : Nat) :
    Nat → Scan → List Point → Bool
  | _, _, [] => true
  | j, s, pt :: rest =>
    (!(decide (start < j) && decide (j ≤ stop)) || honestArrivalB m tk start s pt) &&
      honestLoop m tk start stop (j + 1) (arrive m tk.addr (fun w => tk.balance w m) start s pt) rest

theorem honestLoop_sound {m : Address} {tk : Token} {start stop : Nat} :
    ∀ (rest pre : List Point),
      honestLoop m tk start stop pre.length (pre.foldl (arrive m tk.addr (fun w => tk.balance w m) start) {}) rest = true →
      ∀ k (hk : k < (pre ++ rest).length), pre.length ≤ k → start < k → k ≤ stop →
        HonestArrival m tk start (scanBefore m tk.addr (fun w => tk.balance w m) start (pre ++ rest) k) ((pre ++ rest)[k]) := by
  intro rest
  induction rest with
  | nil => intro pre _ k hk hle; simp only [List.append_nil] at hk; omega
  | cons pt rest ih =>
    intro pre h k hk hle hs he
    simp only [honestLoop, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · subst heq
      simp only [hs, he, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h1
      have hscan : scanBefore m tk.addr (fun w => tk.balance w m) start (pre ++ pt :: rest) pre.length =
          pre.foldl (arrive m tk.addr (fun w => tk.balance w m) start) {} := by
        unfold scanBefore; rw [List.take_left']; rfl
      rw [hscan, List.getElem_append_right (Nat.le_refl _)]
      simpa only [Nat.sub_self, List.getElem_cons_zero] using honestArrival_of_check h1
    · have := ih (pre ++ [pt]) (by
        rw [List.length_append, List.length_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact h2) k (by simpa only [List.append_assoc, List.singleton_append] using hk)
        (by rw [List.length_append, List.length_singleton]; omega) hs he
      simpa only [List.append_assoc, List.singleton_append] using this

theorem honestOn_of_check {hist : History} {pts : List Point} (hpts : hist.points = pts)
    (tk : Token) (p q : hist.Place) (h : honestLoop manager tk p.val q.val 0 {} pts = true) :
    Token.HonestOn manager tk hist p q := by
  intro j hpj hjq
  have := honestLoop_sound (m := manager) (tk := tk) (start := p.val) (stop := q.val) pts [] h j.val
    (by simpa only [List.nil_append, ← hpts] using j.isLt) (Nat.zero_le _) hpj hjq
  simp only [List.nil_append] at this
  rw [pt_eq hpts]
  have e : ∀ a b, scanBefore manager tk.addr (fun w => tk.balance w manager) a hist.points b =
      scanBefore manager tk.addr (fun w => tk.balance w manager) a pts b := by intro a b; rw [hpts]
  rw [e]
  exact this

/-! ### The converses: a checker's "no" is a disproof -/

theorem mem_wordTable_iff {P : List Bytes} {a : Bytes × Nat × Nat} :
    a ∈ wordTable P → ∃ x ∈ P, ∃ i ∈ slotOffsets, a = (x, i, hashSlot x i) := by
  intro h
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  exact ⟨x, List.mem_dedup.mp hx, i, hi, rfl⟩

theorem check_of_slotsApart {m : Address} {consts : List Bytes} {fixed : Nat} {hist : History}
    {p q : hist.Place} {listed : List Bytes} (h : SlotsApart m consts fixed hist p q listed) :
    tableApartB (wordTable (spanPre m hist p q ++ listed ++ consts)) fixed = true := by
  obtain ⟨h1, h2⟩ := h
  simp only [tableApartB, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun a ha b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hx, i, hi, rfl⟩ := mem_wordTable_iff ha
    obtain ⟨y, hy, j, hj, rfl⟩ := mem_wordTable_iff hb
    by_cases he : hashSlot x i = hashSlot y j
    · obtain ⟨rfl, rfl⟩ := h1 x hx y hy i hi j hj he
      simp only [bne_self_eq_false, beq_self_eq_true, Bool.and_self, Bool.or_true]
    · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, he, not_false_eq_true, true_or]
  · obtain ⟨x, hx, i, hi, rfl⟩ := mem_wordTable_iff ha
    simp only [decide_eq_true_eq]
    by_contra hlt
    exact h2 x hx i hi _ (Nat.lt_of_not_le hlt) rfl

theorem not_slotsApart_of_check {m : Address} {consts : List Bytes} {fixed : Nat} {hist : History}
    {p q : hist.Place} {listed : List Bytes}
    (h : tableApartB (wordTable (spanPre m hist p q ++ listed ++ consts)) fixed = false) :
    ¬ SlotsApart m consts fixed hist p q listed := fun hs => by
  rw [check_of_slotsApart hs] at h; cases h

theorem check_of_honestArrival {m : Address} {tk : Token} {start : Nat} {s : Scan}
    {pt : Point} (h : HonestArrival m tk start s pt) : honestArrivalB m tk start s pt = true := by
  obtain ⟨h1, h2⟩ := h
  unfold honestArrivalB
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, fun e he => ?_⟩
  · cases hw : s.prev with
    | none => rfl
    | some w =>
      by_cases hc : pt.restored = false ∧ tk.balance pt.world m < tk.balance w m
      · obtain ⟨a, ha, hle⟩ := h1 w hw hc.1 hc.2
        simp only [hc.1, hc.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, ha,
          decide_eq_true_eq]
        exact hle
      · have : (decide (pt.restored = false) && decide (tk.balance pt.world m < tk.balance w m)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases h' : pt.restored = false
          · exact Or.inr fun h'' => hc ⟨h', h''⟩
          · exact Or.inl h'
        simp only [this, Bool.not_false, Bool.true_or]
  · by_cases hc : start ≤ e.site ∧ IsBalanceQuery m tk.addr e.siteCtx e.sp
    · cases hd : decodedWord? e.sp.result with
      | none => simp only [Bool.or_true]
      | some x =>
        simp only [decide_eq_true_eq, Bool.or_eq_true]
        exact Or.inr (h2 e he hc.1 hc.2 x hd)
    · have : (decide (start ≤ e.site) && decide (IsBalanceQuery m tk.addr e.siteCtx e.sp)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h' : start ≤ e.site
        · exact Or.inr fun h'' => hc ⟨h', h''⟩
        · exact Or.inl h'
      simp only [this, Bool.not_false, Bool.true_or]

theorem honestLoop_complete {m : Address} {tk : Token} {start stop : Nat} :
    ∀ (rest pre : List Point),
      (∀ k (hk : k < (pre ++ rest).length), pre.length ≤ k → start < k → k ≤ stop →
        HonestArrival m tk start (scanBefore m tk.addr (fun w => tk.balance w m) start (pre ++ rest) k) ((pre ++ rest)[k])) →
      honestLoop m tk start stop pre.length (pre.foldl (arrive m tk.addr (fun w => tk.balance w m) start) {}) rest = true := by
  intro rest
  induction rest with
  | nil => intro _ _; rfl
  | cons pt rest ih =>
    intro pre h
    simp only [honestLoop, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · by_cases hc : start < pre.length ∧ pre.length ≤ stop
      · have := h pre.length (by simp only [List.length_append, List.length_cons]; omega) (Nat.le_refl _) hc.1 hc.2
        have hscan : scanBefore m tk.addr (fun w => tk.balance w m) start (pre ++ pt :: rest) pre.length =
            pre.foldl (arrive m tk.addr (fun w => tk.balance w m) start) {} := by
          unfold scanBefore; rw [List.take_left']; rfl
        rw [hscan, List.getElem_append_right (Nat.le_refl _)] at this
        simp only [Nat.sub_self, List.getElem_cons_zero] at this
        rw [check_of_honestArrival this, Bool.or_true]
      · have : (decide (start < pre.length) && decide (pre.length ≤ stop)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases h' : start < pre.length
          · exact Or.inr fun h'' => hc ⟨h', h''⟩
          · exact Or.inl h'
        simp only [this, Bool.not_false, Bool.true_or]
    · have := ih (pre ++ [pt]) (fun k hk hle hs he => by
        have := h k (by simpa only [List.append_assoc, List.singleton_append] using hk)
          (by rw [List.length_append, List.length_singleton] at hle; omega) hs he
        simpa only [List.append_assoc, List.singleton_append] using this)
      rw [List.length_append, List.length_singleton, List.foldl_append, List.foldl_cons,
        List.foldl_nil] at this
      exact this

theorem not_honestOn_of_check {hist : History} {pts : List Point} (hpts : hist.points = pts)
    (tk : Token) (p q : hist.Place) (h : honestLoop manager tk p.val q.val 0 {} pts = false) :
    ¬ Token.HonestOn manager tk hist p q := by
  intro hon
  have e : ∀ a b, scanBefore manager tk.addr (fun w => tk.balance w manager) a hist.points b =
      scanBefore manager tk.addr (fun w => tk.balance w manager) a pts b := by intro a b; rw [hpts]
  have := honestLoop_complete (m := manager) (tk := tk) (start := p.val) (stop := q.val) pts [] (fun k hk _ hs he => by
    simp only [List.nil_append] at hk ⊢
    have hk' : k < hist.points.length := hpts ▸ hk
    have := hon ⟨k, hk'⟩ hs he
    rw [pt_eq hpts, e] at this
    exact this)
  simp only [List.length_nil, List.foldl_nil] at this
  rw [this] at h; cases h

/-- **The manager's hash premise over a set**, from the check over a list with the same members. -/
theorem hashesApart_of_check {hist : History} {p q : hist.Place} {L : List Bytes} {F : Finset Bytes}
    (hm : ∀ x, x ∈ L ↔ x ∈ F)
    (h : tableApartB (wordTable (spanPre manager hist p q ++ L ++ constantPres)) plainSlots = true) :
    HashesApart hist p q F := by
  obtain ⟨h1, h2⟩ := slotsApart_of_check h
  have hP : ∀ x, x ∈ spanPre manager hist p q ++ F.toList ++ constantPres →
      x ∈ spanPre manager hist p q ++ L ++ constantPres := by
    intro x hx
    simp only [List.mem_append, Finset.mem_toList] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr ((hm x).2 hx))
    · exact Or.inr hx
  exact ⟨fun x hx y hy i hi j hj he => h1 x (hP x hx) y (hP y hy) i hi j hj he,
    fun x hx i hi n hn => h2 x (hP x hx) i hi n hn⟩

/-- The listed preimages of one holder and one position, as a list. -/
def listedPreList (c h : Address) (x : Pos) : List Bytes :=
  feesPre c :: claimInnerPre h :: claimOuterPre h c :: x.readPre

theorem mem_listedPreList (c h : Address) (x : Pos) (y : Bytes) :
    y ∈ listedPreList c h x ↔ y ∈ listedPre c {h} {x} := by
  unfold listedPreList listedPre
  simp only [List.mem_cons, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton,
    List.mem_toFinset, exists_eq_left, or_assoc]

/-! ### Ticks, ether -/

def ticksB (pts : List Point) (key : PoolKey) (lo hi : Int) (a b : Nat) : Bool :=
  pts.zipIdx.all fun (pt, j) => !(decide (a ≤ j) && decide (j ≤ b) && pt.kept) ||
    (decide (0 < (tickInfo pt.world key lo).liquidityGross) && decide (0 < (tickInfo pt.world key hi).liquidityGross))

theorem ticks_of_check {hist : History} {pts : List Point} (hpts : hist.points = pts) (key : PoolKey)
    (rg : TickRange) (r₁ r₂ : hist.Place) (h : ticksB pts key rg.lo rg.hi r₁.val r₂.val = true) :
    TicksInitialisedBetween hist key rg r₁ r₂ := by
  intro r h1 h2 hk
  have hr : r.val < pts.length := hpts ▸ r.isLt
  have hm : (pts[r.val], r.val) ∈ pts.zipIdx := by
    have := List.getElem_mem (l := pts.zipIdx) (by simpa only [List.length_zipIdx] using hr)
    simpa only [List.getElem_zipIdx, Nat.zero_add] using this
  have := List.all_eq_true.mp h _ hm
  rw [pt_eq hpts] at hk
  simp only [Fin.le_def] at h1 h2
  simp only [h1, h2, hk, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at this
  rw [world_eq hpts]
  exact this

theorem etherBelow_of {hist : History} {pts : List Point} (hpts : hist.points = pts) (p : hist.Place)
    (h : ∀ (i : Nat) (hi : i < hist.blocks.length), (pts[p.val]'(hpts ▸ p.isLt)).block ≤ i →
      totalEther (hist.blocks[i].parent.state) + withdrawalTotal hist.blocks[i].block.withdrawals < 2 ^ 256) :
    hist.EtherBelowFrom p := by
  intro i hi hb; rw [pt_eq hpts] at hb; exact h i hi hb

/-! ### Values of the statements' terms over the computed points -/

def creditsOn (pts : List Point) (key : PoolKey) (i : Side) (p r₁ r₂ : Nat) :
    Blanc.CL.Outcome (List Credit) :=
  seqOutcomes (((pts.zipIdx).filter fun (pt, j) =>
      decide (p ≤ j) && decide (UpdatesBetween pts r₁ r₂ j pt)).map fun (pt, j) =>
    frameCredits pts key i j pt)

theorem credits_eq {hist : History} {pts : List Point} (hpts : hist.points = pts) (key : PoolKey)
    (i : Side) (p r₁ r₂ : hist.Place) : credits hist key i p r₁ r₂ = creditsOn pts key i p.val r₁.val r₂.val := by
  show creditsOn hist.points key i p.val r₁.val r₂.val = _
  generalize p.val = a; generalize r₁.val = b; generalize r₂.val = c; rw [hpts]


/-! ### A token whose balance of `a` is its slot `a` -/

/-- The token at `tok` that keeps the balance of `a` at storage slot `a` (the harness token). -/
def slotToken (tok : Address) (h : tok ≠ 0) : Token where
  addr := tok
  addr_ne_zero := h
  reads := [tok]
  balance w a := ((w.state.get tok).storage.get a.toU256.toNat.toU256).toNat
  balance_lt _ _ := U256.toNat_lt _
  balance_local w w' h := by
    funext a
    rw [h tok (List.mem_singleton_self _)]

/-! ### Named places and the ledger's terms over the computed points -/

instance (v : Frame.Run.Visit) : Decidable (FinishedHalt v) := by
  unfold FinishedHalt; split <;> infer_instance

/-- `Named` at a point, as a Boolean. -/
def namedB (pt : Point) : Bool :=
  match pt.frame with
  | none => true
  | some ctx => !(RunsAs manager ctx) || pt.closes ||
    match pt.visit with
    | some v => v.frameStart || (spawnOf v).isSome || decide (FinishedHalt v)
    | none => false

theorem named_of {hist : History} {pts : List Point} (hpts : hist.points = pts) (q : hist.Place)
    (h : namedB (pts[q.val]'(hpts ▸ q.isLt)) = true) : Named hist q := by
  unfold Named; rw [pt_eq hpts]
  revert h
  generalize pts[q.val]'(hpts ▸ q.isLt) = pt
  unfold namedB
  cases pt.frame with
  | none => intro _; trivial
  | some ctx =>
    intro h
    cases hv : pt.visit with
    | none =>
      rw [hv] at h
      simp only [Bool.or_false, Bool.or_eq_true, Bool.not_eq_true'] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    | some v =>
      rw [hv] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨v, rfl, by rcases h with (h | h) | h <;> simp only [h, true_or, or_true]⟩)

def deltaAccountsOn (pts : List Point) (a b : Nat) (c : Address) : List Address :=
  ((spanPreOn manager pts a b).filterMap fun x =>
    if x.length = 64 ∧ x.drop 32 = addrWord c then some (wordAddr (Bytes.toU256 (x.take 32)).toNat) else none).dedup

def postedDeltasOn (pts : List Point) (a b : Nat) (w : World) (c : Address) : Int :=
  ((deltaAccountsOn pts a b c).map fun x => delta w x c).sum

def unpostedOn (pts : List Point) (tok : Address) (bal : World → Nat) (a b : Nat) (c : Address) : Int :=
  let s := scanAt manager tok bal a pts b
  ((s.stack ++ s.closed).map (pendingAmount c)).sum

def inProgressOn (pts : List Point) (tok : Address) (bal : World → Nat) (a b : Nat) : Nat :=
  ((scanAt manager tok bal a pts b).stack.map fun e => e.allow.getD 0).sum

def etherInFlightPt (pt : Point) : Nat :=
  match pt.visit with
  | some v =>
    if RunsAs manager v.node.start.context = true then
      match spawnOf v with
      | some sp => if sp.child.message.transfersValue then sp.child.message.context.value.toNat else 0
      | none => 0
    else 0
  | none => 0

theorem postedDeltas_eq {hist : History} {pts : List Point} (hpts : hist.points = pts) (p q : hist.Place)
    (c : Address) : postedDeltas hist p q c = postedDeltasOn pts p.val q.val (pts[q.val]'(hpts ▸ q.isLt)).world c := by
  unfold postedDeltas postedDeltasOn deltaAccounts deltaAccountsOn
  rw [spanPre_eq hpts, world_eq hpts]

theorem scan_eq {hist : History} {pts : List Point} (hpts : hist.points = pts) (tok : Address)
    (bal : World → Nat) (p q : hist.Place) : scan hist tok bal p q = scanAt manager tok bal p.val pts q.val := by
  unfold scan
  have e : ∀ a b, scanAt manager tok bal a hist.points b = scanAt manager tok bal a pts b := by
    intro a b; rw [hpts]
  exact e _ _

theorem unposted_eq {hist : History} {pts : List Point} (hpts : hist.points = pts) (tok : Address)
    (bal : World → Nat) (p q : hist.Place) (c : Address) :
    unposted hist tok bal p q c = unpostedOn pts tok bal p.val q.val c := by
  unfold unposted unpostedOn; rw [scan_eq hpts]

theorem inProgress_eq {hist : History} {pts : List Point} (hpts : hist.points = pts) (tok : Address)
    (bal : World → Nat) (p q : hist.Place) : inProgress hist tok bal p q = inProgressOn pts tok bal p.val q.val := by
  unfold inProgress inProgressOn; rw [scan_eq hpts]

theorem etherInFlight_eq {hist : History} {pts : List Point} (hpts : hist.points = pts) (q : hist.Place) :
    etherInFlight hist q = etherInFlightPt (pts[q.val]'(hpts ▸ q.isLt)) := by
  unfold etherInFlight etherInFlightPt; rw [pt_eq hpts]; rfl

/-- The backing inequality for a token over the computed points. -/
def BackedTokenOn (pts : List Point) (tk : Token) (a b : Nat) (w : World)
    (holders : Finset Address) (positions : Finset Pos) : Prop :=
  let bal : World → Nat := fun w => tk.balance w manager
  let lhs : ℚ := (obligations w tk.addr holders positions : ℚ) + (postedDeltasOn pts a b w tk.addr : ℚ) +
    (unpostedOn pts tk.addr bal a b tk.addr : ℚ) + (inProgressOn pts tk.addr bal a b : ℚ)
  lhs ≤ (bal w : ℚ) ∧ (syncedCurrency w = tk.addr → lhs ≤ (syncedReserve w : ℚ))

instance (pts : List Point) (tk : Token) (a b : Nat) (w : World)
    (holders : Finset Address) (positions : Finset Pos) : Decidable (BackedTokenOn pts tk a b w holders positions) := by
  unfold BackedTokenOn; infer_instance

theorem backedToken_of {hist : History} {pts : List Point} (hpts : hist.points = pts)
    (tk : Token) (p q : hist.Place) (holders : Finset Address) (positions : Finset Pos)
    (h : BackedTokenOn pts tk p.val q.val (pts[q.val]'(hpts ▸ q.isLt)).world holders positions) :
    BackedToken hist tk p q holders positions := by
  dsimp only [BackedToken]
  rw [postedDeltas_eq hpts, unposted_eq hpts, inProgress_eq hpts, world_eq hpts]
  exact h

/-- The backing inequality for ether over the computed points. -/
def BackedEtherOn (pts : List Point) (a b : Nat) (pt : Point) (holders : Finset Address)
    (positions : Finset Pos) : Prop :=
  let w := pt.world
  ((obligations w 0 holders positions : ℚ) + (postedDeltasOn pts a b w 0 : ℚ) +
      (unpostedOn pts 0 etherBalance a b 0 : ℚ) + (etherInFlightPt pt : ℚ)) ≤ (etherBalance w : ℚ)

instance (pts : List Point) (a b : Nat) (pt : Point) (holders : Finset Address) (positions : Finset Pos) :
    Decidable (BackedEtherOn pts a b pt holders positions) := by
  unfold BackedEtherOn; infer_instance

theorem backedEther_of {hist : History} {pts : List Point} (hpts : hist.points = pts) (p q : hist.Place)
    (holders : Finset Address) (positions : Finset Pos)
    (h : BackedEtherOn pts p.val q.val (pts[q.val]'(hpts ▸ q.isLt)) holders positions) :
    BackedEther hist p q holders positions := by
  dsimp only [BackedEther]
  rw [postedDeltas_eq hpts, unposted_eq hpts, etherInFlight_eq hpts, world_eq hpts]
  exact h

end Blanc.V4.Witness
