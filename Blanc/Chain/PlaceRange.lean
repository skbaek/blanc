import Blanc.Chain.PlaceHistory
import Blanc.Chain.PlaceVisits
import Blanc.Chain.RunFacts

/-!
# The place carry over a range of blocks, and the frames a root visits

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC proxy's slots). Two additions to
`PlaceHistory` and `PlaceVisits`:

* `VisitIn T G`: `G` starts a frame among the visits of `T`'s run. Every child that a spine node of
  such a frame runs is again one (`visitIn_child`), and the call that made it is among the calls
  of the frame's run (`spine_child_call`). A frame predicate that consults facts stated per visit
  of a root (who sent it, what it hashed) carries `VisitIn` and reads them there.
* `history_place_carry_range`: `history_place_carry` asked only of the roots of blocks `k` to `e`,
  and concluding only there. A contract's per-point facts often hold over a stretch of the chain
  (a fork scope, an admin's schedule), not to its end.
-/

namespace Blanc.Chain.PlaceCarry

open Jaune Blanc.Chain Blanc.Chain.CallView

/-! ## 1. Children of a spine node -/

/-- A node whose child ran code spawned it and entered it. -/
theorem childNode?_spawn {n G : Frame.Run.Node} (h : childNode? n = some G) :
    ∃ f p pc, step n.start = .ok (.spawn f p pc) ∧ enter f = .run G.start := by
  rcases n with ⟨r, out, t⟩
  cases t with
  | halt | next | callDone | callDoneEnd => cases h
  | callRan hs he ct hres rest =>
    cases h
    exact ⟨_, _, _, hs, he⟩
  | callRanEnd hs he ct hres =>
    cases h
    exact ⟨_, _, _, hs, he⟩

private theorem head_mem {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) :
    Frame.Run.Event.visit ⟨⟨r, out, t⟩, path, kept, fs, enc⟩ ∈
      Frame.Run.eventsFrom t path kept fs enc counter := by
  cases t <;> rw [Frame.Run.eventsFrom] <;> exact List.mem_cons_self

/-- **A spine node's child is a frame-start visit of the run.** -/
theorem spine_child_visit {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) {n G : Frame.Run.Node} (hn : n ∈ Frame.Run.spine t) (hG : childNode? n = some G) :
    ∃ u, Frame.Run.Event.visit u ∈ Frame.Run.eventsFrom t path kept fs enc counter ∧
      u.frameStart = true ∧ u.node = G := by
  cases t with
  | halt hs =>
    rw [Frame.Run.spine, List.mem_singleton] at hn
    subst hn
    cases hG
  | callDoneEnd hs he hres =>
    rw [Frame.Run.spine, List.mem_singleton] at hn
    subst hn
    cases hG
  | next hs rest =>
    rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · cases hG
    · obtain ⟨u, hu, h⟩ := spine_child_visit rest path kept false enc counter hn hG
      refine ⟨u, ?_, h⟩
      rw [Frame.Run.eventsFrom]
      exact List.mem_cons_of_mem _ hu
  | callDone hs he hres rest =>
    rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · cases hG
    · obtain ⟨u, hu, h⟩ := spine_child_visit rest path kept false enc (counter + 1) hn hG
      refine ⟨u, ?_, h⟩
      rw [Frame.Run.eventsFrom]
      exact List.mem_cons_of_mem _ hu
  | callRan hs he ct hres rest =>
    rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · cases hG
      rw [Frame.Run.eventsFrom]
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (head_mem ct _ _ _ _ _)), rfl, rfl⟩
    · obtain ⟨u, hu, h⟩ := spine_child_visit rest path kept false enc (counter + 1) hn hG
      refine ⟨u, ?_, h⟩
      rw [Frame.Run.eventsFrom]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hu))
  | callRanEnd hs he ct hres =>
    rw [Frame.Run.spine, List.mem_singleton] at hn
    subst hn
    cases hG
    rw [Frame.Run.eventsFrom]
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (head_mem ct _ _ _ _ _)), rfl, rfl⟩

/-- **A spine node's child was made by a call among the run's calls**, sited at the node. -/
theorem spine_child_call {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) {n G : Frame.Run.Node} (hn : n ∈ Frame.Run.spine t) (hG : childNode? n = some G) :
    ∃ c ∈ Frame.Run.callsFrom t path kept fs enc counter, c.site.node = n ∧
      ∃ p pc, step n.start = .ok (.spawn c.child p pc) ∧ enter c.child = .run G.start := by
  cases t with
  | halt hs =>
    rw [Frame.Run.spine, List.mem_singleton] at hn
    subst hn
    cases hG
  | callDoneEnd hs he hres =>
    rw [Frame.Run.spine, List.mem_singleton] at hn
    subst hn
    cases hG
  | next hs rest =>
    rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · cases hG
    · obtain ⟨c, hc, h⟩ := spine_child_call rest path kept false enc counter hn hG
      refine ⟨c, ?_, h⟩
      rw [Frame.Run.callsFrom]
      exact hc
  | callDone hs he hres rest =>
    rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · cases hG
    · obtain ⟨c, hc, h⟩ := spine_child_call rest path kept false enc (counter + 1) hn hG
      refine ⟨c, ?_, h⟩
      rw [Frame.Run.callsFrom]
      exact List.mem_cons_of_mem _ hc
  | callRan hs he ct hres rest =>
    rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · cases hG
      rw [Frame.Run.callsFrom]
      exact ⟨_, List.mem_cons_self, rfl, _, _, hs, he⟩
    · obtain ⟨c, hc, h⟩ := spine_child_call rest path kept false enc (counter + 1) hn hG
      refine ⟨c, ?_, h⟩
      rw [Frame.Run.callsFrom]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  | callRanEnd hs he ct hres =>
    rw [Frame.Run.spine, List.mem_singleton] at hn
    subst hn
    cases hG
    rw [Frame.Run.callsFrom]
    exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), rfl, _, _, hs, he⟩

/-! ## 2. Frames a run visits -/

/-- **`G` starts a frame among the visits of `T`'s run**, rolled-back frames included. -/
def VisitIn (T G : Frame.Run.Node) : Prop :=
  ∃ u ∈ Frame.Run.visits T.run, u.frameStart = true ∧ u.node = G

/-- A run's own frame is among its visits. -/
theorem visitIn_self (T : Frame.Run.Node) : VisitIn T T := by
  rcases T with ⟨r, out, t⟩
  refine ⟨⟨⟨r, out, t⟩, [], true, true, []⟩,
    List.mem_filterMap.mpr ⟨.visit ⟨⟨r, out, t⟩, [], true, true, []⟩, ?_, rfl⟩, rfl, rfl⟩
  change _ ∈ Frame.Run.eventsFrom t [] true true [] 0
  cases t <;> rw [Frame.Run.eventsFrom] <;> exact List.mem_cons_self

/-- **The children of a visited frame are visited.** Every child that a spine node of a frame
among `T`'s visits runs is itself among them. -/
theorem visitIn_child {T F : Frame.Run.Node} (hF : VisitIn T F) {n G : Frame.Run.Node}
    (hn : n ∈ Frame.Run.spine F.run) (hG : childNode? n = some G) : VisitIn T G := by
  obtain ⟨u0, hu, hs, rfl⟩ := hF
  obtain ⟨ev, hev, hx⟩ := List.mem_filterMap.mp hu
  cases ev with
  | exit => cases hx
  | visit u' =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hx
    rw [hx] at hev
    obtain ⟨pre, post, split⟩ := List.append_of_mem hev
    obtain ⟨inside, after, hpost, hev', -, -⟩ :=
      eventsFrom_contiguous T.run [] true true [] 0 (fun _ => rfl) pre post u0 split hs
    obtain ⟨w, hw, hws, hwn⟩ := spine_child_visit u0.node.run u0.path u0.kept true u0.enclosing 0 hn hG
    refine ⟨w, List.mem_filterMap.mpr ⟨.visit w, ?_, rfl⟩, hws, hwn⟩
    rw [hev'] at hw
    rw [split]
    rcases List.mem_cons.mp hw with h | h
    · rw [h]
      exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (hpost ▸ List.mem_append_left _ h))

/-! ## 3. Over a range of blocks -/

variable {A : List Address} {codeOf : Address → ByteArray} {b : Address} {P : Storage → Prop}

private theorem isHistory_carry_range (hm : MemberCodes A codeOf) (hb : b ∈ A) {cfg : ChainConfig}
    {start now : BlockChain} {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now)
    (covered : ∀ r ∈ runs, HistoryFork r.fork) (k e : Nat)
    (hR : ∀ i r, runs[i]? = some r → k ≤ i → i ≤ e → ∀ root ∈ r.body.executions,
      RootStep A codeOf b P root)
    (h0 : k = 0 → CodesHeld A codeOf start.state ∧ P (start.state.get b).storage)
    (hs : ∀ i r, runs[i]? = some r → i + 1 = k →
      CodesHeld A codeOf r.post.state ∧ P (r.post.state.get b).storage) :
    (∀ i r, runs[i]? = some r → k ≤ i → i ≤ e → CodesHeld A codeOf r.post.state ∧
        P (r.post.state.get b).storage ∧ ∀ root ∈ r.body.executions, RootSeen A codeOf b P root) ∧
      (k ≤ runs.length → runs.length ≤ e + 1 →
        CodesHeld A codeOf now.state ∧ P (now.state.get b).storage) := by
  induction h with
  | refl =>
    refine ⟨fun _ _ h => (by rw [List.getElem?_nil] at h; cases h), fun hk _ => h0 ?_⟩
    rw [List.length_nil] at hk
    omega
  | @step runs last hpre ih =>
    have lift : ∀ i r, runs[i]? = some r → (runs ++ [last])[i]? = some r := fun i r hi => by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
      exact hi
    have hlastIdx : (runs ++ [last])[runs.length]? = some last := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have hlast := List.mem_append_right runs (List.mem_singleton_self last)
    obtain ⟨hposts, hnow⟩ := ih (fun r hr => covered r (List.mem_append_left _ hr))
      (fun i r hi hk he => hR i r (lift i r hi) hk he) (fun i r hi hk => hs i r (lift i r hi) hk)
    have hblock : k ≤ runs.length → runs.length ≤ e → CodesHeld A codeOf last.post.state ∧
        P (last.post.state.get b).storage ∧ ∀ root ∈ last.body.executions, RootSeen A codeOf b P root :=
      fun hle hlee => by
        obtain ⟨hc, hp⟩ := hnow hle (by omega)
        exact block_carry_of hm hb last (covered last hlast) hc (hR runs.length last hlastIdx hle hlee) hp
    have hpost : k ≤ runs.length + 1 → runs.length ≤ e →
        CodesHeld A codeOf last.post.state ∧ P (last.post.state.get b).storage := fun hk hle => by
      rcases Nat.lt_or_ge runs.length k with hlt | hge
      · exact hs runs.length last hlastIdx (by omega)
      · exact ⟨(hblock hge hle).1, (hblock hge hle).2.1⟩
    refine ⟨fun i r hi hk he => ?_, fun hk hle => ?_⟩
    · rcases Nat.lt_or_ge i runs.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hi
        exact hposts i r hi hk he
      · rw [List.getElem?_append_right hge] at hi
        rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · rw [← heq, Nat.sub_self] at hi
          cases hi
          exact hblock (by omega) (by omega)
        · rw [List.getElem?_eq_none (by rw [List.length_singleton]; omega)] at hi
          cases hi
    · rw [List.length_append, List.length_singleton] at hk hle
      exact hpost hk (by omega)

/-- **`Inv` of a member's words over blocks `k` to `e`, from per-point obligations.**
`history_place_carry` with its root obligations asked only of the roots of blocks `k` to `e`: `Inv`
holds at the end of each of those blocks, at each of their roots' checkpoints, and before every
committed instruction of each root's view; and the members hold their codes at the end of each of
those blocks. -/
theorem history_place_carry_range (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hb : b ∈ A) {Inv : (U256 → U256) → Prop} (k e : Nat)
    (Frm : TopLevel.Execution → Frame.Run.Node → Prop)
    (hroot : ∀ i r, hist.runs[i]? = some r → k ≤ i → i ≤ e → ∀ root ∈ r.body.executions,
      CodesAtRoot A codeOf root → Inv (wordsOf b root.frame.checkpoint.world) →
      MemberGuarded A codeOf root.run.visits ∧ PlaceRules b Inv (Frm root) ∧
        Frm root (rootNode root))
    (h0 : k = 0 → CodesHeld A codeOf hist.start.state ∧ WordsHold Inv (hist.start.state.get b).storage)
    (hs : ∀ i r, hist.runs[i]? = some r → i + 1 = k →
      CodesHeld A codeOf r.post.state ∧ WordsHold Inv (r.post.state.get b).storage) :
    ∀ i r, hist.runs[i]? = some r → k ≤ i → i ≤ e → CodesHeld A codeOf r.post.state ∧
      WordsHold Inv (r.post.state.get b).storage ∧
      ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root ∧
        Inv (wordsOf b root.frame.checkpoint.world) ∧
        ∀ x, Item.step x ∈ everywhere [executionDid root] → Inv (wordsOf b x.state.world) := by
  have hC := hm.size_ne b hb
  have step : ∀ i r, hist.runs[i]? = some r → k ≤ i → i ≤ e → ∀ root ∈ r.body.executions,
      CodesAtRoot A codeOf root → Inv (wordsOf b root.frame.checkpoint.world) →
      MemberGuarded A codeOf root.run.visits ∧ Inv (wordsOf b (settledWorld root)) ∧
        ∀ x, Item.step x ∈ everywhere [executionDid root] → Inv (wordsOf b x.state.world) :=
    fun i r hr hk he root hrt hca hinv => by
      obtain ⟨hg, rules, frm⟩ := hroot i r hr hk he root hrt hca hinv
      obtain ⟨settled, seen⟩ := place_carry_root rules hC root (hca b hb) frm hinv
      exact ⟨hg, settled, seen⟩
  obtain ⟨h1, -⟩ := isHistory_carry_range (P := WordsHold Inv) hm hb hist.isHistory hcov k e
    (fun i r hr hk he root hrt hca hp =>
      ⟨(step i r hr hk he root hrt hca hp).1, (step i r hr hk he root hrt hca hp).2.1⟩)
    h0 hs
  intro i r hr hk he
  refine ⟨(h1 i r hr hk he).1, (h1 i r hr hk he).2.1, fun root hrt => ?_⟩
  obtain ⟨hca, hp⟩ := (h1 i r hr hk he).2.2 root hrt
  exact ⟨hca, hp, (step i r hr hk he root hrt hca hp).2.2⟩

end Blanc.Chain.PlaceCarry
