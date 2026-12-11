import Blanc.Chain.PlaceRange

/-!
# The place carry with a state predicate carried root by root

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC upgraders). `PlaceHistory` and
`PlaceRange` carry a property `P` of one member's storage through a history, root by root, each
root's obligation (`RootStep`) given `P` where it is entered. Some per-root facts hold only while a
second fact about the state holds (an upgrader alive with its slots, or the admin home), and that
fact is itself carried root by root using what the first carry says at the root. This file adds such
a predicate `J` to the carry, additively:

* `J j i s`: the state `s` before the `i`-th root of block `j` (roots counted in the order of the
  block's operations, `Block.Run.body.executions`); between roots `J j i` is kept by every
  operation that runs no root;
* each root's obligation receives `J` before it (`JBefore`: the state the root's operation starts
  from, with the members' codes), and each operation's `J` obligation receives what the carry
  says of its root (`RootSeen`, the guard, `P` where it settles) and returns `J` after it;
* `J` passes from the end of block `j` to the start of block `j + 1` by an obligation.

`op_carry_joint`, `body_carry_joint`, `block_carry_joint` are the joint forms of
`op_carry_of`, `body_carry_of`, `block_carry_of` (derived from them); `history_place_carry_joint`
is `history_place_carry_range` with `J`.
-/

namespace Blanc.Chain.PlaceCarry

open Jaune Blanc.Chain Blanc.Chain.CallView

variable {A : List Address} {codeOf : Address → ByteArray} {b : Address} {P : Storage → Prop}

/-- **`J` before a root**: the root is run by an operation that starts from a state with the
members' codes where `J i` holds. -/
def JBefore (A : List Address) (codeOf : Address → ByteArray) (block : BlockContext)
    (J : Nat → State → Prop) (i : Nat) (root : TopLevel.Execution) : Prop :=
  ∃ q op rec next, Body.stepRecorded block q op = .ok (rec, next) ∧ rec.execution? = some root ∧
    CodesHeld A codeOf q.state ∧ J i q.state

/-- **The `J` step of an operation**: from `J i` where the operation starts, `J (i + 1)` where it
ends if it runs the `i`-th root (given what the carry says of that root), `J i` if it runs none. -/
def JStep (A : List Address) (codeOf : Address → ByteArray) (b : Address) (P : Storage → Prop)
    (block : BlockContext) (roots : List TopLevel.Execution) (J : Nat → State → Prop) : Prop :=
  ∀ q op rec next i, Body.stepRecorded block q op = .ok (rec, next) →
    CodesHeld A codeOf q.state → P (q.state.get b).storage → J i q.state →
    (∀ root, rec.execution? = some root → roots[i]? = some root → RootSeen A codeOf b P root →
      MemberGuarded A codeOf root.run.visits → P ((settledWorld root).state.get b).storage →
      J (i + 1) next.state) ∧
    (rec.execution? = none → J i next.state)

/-! ## 1. An operation, a body, a block -/

/-- **An operation carries `P` and `J`.** -/
theorem op_carry_joint (hm : MemberCodes A codeOf) (hb : b ∈ A) {block : BlockContext}
    {q next : Jaune.Body.InterimResult} {op : BodyOperation} {rec : Body.OperationResult}
    {roots : List TopLevel.Execution} {J : Nat → State → Prop} {i : Nat}
    (hn : block.rules.stateGas = none) (hc : CodesHeld A codeOf q.state)
    (h : Body.stepRecorded block q op = .ok (rec, next))
    (hidx : ∀ root, rec.execution? = some root → roots[i]? = some root)
    (hR : ∀ root, rec.execution? = some root → JBefore A codeOf block J i root →
      RootStep A codeOf b P root)
    (hJ : JStep A codeOf b P block roots J) (hp0 : P (q.state.get b).storage) (hj0 : J i q.state) :
    CodesHeld A codeOf next.state ∧ P (next.state.get b).storage ∧
      (∀ root, rec.execution? = some root → RootSeen A codeOf b P root ∧
        JBefore A codeOf block J i root ∧ J (i + 1) next.state) ∧
      (rec.execution? = none → J i next.state) := by
  have before : ∀ root, rec.execution? = some root → JBefore A codeOf block J i root :=
    fun root hr => ⟨q, op, rec, next, h, hr, hc, hj0⟩
  obtain ⟨hc1, hp1, hs1⟩ := op_carry_of hm hb hn hc h (fun root hr => hR root hr (before root hr)) hp0
  obtain ⟨hjSome, hjNone⟩ := hJ q op rec next i h hc hp0 hj0
  refine ⟨hc1, hp1, fun root hr => ?_, hjNone⟩
  have seen := hs1 root hr
  have step := hR root hr (before root hr) seen.1 seen.2
  exact ⟨seen, before root hr, hjSome root hr (hidx root hr) seen step.1 step.2⟩

/-- **A body carries `P` and `J`**, its roots counted from `pre.length` in the block's list
`roots = pre ++ …`. -/
theorem body_carry_joint (hm : MemberCodes A codeOf) (hb : b ∈ A) {block : BlockContext}
    {J : Nat → State → Prop} {roots : List TopLevel.Execution}
    (hn : block.rules.stateGas = none)
    (hR : ∀ i root, roots[i]? = some root → JBefore A codeOf block J i root →
      RootStep A codeOf b P root)
    (hJ : JStep A codeOf b P block roots J) :
    ∀ {q : Jaune.Body.InterimResult} {ops : List BodyOperation} {res : Body.RecordedResult}
      (pre : List TopLevel.Execution), roots = pre ++ res.records.filterMap Body.OperationResult.execution? →
      CodesHeld A codeOf q.state → Body.runRecorded block q ops = .ok res →
      P (q.state.get b).storage → J pre.length q.state →
      CodesHeld A codeOf res.final.state ∧ P (res.final.state.get b).storage ∧
        J roots.length res.final.state ∧
        ∀ i root, pre.length ≤ i → roots[i]? = some root →
          RootSeen A codeOf b P root ∧ JBefore A codeOf block J i root := by
  intro q ops
  induction ops generalizing q with
  | nil =>
    intro res pre hroots hc h hp0 hj0
    cases h
    simp only [List.filterMap_nil, List.append_nil] at hroots
    subst hroots
    refine ⟨hc, hp0, hj0, fun i root hi hr => ?_⟩
    rw [List.getElem?_eq_none hi] at hr
    cases hr
  | cons op ops ih =>
    intro res pre hroots hc h hp0 hj0
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    change roots = pre ++ (rec :: tail).filterMap Body.OperationResult.execution? at hroots
    rw [List.filterMap_cons] at hroots
    cases hx : rec.execution? with
    | none =>
      rw [hx] at hroots
      obtain ⟨hc1, hp1, -, hjn⟩ := op_carry_joint (i := pre.length) hm hb hn hc hstep
        (fun root hr => by rw [hx] at hr; cases hr) (fun root hr => hR _ root (by rw [hx] at hr; cases hr))
        hJ hp0 hj0
      exact ih (res := ⟨tail, endPrefix⟩) pre hroots hc1 hbody hp1 (hjn hx)
    | some root =>
      rw [hx] at hroots
      have hidx : roots[pre.length]? = some root := by
        rw [hroots, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      obtain ⟨hc1, hp1, hjs, -⟩ := op_carry_joint (i := pre.length) hm hb hn hc hstep
        (fun r hr => by rw [hx] at hr; cases hr; exact hidx)
        (fun r hr => by rw [hx] at hr; cases hr; exact hR _ root hidx) hJ hp0 hj0
      obtain ⟨seen, bef, hj1⟩ := hjs root hx
      have hroots' : roots = (pre ++ [root]) ++ tail.filterMap Body.OperationResult.execution? := by
        rw [hroots, List.append_assoc]
        rfl
      obtain ⟨hc2, hp2, hj2, hs2⟩ := ih (res := ⟨tail, endPrefix⟩) (pre ++ [root]) hroots' hc1 hbody hp1
        (by rw [List.length_append, List.length_singleton]; exact hj1)
      refine ⟨hc2, hp2, hj2, fun i r hi hr => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with heq | hlt
      · subst heq
        rw [hidx] at hr
        cases hr
        exact ⟨seen, bef⟩
      · exact hs2 i r (by rw [List.length_append, List.length_singleton]; omega) hr

/-- **A block carries `P` and `J`**, from `J j 0` at its parent to `J j (roots)` at its end. -/
theorem block_carry_joint (hm : MemberCodes A codeOf) (hb : b ∈ A) {cfg : ChainConfig}
    (r : Block.Run cfg) (hf : HistoryFork r.fork) {J : Nat → State → Prop}
    (hc : CodesHeld A codeOf r.parent.state)
    (hR : ∀ i root, r.body.executions[i]? = some root →
      JBefore A codeOf (initBlockContext r.fork r.parent r.block.header) J i root →
      RootStep A codeOf b P root)
    (hJ : JStep A codeOf b P (initBlockContext r.fork r.parent r.block.header) r.body.executions J)
    (hp0 : P (r.parent.state.get b).storage) (hj0 : J 0 r.parent.state) :
    CodesHeld A codeOf r.post.state ∧ P (r.post.state.get b).storage ∧
      J r.body.executions.length r.post.state ∧
      ∀ i root, r.body.executions[i]? = some root → RootSeen A codeOf b P root ∧
        JBefore A codeOf (initBlockContext r.fork r.parent r.block.header) J i root := by
  have hb' := r.run_eq
  unfold Block.runBodyRecorded at hb'
  obtain ⟨_, _, hb'⟩ := Except.bind_eq_ok hb'
  obtain ⟨⟨records, final⟩, hbody, hb'⟩ := Except.bind_eq_ok hb'
  have hr := (Except.ok.inj hb').symm
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf
  have hstate := r.post_state
  have hroots : r.body.executions = [] ++ records.filterMap Body.OperationResult.execution? := by
    rw [hr]
    rfl
  obtain ⟨hc1, hp1, hj1, hs1⟩ := body_carry_joint (P := P) hm hb hn hR hJ
    (res := ⟨records, final⟩) [] hroots hc hbody hp0 hj0
  rw [hr] at hstate
  rw [← hstate]
  exact ⟨hc1, hp1, hj1, fun i root hroot => hs1 i root (Nat.zero_le _) hroot⟩

/-! ## 2. Over a range of blocks -/

/-- The block context of a block run. -/
abbrev blockCtx {cfg : ChainConfig} (r : Block.Run cfg) : BlockContext :=
  initBlockContext r.fork r.parent r.block.header

private theorem isHistory_carry_joint (hm : MemberCodes A codeOf) (hb : b ∈ A) {cfg : ChainConfig}
    {start now : BlockChain} {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now)
    (covered : ∀ r ∈ runs, HistoryFork r.fork) (k e : Nat) (J : Nat → Nat → State → Prop)
    (hR : ∀ j r, runs[j]? = some r → k ≤ j → j ≤ e → ∀ i root, r.body.executions[i]? = some root →
      JBefore A codeOf (blockCtx r) (J j) i root → RootStep A codeOf b P root)
    (hJ : ∀ j r, runs[j]? = some r → k ≤ j → j ≤ e → JStep A codeOf b P (blockCtx r) r.body.executions (J j))
    (hNext : ∀ j r, runs[j]? = some r → k ≤ j → j < e → J j r.body.executions.length r.post.state →
      J (j + 1) 0 r.post.state)
    (h0 : k = 0 → CodesHeld A codeOf start.state ∧ P (start.state.get b).storage ∧ J 0 0 start.state)
    (hs : ∀ i r, runs[i]? = some r → i + 1 = k →
      CodesHeld A codeOf r.post.state ∧ P (r.post.state.get b).storage ∧ J k 0 r.post.state) :
    (∀ j r, runs[j]? = some r → k ≤ j → j ≤ e → CodesHeld A codeOf r.post.state ∧
        P (r.post.state.get b).storage ∧ J j r.body.executions.length r.post.state ∧
        ∀ i root, r.body.executions[i]? = some root → RootSeen A codeOf b P root ∧
          JBefore A codeOf (blockCtx r) (J j) i root) ∧
      (k ≤ runs.length → runs.length ≤ e →
        CodesHeld A codeOf now.state ∧ P (now.state.get b).storage ∧ J runs.length 0 now.state) := by
  induction h with
  | refl =>
    refine ⟨fun _ _ h => (by rw [List.getElem?_nil] at h; cases h), fun hk _ => ?_⟩
    rw [List.length_nil] at hk ⊢
    exact h0 (by omega)
  | @step runs last hpre ih =>
    have lift : ∀ i r, runs[i]? = some r → (runs ++ [last])[i]? = some r := fun i r hi => by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
      exact hi
    have hlastIdx : (runs ++ [last])[runs.length]? = some last := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have hlast := List.mem_append_right runs (List.mem_singleton_self last)
    obtain ⟨hposts, hnow⟩ := ih (fun r hr => covered r (List.mem_append_left _ hr))
      (fun j r hi hk he => hR j r (lift j r hi) hk he) (fun j r hi hk he => hJ j r (lift j r hi) hk he)
      (fun j r hi hk he => hNext j r (lift j r hi) hk he) (fun i r hi hk => hs i r (lift i r hi) hk)
    have hblock : k ≤ runs.length → runs.length ≤ e → CodesHeld A codeOf last.post.state ∧
        P (last.post.state.get b).storage ∧ J runs.length last.body.executions.length last.post.state ∧
        ∀ i root, last.body.executions[i]? = some root → RootSeen A codeOf b P root ∧
          JBefore A codeOf (blockCtx last) (J runs.length) i root :=
      fun hle hlee => by
        obtain ⟨hc, hp, hj⟩ := hnow hle hlee
        exact block_carry_joint hm hb last (covered last hlast) hc
          (hR runs.length last hlastIdx hle hlee) (hJ runs.length last hlastIdx hle hlee) hp hj
    have hpost : k ≤ runs.length + 1 → runs.length + 1 ≤ e →
        CodesHeld A codeOf last.post.state ∧ P (last.post.state.get b).storage ∧
          J (runs.length + 1) 0 last.post.state := fun hk hle => by
      rcases Nat.lt_or_ge runs.length k with hlt | hge
      · have := hs runs.length last hlastIdx (by omega)
        rw [show runs.length + 1 = k by omega]
        exact this
      · obtain ⟨hc, hp, hj, -⟩ := hblock hge (by omega)
        exact ⟨hc, hp, hNext runs.length last hlastIdx hge (by omega) hj⟩
    refine ⟨fun i r hi hk he => ?_, fun hk hle => ?_⟩
    · rcases Nat.lt_or_ge i runs.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hi
        exact hposts i r hi hk he
      · rw [List.getElem?_append_right hge] at hi
        rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · subst heq
          rw [Nat.sub_self] at hi
          cases hi
          exact hblock (by omega) (by omega)
        · rw [List.getElem?_eq_none (by rw [List.length_singleton]; omega)] at hi
          cases hi
    · rw [List.length_append, List.length_singleton] at hk hle ⊢
      exact hpost hk hle

/-- **`Inv` of a member's words and a state predicate `J` over blocks `k` to `e`.**
`history_place_carry_range` with `J` carried root by root: each root's obligations receive `J`
before it (`JBefore`), each operation's `J` obligation (`JStep`) receives what the carry says of its
root, `J` passes between blocks by `hNext`, and is seeded with the words at the end of block
`k - 1` (or the history's start). Concludes, besides `history_place_carry_range`'s facts, `J` at
the end of each block and before each of its roots. -/
theorem history_place_carry_joint (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hb : b ∈ A) {Inv : (U256 → U256) → Prop} (k e : Nat)
    (Frm : TopLevel.Execution → Frame.Run.Node → Prop) (J : Nat → Nat → State → Prop)
    (hroot : ∀ j r, hist.runs[j]? = some r → k ≤ j → j ≤ e → ∀ i root, r.body.executions[i]? = some root →
      JBefore A codeOf (blockCtx r) (J j) i root →
      CodesAtRoot A codeOf root → Inv (wordsOf b root.frame.checkpoint.world) →
      MemberGuarded A codeOf root.run.visits ∧ PlaceRules b Inv (Frm root) ∧
        Frm root (rootNode root))
    (hJ : ∀ j r, hist.runs[j]? = some r → k ≤ j → j ≤ e →
      JStep A codeOf b (WordsHold Inv) (blockCtx r) r.body.executions (J j))
    (hNext : ∀ j r, hist.runs[j]? = some r → k ≤ j → j < e → J j r.body.executions.length r.post.state →
      J (j + 1) 0 r.post.state)
    (h0 : k = 0 → CodesHeld A codeOf hist.start.state ∧ WordsHold Inv (hist.start.state.get b).storage ∧
      J 0 0 hist.start.state)
    (hs : ∀ i r, hist.runs[i]? = some r → i + 1 = k →
      CodesHeld A codeOf r.post.state ∧ WordsHold Inv (r.post.state.get b).storage ∧ J k 0 r.post.state) :
    ∀ j r, hist.runs[j]? = some r → k ≤ j → j ≤ e → CodesHeld A codeOf r.post.state ∧
      WordsHold Inv (r.post.state.get b).storage ∧ J j r.body.executions.length r.post.state ∧
      ∀ i root, r.body.executions[i]? = some root → CodesAtRoot A codeOf root ∧
        Inv (wordsOf b root.frame.checkpoint.world) ∧ JBefore A codeOf (blockCtx r) (J j) i root ∧
        ∀ x, Item.step x ∈ everywhere [executionDid root] → Inv (wordsOf b x.state.world) := by
  have hC := hm.size_ne b hb
  have step : ∀ j r, hist.runs[j]? = some r → k ≤ j → j ≤ e → ∀ i root,
      r.body.executions[i]? = some root → JBefore A codeOf (blockCtx r) (J j) i root →
      CodesAtRoot A codeOf root → Inv (wordsOf b root.frame.checkpoint.world) →
      MemberGuarded A codeOf root.run.visits ∧ Inv (wordsOf b (settledWorld root)) ∧
        ∀ x, Item.step x ∈ everywhere [executionDid root] → Inv (wordsOf b x.state.world) :=
    fun j r hr hk he i root hrt hjb hca hinv => by
      obtain ⟨hg, rules, frm⟩ := hroot j r hr hk he i root hrt hjb hca hinv
      obtain ⟨settled, seen⟩ := place_carry_root rules hC root (hca b hb) frm hinv
      exact ⟨hg, settled, seen⟩
  obtain ⟨h1, -⟩ := isHistory_carry_joint (P := WordsHold Inv) hm hb hist.isHistory hcov k e J
    (fun j r hr hk he i root hrt hjb hca hp =>
      ⟨(step j r hr hk he i root hrt hjb hca hp).1, (step j r hr hk he i root hrt hjb hca hp).2.1⟩)
    hJ hNext h0 hs
  intro j r hr hk he
  obtain ⟨hc, hp, hj, hroots⟩ := h1 j r hr hk he
  refine ⟨hc, hp, hj, fun i root hrt => ?_⟩
  obtain ⟨⟨hca, hinv⟩, hjb⟩ := hroots i root hrt
  exact ⟨hca, hinv, hjb, (step j r hr hk he i root hrt hjb hca hinv).2.2⟩

end Blanc.Chain.PlaceCarry
