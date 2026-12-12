import Blanc.Chain.FrameInProgress
import Blanc.Composition.Uniswap.V4.Proof.RulesSpineMoves

/-!
# Token rules up to a node in a frame in progress

A walk outside the token's storage context keeps the rules up to its endpoint.
An ordinary step and an open call's entry preserve the token's words. Calls
already returned contribute their singleton rules, with only their committed
execution inside. The same walk carries a predicate of the token's words,
a predicate of the nodes that supplies the local call obligations, and
observations of the items already done.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4

/-- Local rules along a walk outside the token. The index-zero call witnesses
describe the node at which the walk stands. The site equality lets a caller
recover the corresponding witness on an enclosing frame's spine. Only
the accounting conclusions need `entry`. The storage and item invariants
remain available independently. -/
structure PrefixMoveRules (B : RuleBook) (H : Frame.Run.Node → Prop)
    (Inv : (U256 → U256) → Prop) (entry : Prop) : Prop where
  /-- Carry the node predicate when the caller proceeds or resumes. -/
  next : ∀ {site resumed}, H site → site.start.context.recipient ≠ B.token.addr →
    site.parentNext = some resumed → H resumed
  /-- Carry the node predicate when the walk follows an open call into its callee. -/
  enter : ∀ {site callee}, H site → site.start.context.recipient ≠ B.token.addr →
    enteredNode? site = some callee → H callee
  /-- Check the rules for a call that finished during entry. Its storage is preserved. -/
  done : ∀ {site} (c : DoneAt site 0),
    (⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩ : Frame.Run.Node) = site →
    H site → site.start.context.recipient ≠ B.token.addr →
    (site.start.state.world.state.get B.token.addr).code.size ≠ 0 →
    Inv (wordsOf B.token.addr site.start.state.world) →
    RulesOver B c.f.enteredWorld [c.item] c.state.world
  /-- Check the rules for the returned call item and restore the invariant at the caller. -/
  ran : ∀ {site} (c : RanAt site 0), c.node = site →
    H site → site.start.context.recipient ≠ B.token.addr →
    (site.start.state.world.state.get B.token.addr).code.size ≠ 0 →
    Inv (wordsOf B.token.addr site.start.state.world) →
    (entry → RulesOver B c.made.start [c.item] c.state.world) ∧ Inv (wordsOf B.token.addr c.state.world)

private theorem words_eq_of_sload {a : Address} {w w' : World}
    (same : ∀ k, sload a w' k = sload a w k) : wordsOf a w' = wordsOf a w := by
  funext k
  have hk := same k.toNat
  rw [sload, sload, toU256_toNat] at hk
  exact U256.toNat_inj _ _ hk

private theorem enteredNode_words {a : Address} {site callee : Frame.Run.Node}
    (enters : enteredNode? site = some callee)
    (coded : (site.start.state.world.state.get a).code.size ≠ 0) :
    wordsOf a callee.start.state.world = wordsOf a site.start.state.world ∧
      (callee.start.state.world.state.get a).code.size ≠ 0 := by
  rcases site with ⟨r, out, run⟩
  cases run with
  | halt | next | callDone | callDoneEnd => cases enters
  | callRan stepped entered child returned rest | callRanEnd stepped entered child returned =>
    obtain rfl := Option.some.inj enters
    obtain ⟨words, -, code⟩ := spawn_entry_words stepped entered coded
    exact ⟨words_eq_of_sload words, fun empty => coded (code.symm ▸ empty)⟩

private theorem rulesOver_nil {B : RuleBook} {start finish : World}
    (move : MoveOK B ⟨start, finish, none⟩) : RulesOver B start [] finish := by
  apply RulesOver.of_moves
  · intro m member
    rw [movesOver_eq, movesFrom_nil, List.nil_append, List.mem_singleton] at member
    exact member ▸ move
  · intro made inside after member
    rw [everywhere] at member
    exact (List.not_mem_nil member).elim

private theorem rulesOver_cons_step {B : RuleBook} {start finish : World}
    {r : Frame.Running} {items : List Item}
    (move : MoveOK B ⟨start, r.state.world, none⟩)
    (tail : RulesOver B r.state.world items finish) :
    RulesOver B start (.step r :: items) finish := by
  apply RulesOver.of_moves
  · intro m member
    rw [movesOver_eq, movesFrom_step, List.cons_append] at member
    rcases List.mem_cons.mp member with rfl | inTail
    · exact move
    · exact tail.moveOK m inTail
  · intro made inside after member
    rw [everywhere] at member
    rcases List.mem_cons.mp member with same | inTail
    · cases same
    · exact ⟨tail.transferMost _ _ _ inTail, tail.balanceTrue _ _ _ inTail⟩

/-- The changes of world along two lists one after the other: those along the first, then those
along the second from where the first left off. -/
theorem movesFrom_append (tok : Address) (use : Option Call) :
    ∀ (w : World) (A B : List Item), movesFrom tok use w (A ++ B) =
      ((movesFrom tok use w A).1 ++ (movesFrom tok use (movesFrom tok use w A).2 B).1,
        (movesFrom tok use (movesFrom tok use w A).2 B).2)
  | w, [], B => by
    simp only [List.nil_append, movesFrom_nil]
  | w, .step b :: A, B => by
    simp only [List.cons_append, movesFrom_step, movesFrom_append tok use _ A B]
  | w, .call made inside after :: A, B => by
    simp only [List.cons_append, movesFrom_call, movesFrom_append tok use after A B,
      List.append_assoc]

/-- Over nothing done, from a world to itself, a token keeps the rules. -/
theorem RulesOver.nil_self (B : RuleBook) (w : World) : RulesOver B w [] w :=
  rulesOver_nil (MoveOK.of_same rfl rfl)

/-- **The rules over two stretches one after the other**, the second starting with an instruction
run in the world the first ends in. -/
theorem RulesOver.append_step {B : RuleBook} {w0 w1 w2 : World} {A rest : List Item}
    {b : Frame.Running} (first : RulesOver B w0 A w1) (second : RulesOver B w1 (.step b :: rest) w2)
    (at1 : b.state.world = w1) : RulesOver B w0 (A ++ .step b :: rest) w2 := by
  have m1 := first.moveOK
  have m2 := second.moveOK
  rw [movesOver_eq] at m1
  rw [movesOver_eq, movesFrom_step] at m2
  refine RulesOver.of_moves (fun m member => ?_) (fun made inside after member => ?_)
  · rw [movesOver_eq, movesFrom_append, movesFrom_step] at member
    rcases List.mem_append.mp member with member | last
    · rcases List.mem_append.mp member with inA | inB
      · exact m1 m (List.mem_append_left _ inA)
      · rcases List.mem_cons.mp inB with rfl | inR
        · rw [at1]
          exact m1 _ (List.mem_append_right _ List.mem_cons_self)
        · exact m2 m (List.mem_append_left _ (List.mem_cons_of_mem _ inR))
    · exact m2 m (List.mem_append_right _ last)
  · rcases mem_everywhere_append.mp member with h | h
    · exact ⟨first.transferMost _ _ _ h, first.balanceTrue _ _ _ h⟩
    · exact ⟨second.transferMost _ _ _ h, second.balanceTrue _ _ _ h⟩


/-- A call completing at entry contributes just the spawning instruction to the
prefix. Its starting storage agrees with the storage at the instruction. -/
theorem RulesOver.append_site {B : RuleBook} {start finish : World} {prior : List Item}
    {site : Frame.Running} (prefixRules : RulesOver B start prior site.state.world)
    (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (same : wordsOf B.token.addr finish = wordsOf B.token.addr site.state.world) :
    RulesOver B start (prior ++ [.step site]) finish :=
  prefixRules.append_step (rulesOver_cons_step (MoveOK.of_words reads rfl)
    (rulesOver_nil (MoveOK.of_words reads same))) rfl

private theorem rulesOver_cons_call {B : RuleBook} {start after finish : World} {made : Call}
    {inside items : List Item} (entry : MoveOK B ⟨start, made.start, none⟩)
    (call : RulesOver B made.start [.call made inside after] after)
    (tail : RulesOver B after items finish) :
    RulesOver B start (.call made inside after :: items) finish := by
  obtain ⟨inner, returned⟩ := call.callMoves
  apply RulesOver.of_moves
  · intro m member
    simp only [movesOver_eq, movesFrom_call, List.cons_append, List.append_assoc] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact entry
    rcases List.mem_append.mp member with inCall | later
    · exact inner m inCall
    · rcases List.mem_cons.mp later with rfl | later
      · exact returned
      · exact tail.moveOK m later
  · intro c body post member
    rw [← List.singleton_append] at member
    rcases mem_everywhere_append.mp member with here | later
    · exact ⟨call.transferMost _ _ _ here, call.balanceTrue _ _ _ here⟩
    · exact ⟨tail.transferMost _ _ _ later, tail.balanceTrue _ _ _ later⟩

private theorem resumed_coded {a : Address} {r resumed : Frame.Running} {out : Except Fault Frame.Exit}
    {run : Frame.Run r (.exit out)} {rest : Frame.Run resumed (.exit out)}
    (edge : (⟨r, out, run⟩ : Frame.Run.Node).parentNext = some ⟨resumed, out, rest⟩)
    (coded : (r.state.world.state.get a).code.size ≠ 0) :
    (resumed.state.world.state.get a).code.size ≠ 0 := by
  have member := spine_mem_parentNext (Blanc.Lift.spine_self_mem ⟨r, out, run⟩) edge
  have same := (spine_keep_code run coded rfl).1 _ member
  rw [show (resumed.state.world.state.get a).code = (r.state.world.state.get a).code from same]
  exact coded

/-- From a world agreeing with the walk's first node on the token's words,
the items before the reached node satisfy the book. The storage invariant
and the local node predicate also hold at the endpoint, including when it
is the first node inside the token. Each returned call can use its inclusion
in the known items to check its committed execution and carry an additional
property of the storage to the next site. -/
theorem PrefixMoveRules.withItems {B : RuleBook} {H : Frame.Run.Node → Prop}
    {Inv : (U256 → U256) → Prop} {entry : Prop} (rules : PrefixMoveRules B H Inv entry)
    (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    {F n : Frame.Run.Node} {before : List Item} (reached : ReachedOutside B.token.addr F before n)
    {start : World} (agree : wordsOf B.token.addr F.start.state.world = wordsOf B.token.addr start)
    (coded : (F.start.state.world.state.get B.token.addr).code.size ≠ 0)
    (inv : Inv (wordsOf B.token.addr F.start.state.world)) (frm : H F)
    (P : Item → Prop) (known : List Item)
    (J : (U256 → U256) → Prop) (seed : J (wordsOf B.token.addr F.start.state.world))
    (seen : ∀ x ∈ everywhere before, x ∈ everywhere known)
    (step : ∀ r, P (.step r))
    (done : ∀ {site} (c : DoneAt site 0),
      (⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩ : Frame.Run.Node) = site →
      H site → site.start.context.recipient ≠ B.token.addr →
      (site.start.state.world.state.get B.token.addr).code.size ≠ 0 →
      Inv (wordsOf B.token.addr site.start.state.world) →
      (∀ x ∈ everywhere [c.item], x ∈ everywhere known) →
      ∀ x ∈ everywhere [c.item], P x)
    (ran : ∀ {site} (c : RanAt site 0), c.node = site →
      H site → site.start.context.recipient ≠ B.token.addr →
      (site.start.state.world.state.get B.token.addr).code.size ≠ 0 →
      Inv (wordsOf B.token.addr site.start.state.world) →
      (∀ x ∈ everywhere [c.item], x ∈ everywhere known) →
      (∀ x ∈ everywhere [c.item], P x) ∧
        (J (wordsOf B.token.addr site.start.state.world) → J (wordsOf B.token.addr c.state.world))) :
    ((entry → RulesOver B start before n.start.state.world) ∧ Inv (wordsOf B.token.addr n.start.state.world) ∧
      H n) ∧ (∀ x ∈ everywhere before, P x) ∧ J (wordsOf B.token.addr n.start.state.world) := by
  have stepItems {r : Frame.Running} {items : List Item} (tail : ∀ x ∈ everywhere items, P x) :
      ∀ x ∈ everywhere (.step r :: items), P x := by
    intro x member
    rw [everywhere] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact step r
    · exact tail x member
  have stepMember {r : Frame.Running} {items : List Item} {x : Item}
      (member : x ∈ everywhere items) : x ∈ everywhere (.step r :: items) := by
    rw [everywhere]
    exact List.mem_cons_of_mem _ member
  have appendItems {xs ys : List Item} (head : ∀ x ∈ everywhere xs, P x)
      (tail : ∀ x ∈ everywhere ys, P x) : ∀ x ∈ everywhere (xs ++ ys), P x := by
    intro x member
    rcases mem_everywhere_append.mp member with member | member
    · exact head x member
    · exact tail x member
  induction reached generalizing start with
  | here n =>
    refine ⟨⟨fun _ => rulesOver_nil (MoveOK.of_words reads agree), inv, frm⟩, ?_, seed⟩
    intro x member
    rw [everywhere] at member
    exact (List.not_mem_nil member).elim
  | @next site resumed _ before other resumes rest ih =>
    have nextFrm := rules.next frm other resumes
    have tailSeen : ∀ x ∈ everywhere before, x ∈ everywhere known :=
      fun x member => seen x (mem_everywhere_append.mpr (.inr member))
    rcases site with ⟨r, out, run⟩
    cases run with
    | halt | callDoneEnd | callRanEnd => cases resumes
    | @next _ pc state _ stepped tail =>
      obtain rfl := Option.some.inj resumes
      have kept := step_keeps B.token.addr r (.next pc state) other (protected_of_code coded) stepped
      have same := words_eq_of_storage kept.storage
      obtain ⟨⟨later, atEnd⟩, tailItems, last⟩ := ih same
        (resumed_coded resumes coded) (same.symm ▸ inv) nextFrm (same.symm ▸ seed) tailSeen
      exact ⟨⟨fun h => rulesOver_cons_step (MoveOK.of_words reads agree) (later h), atEnd⟩, stepItems tailItems, last⟩
    | @callDone _ f pending pc result state _ stepped entered returned tail =>
      obtain rfl := Option.some.inj resumes
      let site : Frame.Run.Node := ⟨r, out, .callDone stepped entered returned tail⟩
      let c : DoneAt site 0 :=
        ⟨r, f, pending, pc, result, state, out, stepped, entered, returned, tail, spine_zero _⟩
      have call := rules.done c rfl frm other coded inv
      have callItems := done c rfl frm other coded inv (fun x member =>
        seen x (mem_everywhere_append.mpr (.inl (stepMember (r := r) member))))
      have entry := words_eq_of_sload (callDone_entry_words (n := site) (a := B.token.addr) rfl)
      have kept := parentNext_done_keeps (n := site) rfl resumes (protected_of_code coded)
      have same := words_eq_of_storage kept.storage
      obtain ⟨⟨later, atEnd⟩, tailItems, last⟩ := ih (start := state.world) rfl
        (resumed_coded resumes coded) (same.symm ▸ inv) nextFrm (same.symm ▸ seed) tailSeen
      exact ⟨⟨fun h => rulesOver_cons_step (MoveOK.of_words reads agree)
        (rulesOver_cons_call (MoveOK.of_words reads entry) call (later h)), atEnd⟩,
        stepItems (appendItems callItems tailItems), last⟩
    | @callRan _ f pending pc cr raw state _ stepped entered child returned tail =>
      obtain rfl := Option.some.inj resumes
      let site : Frame.Run.Node := ⟨r, out, .callRan stepped entered child returned tail⟩
      let c : RanAt site 0 :=
        ⟨r, f, pending, pc, cr, raw, state, out, stepped, entered, child, returned, tail, spine_zero _⟩
      obtain ⟨call, nextInv⟩ := rules.ran c rfl frm other coded inv
      obtain ⟨callItems, carry⟩ := ran c rfl frm other coded inv (fun x member =>
        seen x (mem_everywhere_append.mpr (.inl (stepMember (r := r) member))))
      have entry := words_eq_of_sload (spawn_entry_words stepped entered coded).1
      obtain ⟨⟨later, atEnd⟩, tailItems, last⟩ := ih (start := state.world) rfl
        (resumed_coded resumes coded) nextInv nextFrm (carry seed) tailSeen
      exact ⟨⟨fun h => rulesOver_cons_step (MoveOK.of_words reads agree)
        (rulesOver_cons_call (MoveOK.of_words reads entry) (call h) (later h)), atEnd⟩,
        stepItems (appendItems callItems tailItems), last⟩
  | @enter site callee _ before other enters rest ih =>
    obtain ⟨same, childCoded⟩ := enteredNode_words enters coded
    obtain ⟨⟨later, atEnd⟩, tailItems, last⟩ :=
      ih same childCoded (same.symm ▸ inv) (rules.enter frm other enters) (same.symm ▸ seed)
        (fun x member => seen x (stepMember member))
    exact ⟨⟨fun h => rulesOver_cons_step (MoveOK.of_words reads agree) (later h), atEnd⟩, stepItems tailItems, last⟩

/-- From a world agreeing with the walk's first node on the token's words,
the items before the reached node satisfy the book. The storage invariant
and the local node predicate also hold at the endpoint, including when it
is the first node inside the token. -/
theorem PrefixMoveRules.rulesOver {B : RuleBook} {H : Frame.Run.Node → Prop}
    {Inv : (U256 → U256) → Prop} {entry : Prop} (rules : PrefixMoveRules B H Inv entry)
    (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    {F n : Frame.Run.Node} {before : List Item} (reached : ReachedOutside B.token.addr F before n)
    {start : World} (agree : wordsOf B.token.addr F.start.state.world = wordsOf B.token.addr start)
    (coded : (F.start.state.world.state.get B.token.addr).code.size ≠ 0)
    (inv : Inv (wordsOf B.token.addr F.start.state.world)) (frm : H F) :
    (entry → RulesOver B start before n.start.state.world) ∧ Inv (wordsOf B.token.addr n.start.state.world) ∧
      H n :=
  (rules.withItems reads reached agree coded inv frm (fun _ => True) before (fun _ => True) trivial
    (fun _ h => h)
    (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ => ⟨fun _ _ => trivial, id⟩)).1

end Blanc.V4.Headline
