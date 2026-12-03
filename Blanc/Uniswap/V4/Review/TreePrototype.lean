import Blanc.Uniswap.V4.Review.SolvencyProposed
import Blanc.Uniswap.V4.Proof.SolvencyNodes
import Blanc.Chain.DoneCallFacts
import Blanc.Chain.WordsHistoryMessage
import Blanc.Chain.SegmentBridgeEnd

/-!
# Prototype: carrying an invariant along what code did, by induction on the run

A prototype for the user's review. It tests whether the history half of the solvency proof can be
an induction on Jaune's `Frame.Run`, next to `did` of `SolvencyProposed.lean`, with no list of
points and no scan. Everything here is proved; nothing is frozen.

## What is proved

`carry_aux` (and `carry_frame`, `carry_root`) is contract-neutral. For a holder `m`, a balance
reading `bal`, and an invariant `Inv world slack` that reads the world only through the holder's
account and through how far the balance is above the slack (`Carries`): if the budget rule
`within` holds along what a frame did, the invariant holds in the last world, and at the start of
every call inside that ran code and succeeded.

* **Code that does not run as the holder** is handled here, one constructor of `Frame.Run` at a
  time, from call-level lemmas the library already had: a step (`head_keeps`), a call's entry
  (`callRan_entry_words`), a call that completes at once (`parentNext_done_keeps`), a successful
  return (`return_keeps`), a finishing instruction (`finished_node_keeps_account`).
* **A frame of the holder** is handled through `Own.segment`, which has the quantifiers of the
  bytecode half's `SegmentRulesAt`: one segment of the frame's spine at a time, between
  `SegStartDone` and `SegEndN`. `close_segment` is the one place where the walk from the front of
  the run meets that vocabulary, through the existing `segment_nodes`.
* **A call that fails is crossed without opening it**: its case uses `undo_world_all` and no
  induction hypothesis, so no premise about its inside is used.
* **Nesting needs no stack.** The slack of the transfers further out is the constant `C` of the
  statement; a transfer's own budget is the `left` handed to the recursion on its inside.

## What a direct proof of the headline still needs

1. **The v4 invariant as an instance.** `Own.segment` is simpler than `SegmentRulesAt`: it has no
   ghost, no list of hashed preimages, no after-hook amounts, no reply credit and no lock facts.
   Those thread more state through the same places of the induction. Not attempted.
2. **Every frame running as the manager runs the manager's code**, entered fresh. Proved today
   over points (`ManagerCodeStatement`); here it would be carried by the same induction.
3. **Between top-level calls and around a block**: transaction preparation and settlement, system
   operations and withdrawals keep the manager's account; a top-level call that fails. Proved
   today over points (`CodeHistory*`, `WordsHistory*`). `carry_root` covers a top-level call that
   succeeds.
4. **True answers**: a static `balanceOf` keeps the token's storage (`static_run_keeps` is
   already in call form), so the reply is the balance where the caller resumes.
5. **The start**: from `FreshAtBlockEnd` to the invariant.
6. **The ether statement**, with the call's value in place of the transfer's amount.
-/

namespace Blanc.V4.Headline.Tree

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof Blanc.V4.Headline

/-! ## 1. The budget rule, unfolded -/

theorem fallTo_some {bal : World → Nat} {left l' : Nat} {w w' : World}
    (h : fallTo bal left w w' = some l') : bal w + l' ≤ bal w' + left ∧ l' ≤ left := by
  unfold fallTo at h
  split at h
  · cases h; omega
  · cases h

theorem within_nil {m tok : Address} {bal : World → Nat} {left l' : Nat} {w w' : World}
    (h : within m tok bal left w [] = some (l', w')) : l' = left ∧ w' = w := by
  rw [within] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem within_step {m tok : Address} {bal : World → Nat} {left l' : Nat} {w w' : World}
    {b : Frame.Running} {rest : List Item}
    (h : within m tok bal left w (.step b :: rest) = some (l', w')) :
    ∃ l₁, fallTo bal left w b.state.world = some l₁ ∧
      within m tok bal l₁ b.state.world rest = some (l', w') := by
  rw [within] at h
  cases hf : fallTo bal left w b.state.world with
  | none => rw [hf] at h; cases h
  | some l₁ => rw [hf] at h; exact ⟨l₁, rfl, h⟩

theorem within_call {m tok : Address} {bal : World → Nat} {left l' : Nat} {w w' : World}
    {c : Call} {inside : List Item} {after : World} {rest : List Item}
    (h : within m tok bal left w (.call c inside after :: rest) = some (l', w')) :
    ∃ l₁, fallTo bal left w c.start = some l₁ ∧
      ((∃ a inner last x, c.transferBy? m tok = some a ∧
          within m tok bal a c.start inside = some (inner, last) ∧
          fallTo bal inner last after = some x ∧ within m tok bal l₁ after rest = some (l', w')) ∨
        (c.transferBy? m tok = none ∧ ∃ l₂ last l₃,
          within m tok bal l₁ c.start inside = some (l₂, last) ∧
          fallTo bal l₂ last after = some l₃ ∧ within m tok bal l₃ after rest = some (l', w'))) := by
  rw [within] at h
  cases hf : fallTo bal left w c.start with
  | none => rw [hf] at h; cases h
  | some l₁ =>
    rw [hf] at h
    refine ⟨l₁, rfl, ?_⟩
    cases ht : c.transferBy? m tok with
    | some a =>
      rw [ht] at h
      cases hi : within m tok bal a c.start inside with
      | none => simp [hi] at h
      | some p =>
        obtain ⟨inner, last⟩ := p
        cases hx : fallTo bal inner last after with
        | none => simp [hi, hx] at h
        | some x => exact Or.inl ⟨a, inner, last, x, rfl, hi, hx, by simpa [hi, hx] using h⟩
    | none =>
      rw [ht] at h
      cases hi : within m tok bal l₁ c.start inside with
      | none => simp [hi] at h
      | some p =>
        obtain ⟨l₂, last⟩ := p
        cases hx : fallTo bal l₂ last after with
        | none => simp [hi, hx] at h
        | some l₃ => exact Or.inr ⟨rfl, l₂, last, l₃, rfl, hx, by simpa [hi, hx] using h⟩

/-- A call made by code that does not run as the holder, or that ran no code, is no transfer by
the holder. -/
theorem transferBy?_none_of {m tok : Address} {c : Call}
    (h : (∀ ctx, c.caller = some ctx → RunsAs m ctx = false) ∨ c.ranCode = false) :
    c.transferBy? m tok = none := by
  rcases c with ⟨caller, message, ranCode, start, result⟩
  unfold Call.transferBy?
  dsimp only at h ⊢
  cases caller with
  | none => rfl
  | some ctx =>
    cases hk : message.kind with
    | create => rfl
    | call =>
      dsimp only
      rw [if_neg]
      rintro ⟨h1, h2, -⟩
      rcases h with h | h
      · rw [h ctx rfl] at h1; cases h1
      · rw [h] at h2; cases h2

/-! ## 2. `did`, constructor by constructor -/

theorem did_halt {r : Frame.Running} {out : Except Fault Frame.Exit} (hs : step r = out.map Step.exit) :
    did (Frame.Run.halt hs) = [.step r] := by rw [did]

theorem did_next {r : Frame.Running} {pc : Nat} {state : Frame.State} {e : Frame.Run.End}
    (hs : step r = .ok (.next pc state)) (rest : Frame.Run ⟨pc, r.context, state⟩ e) :
    did (Frame.Run.next hs rest) = .step r :: did rest := by rw [did]

theorem did_callDone {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {result : Except Fault Frame.Result} {state : Frame.State} {e : Frame.Run.End}
    (hs : step r = .ok (.spawn child pending pc)) (hen : enter child = .done result)
    (hres : resumeCaller r.context.block.rules child pending result = .ok state)
    (rest : Frame.Run ⟨pc, r.context, state⟩ e) :
    did (Frame.Run.callDone hs hen hres rest) =
      .step r :: .call ⟨some r.context, child.message, false, child.enteredWorld, result⟩ [] state.world ::
        did rest := by rw [did]

theorem did_callRan {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} {state : Frame.State} {e : Frame.Run.End}
    (hs : step r = .ok (.spawn child pending pc)) (hen : enter child = .run cr)
    (run : Frame.Run cr (.exit raw))
    (hres : resumeCaller r.context.block.rules child pending (raw >>= settle child) = .ok state)
    (rest : Frame.Run ⟨pc, r.context, state⟩ e) :
    did (Frame.Run.callRan hs hen run hres rest) =
      .step r :: .call ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩
          (if succeeded (raw >>= settle child) then did run else []) state.world :: did rest := by
  rw [did]

theorem succeeded_settle (f : Frame) (raw : Except Fault Frame.Exit) :
    succeeded (raw >>= settle f) = Frame.settlementCommits f raw := by
  unfold Frame.settlementCommits succeeded
  split <;> simp_all

/-! ## 3. The vocabulary of the induction -/

/-- Account `a` reads the same in `w'` as in `w`: persistent words, transient words, code. -/
structure SameWords (a : Address) (w w' : World) : Prop where
  sload : ∀ k, sload a w' k = sload a w k
  tload : ∀ k, tload a w' k = tload a w k
  code : (w'.state.get a).code = (w.state.get a).code

theorem SameWords.refl (a : Address) (w : World) : SameWords a w w := ⟨fun _ => rfl, fun _ => rfl, rfl⟩

theorem SameWords.symm {a : Address} {w w' : World} (h : SameWords a w w') : SameWords a w' w :=
  ⟨fun k => (h.sload k).symm, fun k => (h.tload k).symm, h.code.symm⟩

theorem SameWords.trans {a : Address} {w w' w'' : World} (h : SameWords a w w') (h' : SameWords a w' w'') :
    SameWords a w w'' :=
  ⟨fun k => (h'.sload k).trans (h.sload k), fun k => (h'.tload k).trans (h.tload k), h'.code.trans h.code⟩

theorem SameWords.of_kept {a : Address} {w w' : World} (h : AccountKept a w w') : SameWords a w w' :=
  ⟨h.sload_eq, h.tload_eq, h.code⟩

/-- The call a node's step makes, as `did` records it. -/
def headCall (ctx : CallContext) : Frame.Run.Head → Option Call
  | .callDone f res _ _ => some ⟨some ctx, f.message, false, f.enteredWorld, res⟩
  | .callRan f cr raw _ _ => some ⟨some ctx, f.message, true, cr.state.world, raw >>= settle f⟩
  | _ => none

/-- What the node's step opens: the amount, if it makes a `transfer` by the holder. -/
def opened (m tok : Address) (n : Frame.Run.Node) : Nat :=
  ((headCall n.start.context n.head).bind (Call.transferBy? m tok)).getD 0

/-- **What the induction asks of an invariant** `Inv world slack`, where the slack is what the
transfers in progress may still take. -/
structure Carries (m : Address) (bal : World → Nat) (Inv : World → Nat → Prop) : Prop where
  /-- It reads the world only through the holder's account and through how far the balance is
  above the slack. -/
  frame : ∀ {w w' : World} {K K' : Nat}, Inv w K → SameWords m w w' → bal w + K' ≤ bal w' + K → Inv w' K'
  /-- Where it holds, the holder has code. -/
  coded : ∀ {w : World} {K : Nat}, Inv w K → (w.state.get m).code.size ≠ 0

/-- **What the bytecode half supplies** for the holder's own frames, with the quantifiers of
`SegmentRulesAt`: each segment of a finished frame carries the invariant from its start to its
end, where the end's call may open a transfer. And the holder's code never self-destructs. -/
structure Own (m tok : Address) (bal : World → Nat) (Inv : World → Nat → Prop) : Prop where
  segment : ∀ (F : Frame.Run.Node), RunsAs m F.start.context = true → Frame.rawFinished F.exit = true →
    ∀ (prev : Option Frame.Run.Node) (n e : Frame.Run.Node) (K K' : Nat),
      SegStartDone F prev n → SegEndN n e → Inv (nodeWorldN n) K →
      bal (nodeWorldN n) + K' ≤ bal (nodeWorldN e) + K → Inv (nodeWorldN e) (K' + opened m tok e)
  noSelfDestruct : ∀ r : Frame.Running, RunsAs m r.context = true → r.getOp ≠ some (.halt .selfdestruct)

/-- No node at an index from `s` up to `i` calls out or finishes, except a call at `s` itself
that completed at entry. -/
def Quiet (sp : List Frame.Run.Node) (s i : Nat) : Prop :=
  ∀ j n, s ≤ j → j < i → sp[j]? = some n →
    (IsCallNode n || IsFinishNode n) = false ∨ (j = s ∧ IsDoneCall n = true)

theorem Quiet.snoc {sp : List Frame.Run.Node} {s i : Nat} {x : Frame.Run.Node} (hq : Quiet sp s i)
    (hx : sp[i]? = some x)
    (h : (IsCallNode x || IsFinishNode x) = false ∨ (i = s ∧ IsDoneCall x = true)) :
    Quiet sp s (i + 1) := by
  intro j n hsj hj hjn
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact hq j n hsj hj hjn
  · rw [hx] at hjn; cases hjn; exact h

/-- **Inside a segment of a holder frame**: at index `i` of the frame's spine, in the world `w₀`,
the segment in progress started at an index `s` where the invariant held, nothing since has called
out, and the balance has not fallen below the slack `K`. -/
def InSeg (bal : World → Nat) (Inv : World → Nat → Prop) (sp : List Frame.Run.Node) (i : Nat)
    (w₀ : World) (K : Nat) : Prop :=
  ∃ (s : Nat) (n₀ : Frame.Run.Node) (K₀ : Nat), s ≤ i ∧ SegStart sp s ∧ Quiet sp s i ∧ sp[s]? = some n₀ ∧
    Inv (nodeWorldN n₀) K₀ ∧ bal (nodeWorldN n₀) + K ≤ bal w₀ + K₀

/-- **Closing a segment**: where the spine reaches a node that calls out or finishes, the
bytecode half's rule gives the invariant there. This is the one place the index form of a segment
meets the node form `SegmentRulesAt` speaks. -/
theorem close_segment {m tok : Address} {bal : World → Nat} {Inv : World → Nat → Prop}
    (own : Own m tok bal Inv) {F : Frame.Run.Node} (hm : RunsAs m F.start.context = true)
    (hF : Frame.rawFinished F.exit = true) {s i : Nat} {n₀ x : Frame.Run.Node} {K₀ K : Nat}
    (hsi : s ≤ i) (hs : SegStart (Frame.Run.spine F.run) s) (hq : Quiet (Frame.Run.spine F.run) s i)
    (hn₀ : (Frame.Run.spine F.run)[s]? = some n₀) (hx : (Frame.Run.spine F.run)[i]? = some x)
    (hend : (IsCallNode x || IsFinishNode x) = true) (hd : i = s → IsDoneCall x = false)
    (hinv : Inv (nodeWorldN n₀) K₀) (hmar : bal (nodeWorldN n₀) + K ≤ bal (nodeWorldN x) + K₀) :
    Inv (nodeWorldN x) (K + opened m tok x) := by
  have hse : SegEnd (Frame.Run.spine F.run) s i := ⟨hsi, ⟨x, hx, hend, hd⟩, fun j n hsj hji hj => hq j n hsj hji hj⟩
  obtain ⟨prev, hstart, -, hendN, -⟩ := segment_nodes F s i n₀ x hn₀ hx hs hse
  rcases segStartDone_of_segStartAt hstart with h | ⟨-, -, h⟩
  · exact own.segment F hm hF prev n₀ x K₀ K h hendN hinv hmar
  · exact own.segment F hm hF (some n₀) n₀ x K₀ K h hendN hinv hmar

/-- The invariant holds, with some slack, where each call that ran code and succeeded starts. -/
def AtCalls (Inv : World → Nat → Prop) (items : List Item) : Prop :=
  ∀ c inside after, Item.call c inside after ∈ everywhere items → c.ranCode = true →
    succeeded c.result = true → ∃ K, Inv c.start K

theorem atCalls_nil {Inv : World → Nat → Prop} : AtCalls Inv [] := by
  intro c i a h
  rw [everywhere] at h
  cases h

theorem atCalls_step {Inv : World → Nat → Prop} {b : Frame.Running} {rest : List Item}
    (h : AtCalls Inv rest) : AtCalls Inv (.step b :: rest) := by
  intro c i a hm
  rw [everywhere] at hm
  rcases List.mem_cons.mp hm with h' | h'
  · cases h'
  · exact h c i a h'

theorem atCalls_call {Inv : World → Nat → Prop} {c : Call} {inside : List Item} {after : World}
    {rest : List Item} (hc : c.ranCode = true → succeeded c.result = true → ∃ K, Inv c.start K)
    (hi : AtCalls Inv inside) (hr : AtCalls Inv rest) : AtCalls Inv (.call c inside after :: rest) := by
  intro c' i a hm
  rw [everywhere] at hm
  rcases List.mem_cons.mp hm with h' | h'
  · cases h'; exact hc
  · rcases List.mem_append.mp h' with h' | h'
    · exact hi c' i a h'
    · exact hr c' i a h'

/-! ## 4. The induction -/

/-- What is known on arriving at a run of a frame, from the world `w₀`, with slack `K`: in code
that does not run as the holder, the invariant held at `w₀` and the holder's account has not
changed since; in a frame `F` of the holder, the run continues `F`'s spine inside a segment. -/
def Pre (m : Address) (bal : World → Nat) (Inv : World → Nat → Prop) {r : Frame.Running}
    {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit) (he : e = .exit out)
    (w₀ : World) (K : Nat) : Prop :=
  (r.context.recipient ≠ m ∧ Inv w₀ K ∧ SameWords m w₀ r.state.world) ∨
    (∃ (F : Frame.Run.Node) (P : List Frame.Run.Node), RunsAs m F.start.context = true ∧
      Frame.rawFinished F.exit = true ∧ Frame.Run.spine F.run = P ++ Frame.Run.spine (he ▸ t) ∧
      InSeg bal Inv (Frame.Run.spine F.run) P.length w₀ K)

/-- **The statement carried along a run** that ends its frame successfully: if the budget rule
holds along what the run did, from `w₀` with `left`, then the invariant holds in the last world
with what is left, the holder's account reads the same in the frame's exit world, and the
invariant holds where each call inside that ran code and succeeded starts. `C` is the slack of
the transfers further out, which nothing inside can touch. -/
def Carried (m tok : Address) (bal : World → Nat) (Inv : World → Nat → Prop) {r : Frame.Running}
    {e : Frame.Run.End} (t : Frame.Run r e) : Prop :=
  ∀ (out : Except Fault Frame.Exit) (he : e = .exit out), Frame.rawFinished out = true →
    ∀ (w₀ : World) (left C left' : Nat) (w' : World),
      within m tok bal left w₀ (did t) = some (left', w') →
      Pre m bal Inv t out he w₀ (left + C) →
      Inv w' (left' + C) ∧ (∀ bytes st, out = .ok (.finished bytes st) → SameWords m w' st.world) ∧
        AtCalls Inv (did t)

theorem finished_form {out : Except Fault Frame.Exit} (h : Frame.rawFinished out = true) :
    ∃ bytes s, out = .ok (.finished bytes s) := by
  rcases out with f | ⟨o, s⟩ | ⟨o, s⟩ | ⟨rsn, s⟩
  · cases h
  · exact ⟨o, s, rfl⟩
  · cases h
  · cases h

theorem getElem?_append_cons {α : Type} (P : List α) (x : α) (tail : List α) :
    (P ++ x :: tail)[P.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem runsAs_of_eq {m : Address} {ctx : CallContext} (h : ctx.recipient = m) : RunsAs m ctx = true := by
  unfold RunsAs
  rw [h]
  exact beq_self_eq_true _

theorem carry_aux {m tok : Address} {bal : World → Nat} {Inv : World → Nat → Prop}
    (hI : Carries m bal Inv) (own : Own m tok bal Inv) {r : Frame.Running} {e : Frame.Run.End}
    (t : Frame.Run r e) : Carried m tok bal Inv t := by
  induction t with
  | stop r => intro out he; cases he
  | @halt r out₀ hs =>
    intro out he fin w₀ left C left' w' hw hpre
    cases he
    rw [did_halt] at hw ⊢
    obtain ⟨L, h1, h2⟩ := within_step hw
    obtain ⟨rfl, rfl⟩ := within_nil h2
    obtain ⟨bytes, st, rfl⟩ := finished_form fin
    have m1 := (fallTo_some h1).1
    have hinv : Inv r.state.world (left' + C) := by
      rcases hpre with ⟨hne, hinv, hsw⟩ | ⟨F, P, hm, hF, hsp, s, n₀, K₀, hsi, hss, hq, hn₀, hinv, hmar⟩
      · exact hI.frame hinv hsw (by omega)
      · have hsp' : Frame.Run.spine F.run = P ++ [⟨r, _, Frame.Run.halt hs⟩] := by
          rw [hsp]; congr 1; rw [Frame.Run.spine]
        have hx : (Frame.Run.spine F.run)[P.length]? = some ⟨r, _, Frame.Run.halt hs⟩ := by
          rw [hsp']; exact getElem?_append_cons P _ []
        exact close_segment own hm hF hsi hss hq hn₀ hx rfl (fun _ => rfl) hinv
          (show bal (nodeWorldN n₀) + (left' + C) ≤ bal r.state.world + K₀ by omega)
    refine ⟨hinv, ?_, atCalls_step atCalls_nil⟩
    intro b s' hb
    cases hb
    exact .of_kept (finished_node_keeps_account (n := ⟨r, _, Frame.Run.halt hs⟩)
      (protected_of_code (hI.coded hinv)) (fun hr => own.noSelfDestruct r (runsAs_of_eq hr)) rfl)
  | @next r pc state e hs rest ih =>
    intro out he fin w₀ left C left' w' hw hpre
    subst he
    rw [did_next] at hw ⊢
    obtain ⟨L, h1, h2⟩ := within_step hw
    have m1 := (fallTo_some h1).1
    rcases hpre with ⟨hne, hinv, hsw⟩ | ⟨F, P, hm, hF, hsp, s, n₀, K₀, hsi, hss, hq, hn₀, hinv, hmar⟩
    · have hinv' : Inv r.state.world (L + C) := hI.frame hinv hsw (by omega)
      have hk : AccountKept m r.state.world state.world :=
        head_keeps m ⟨r, out, Frame.Run.next hs rest⟩ hne (protected_of_code (hI.coded hinv'))
      obtain ⟨g1, g2, g3⟩ := ih out rfl fin r.state.world L C left' w' h2 (Or.inl ⟨hne, hinv', .of_kept hk⟩)
      exact ⟨g1, g2, atCalls_step g3⟩
    · have hsp' : Frame.Run.spine F.run =
          P ++ ⟨r, out, Frame.Run.next hs rest⟩ :: Frame.Run.spine rest := by
        rw [hsp]; congr 1; rw [Frame.Run.spine]
      have hx := getElem?_append_cons P (⟨r, out, Frame.Run.next hs rest⟩ : Frame.Run.Node) (Frame.Run.spine rest)
      rw [← hsp'] at hx
      obtain ⟨g1, g2, g3⟩ := ih out rfl fin r.state.world L C left' w' h2 (Or.inr ⟨F,
        P ++ [⟨r, out, Frame.Run.next hs rest⟩], hm, hF, by rw [hsp', List.append_assoc]; rfl, by
          rw [List.length_append, List.length_singleton]
          exact ⟨s, n₀, K₀, by omega, hss, hq.snoc hx (Or.inl rfl), hn₀, hinv, by omega⟩⟩)
      exact ⟨g1, g2, atCalls_step g3⟩
  | @callDone r child pending pc result state e hs hen hres rest ih =>
    intro out he fin w₀ left C left' w' hw hpre
    subst he
    rw [did_callDone] at hw ⊢
    obtain ⟨L, h1, h2⟩ := within_step hw
    obtain ⟨L₁, h3, h4⟩ := within_call h2
    have hnt : Call.transferBy? m tok
        ⟨some r.context, child.message, false, child.enteredWorld, result⟩ = none :=
      transferBy?_none_of (Or.inr rfl)
    rcases h4 with ⟨a, _, _, _, ha, -⟩ | ⟨-, L₂, last, L₃, h5, h6, h7⟩
    · rw [hnt] at ha; cases ha
    obtain ⟨rfl, rfl⟩ := within_nil h5
    have m1 := (fallTo_some h1).1
    have m3 : bal r.state.world + L₂ ≤ bal child.enteredWorld + L := (fallTo_some h3).1
    have m6 : bal child.enteredWorld + L₃ ≤ bal state.world + L₂ := (fallTo_some h6).1
    have hcall : AtCalls Inv (did rest) → AtCalls Inv
        (Item.call ⟨some r.context, child.message, false, child.enteredWorld, result⟩ [] state.world ::
          did rest) := fun g => atCalls_call (fun h => by cases h) atCalls_nil g
    rcases hpre with ⟨hne, hinv, hsw⟩ | ⟨F, P, hm, hF, hsp, s, n₀, K₀, hsi, hss, hq, hn₀, hinv, hmar⟩
    · have hinv' : Inv r.state.world (L + C) := hI.frame hinv hsw (by omega)
      have hk : AccountKept m r.state.world state.world :=
        parentNext_done_keeps (n := ⟨r, out, Frame.Run.callDone hs hen hres rest⟩) rfl rfl
          (protected_of_code (hI.coded hinv'))
      have hafter : Inv state.world (L₃ + C) := hI.frame hinv' (.of_kept hk) (by omega)
      obtain ⟨g1, g2, g3⟩ := ih out rfl fin state.world L₃ C left' w' h7
        (Or.inl ⟨hne, hafter, SameWords.refl _ _⟩)
      exact ⟨g1, g2, atCalls_step (hcall g3)⟩
    · have hsp' : Frame.Run.spine F.run =
          P ++ ⟨r, out, Frame.Run.callDone hs hen hres rest⟩ :: Frame.Run.spine rest := by
        rw [hsp]; congr 1; rw [Frame.Run.spine]
      have hx := getElem?_append_cons P
        (⟨r, out, Frame.Run.callDone hs hen hres rest⟩ : Frame.Run.Node) (Frame.Run.spine rest)
      rw [← hsp'] at hx
      have hseg : InSeg bal Inv (Frame.Run.spine F.run) (P.length + 1) state.world (L₃ + C) := by
        by_cases his : P.length = s
        · exact ⟨s, n₀, K₀, by omega, hss, hq.snoc hx (Or.inr ⟨his, rfl⟩), hn₀, hinv, by omega⟩
        · have hclose := close_segment own hm hF hsi hss hq hn₀ hx rfl (fun h => absurd h his) hinv
            (show bal (nodeWorldN n₀) + (L + C) ≤ bal r.state.world + K₀ by omega)
          exact ⟨P.length, _, _, by omega, Or.inr (Or.inr ⟨_, hx, rfl⟩),
            Quiet.snoc (fun j n h1 h2 _ => absurd h1 (by omega)) hx (Or.inr ⟨rfl, rfl⟩), hx, hclose,
            show bal r.state.world + (L₃ + C) ≤ bal state.world + _ by omega⟩
      obtain ⟨g1, g2, g3⟩ := ih out rfl fin state.world L₃ C left' w' h7 (Or.inr ⟨F,
        P ++ [⟨r, out, Frame.Run.callDone hs hen hres rest⟩], hm, hF,
        by rw [hsp', List.append_assoc]; rfl,
        by rw [List.length_append, List.length_singleton]; exact hseg⟩)
      exact ⟨g1, g2, atCalls_step (hcall g3)⟩
  | @callRan r child pending pc cr raw state e hs hen run hres rest ihc ih =>
    intro out he fin w₀ left C left' w' hw hpre
    subst he
    rw [did_callRan] at hw ⊢
    obtain ⟨L, h1, h2⟩ := within_step hw
    obtain ⟨L₁, h3, h4⟩ := within_call h2
    have m1 := (fallTo_some h1).1
    have m3 : bal r.state.world + L₁ ≤ bal cr.state.world + L := (fallTo_some h3).1
    -- Across the call: from the invariant where the callee starts to the invariant where the
    -- caller resumes, whether the call succeeded or not.
    have across : ∀ (B D B' B'' : Nat) (last : World), (r.state.world.state.get m).code.size ≠ 0 →
        Inv cr.state.world (B + D) →
        within m tok bal B cr.state.world (if succeeded (raw >>= settle child) then did run else []) =
          some (B', last) →
        fallTo bal B' last state.world = some B'' →
        Inv state.world (B'' + D) ∧
          AtCalls Inv (if succeeded (raw >>= settle child) then did run else []) := by
      intro B D B' B'' last hcode hstart hin hout
      have mo := (fallTo_some hout).1
      have entry := callRan_entry_words (n := ⟨r, out, Frame.Run.callRan hs hen run hres rest⟩)
        (a := m) rfl hcode
      by_cases hsucc : succeeded (raw >>= settle child) = true
      · rw [if_pos hsucc] at hin ⊢
        have hcom : Frame.settlementCommits child raw = true := by rw [← succeeded_settle]; exact hsucc
        have hfin := Frame.finished_of_settlementCommits hcom
        obtain ⟨bytes, st, rfl⟩ := finished_form hfin
        have hpre : Pre m bal Inv run _ rfl cr.state.world (B + D) := by
          by_cases hrm : cr.context.recipient = m
          · exact Or.inr ⟨⟨cr, _, run⟩, [], runsAs_of_eq hrm, hfin, rfl, 0, ⟨cr, _, run⟩, B + D,
              Nat.le_refl _, Or.inl rfl, fun j n _ h2 _ => absurd h2 (Nat.not_lt_zero _), spine_zero run,
              hstart, Nat.le_refl _⟩
          · exact Or.inl ⟨hrm, hstart, SameWords.refl _ _⟩
        obtain ⟨g1, g2, g3⟩ := ihc _ rfl hfin cr.state.world B D B' last hin hpre
        have hret : AccountKept m st.world state.world :=
          (return_keeps m ⟨r, out, Frame.Run.callRan hs hen run hres rest⟩ child cr _ pc state rfl).1
            _ rfl hcom (create_recipient_ne hs hcode)
        exact ⟨hI.frame g1 ((g2 bytes st rfl).trans (.of_kept hret)) (by omega), g3⟩
      · rw [if_neg hsucc] at hin ⊢
        obtain ⟨rfl, rfl⟩ := within_nil hin
        have hcom : Frame.settlementCommits child raw = false := by
          rw [← succeeded_settle]; simpa using hsucc
        obtain ⟨htr, hall⟩ := undo_world_all ⟨r, out, Frame.Run.callRan hs hen run hres rest⟩
          child cr raw pc state rfl hcom
        have hwc : state.world = child.checkpoint.world :=
          (return_keeps m ⟨r, out, Frame.Run.callRan hs hen run hres rest⟩ child cr raw pc state rfl).2 hcom
        obtain ⟨-, hacc⟩ := spawn_checkpoint_accounts hs
        have hundo : SameWords m r.state.world state.world :=
          ⟨fun k => by unfold sload; rw [(hall m).1], fun k => by unfold tload; rw [htr],
            by rw [hwc]; exact (hacc m).2.1⟩
        have hent : SameWords m r.state.world cr.state.world := ⟨entry.1, entry.2.1, entry.2.2⟩
        exact ⟨hI.frame hstart (hent.symm.trans hundo) (by omega), atCalls_nil⟩
    rcases hpre with ⟨hne, hinv, hsw⟩ | ⟨F, P, hm, hF, hsp, s, n₀, K₀, hsi, hss, hq, hn₀, hinv, hmar⟩
    · have hinv' : Inv r.state.world (L + C) := hI.frame hinv hsw (by omega)
      have hcode := hI.coded hinv'
      have hnt : Call.transferBy? m tok
          ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩ = none :=
        transferBy?_none_of (Or.inl fun ctx h => by cases h; exact beq_false_of_ne hne)
      rcases h4 with ⟨a, _, _, _, ha, -⟩ | ⟨-, L₂, last, L₃, h5, h6, h7⟩
      · rw [hnt] at ha; cases ha
      have entry := callRan_entry_words (n := ⟨r, out, Frame.Run.callRan hs hen run hres rest⟩)
        (a := m) rfl hcode
      have hstart : Inv cr.state.world (L₁ + C) :=
        hI.frame hinv' ⟨entry.1, entry.2.1, entry.2.2⟩ (by omega)
      obtain ⟨hafter, hic⟩ := across L₁ C L₂ L₃ last hcode hstart h5 h6
      obtain ⟨g1, g2, g3⟩ := ih out rfl fin state.world L₃ C left' w' h7
        (Or.inl ⟨hne, hafter, SameWords.refl _ _⟩)
      exact ⟨g1, g2, atCalls_step (atCalls_call (fun _ _ => ⟨_, hstart⟩) hic g3)⟩
    · have hsp' : Frame.Run.spine F.run =
          P ++ ⟨r, out, Frame.Run.callRan hs hen run hres rest⟩ :: Frame.Run.spine rest := by
        rw [hsp]; congr 1; rw [Frame.Run.spine]
      have hx := getElem?_append_cons P
        (⟨r, out, Frame.Run.callRan hs hen run hres rest⟩ : Frame.Run.Node) (Frame.Run.spine rest)
      rw [← hsp'] at hx
      have hclose : Inv r.state.world
          (L + C + opened m tok ⟨r, out, Frame.Run.callRan hs hen run hres rest⟩) :=
        close_segment own hm hF hsi hss hq hn₀ hx rfl (fun _ => rfl) hinv
          (show bal (nodeWorldN n₀) + (L + C) ≤ bal r.state.world + K₀ by omega)
      have hcode := hI.coded hclose
      have entry := callRan_entry_words (n := ⟨r, out, Frame.Run.callRan hs hen run hres rest⟩)
        (a := m) rfl hcode
      have hent : SameWords m r.state.world cr.state.world := ⟨entry.1, entry.2.1, entry.2.2⟩
      have hnext : (Frame.Run.spine F.run)[P.length + 1]? = some ⟨_, out, rest⟩ := by
        rw [hsp', List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact spine_zero rest
      -- After the call a new segment starts, where the caller resumes.
      have resume : ∀ K, Inv state.world K →
          Pre m bal Inv rest out rfl state.world K := fun K hK => Or.inr ⟨F,
        P ++ [⟨r, out, Frame.Run.callRan hs hen run hres rest⟩], hm, hF,
        by rw [hsp', List.append_assoc]; rfl, by
          rw [List.length_append, List.length_singleton]
          exact ⟨P.length + 1, _, K, Nat.le_refl _, Or.inr (Or.inl ⟨_, Nat.succ_pos _, hx, rfl⟩),
            fun j n h1 h2 _ => absurd h1 (by omega), hnext, hK, Nat.le_refl _⟩⟩
      rcases h4 with ⟨a, inner, last, y, ha, h5, h6, h7⟩ | ⟨hnone, L₂, last, L₃, h5, h6, h7⟩
      · have hop : opened m tok ⟨r, out, Frame.Run.callRan hs hen run hres rest⟩ = a := by
          show (Option.bind (some _) (Call.transferBy? m tok)).getD 0 = a
          rw [Option.bind_some, ha]; rfl
        rw [hop] at hclose
        have hstart : Inv cr.state.world (a + (L₁ + C)) := hI.frame hclose hent (by omega)
        obtain ⟨hafter, hic⟩ := across a (L₁ + C) inner y last hcode hstart h5 h6
        have hafter' : Inv state.world (L₁ + C) := hI.frame hafter (SameWords.refl _ _) (by omega)
        obtain ⟨g1, g2, g3⟩ := ih out rfl fin state.world L₁ C left' w' h7 (resume _ hafter')
        exact ⟨g1, g2, atCalls_step (atCalls_call (fun _ _ => ⟨_, hstart⟩) hic g3)⟩
      · have hop : opened m tok ⟨r, out, Frame.Run.callRan hs hen run hres rest⟩ = 0 := by
          show (Option.bind (some _) (Call.transferBy? m tok)).getD 0 = 0
          rw [Option.bind_some, hnone]; rfl
        rw [hop] at hclose
        have hstart : Inv cr.state.world (L₁ + C) := hI.frame hclose hent (by omega)
        obtain ⟨hafter, hic⟩ := across L₁ C L₂ L₃ last hcode hstart h5 h6
        obtain ⟨g1, g2, g3⟩ := ih out rfl fin state.world L₃ C left' w' h7 (resume _ hafter)
        exact ⟨g1, g2, atCalls_step (atCalls_call (fun _ _ => ⟨_, hstart⟩) hic g3)⟩
  | @callDoneEnd r child pending pc result out₀ hs hen hres =>
    intro out he fin
    cases he
    rw [resumeCaller_error_raw hres] at fin
    cases fin
  | @callRanEnd r child pending pc cr raw out₀ hs hen run hres ihc =>
    intro out he fin
    cases he
    rw [resumeCaller_error_raw hres] at fin
    cases fin

/-! ## 5. A whole frame, and a top-level call -/

/-- **Along a whole frame that succeeds**, entered where the invariant holds. -/
theorem carry_frame {m tok : Address} {bal : World → Nat} {Inv : World → Nat → Prop}
    (hI : Carries m bal Inv) (own : Own m tok bal Inv) {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} (run : Frame.Run cr (.exit raw)) (fin : Frame.rawFinished raw = true)
    {left C left' : Nat} {w' : World}
    (hw : within m tok bal left cr.state.world (did run) = some (left', w'))
    (hinv : Inv cr.state.world (left + C)) :
    Inv w' (left' + C) ∧ (∀ bytes st, raw = .ok (.finished bytes st) → SameWords m w' st.world) ∧
      AtCalls Inv (did run) := by
  refine carry_aux hI own run raw rfl fin cr.state.world left C left' w' hw ?_
  by_cases hrm : cr.context.recipient = m
  · exact Or.inr ⟨⟨cr, _, run⟩, [], runsAs_of_eq hrm, fin, rfl, 0, ⟨cr, _, run⟩, left + C,
      Nat.le_refl _, Or.inl rfl, fun j n _ h2 _ => absurd h2 (Nat.not_lt_zero _), spine_zero run,
      hinv, Nat.le_refl _⟩
  · exact Or.inl ⟨hrm, hinv, SameWords.refl _ _⟩

/-- **Across a top-level call that succeeds**: from the invariant in a world `w₀` before it (the
holder's account unchanged up to the call's start) to the invariant in the world its settlement
leaves, and at the start of every call inside it that ran code and succeeded, the top-level call
included. The side condition says the call is not a creation at the holder's own address. -/
theorem carry_root {m tok : Address} {bal : World → Nat} {Inv : World → Nat → Prop}
    (hI : Carries m bal Inv) (own : Own m tok bal Inv) (root : Root)
    (hok : succeeded root.settled = true)
    (hkind : root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ m)
    {w₀ : World} {left left' : Nat} {w' : World}
    (hw : within m tok bal left w₀ [rootDid root] = some (left', w'))
    (hinv : Inv w₀ left) (hsame : SameWords m w₀ root.running.state.world) :
    w' = settledWorld root ∧ Inv (settledWorld root) left' ∧ AtCalls Inv [rootDid root] := by
  unfold rootDid at hw ⊢
  rw [if_pos hok] at hw ⊢
  obtain ⟨L₁, h3, h4⟩ := within_call hw
  have hnt : Call.transferBy? m tok
      ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩ = none := rfl
  rcases h4 with ⟨a, _, _, _, ha, -⟩ | ⟨-, L₂, last, L₃, h5, h6, h7⟩
  · rw [hnt] at ha; cases ha
  obtain ⟨rfl, rfl⟩ := within_nil h7
  have m3 : bal w₀ + L₁ ≤ bal root.running.state.world + left := (fallTo_some h3).1
  have m6 := (fallTo_some h6).1
  have hstart : Inv root.running.state.world (L₁ + 0) := hI.frame hinv hsame (by omega)
  have hcom : Frame.settlementCommits root.frame root.outcome = true := by
    rw [← succeeded_settle]; exact hok
  have hfin := Frame.finished_of_settlementCommits hcom
  obtain ⟨g1, g2, g3⟩ := carry_frame hI own root.run hfin (C := 0) h5 hstart
  obtain ⟨bytes, st, hout⟩ := finished_form hfin
  have hlast := g2 bytes st hout
  have hsettled : root.settled = settle root.frame (.finished bytes st) := by
    unfold Root.settled; rw [hout]; rfl
  have hw' : ∃ o g mt w sub tr, settle root.frame (.finished bytes st) = .ok (.success o g mt w sub tr) ∧
      settledWorld root = w := by
    unfold settledWorld
    rw [hsettled] at hok ⊢
    cases hs : settle root.frame (.finished bytes st) with
    | error f => rw [hs] at hok; cases hok
    | ok res =>
      cases res with
      | success o g mt w sub tr => exact ⟨o, g, mt, w, sub, tr, rfl, rfl⟩
      | revert => rw [hs] at hok; cases hok
      | halt => rw [hs] at hok; cases hok
  obtain ⟨o, g, mt, w, sub, tr, hs, hwe⟩ := hw'
  have hkept : AccountKept m st.world w := (settle_world hs).2 m hkind
  have hend : Inv (settledWorld root) left' := by
    rw [hwe]
    exact hI.frame g1 (hlast.trans (.of_kept hkept)) (by rw [← hwe]; omega)
  exact ⟨rfl, hend, atCalls_call (fun _ _ => ⟨_, hstart⟩) g3 atCalls_nil⟩

end Blanc.V4.Headline.Tree
