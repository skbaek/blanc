import Blanc.Lift.Check
import Jaune.FrameRun.Views

/-!
# The lifting theorem (safety direction)

`lift_sound`: if a certificate checks against the bytes, every run of those bytes from pc `0`
that stops (Jaune's `Frame.Run` ending in a finished or reverted exit) is a synthetic run of the
certificate's program. It is stated over arbitrary bytes and certificates, on every fork; a
contract instantiates it with one kernel-checked `Cert.check … = true`.

The proof is one strong recursion over the frame's own steps in Jaune's `Frame.Run`
(`ownSteps`). Its invariant relates the concrete operand stack to an abstract frame:
the stack is `S ++ base`, where `S` matches the frame word by word (`FrameMatches ρ`, with `.ret`
read as the current function's return address `ρ`) and `base` belongs to the callers and is left
untouched. A node either stops, or returns: the current function jumps to `ρ` leaving exactly `m`
words above `base`, and the rest of the run from `ρ` has strictly fewer own steps, which is what
lets the caller's `callNext` continue by recursion.
-/

namespace Blanc.Lift

open Jaune

/-! ### Exits that stop the frame -/

/-- The frame stopped by its own halting instruction: finished or reverted, not an exceptional
halt. -/
def Stops : Frame.Exit → Prop
  | .halted .. => False
  | _ => True

/-- The frame's own steps in a run: children's steps are not counted. -/
def ownSteps : {r : Frame.Running} → {e : Frame.Run.End} → Frame.Run r e → Nat
  | _, _, .stop _ => 0
  | _, _, .halt _ => 0
  | _, _, .next _ rest => ownSteps rest + 1
  | _, _, .callDone _ _ _ rest => ownSteps rest + 1
  | _, _, .callRan _ _ _ _ rest => ownSteps rest + 1
  | _, _, .callDoneEnd .. => 0
  | _, _, .callRanEnd .. => 0

/-! ### Frames -/

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {k : Nat} {a : α}, List.Forall₂ R l₁ l₂ → l₁[k]? = some a →
      ∃ b, l₂[k]? = some b ∧ R a b
  | _, _, _, _, .nil, h => by simp only [List.length_nil, not_lt_zero, not_false_eq_true,
    getElem?_neg, reduceCtorEq] at h
  | _, _, 0, _, .cons hab _, h => by simp only [List.length_cons, lt_add_iff_pos_left, add_pos_iff,
    zero_lt_one, or_true, getElem?_pos, List.getElem_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hab⟩
  | _, _, k + 1, _, .cons _ rest, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact forall₂_getElem? rest h

theorem forall₂_set {α β : Type} {R : α → β → Prop} {a : α} {b : β} (hab : R a b) :
    ∀ {l₁ : List α} {l₂ : List β} (k : Nat), List.Forall₂ R l₁ l₂ →
      List.Forall₂ R (l₁.set k a) (l₂.set k b)
  | _, _, _, .nil => by simp only [List.set_nil]; exact .nil
  | _, _, 0, .cons _ rest => by simp only [List.set_cons_zero]; exact .cons hab rest
  | _, _, k + 1, .cons h rest => by
    simp only [List.set_cons_succ]
    exact .cons h (forall₂_set hab k rest)

theorem FrameMatches.length {ρ : U256} {a : List AVal} {S : List U256} (h : FrameMatches ρ a S) :
    a.length = S.length := List.Forall₂.length_eq h

/-- **The abstract shapes are sound** for the words above the base. -/
theorem absShape_sound {ρ : U256} {sh : Shape} {a a' : List AVal} {S base after : List U256}
    (habs : absShape sh a = some a') (hm : FrameMatches ρ a S)
    (hold : sh.Holds (S ++ base) after) :
    ∃ S', after = S' ++ base ∧ FrameMatches ρ a' S' := by
  have hlen := hm.length
  cases sh with
  | pops n push =>
    simp only [absShape] at habs
    split at habs
    · rename_i hn
      cases habs
      obtain ⟨args, rest, hb, hl, ha⟩ := hold
      have hrest : rest = S.drop n ++ base := by
        have := congrArg (List.drop n) hb
        rw [List.drop_append_of_le_length (by omega), ← hl, List.drop_left] at this
        rw [hl] at this
        exact this.symm
      have hdrop : FrameMatches ρ (a.drop n) (S.drop n) := List.forall₂_drop n hm
      cases push with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ha
        exact ⟨S.drop n, by rw [ha, hrest], by simpa only [Bool.false_eq_true, ↓reduceIte,
          List.nil_append] using hdrop⟩
      | true =>
        simp only [↓reduceIte] at ha
        obtain ⟨w, hw⟩ := ha
        exact ⟨w :: S.drop n, by rw [hw, hrest]; rfl, List.Forall₂.cons (show AVal.Matches ρ .unk w from trivial) hdrop⟩
    · cases habs
  | shuffle sh =>
    cases sh with
    | dup i =>
      simp only [absShape, Option.map_eq_some_iff] at habs
      obtain ⟨v, hv, rfl⟩ := habs
      obtain ⟨w, hw, hvw⟩ := forall₂_getElem? hm hv
      have hi : i < S.length := by
        have := (List.getElem?_eq_some_iff.mp hw).1; exact this
      simp only [Shape.Holds, Shuffle.apply] at hold
      rw [List.getElem?_append_left hi, hw] at hold
      simp only [Option.map_some, Option.some.injEq] at hold
      exact ⟨w :: S, by rw [← hold]; rfl, List.Forall₂.cons hvw hm⟩
    | swap i =>
      simp only [absShape] at habs
      simp only [Shape.Holds, Shuffle.apply] at hold
      cases hm with
      | nil => simp only [Jaune.List.swap, reduceCtorEq] at habs
      | @cons x w xs ws hxw rest =>
        simp only [Jaune.List.swap, Option.bind_eq_bind] at habs hold
        cases hk : xs[i]? with
        | none => simp only [hk, Option.bind_none, reduceCtorEq] at habs
        | some y =>
          rw [hk] at habs
          simp only [Option.bind_some, Option.some.injEq] at habs
          subst habs
          obtain ⟨z, hz, hyz⟩ := forall₂_getElem? rest hk
          have hi : i < ws.length := (List.getElem?_eq_some_iff.mp hz).1
          rw [List.cons_append] at hold
          dsimp only at hold
          rw [List.getElem?_append_left hi, hz] at hold
          simp only [Option.bind_some, Option.some.injEq] at hold
          refine ⟨z :: ws.set i w, ?_, List.Forall₂.cons hyz (forall₂_set hxw i rest)⟩
          rw [← hold, List.set_append_left _ _ hi]; rfl
    | exchange i j => simp only [absShape, reduceCtorEq] at habs

/-! ### Gas-weakened relations -/

theorem popBurn_intro {s : Frame.State} {xs rest : List U256} {g : Nat}
    (hs : s.stack = xs ++ rest) (hg : g ≤ s.gasLeft) :
    PopBurn xs s { s with machine := { s.machine with stack := rest, gasLeft := g } } :=
  ⟨⟨hs, rfl, hg, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem burn_intro {s : Frame.State} {g : Nat} (hg : g ≤ s.gasLeft) :
    Burn s { s with machine := { s.machine with gasLeft := g } } :=
  ⟨⟨rfl, rfl, hg, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ### Decoding -/

theorem getOp_of_nextAt {code : ByteArray} {pc : Nat} {n : NextOp} (h : nextAt code pc n = true) :
    code.getOp pc = some (.next n) := by
  unfold nextAt at h
  split at h
  · rename_i n' hop; simp only [decide_eq_true_eq] at h; subst h; exact hop
  · cases h

theorem getOp_of_haltAt {code : ByteArray} {pc : Nat} {l : HaltOp} (h : haltAt code pc l = true) :
    code.getOp pc = some (.halt l) := by
  unfold haltAt at h
  split at h
  · rename_i l' hop; simp only [decide_eq_true_eq] at h; subst h; exact hop
  · cases h

theorem getOp_of_jumpAt {code : ByteArray} {pc : Nat} {j : JumpOp} (h : jumpAt code pc j = true) :
    code.getOp pc = some (.jump j) := by
  unfold jumpAt at h
  split at h
  · rename_i j' hop; simp only [decide_eq_true_eq] at h; subst h; exact hop
  · cases h

theorem step_of_jumpOp {r : Frame.Running} {j : JumpOp}
    (h : r.context.code.getOp r.pc = some (.jump j)) :
    step r = .ok (Step.ofJump (JumpOp.step r j)) := by
  unfold step
  rw [show r.getOp = some (.jump j) from h]

theorem step_of_getOp_none {r : Frame.Running} (h : r.context.code.getOp r.pc = none) :
    step r = .ok (.exit (.halted (.invalidOpcode .none) r.state)) := by
  unfold step
  rw [show r.getOp = none from h]

/-! ### Jumps -/

theorem jumpdest_run {r r' : Frame.Running} (h : JumpOp.step r .jumpdest = .ok r') :
    r'.pc = r.pc + 1 ∧ r'.context = r.context ∧ Burn r.state r'.state := by
  simp only [JumpOp.step, JumpOp.stepCore, Frame.State.chargeGas, Frame.State.liftMachine,
    Machine.chargeGas, safeSub, bind, Except.bind] at h
  by_cases hg : Gas.jumpdest ≤ r.state.machine.gasLeft
  · simp only [hg, ↓reduceIte, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, burn_intro (Nat.sub_le _ _)⟩
  · simp only [hg, ↓reduceIte, reduceCtorEq] at h

theorem jump_run {r r' : Frame.Running} {d : U256} {rest : List U256}
    (hs : r.state.stack = d :: rest) (h : JumpOp.step r .jump = .ok r') :
    r'.pc = d.toNat ∧ r'.context = r.context ∧ PopBurn [d] r.state r'.state := by
  have hs' : r.state.machine.stack = d :: rest := hs
  simp only [JumpOp.step, JumpOp.stepCore, Frame.State.pop, Frame.State.liftMachineValue,
    Frame.State.chargeGas, Frame.State.liftMachine, Machine.pop, Machine.chargeGas, safeSub,
    hs', Frame.State.withMachine, bind, Except.bind] at h
  by_cases hg : Gas.mid ≤ r.state.machine.gasLeft
  · simp only [hg, ↓reduceIte, Except.assert, pure, Except.pure] at h
    by_cases hj : jumpable r.context.code d.toNat = true
    · simp only [hj, ↓reduceIte, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, rfl, popBurn_intro (by simpa only [List.cons_append, List.nil_append] using hs') (Nat.sub_le _ _)⟩
    · simp only [hj, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · simp only [hg, ↓reduceIte, reduceCtorEq] at h

theorem jumpi_run {r r' : Frame.Running} {d w : U256} {rest : List U256}
    (hs : r.state.stack = d :: w :: rest) (h : JumpOp.step r .jumpi = .ok r') :
    r'.pc = (if w = 0 then r.pc + 1 else d.toNat) ∧ r'.context = r.context ∧
      PopBurn [d, w] r.state r'.state := by
  have hs' : r.state.machine.stack = d :: w :: rest := hs
  simp only [JumpOp.step, JumpOp.stepCore, Frame.State.pop, Frame.State.liftMachineValue,
    Frame.State.chargeGas, Frame.State.liftMachine, Machine.pop, Machine.chargeGas, safeSub,
    hs', Frame.State.withMachine, bind, Except.bind] at h
  by_cases hg : Gas.high ≤ r.state.machine.gasLeft
  · have pb : PopBurn [d, w] r.state { r.state with machine := { r.state.machine with stack := rest, gasLeft := r.state.machine.gasLeft - Gas.high } } :=
      popBurn_intro (by simpa only [List.cons_append, List.nil_append] using hs') (Nat.sub_le _ _)
    by_cases hw : w = 0
    · simp only [hg, hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨by simp only [hw, ↓reduceIte], rfl, by simpa only [hw] using pb⟩
    · simp only [hg, hw, ↓reduceIte, Except.assert, pure, Except.pure] at h
      by_cases hj : jumpable r.context.code d.toNat = true
      · simp only [hj, ↓reduceIte, Except.ok.injEq] at h
        subst h
        exact ⟨by simp only [hw, ↓reduceIte], rfl, pb⟩
      · simp only [hj, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · simp only [hg, ↓reduceIte, reduceCtorEq] at h

/-! ### One non-jump step: its value and its abstract effect -/

theorem nodeRun_plain {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    (run : NodeRun ctx s (.plain op) s') : ∃ pc, PlainOp.step ⟨pc, ctx, s⟩ op = .ok s' := by
  cases run with
  | next pc h => exact ⟨pc, (ofHalt_next h).1⟩
  | callDone pc h => exact absurd h ofHalt_ne_spawn
  | callRan pc h => exact absurd h ofHalt_ne_spawn

theorem nodeRun_push {ctx : CallContext} {s s' : Frame.State} {bs : Bytes} {hb : bs.length ≤ 32}
    (run : NodeRun ctx s (.push bs hb) s') : s'.stack = bs.toU256 :: s.stack := by
  cases run with
  | next pc h =>
    have hrun := (ofHalt_next h).1
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok hrun
    obtain ⟨_, args, rest, hs, -, hout, -⟩ := WordRow.step_ok hm
    simp only [Words.toList, List.nil_append, NextOp.pushRow] at hs hout
    rw [withMachine_stack, hout, ← hs]
  | callDone pc h => exact absurd h ofHalt_ne_spawn
  | callRan pc h => exact absurd h ofHalt_ne_spawn

theorem nodeRun_binary {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256 → U256} {cost : Nat} (hf : PlainOp.family op = .word (.binary f cost))
    {x y : U256} {rest : List U256} (hs : s.stack = x :: y :: rest)
    (run : NodeRun ctx s (.plain op) s') : s'.stack = f x y :: rest := by
  obtain ⟨pc, h⟩ := nodeRun_plain run
  simp only [PlainOp.step, PlainOp.stepCore, hf, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest', hs', -, hout, -⟩ := WordRow.step_ok hm
  rcases args with ⟨a, b⟩
  simp only [WordRow.binary, Words.toList, List.cons_append, List.nil_append] at hs' hout
  have hs'' : s.machine.stack = x :: y :: rest := hs
  rw [hs''] at hs'
  simp only [List.cons.injEq] at hs'
  obtain ⟨rfl, rfl, rfl⟩ := hs'
  rw [withMachine_stack, hout]

theorem nodeRun_unary {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256} {cost : Nat} (hf : PlainOp.family op = .word (.unary f cost))
    {x : U256} {rest : List U256} (hs : s.stack = x :: rest)
    (run : NodeRun ctx s (.plain op) s') : s'.stack = f x :: rest := by
  obtain ⟨pc, h⟩ := nodeRun_plain run
  simp only [PlainOp.step, PlainOp.stepCore, hf, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, a, rest', hs', -, hout, -⟩ := WordRow.step_ok hm
  have hs'' : s.machine.stack = x :: rest := hs
  rw [hs''] at hs'
  change x :: rest = ([a] : List U256) ++ rest' at hs'
  change m.stack = f a :: rest' at hout
  obtain ⟨hxa, hrr⟩ := List.cons.inj hs'
  subst hrr
  rw [hxa]
  rw [withMachine_stack, hout]

private theorem fold2 {ρ : U256} {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256 → U256} {cost : Nat} (hf : PlainOp.family op = .word (.binary f cost))
    {x y : U256} {tail : List AVal} {S base : List U256}
    (hm : FrameMatches ρ (.const x :: .const y :: tail) S) (hs : s.stack = S ++ base)
    (run : NodeRun ctx s (.plain op) s') : ∃ rest, s'.stack = f x y :: rest := by
  cases hm with
  | cons hx hm =>
    cases hm with
    | cons hy _ =>
      simp only [AVal.Matches] at hx hy
      subst hx hy
      exact ⟨_, nodeRun_binary hf (by rw [hs]; rfl) run⟩

private theorem fold1 {ρ : U256} {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256} {cost : Nat} (hf : PlainOp.family op = .word (.unary f cost))
    {x : U256} {tail : List AVal} {S base : List U256}
    (hm : FrameMatches ρ (.const x :: tail) S) (hs : s.stack = S ++ base)
    (run : NodeRun ctx s (.plain op) s') : ∃ rest, s'.stack = f x :: rest := by
  cases hm with
  | cons hx _ =>
    simp only [AVal.Matches] at hx
    subst hx
    exact ⟨_, nodeRun_unary hf (by rw [hs]; rfl) run⟩

/-- A folded constant is the word the step leaves on top. -/
theorem foldConst_sound {ρ : U256} {n : NextOp} {a : List AVal} {S base : List U256}
    {ctx : CallContext} {s s' : Frame.State} {c : U256}
    (hf : foldConst n a = some c) (hm : FrameMatches ρ a S) (hs : s.stack = S ++ base)
    (run : NodeRun ctx s n s') : ∃ rest, s'.stack = c :: rest := by
  unfold foldConst at hf
  split at hf <;> (try cases hf) <;> first
    | exact fold2 rfl hm hs run
    | exact fold1 (f := fun x => U256.eqCheck x 0) rfl hm hs run
    | (cases hm with
       | cons hx _ =>
         exact ⟨_, by
           rw [nodeRun_unary (f := fun x => U256.eqCheck x 0) rfl (by rw [hs]; rfl) run,
             show U256.eqCheck _ 0 = 0 from ite_eq_right hx]⟩)

theorem absNext_nonpush {n : NextOp} (hn : ∀ bs h, n ≠ .push bs h) (a : List AVal) :
    absNext n a = (nextShape n).bind fun sh =>
      (absShape sh a).bind fun a' => some (foldTop (foldConst n a) a') := by
  cases n with
  | push bs h => exact absurd rfl (hn bs h)
  | _ => rfl

/-- **One accepted step keeps the frame invariant.** -/
theorem absNext_sound {ρ : U256} {n : NextOp} {a a' : List AVal} {S base : List U256}
    {ctx : CallContext} {s s' : Frame.State}
    (law : ∀ x, n = .message x → MessageStackLaw ctx.block.rules x)
    (habs : absNext n a = some a') (hm : FrameMatches ρ a S) (hs : s.stack = S ++ base)
    (run : NodeRun ctx s n s') : ∃ S', s'.stack = S' ++ base ∧ FrameMatches ρ a' S' := by
  by_cases hp : ∃ bs h, n = .push bs h
  · obtain ⟨bs, h, rfl⟩ := hp
    simp only [absNext, Option.some.injEq] at habs
    subst habs
    refine ⟨bs.toU256 :: S, by rw [nodeRun_push run, hs]; rfl, List.Forall₂.cons rfl hm⟩
  · have hn : ∀ bs h, n ≠ .push bs h := fun bs h e => hp ⟨bs, h, e⟩
    rw [absNext_nonpush hn] at habs
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at habs
    obtain ⟨sh, hsh, a0, ha0, rfl⟩ := habs
    have hold : sh.Holds s.stack s'.stack := by
      by_cases hmsg : ∃ x, n = .message x
      · obtain ⟨x, rfl⟩ := hmsg
        simp only [nextShape, Option.some.injEq] at hsh
        subst hsh
        have hle : MessageOp.arity x ≤ s.stack.length := by
          simp only [absShape] at ha0
          split at ha0
          · rename_i hle
            rw [hs, List.length_append, ← hm.length]
            omega
          · cases ha0
        exact messageRun_shape (law x rfl) hle run
      · exact nodeRun_shape hsh (fun x h => hmsg ⟨x, h⟩) run
    rw [hs] at hold
    obtain ⟨S0, hS0, hm0⟩ := absShape_sound ha0 hm hold
    cases hfc : foldConst n a with
    | none => exact ⟨S0, hS0, by simpa only [foldTop] using hm0⟩
    | some c =>
      obtain ⟨rest, hrest⟩ := foldConst_sound hfc hm hs run
      cases hm0 with
      | nil => exact ⟨[], hS0, .nil⟩
      | @cons v w a0' S0' _ hrest' =>
        have hw : w = c := by
          have := hS0.symm.trans hrest
          simp only [List.cons_append, List.cons.injEq] at this
          exact this.1
        subst hw
        exact ⟨w :: S0', hS0, List.Forall₂.cons rfl hrest'⟩

/-! ### What a stopping run does at one instruction -/

theorem ofHalt_cases {pc : Nat} {x : Except (ExceptionalHalt × Frame.State) Frame.State} {st : Step}
    (h : Step.ofHalt pc x = st) :
    (∃ s, st = .next pc s) ∨ ∃ reason s, st = .exit (.halted reason s) := by
  unfold Step.ofHalt at h
  split at h
  · exact .inr ⟨_, _, h.symm⟩
  · exact .inl ⟨_, h.symm⟩

theorem nextOp_step_cases (r : Frame.Running) (n : NextOp) :
    (∃ s, NextOp.step r n = .next (r.pc + n.size) s) ∨
    (∃ c p, NextOp.step r n = .spawn c p (r.pc + n.size)) ∨
    ∃ reason s, NextOp.step r n = .exit (.halted reason s) := by
  have key : ∀ x, (∃ s, Step.ofHalt (r.pc + n.size) x = .next (r.pc + n.size) s) ∨
      (∃ c p, Step.ofHalt (r.pc + n.size) x = .spawn c p (r.pc + n.size)) ∨
      ∃ reason s, Step.ofHalt (r.pc + n.size) x = .exit (.halted reason s) := by
    intro x
    rcases ofHalt_cases (x := x) (pc := r.pc + n.size) rfl with ⟨s, h⟩ | ⟨e, s, h⟩
    · exact .inl ⟨s, h⟩
    · exact .inr (.inr ⟨e, s, h⟩)
  cases n with
  | message x =>
    simp only [NextOp.step]
    cases MessageOp.step r.context r.state x with
    | done res => exact key res
    | spawn c p => exact .inr (.inl ⟨c, p, rfl⟩)
  | _ => exact key _

theorem resumeCaller_error_not_stops {rules : ForkRules} {child : Frame} {pending : Pending}
    {result : Except Fault Frame.Result} {out : Except Fault Frame.Exit}
    (h : resumeCaller rules child pending result = .error out) :
    ∀ e, out = .ok e → ¬ Stops e := by
  intro e he
  subst he
  unfold resumeCaller at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact id
    · cases h

/-- A stopping run at a non-jump operation takes one lifted step and goes on with fewer own
steps; the rest of the run is the node's continuation in its frame (`Node.parentNext`). -/
theorem run_of_nextOp {r : Frame.Running} {n : NextOp} {ex : Frame.Exit} (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) (hs : step r = .ok (NextOp.step r n)) :
    ∃ s', NodeRun r.context r.state n s' ∧
      (NextOp.step r n = .next (r.pc + n.size) s' ∨
        ∃ c p, NextOp.step r n = .spawn c p (r.pc + n.size)) ∧
      ∃ rest : Frame.Run ⟨r.pc + n.size, r.context, s'⟩ (.exit (.ok ex)),
        ownSteps rest < ownSteps t ∧
        Frame.Run.Node.parentNext ⟨r, .ok ex, t⟩ = some ⟨_, _, rest⟩ := by
  rcases r with ⟨pc0, ctx, st⟩
  cases t with
  | halt h =>
    rw [hs] at h
    simp only [Except.map, Except.ok.injEq] at h
    rcases nextOp_step_cases ⟨pc0, ctx, st⟩ n with ⟨s, h'⟩ | ⟨c, p, h'⟩ | ⟨e, s, h'⟩
    · rw [h'] at h; cases h
    · rw [h'] at h; cases h
    · rw [h'] at h; cases h; exact absurd hstops id
  | next h rest =>
    rw [hs] at h
    simp only [Except.ok.injEq] at h
    rcases nextOp_step_cases ⟨pc0, ctx, st⟩ n with ⟨s, h'⟩ | ⟨c, p, h'⟩ | ⟨e, s, h'⟩
    · rw [h'] at h
      cases h
      exact ⟨_, .next pc0 h', .inl h', rest, by simp only [ownSteps, lt_add_iff_pos_right,
        zero_lt_one], rfl⟩
    · rw [h'] at h; cases h
    · rw [h'] at h; cases h
  | callDone h he hr rest =>
    rw [hs] at h
    simp only [Except.ok.injEq] at h
    rcases nextOp_step_cases ⟨pc0, ctx, st⟩ n with ⟨s, h'⟩ | ⟨c, p, h'⟩ | ⟨e, s, h'⟩
    · rw [h'] at h; cases h
    · rw [h'] at h
      cases h
      exact ⟨_, .callDone pc0 h' he hr, .inr ⟨_, _, h'⟩, rest, by simp only [ownSteps,
        lt_add_iff_pos_right, zero_lt_one], rfl⟩
    · rw [h'] at h; cases h
  | callRan h he child hr rest =>
    rw [hs] at h
    simp only [Except.ok.injEq] at h
    rcases nextOp_step_cases ⟨pc0, ctx, st⟩ n with ⟨s, h'⟩ | ⟨c, p, h'⟩ | ⟨e, s, h'⟩
    · rw [h'] at h; cases h
    · rw [h'] at h
      cases h
      exact ⟨_, .callRan pc0 h' he ⟨child⟩ hr, .inr ⟨_, _, h'⟩, rest, by simp only [ownSteps,
        lt_add_iff_pos_right, zero_lt_one], rfl⟩
    · rw [h'] at h; cases h
  | callDoneEnd h he hr => exact absurd hstops (resumeCaller_error_not_stops hr ex rfl)
  | callRanEnd h he child hr => exact absurd hstops (resumeCaller_error_not_stops hr ex rfl)

/-- A stopping run at a jump operation jumps and goes on with fewer own steps. -/
theorem run_of_jump {r : Frame.Running} {j : JumpOp} {ex : Frame.Exit} (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) (hs : step r = .ok (Step.ofJump (JumpOp.step r j))) :
    ∃ r', JumpOp.step r j = .ok r' ∧
      ∃ rest : Frame.Run ⟨r'.pc, r.context, r'.state⟩ (.exit (.ok ex)),
        ownSteps rest < ownSteps t ∧
        Frame.Run.Node.parentNext ⟨r, .ok ex, t⟩ = some ⟨_, _, rest⟩ := by
  cases t with
  | halt h =>
    rw [hs] at h
    simp only [Except.map, Except.ok.injEq] at h
    unfold Step.ofJump at h
    split at h
    · cases h; exact absurd hstops id
    · cases h
  | next h rest =>
    rw [hs] at h
    simp only [Except.ok.injEq] at h
    unfold Step.ofJump at h
    split at h
    · cases h
    · rename_i r' hj
      cases h
      exact ⟨r', hj, rest, by simp only [ownSteps, lt_add_iff_pos_right, zero_lt_one], rfl⟩
  | callDone h =>
    rw [hs] at h; simp only [Except.ok.injEq] at h; unfold Step.ofJump at h; split at h <;> cases h
  | callRan h =>
    rw [hs] at h; simp only [Except.ok.injEq] at h; unfold Step.ofJump at h; split at h <;> cases h
  | callDoneEnd h =>
    rw [hs] at h; simp only [Except.ok.injEq] at h; unfold Step.ofJump at h; split at h <;> cases h
  | callRanEnd h =>
    rw [hs] at h; simp only [Except.ok.injEq] at h; unfold Step.ofJump at h; split at h <;> cases h

/-- A stopping run at a halting operation is that operation's exit, with no continuation node. -/
theorem run_of_halt {r : Frame.Running} {l : HaltOp} {ex : Frame.Exit}
    (t : Frame.Run r (.exit (.ok ex))) (hs : step r = (HaltOp.step r.context r.state l).map Step.exit) :
    HaltOp.step r.context r.state l = .ok ex ∧
      Frame.Run.Node.parentNext ⟨r, .ok ex, t⟩ = none := by
  cases t with
  | halt h =>
    rw [hs] at h
    cases hh : HaltOp.step r.context r.state l with
    | error e => rw [hh] at h; cases h
    | ok e =>
      rw [hh] at h
      simp only [Except.map, Except.ok.injEq, Step.exit.injEq] at h
      rw [h]
      exact ⟨rfl, rfl⟩
  | next h =>
    rw [hs] at h; cases hh : HaltOp.step r.context r.state l <;> rw [hh] at h <;> cases h
  | callDone h =>
    rw [hs] at h; cases hh : HaltOp.step r.context r.state l <;> rw [hh] at h <;> cases h
  | callRan h =>
    rw [hs] at h; cases hh : HaltOp.step r.context r.state l <;> rw [hh] at h <;> cases h
  | callDoneEnd h =>
    rw [hs] at h; cases hh : HaltOp.step r.context r.state l <;> rw [hh] at h <;> cases h
  | callRanEnd h =>
    rw [hs] at h; cases hh : HaltOp.step r.context r.state l <;> rw [hh] at h <;> cases h

/-- A stopping run never reaches an undecodable byte. -/
theorem run_not_undefined {r : Frame.Running} {ex : Frame.Exit} (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) (hs : step r = .ok (.exit (.halted (.invalidOpcode .none) r.state))) :
    False := by
  cases t with
  | halt h =>
    rw [hs] at h
    simp only [Except.map, Except.ok.injEq, Step.exit.injEq] at h
    subst h
    exact hstops
  | next h => rw [hs] at h; cases h
  | callDone h => rw [hs] at h; cases h
  | callRan h => rw [hs] at h; cases h
  | callDoneEnd h => rw [hs] at h; cases h
  | callRanEnd h => rw [hs] at h; cases h

/-! ### Frames at jumps and calls -/

lemma cert_pair_mem : ∀ (c : Cert) (k : Nat) (e : Entry) (f : SFunc),
    c.entries[k]? = some e → c.prog[k]? = some f → List.Mem (e, f) c
  | [], _, _, _, he, _ => by simp only [Cert.entries, List.map_nil, List.length_nil, not_lt_zero,
    not_false_eq_true, getElem?_neg, reduceCtorEq] at he
  | (e0, f0) :: c, 0, e, f, he, hf => by
      simp only [Cert.entries, Cert.prog, List.map_cons,
        List.getElem?_cons_zero, Option.some.injEq] at he hf
      cases he; cases hf; exact List.mem_cons_self
  | (e0, f0) :: c, k + 1, e, f, he, hf => by
      apply List.mem_cons_of_mem
      apply cert_pair_mem c k e f
      · simpa only [Cert.entries, List.getElem?_map, Option.map_eq_some_iff, Prod.exists,
        exists_and_right, exists_eq_right, List.map_cons, List.getElem?_cons_succ] using he
      · simpa only [Cert.prog, List.getElem?_map, Option.map_eq_some_iff, Prod.exists,
        exists_eq_right, List.map_cons, List.getElem?_cons_succ] using hf

lemma cert_prog_of_entry : ∀ (c : Cert) (k : Nat) (e : Entry),
    c.entries[k]? = some e → ∃ f, c.prog[k]? = some f
  | [], _, _, he => by simp only [Cert.entries, List.map_nil, List.length_nil, not_lt_zero,
    not_false_eq_true, getElem?_neg, reduceCtorEq] at he
  | (e0, f0) :: c, 0, e, he => ⟨f0, by simp only [Cert.prog, List.map_cons, List.length_cons,
    List.length_map, lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, getElem?_pos,
    List.getElem_cons_zero]⟩
  | (e0, f0) :: c, k + 1, e, he => by
      obtain ⟨f, hf⟩ := cert_prog_of_entry c k e (by simpa only [Cert.entries,
        List.getElem?_map, Option.map_eq_some_iff, Prod.exists, exists_and_right, exists_eq_right,
        List.map_cons, List.getElem?_cons_succ] using he)
      exact ⟨f, by simpa only [Cert.prog, List.map_cons, List.getElem?_cons_succ,
        List.getElem?_map, Option.map_eq_some_iff, Prod.exists, exists_eq_right] using hf⟩

/-- Every entry's tree checks. -/
def Cert.Checked (code : ByteArray) (c : Cert) : Prop :=
  ∀ (k : Nat) (e : Entry) (f : SFunc), c.entries[k]? = some e → c.prog[k]? = some f →
    checkNode code c.entries e.rets e.pc e.frame f = true

lemma Cert.checked_of_check {code : ByteArray} {c : Cert} (hc : Cert.check code c = true) :
    Cert.Checked code c := by
  intro k e f he hf
  have hmem := cert_pair_mem c k e f he hf
  simp only [Cert.check, Bool.and_eq_true] at hc
  exact List.all_eq_true.mp hc.2 (e, f) hmem

lemma frameMatches_gotoCompat {ρ : U256} :
    ∀ {a e : List AVal} {s : List U256}, gotoCompat a e = true → FrameMatches ρ a s →
      FrameMatches ρ e s := by
  intro a
  induction a with
  | nil =>
    intro e s hg hm
    cases e with
    | nil => exact hm
    | cons e es => simp only [gotoCompat, Bool.false_eq_true] at hg
  | cons av a ih =>
    intro e s hg hm
    cases e with
    | nil => simp only [gotoCompat, Bool.false_eq_true] at hg
    | cons ev es =>
      cases hm with
      | cons hhead htail =>
        cases av <;> cases ev <;>
          simp_all only [FrameMatches, AVal.Matches, gotoCompat, Bool.and_eq_true, beq_iff_eq,
            List.forall₂_cons, and_self, Bool.false_eq_true, true_and]

lemma ret_mem_of_gotoCompat : ∀ {a e : List AVal},
    gotoCompat a e = true → AVal.ret ∈ e → AVal.ret ∈ a := by
  intro a
  induction a with
  | nil =>
    intro e hg hm
    cases e with
    | nil => simp only [List.not_mem_nil] at hm
    | cons e es => simp only [gotoCompat, Bool.false_eq_true] at hg
  | cons av a ih =>
    intro e hg hm
    cases e with
    | nil => simp only [gotoCompat, Bool.false_eq_true] at hg
    | cons ev es =>
      cases av <;> cases ev <;>
        simp_all only [List.mem_cons, reduceCtorEq, false_or, gotoCompat, Bool.and_eq_true,
          beq_iff_eq, true_or, Bool.false_eq_true] <;>
        first | exact ih hg.2 hm | exact ih hg hm

lemma frameMatches_callCompat {r ρ : U256} :
    ∀ {a e : List AVal} {s : List U256},
      callCompat r a e = true → FrameMatches ρ a s →
      ∃ sf sr, s = sf ++ sr ∧ FrameMatches r e sf ∧
        FrameMatches ρ (a.drop e.length) sr := by
  intro a
  induction a with
  | nil =>
    intro e s hc hm
    cases e with
    | nil => exact ⟨[], s, by simp only [List.nil_append], .nil, by simpa only [List.length_nil, List.drop_nil] using hm⟩
    | cons ev es => simp only [callCompat, Bool.false_eq_true] at hc
  | cons av a ih =>
    intro e s hc hm
    cases e with
    | nil => exact ⟨[], s, by simp only [List.nil_append], .nil, by simpa only [List.length_nil, List.drop_zero] using
      hm⟩
    | cons ev es =>
      cases s with
      | nil => cases hm
      | cons w s =>
        cases hm with
        | cons hhead htail =>
          cases av <;> cases ev <;>
            simp only [callCompat, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hc
          all_goals
            have hcall : callCompat r a es = true := by
              first | exact hc.2 | exact hc
            rcases ih hcall htail with ⟨sf, sr, hs, hf, hr⟩
            refine ⟨w :: sf, sr, ?_, ?_, ?_⟩
            · simp only [hs, List.cons_append]
            · apply List.Forall₂.cons
              · first
                | simpa only [AVal.Matches, hc.1] using hhead
                | trivial
              · exact hf
            · simpa only [List.length_cons, List.drop_succ_cons] using hr

lemma ret_not_mem_of_findIdx_none {xs : List AVal}
    (h : xs.findIdx? (· == .ret) = none) : AVal.ret ∉ xs := by
  intro hx
  have hf := (List.findIdx?_eq_none_iff.mp h) _ hx
  simp only [BEq.rfl, Bool.true_eq_false] at hf

lemma frameMatches_unk_length {ρ : U256} : ∀ s : List U256,
    FrameMatches ρ (List.replicate s.length .unk) s
  | [] => .nil
  | _ :: s => List.Forall₂.cons trivial (frameMatches_unk_length s)

/-- An abstract step introduces no return address. -/
lemma ret_mem_of_absNext {n : NextOp} {a a' : List AVal} (h : absNext n a = some a')
    (hr : AVal.ret ∈ a') : AVal.ret ∈ a := by
  by_cases hp : ∃ bs h, n = .push bs h
  · obtain ⟨bs, hb, rfl⟩ := hp
    simp only [absNext, Option.some.injEq] at h
    subst h
    simpa only [List.mem_cons, reduceCtorEq, false_or] using hr
  · rw [absNext_nonpush (fun bs h e => hp ⟨bs, h, e⟩)] at h
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨sh, -, a0, ha0, rfl⟩ := h
    have hr0 : AVal.ret ∈ a0 := by
      cases hf : foldConst n a with
      | none => simpa only [foldTop, hf] using hr
      | some c =>
        rw [hf] at hr
        cases a0 with
        | nil => simpa only [List.not_mem_nil, foldTop] using hr
        | cons v a0 => simp only [foldTop, List.mem_cons, reduceCtorEq, false_or] at hr; exact List.mem_cons_of_mem _ hr
    cases sh with
    | pops k push =>
      simp only [absShape] at ha0
      split at ha0
      · cases ha0
        cases push <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.mem_cons, reduceCtorEq, false_or] at hr0
        · exact List.mem_of_mem_drop hr0
        · exact List.mem_of_mem_drop hr0
      · cases ha0
    | shuffle sh =>
      cases sh with
      | dup i =>
        simp only [absShape, Option.map_eq_some_iff] at ha0
        obtain ⟨v, hv, rfl⟩ := ha0
        rcases List.mem_cons.mp hr0 with h | h
        · subst h; exact List.mem_of_getElem? hv
        · exact h
      | swap i =>
        simp only [absShape] at ha0
        cases a with
        | nil => simp only [Jaune.List.swap, reduceCtorEq] at ha0
        | cons x xs =>
          simp only [Jaune.List.swap, Option.bind_eq_bind] at ha0
          cases hk : xs[i]? with
          | none => simp only [hk, Option.bind_none, reduceCtorEq] at ha0
          | some y =>
            rw [hk] at ha0
            simp only [Option.bind_some, Option.some.injEq] at ha0
            subst ha0
            rcases List.mem_cons.mp hr0 with h | h
            · subst h; exact List.mem_cons_of_mem _ (List.mem_of_getElem? hk)
            · rcases List.mem_or_eq_of_mem_set h with h | h
              · exact List.mem_cons_of_mem _ h
              · subst h; exact List.mem_cons_self
      | exchange i j => simp only [absShape, reduceCtorEq] at ha0

/-- On a nonzero condition word, what the checker asks of the taken side of a `JUMPI` holds. -/
theorem taken_succ {ρ w : U256} {v : AVal} {P : Prop} (hw : AVal.Matches ρ v w) (hnz : w ≠ 0)
    (h : v.jumps? = some false ∨ P) : P := by
  rcases h with h | h
  · cases v with
    | const w' =>
      simp only [AVal.Matches] at hw
      subst hw
      simp only [AVal.jumps?, Option.some.injEq, bne_eq_false_iff_eq] at h
      exact absurd h hnz
    | ret => simp only [AVal.jumps?, reduceCtorEq] at h
    | unk => simp only [AVal.jumps?, reduceCtorEq] at h
    | nonzero => simp only [AVal.jumps?, Option.some.injEq, Bool.true_eq_false] at h
  · exact h

/-- **A node's successor is checked with a frame that describes it.** A successful step of a node
whose abstract effect is `a'` leaves a stack that one of `nextFrames n f a'` describes. -/
theorem nextFrames_sound {ρ : U256} {n : NextOp} {a a' : List AVal} {S base : List U256}
    {ctx : CallContext} {s s' : Frame.State}
    (law : ∀ x, n = .message x → MessageStackLaw ctx.block.rules x)
    (habs : absNext n a = some a') (hm : FrameMatches ρ a S) (hs : s.stack = S ++ base)
    (run : NodeRun ctx s n s') (f : SFunc) :
    ∃ b ∈ nextFrames n f a', (AVal.ret ∈ b → AVal.ret ∈ a) ∧
      ∃ S', s'.stack = S' ++ base ∧ FrameMatches ρ b S' := by
  obtain ⟨S', hs', hm'⟩ := absNext_sound law habs hm hs run
  have hret := fun h => ret_mem_of_absNext habs h
  unfold nextFrames
  split
  · rename_i r htest
    have hn : n = .plain (.dup 0) := by
      unfold zeroTest at htest
      split at htest
      · rfl
      · rfl
      · cases htest
    subst hn
    have hold := nodeRun_shape (sh := .shuffle (.dup 0)) rfl (fun _ h => by cases h) run
    cases hm' with
    | @cons _ w _ _ _ hm1 =>
      cases hm1 with
      | @cons _ w' _ S0 _ hm0 =>
        have hw : w = w' := by
          rw [hs'] at hold
          cases hb : s.stack with
          | nil => rw [hb] at hold; cases hold
          | cons x xs =>
            rw [hb] at hold
            have := Option.some.inj hold
            simp only [List.cons_append, List.cons.injEq] at this
            exact this.1.symm.trans this.2.1
        subst hw
        by_cases h0 : w = 0
        · refine ⟨_, List.mem_cons_self, fun h => hret ?_, _, hs', .cons h0 (.cons h0 hm0)⟩
          simpa only [List.mem_cons, reduceCtorEq, false_or] using h
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun h => hret ?_, _, hs',
            .cons h0 (.cons h0 hm0)⟩
          simpa only [List.mem_cons, reduceCtorEq, false_or] using h
  · exact ⟨_, List.mem_singleton.mpr rfl, hret, S', hs', hm'⟩

theorem treeLaw_next {rules : ForkRules} {n : NextOp} {f : SFunc} (h : TreeLaw rules (.next n f)) :
    (∀ x, n = .message x → MessageStackLaw rules x) ∧ TreeLaw rules f := by
  refine ⟨fun x hx => h x (List.mem_append_left _ ?_), fun x hx => h x (List.mem_append_right _ hx)⟩
  subst hx
  exact List.mem_singleton_self x

/-- `PC` pushes the program counter it runs at. -/
theorem pc_step_stack {pc : Nat} {ctx : CallContext} {s s' : Frame.State} {pc' : Nat}
    (h : NextOp.step ⟨pc, ctx, s⟩ (.plain .pc) = .next pc' s') :
    s'.stack = pc.toU256 :: s.stack := by
  have hrun := (ofHalt_next h).1
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok hrun
  obtain ⟨_, args, rest, hs, -, hout, -⟩ := WordRow.step_ok hm
  change s.machine.stack = [] ++ rest at hs
  change m.stack = pc.toU256 :: rest at hout
  rw [withMachine_stack, hout]
  simpa only [List.cons.injEq, true_and, List.nil_append] using hs.symm

/-! ### Where a lifted step sits in the root run

The recursion walks one frame's own steps, but each of them is a node of a larger run `T` (the
root of a transaction, say): a visit of `T` in Jaune's pre-order view (`Frame.Run.visits`). The
recursion keeps that location, so every lifted step is recorded as the first step of one of
`T`'s visits (`StepIn T`); a call step's child is then one of `T`'s calls
(`Frame.Run.calls_of_visit_spawn`, used in `Blanc/Lift/FrameBridge.lean`). -/

open Frame.Run in
/-- The first visit of a run is its own node. -/
theorem eventsFrom_head {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept frameStart : Bool)
    (enclosing : List CallContext) (counter : Nat) :
    ∃ es, eventsFrom t path kept frameStart enclosing counter =
      .visit ⟨⟨r, out, t⟩, path, kept, frameStart, enclosing⟩ :: es := by
  cases t <;> (rw [eventsFrom]; exact ⟨_, rfl⟩)

open Frame.Run in
/-- The node a visit continues with in its own frame is again a visit of the run. -/
theorem eventsFrom_parentNext {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept frameStart : Bool)
    (enclosing : List CallContext) (counter : Nat) :
    ∀ v ∈ (eventsFrom t path kept frameStart enclosing counter).filterMap Event.visit?,
      ∀ nx, v.node.parentNext = some nx →
        ∃ v' ∈ (eventsFrom t path kept frameStart enclosing counter).filterMap Event.visit?,
          v'.node = nx := by
  intro v hv nx hnx
  have headMem : ∀ {r' out'} (t' : Frame.Run r' (.exit out')) p k f e c (L : List Event),
      ∃ v' ∈ (eventsFrom t' p k f e c ++ L).filterMap Event.visit?, v'.node = ⟨r', out', t'⟩ := by
    intro r' out' t' p k f e c L
    obtain ⟨es, hes⟩ := eventsFrom_head t' p k f e c
    exact ⟨_, by rw [hes]; exact List.mem_cons_self, rfl⟩
  cases t with
  | halt h =>
    rw [eventsFrom] at hv
    simp only [List.filterMap_cons, Event.visit?, List.filterMap_nil, List.mem_singleton] at hv
    subst hv
    simp only [Node.parentNext, reduceCtorEq] at hnx
  | next h rest =>
    rw [eventsFrom] at hv ⊢
    simp only [List.filterMap_cons, Event.visit?, List.mem_cons] at hv ⊢
    rcases hv with rfl | hv
    · simp only [Node.parentNext, Option.some.injEq] at hnx
      subst hnx
      obtain ⟨v', hv', hn⟩ := headMem rest path kept false enclosing counter []
      rw [List.append_nil] at hv'
      exact ⟨v', .inr hv', hn⟩
    · obtain ⟨v', hv', hn⟩ := eventsFrom_parentNext rest _ _ _ _ _ v hv nx hnx
      exact ⟨v', .inr hv', hn⟩
  | callDone hs he hr rest =>
    rw [eventsFrom] at hv ⊢
    simp only [List.filterMap_cons, Event.visit?, List.mem_cons] at hv ⊢
    rcases hv with rfl | hv
    · simp only [Node.parentNext, Option.some.injEq] at hnx
      subst hnx
      obtain ⟨v', hv', hn⟩ := headMem rest path kept false enclosing (counter + 1) []
      rw [List.append_nil] at hv'
      exact ⟨v', .inr hv', hn⟩
    · obtain ⟨v', hv', hn⟩ := eventsFrom_parentNext rest _ _ _ _ _ v hv nx hnx
      exact ⟨v', .inr hv', hn⟩
  | callRan hs he child hr rest =>
    rw [eventsFrom] at hv ⊢
    simp only [List.filterMap_cons, Event.visit?, List.filterMap_append, List.mem_cons,
      List.mem_append] at hv ⊢
    rcases hv with rfl | hv | hv
    · simp only [Node.parentNext, Option.some.injEq] at hnx
      subst hnx
      obtain ⟨v', hv', hn⟩ := headMem rest path kept false enclosing (counter + 1) []
      rw [List.append_nil] at hv'
      exact ⟨v', .inr (.inr hv'), hn⟩
    · obtain ⟨v', hv', hn⟩ := eventsFrom_parentNext child _ _ _ _ _ v hv nx hnx
      exact ⟨v', .inr (.inl hv'), hn⟩
    · obtain ⟨v', hv', hn⟩ := eventsFrom_parentNext rest _ _ _ _ _ v hv nx hnx
      exact ⟨v', .inr (.inr hv'), hn⟩
  | callDoneEnd hs he hr =>
    rw [eventsFrom] at hv
    simp only [List.filterMap_cons, Event.visit?, List.filterMap_nil, List.mem_singleton] at hv
    subst hv
    simp only [Node.parentNext, reduceCtorEq] at hnx
  | callRanEnd hs he child hr =>
    rw [eventsFrom] at hv ⊢
    simp only [List.filterMap_cons, Event.visit?, List.filterMap_append, List.filterMap_nil,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with rfl | hv
    · simp only [Node.parentNext, reduceCtorEq] at hnx
    · obtain ⟨v', hv', hn⟩ := eventsFrom_parentNext child _ _ _ _ _ v hv nx hnx
      exact ⟨v', .inr hv', hn⟩
termination_by sizeOf t

/-- The node `n` is one of the visits of the run `T`, at any depth. -/
def VisitOf (T : Frame.Run.Node) (n : Frame.Run.Node) : Prop :=
  ∃ v ∈ Frame.Run.visits T.run, v.node = n

theorem VisitOf.self {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) : VisitOf ⟨r, out, t⟩ ⟨r, out, t⟩ := by
  obtain ⟨es, hes⟩ := eventsFrom_head t [] true true [] 0
  refine ⟨⟨⟨r, out, t⟩, [], true, true, []⟩, ?_, rfl⟩
  simp only [Frame.Run.visits, Frame.Run.events, hes, List.filterMap_cons, Frame.Run.Event.visit?]
  exact List.mem_cons_self

theorem VisitOf.next {T n nx : Frame.Run.Node} (h : VisitOf T n)
    (hp : n.parentNext = some nx) : VisitOf T nx := by
  obtain ⟨v, hv, rfl⟩ := h
  exact eventsFrom_parentNext T.run [] true true [] 0 v hv nx hp

/-- **A lifted step located in the run `T`.** Jaune's step relation (`NextOp.Run`), and the step is
the first step of a visit `nd` of `T` running in `ctx` from `s`, whose instruction is `n` and
whose continuation in its frame starts from `s'`. -/
def StepIn (T : Frame.Run.Node) (ctx : CallContext) (s : Frame.State) (n : NextOp)
    (s' : Frame.State) : Prop :=
  NextOp.Run ctx s n s' ∧
    ∃ nd : Frame.Run.Node, VisitOf T nd ∧ nd.start.context = ctx ∧ nd.start.state = s ∧
      step nd.start = .ok (NextOp.step nd.start n) ∧
      ∃ nx, nd.parentNext = some nx ∧ nx.start.state = s'

theorem StepIn.run {T : Frame.Run.Node} {ctx : CallContext} {s s' : Frame.State} {n : NextOp}
    (h : StepIn T ctx s n s') : NextOp.Run ctx s n s' := h.1

theorem parentNext_context {nd nx : Frame.Run.Node} (h : nd.parentNext = some nx) :
    nx.start.context = nd.start.context ∧ nx.exit = nd.exit := by
  rcases nd with ⟨⟨pc, ctx, s⟩, out, run⟩
  cases run <;> simp only [Frame.Run.Node.parentNext, Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; exact ⟨rfl, rfl⟩)

/-- Spine-indexed run relation of a certified tree, recording at each node its bytecode opcode,
parent continuation in `Frame.Run.Node`, step witness, and callee return stack preservation. -/
inductive SFunc.RunSpine (c : Cert) : Frame.Run.Node → SFunc → Option Frame.Run.Node → Prop
  | zero {nd nx : Frame.Run.Node} {f g : SFunc} {endN : Option Frame.Run.Node} (d : U256) :
      nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) →
      nd.parentNext = some nx →
      PopBurn [d, 0] nd.start.state nx.start.state →
      SFunc.RunSpine c nx f endN →
      SFunc.RunSpine c nd (.branch f g) endN
  | succ {nd nx : Frame.Run.Node} {f g : SFunc} {endN : Option Frame.Run.Node} (d w : U256) :
      w ≠ 0 →
      nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) →
      nd.parentNext = some nx →
      PopBurn [d, w] nd.start.state nx.start.state →
      SFunc.RunSpine c nx g endN →
      SFunc.RunSpine c nd (.branch f g) endN
  | toZero {nd nx : Frame.Run.Node} {f : SFunc} {k : Nat} {endN : Option Frame.Run.Node}
      (d : U256) :
      nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) →
      nd.parentNext = some nx →
      PopBurn [d, 0] nd.start.state nx.start.state →
      SFunc.RunSpine c nx f endN →
      SFunc.RunSpine c nd (.branchTo f k) endN
  | toSucc {nd nx : Frame.Run.Node} {f g : SFunc} {k : Nat} {endN : Option Frame.Run.Node}
      (d w : U256) :
      w ≠ 0 →
      c.prog[k]? = some g →
      nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) →
      nd.parentNext = some nx →
      PopBurn [d, w] nd.start.state nx.start.state →
      SFunc.RunSpine c nx g endN →
      SFunc.RunSpine c nd (.branchTo f k) endN
  | last {nd : Frame.Run.Node} {l : HaltOp} {ex : Frame.Exit} :
      HaltOp.At nd.start.context.code nd.start.pc l →
      HaltOp.step nd.start.context nd.start.state l = .ok ex →
      nd.parentNext = none →
      nd.exit = .ok ex →
      SFunc.RunSpine c nd (.last l) none
  | next {nd nx : Frame.Run.Node} {n : NextOp} {f : SFunc} {endN : Option Frame.Run.Node} :
      NextOp.At nd.start.context.code nd.start.pc n →
      NextOp.Run nd.start.context nd.start.state n nx.start.state →
      nd.parentNext = some nx →
      step nd.start = .ok (NextOp.step nd.start n) →
      SFunc.RunSpine c nx f endN →
      SFunc.RunSpine c nd (.next n f) endN
  | dest {nd nx : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} :
      nd.start.context.code.getOp nd.start.pc = some (.jump .jumpdest) →
      nd.parentNext = some nx →
      Burn nd.start.state nx.start.state →
      SFunc.RunSpine c nx f endN →
      SFunc.RunSpine c nd (.dest f) endN
  | jump {nd nx : Frame.Run.Node} {k : Nat} {f : SFunc} {endN : Option Frame.Run.Node}
      (d : U256) :
      c.prog[k]? = some f →
      nd.start.context.code.getOp nd.start.pc = some (.jump .jump) →
      nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunSpine c nx f endN →
      SFunc.RunSpine c nd (.jump k) endN
  | ret {nd nx : Frame.Run.Node} (d : U256) :
      nd.start.context.code.getOp nd.start.pc = some (.jump .jump) →
      nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunSpine c nd .ret (some nx)
  | callHalt {nd nx : Frame.Run.Node} {k : Nat} {f g : SFunc} (d : U256) :
      c.prog[k]? = some g →
      nd.start.context.code.getOp nd.start.pc = some (.jump .jump) →
      nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunSpine c nx g none →
      SFunc.RunSpine c nd (.callNext k f) none
  | callRet {nd nx mid : Frame.Run.Node} {k : Nat} {e : Entry} {f g : SFunc}
      {endN : Option Frame.Run.Node} (d : U256) :
      c.entries[k]? = some e →
      c.prog[k]? = some g →
      nd.start.context.code.getOp nd.start.pc = some (.jump .jump) →
      nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunSpine c nx g (some mid) →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ nx.start.state.stack.drop e.frame.length) →
      SFunc.RunSpine c mid f endN →
      SFunc.RunSpine c nd (.callNext k f) endN
  | pcAt {nd nx : Frame.Run.Node} {p : Nat} {f : SFunc} {endN : Option Frame.Run.Node} :
      NextOp.At nd.start.context.code nd.start.pc (.plain .pc) →
      NextOp.Run nd.start.context nd.start.state (.plain .pc) nx.start.state →
      nd.parentNext = some nx →
      step nd.start = .ok (NextOp.step nd.start (.plain .pc)) →
      NextOp.step ⟨p, nd.start.context, nd.start.state⟩ (.plain .pc) = .next (p + 1) nx.start.state →
      SFunc.RunSpine c nx f endN →
      SFunc.RunSpine c nd (.pcAt p f) endN

/-- Whole-frame spine run from entry `0`. -/
def SProg.RunSpine (c : Cert) (nd : Frame.Run.Node) : Prop :=
  ∃ f, c.prog[0]? = some f ∧ SFunc.RunSpine c nd f none

theorem SFunc.RunSpine.end_context {c : Cert} {nd mid : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunSpine c nd f (some mid)) :
    mid.start.context = nd.start.context ∧ mid.exit = nd.exit := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | succ _ _ _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | toZero _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | toSucc _ _ _ _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | last => cases hend
  | next _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | dest _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | jump _ _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | ret _ _ hpn _ =>
    cases hend
    exact parentNext_context hpn
  | callHalt => cases hend
  | callRet _ _ _ _ hpn _ _ _ _ ih1 ih2 =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc1, ihe1⟩ := ih1 rfl
    obtain ⟨ihc2, ihe2⟩ := ih2 hend
    exact ⟨ihc2.trans (ihc1.trans hc), ihe2.trans (ihe1.trans he)⟩
  | pcAt _ _ hpn _ _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩

theorem SFunc.RunSpine.visitOf {c : Cert} {T nd mid : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunSpine c nd f (some mid)) (hloc : VisitOf T nd) : VisitOf T mid := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ hpn _ _ ih => exact ih (hloc.next hpn) hend
  | succ _ _ _ _ hpn _ _ ih => exact ih (hloc.next hpn) hend
  | toZero _ _ hpn _ _ ih => exact ih (hloc.next hpn) hend
  | toSucc _ _ _ _ _ hpn _ _ ih => exact ih (hloc.next hpn) hend
  | last => cases hend
  | next _ _ hpn _ _ ih => exact ih (hloc.next hpn) hend
  | dest _ hpn _ _ ih => exact ih (hloc.next hpn) hend
  | jump _ _ _ hpn _ _ ih => exact ih (hloc.next hpn) hend
  | ret _ _ hpn _ => cases hend; exact hloc.next hpn
  | callHalt => cases hend
  | callRet _ _ _ _ hpn _ _ _ _ ih1 ih2 =>
    exact ih2 (ih1 (hloc.next hpn) rfl) hend
  | pcAt _ _ hpn _ _ _ ih => exact ih (hloc.next hpn) hend

private def spineOutcome (ex : Frame.Exit) : Option Frame.Run.Node → Outcome
  | none => .halted ex
  | some nx => .returned nx.start.state

theorem SFunc.RunSpine.toRunP {c : Cert} {T nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {ex : Frame.Exit}
    (hs : SFunc.RunSpine c nd f endN) (hloc : VisitOf T nd)
    (hex : endN = none → nd.exit = .ok ex) :
    SFunc.RunP (StepIn T) c.prog nd.start.context nd.start.state f (spineOutcome ex endN) := by
  induction hs with
  | zero d _ hpn pb _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    have hrun := ih (hloc.next hpn) (fun h => by rw [he, hex h])
    rw [hc] at hrun
    exact .zero d pb hrun
  | succ d w hnz _ hpn pb _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    have hrun := ih (hloc.next hpn) (fun h => by rw [he, hex h])
    rw [hc] at hrun
    exact .succ d w hnz pb hrun
  | toZero d _ hpn pb _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    have hrun := ih (hloc.next hpn) (fun h => by rw [he, hex h])
    rw [hc] at hrun
    exact .toZero d pb hrun
  | toSucc d w hnz hg _ hpn pb _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    have hrun := ih (hloc.next hpn) (fun h => by rw [he, hex h])
    rw [hc] at hrun
    exact .toSucc d w hnz hg pb hrun
  | last _ hrun _ hexNd =>
    have h' := hex rfl
    rw [hexNd, Except.ok.injEq] at h'
    subst h'
    exact .last hrun
  | @next nd nx n f endN _ hrun hpn hstep _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    have hin : StepIn T nd.start.context nd.start.state n nx.start.state :=
      ⟨hrun, nd, hloc, rfl, rfl, hstep, nx, hpn, rfl⟩
    have htail := ih (hloc.next hpn) (fun h => by rw [he, hex h])
    rw [hc] at htail
    exact .next hin htail
  | dest _ hpn hb _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    have hrun := ih (hloc.next hpn) (fun h => by rw [he, hex h])
    rw [hc] at hrun
    exact .dest hb hrun
  | jump d hf _ hpn pb _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    have hrun := ih (hloc.next hpn) (fun h => by rw [he, hex h])
    rw [hc] at hrun
    exact .jump d hf pb hrun
  | ret d _ hpn pb =>
    exact .ret d pb
  | callHalt d hg _ hpn pb _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    have hrun := ih (hloc.next hpn) (fun _ => by rw [he, hex rfl])
    rw [hc] at hrun
    exact .callHalt d hg pb hrun
  | @callRet nd nx mid k e f g endN d _ hg _ hpn pb hr1 _ _ ih1 ih2 =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨hc1, he1⟩ := hr1.end_context
    have hr1' := ih1 (hloc.next hpn) (fun h => by cases h)
    rw [hc] at hr1'
    have hr2' := ih2 (hr1.visitOf (hloc.next hpn)) (fun h => by rw [he1, he, hex h])
    rw [hc1, hc] at hr2'
    exact .callRet d hg pb hr1' hr2'
  | @pcAt nd nx p f endN _ hrun hpn hstep hpc _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    have hin : StepIn T nd.start.context nd.start.state (.plain .pc) nx.start.state :=
      ⟨hrun, nd, hloc, rfl, rfl, hstep, nx, hpn, rfl⟩
    have htail := ih (hloc.next hpn) (fun h => by rw [he, hex h])
    rw [hc] at htail
    exact .pcAt hin hpc htail

/-! ### The recursion -/

/-- The recursion invariant for `node_sound_spine`. -/
def NodeSpineClaim (rules : ForkRules) (code : ByteArray) (c : Cert)
    (ex : Frame.Exit) {r : Frame.Running} (t : Frame.Run r (.exit (.ok ex))) : Prop :=
  r.context.code = code → r.context.block.rules = rules →
  ∀ (m : Nat) (a : List AVal) (f : SFunc) (ρ : U256) (S base : List U256),
    TreeLaw rules f →
    checkNode code c.entries m r.pc a f = true →
    r.state.stack = S ++ base → FrameMatches ρ a S →
    SFunc.RunSpine c ⟨r, .ok ex, t⟩ f none ∨
    (AVal.ret ∈ a ∧ ∃ (s' : Frame.State) (S' : List U256)
      (t' : Frame.Run ⟨ρ.toNat, r.context, s'⟩ (.exit (.ok ex))),
      ownSteps t' < ownSteps t ∧
      SFunc.RunSpine c ⟨r, .ok ex, t⟩ f (some ⟨⟨ρ.toNat, r.context, s'⟩, .ok ex, t'⟩) ∧
      s'.stack = S' ++ base ∧ S'.length = m)

private theorem popBurn_stack {xs : List U256} {s s' : Frame.State} (h : PopBurn xs s s') :
    s.stack = xs ++ s'.stack := h.machine.stack

private theorem burn_stack {s s' : Frame.State} (h : Burn s s') : s'.stack = s.stack :=
  h.machine.stack.symm

private theorem lane_prog {rules : ForkRules} {c : Cert} (hlaw : ProgMessageLaw rules c.prog)
    {k : Nat} {g : SFunc} (hg : c.prog[k]? = some g) : TreeLaw rules g :=
  hlaw k g hg

theorem node_sound_spine {rules : ForkRules} {code : ByteArray} {c : Cert} {ex : Frame.Exit}
    (hc : Cert.Checked code c) (hstops : Stops ex) (hlaw : ProgMessageLaw rules c.prog) :
    ∀ (N : Nat) {r : Frame.Running} (t : Frame.Run r (.exit (.ok ex))), ownSteps t < N →
      NodeSpineClaim rules code c ex t
  | 0, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, r, t, hN => by
    have IH : ∀ {r' : Frame.Running} (t' : Frame.Run r' (.exit (.ok ex))),
        ownSteps t' < ownSteps t → NodeSpineClaim rules code c ex t' :=
      fun t' h => node_sound_spine hc hstops hlaw N t' (by omega)
    intro hcode hrules m a f ρ S base hlane hcheck hs hm
    cases f with
    | next n f =>
      simp only [checkNode, Bool.and_eq_true] at hcheck
      obtain ⟨⟨hat, -⟩, hrest⟩ := hcheck
      cases ha : absNext n a with
      | none => rw [ha] at hrest; cases hrest
      | some a' =>
        rw [ha] at hrest
        have hop : NextOp.At r.context.code r.pc n := by
          show r.context.code.getOp r.pc = _; rw [hcode]; exact getOp_of_nextAt hat
        obtain ⟨s', hrun, -, rest, hlt, hpn⟩ := run_of_nextOp hstops t (step_of_next hop)
        have hl : (∀ x, n = .message x → MessageStackLaw r.context.block.rules x) ∧
            TreeLaw rules f := by
          rw [hrules]
          exact treeLaw_next hlane
        obtain ⟨b, hb, hbr, S', hs', hm'⟩ := nextFrames_sound hl.1 ha hm hs hrun f
        rcases IH rest hlt hcode hrules m b f ρ S' base hl.2 (List.all_eq_true.mp hrest b hb) hs' hm' with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
        · exact .inl (.next hop hrun.toNextOpRun hpn (step_of_next hop) h)
        · exact .inr ⟨hbr hret, s'', S'', t', by omega, .next hop hrun.toNextOpRun hpn (step_of_next hop) hr, hs'', hlen⟩
    | last l =>
      simp only [checkNode] at hcheck
      have hop : HaltOp.At r.context.code r.pc l := by
        show r.context.code.getOp r.pc = _; rw [hcode]; exact getOp_of_haltAt hcheck
      obtain ⟨hlr, hpn⟩ := run_of_halt t (step_of_halt hop)
      exact .inl (.last hop hlr hpn rfl)
    | dest f =>
      simp only [checkNode, Bool.and_eq_true] at hcheck
      obtain ⟨hat, hrest⟩ := hcheck
      have hop : r.context.code.getOp r.pc = some (.jump .jumpdest) := by
        rw [hcode]; exact getOp_of_jumpAt hat
      obtain ⟨r', hj, rest, hlt, hpn⟩ := run_of_jump hstops t (step_of_jumpOp hop)
      obtain ⟨hpc, -, hb⟩ := jumpdest_run hj
      have hs' : r'.state.stack = S ++ base := by rw [burn_stack hb, hs]
      rw [← hpc] at hrest
      have hlane' : TreeLaw rules f := hlane
      rcases IH rest hlt hcode hrules m a f ρ S base hlane' hrest hs' hm with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
      · exact .inl (.dest hop hpn hb h)
      · exact .inr ⟨hret, s'', S'', t', by omega, .dest hop hpn hb hr, hs'', hlen⟩
    | branch f g =>
      simp only [checkNode] at hcheck
      match a, hm, hcheck with
      | .const tv :: v :: a', hm, hcheck =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
        obtain ⟨⟨hat, hf⟩, hg⟩ := hcheck
        cases hm with
        | @cons _ w1 _ S1 hw1 hm1 =>
          cases hm1 with
          | @cons _ w2 _ S0 hw2 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : r.context.code.getOp r.pc = some (.jump .jumpi) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, rest, hlt, hpn⟩ := run_of_jump hstops t (step_of_jumpOp hop)
            obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
            have hs' : r'.state.stack = S0 ++ base := by
              have := popBurn_stack pb
              rw [hs] at this
              simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using
                this.symm
            have hlf : TreeLaw rules f := fun x hx => hlane x (List.mem_append_left _ hx)
            have hlg : TreeLaw rules g := fun x hx => hlane x (List.mem_append_right _ hx)
            by_cases hw : w2 = 0
            · subst hw
              have hf' : checkNode code c.entries m (r.pc + 1) a' f = true := by
                rcases hf with h | h
                · cases v <;> simp_all only [AVal.jumps?, Bool.true_and, List.cons_append, ↓reduceIte, Option.some.injEq, bne_eq_false_iff_eq, AVal.Matches, bne_self_eq_false, Bool.false_eq_true, reduceCtorEq, false_or, ne_eq, not_true_eq_false]
                · exact h
              simp only [↓reduceIte] at hpc
              rw [← hpc] at hf'
              rcases IH rest hlt hcode hrules m a' f ρ S0 base hlf hf' hs' hm0 with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
              · exact .inl (.zero tv hop hpn pb h)
              · exact .inr ⟨by simp only [List.mem_cons, reduceCtorEq, hret, or_true], s'', S'', t', by omega, .zero tv hop hpn pb hr, hs'', hlen⟩
            · have hg' : checkNode code c.entries m tv.toNat a' g = true := by
                rcases hg with h | h
                · cases v <;> simp_all only [AVal.jumps?, Bool.true_and, List.cons_append, ↓reduceIte, Option.some.injEq, bne_iff_ne, ne_eq, AVal.Matches, bne_eq_false_iff_eq, not_true_eq_false, reduceCtorEq, false_or]
                · exact h
              simp only [hw, ↓reduceIte] at hpc
              rw [← hpc] at hg'
              rcases IH rest hlt hcode hrules m a' g ρ S0 base hlg hg' hs' hm0 with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
              · exact .inl (.succ tv w2 hw hop hpn pb h)
              · exact .inr ⟨by simp only [List.mem_cons, reduceCtorEq, hret, or_true], s'', S'', t', by omega, .succ tv w2 hw hop hpn pb hr, hs'', hlen⟩
      | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | [_], _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .ret :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .unk :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .nonzero :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | branchTo f k =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none => rw [hes] at hcheck; split at hcheck <;> simp_all only [reduceCtorEq, getElem?_eq_none_iff, not_lt, implies_true, Bool.false_eq_true]
      | some e =>
        rw [hes] at hcheck
        match a, hm, hcheck with
        | .const tv :: v :: a', hm, hcheck =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
          obtain ⟨⟨hat, hto⟩, hf⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S1 hw1 hm1 =>
            cases hm1 with
            | @cons _ w2 _ S0 hw2 hm0 =>
              simp only [AVal.Matches] at hw1
              subst w1
              have hop : r.context.code.getOp r.pc = some (.jump .jumpi) := by
                rw [hcode]; exact getOp_of_jumpAt hat
              obtain ⟨r', hj, rest, hlt, hpn⟩ := run_of_jump hstops t (step_of_jumpOp hop)
              obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
              have hs' : r'.state.stack = S0 ++ base := by
                have := popBurn_stack pb
                rw [hs] at this
                simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using
                  this.symm
              by_cases hw : w2 = 0
              · subst hw
                have hf' : checkNode code c.entries m (r.pc + 1) a' f = true := by
                  rcases hf with h | h
                  · cases v <;> simp_all only [Bool.true_and, AVal.jumps?, List.cons_append, ↓reduceIte, AVal.Matches, bne_self_eq_false, Option.some.injEq, Bool.false_eq_true, reduceCtorEq, ne_eq, not_true_eq_false]
                  · exact h
                simp only [↓reduceIte] at hpc
                rw [← hpc] at hf'
                have hlf : TreeLaw rules f := hlane
                rcases IH rest hlt hcode hrules m a' f ρ S0 base hlf hf' hs' hm0 with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
                · exact .inl (.toZero tv hop hpn pb h)
                · exact .inr ⟨by simp only [List.mem_cons, reduceCtorEq, hret, or_true], s'', S'', t', by omega, .toZero tv hop hpn pb hr, hs'', hlen⟩
              · obtain ⟨⟨hepc, herets⟩, hgoto⟩ := taken_succ hw2 hw hto
                simp only [hw, ↓reduceIte] at hpc
                obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
                have hcg := hc k e g hes hg
                rw [herets, hepc, ← hpc] at hcg
                rcases IH rest hlt hcode hrules m e.frame g ρ S0 base (lane_prog hlaw hg) hcg hs'
                    (frameMatches_gotoCompat hgoto hm0) with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
                · exact .inl (.toSucc tv w2 hw hg hop hpn pb h)
                · exact .inr ⟨by simp only [List.mem_cons, reduceCtorEq,
                  ret_mem_of_gotoCompat hgoto hret, or_true], s'', S'', t', by omega,
                    .toSucc tv w2 hw hg hop hpn pb hr, hs'', hlen⟩
        | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | [_], _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .nonzero :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | jump k =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none => rw [hes] at hcheck; split at hcheck <;> simp_all only [reduceCtorEq, getElem?_eq_none_iff, not_lt, implies_true, Bool.false_eq_true]
      | some e =>
        rw [hes] at hcheck
        match a, hm, hcheck with
        | .const tv :: a', hm, hcheck =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
          obtain ⟨⟨⟨hat, hepc⟩, herets⟩, hgoto⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S0 hw1 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : r.context.code.getOp r.pc = some (.jump .jump) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, rest, hlt, hpn⟩ := run_of_jump hstops t (step_of_jumpOp hop)
            obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
            have hs' : r'.state.stack = S0 ++ base := by
              have := popBurn_stack pb
              rw [hs] at this
              simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using
                this.symm
            obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
            have hcg := hc k e g hes hg
            rw [herets, hepc, ← hpc] at hcg
            rcases IH rest hlt hcode hrules m e.frame g ρ S0 base (lane_prog hlaw hg) hcg hs'
                (frameMatches_gotoCompat hgoto hm0) with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
            · exact .inl (.jump tv hg hop hpn pb h)
            · exact .inr ⟨by simp only [List.mem_cons, reduceCtorEq,
              ret_mem_of_gotoCompat hgoto hret, or_true], s'', S'', t', by omega,
                .jump tv hg hop hpn pb hr, hs'', hlen⟩
        | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .nonzero :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | callNext k f =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none => rw [hes] at hcheck; split at hcheck <;> simp_all only [reduceCtorEq, getElem?_eq_none_iff, not_lt, implies_true, Bool.false_eq_true]
      | some e =>
        rw [hes] at hcheck
        match a, f, hm, hcheck, hlane with
        | .const tv :: a', .dest f0, hm, hcheck, hlane =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
          obtain ⟨⟨⟨hat, hepc⟩, hlenle⟩, hcall⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S0 hw1 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : r.context.code.getOp r.pc = some (.jump .jump) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, rest, hlt, hpn⟩ := run_of_jump hstops t (step_of_jumpOp hop)
            obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
            have hs' : r'.state.stack = S0 ++ base := by
              have := popBurn_stack pb
              rw [hs] at this
              simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using
                this.symm
            obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
            have hcg := hc k e g hes hg
            rw [hepc, ← hpc] at hcg
            have hlf : TreeLaw rules (.dest f0) := hlane
            cases hidx : e.frame.findIdx? (· == .ret) with
            | none =>
              rw [hidx] at hcall
              obtain ⟨sf, sr, rfl, hmf, -⟩ := frameMatches_callCompat hcall hm0
              rcases IH rest hlt hcode hrules e.rets e.frame g 0 sf (sr ++ base) (lane_prog hlaw hg) hcg
                  (by rw [hs']; simp only [List.append_assoc]) hmf with h | ⟨hret, -⟩
              · exact .inl (.callHalt tv hg hop hpn pb h)
              · exact absurd hret (ret_not_mem_of_findIdx_none hidx)
            | some i =>
              rw [hidx] at hcall
              dsimp only at hcall
              split at hcall
              · rename_i rr _
                simp only [Bool.and_eq_true] at hcall
                obtain ⟨hcc, hcont⟩ := hcall
                obtain ⟨sf, sr, hsfsr, hmf, hmr⟩ := frameMatches_callCompat hcc hm0
                rw [hsfsr] at hm0
                rcases IH rest hlt hcode hrules e.rets e.frame g rr sf (sr ++ base) (lane_prog hlaw hg) hcg
                    (by rw [hs', hsfsr]; simp only [List.append_assoc]) hmf with h | ⟨-, s1, S1, t1, hlt1, hr1, hs1, hlen1⟩
                · exact .inl (.callHalt tv hg hop hpn pb h)
                · have hm2 : FrameMatches ρ (List.replicate e.rets .unk ++ a'.drop e.frame.length)
                      (S1 ++ sr) := by
                    rw [← hlen1]
                    exact List.rel_append (frameMatches_unk_length S1) hmr
                  have hmidStack : s1.stack = S1 ++ r'.state.stack.drop e.frame.length := by
                    rw [hs1, hs', hsfsr, List.append_assoc, hmf.length, List.drop_left]
                  rcases IH t1 (by omega) hcode hrules m _ (.dest f0) ρ (S1 ++ sr) base hlf hcont
                      (by rw [hs1]; simp only [List.append_assoc]) hm2 with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
                  · exact .inl (.callRet tv hes hg hop hpn pb hr1 ⟨S1, hlen1, hmidStack⟩ h)
                  · refine .inr ⟨?_, s'', S'', t', by omega, .callRet tv hes hg hop hpn pb hr1 ⟨S1, hlen1, hmidStack⟩ hr, hs'', hlen⟩
                    rcases List.mem_append.mp hret with h | h
                    · simp only [List.mem_replicate, ne_eq, reduceCtorEq, and_false] at h
                    · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop h)
              · simp only [Bool.false_eq_true] at hcall
        | [], _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _, _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _, _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .nonzero :: _, _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .branch _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .branchTo _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .last _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .next _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .jump _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .callNext _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .ret, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .pcAt _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .undefined, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
    | ret =>
      simp only [checkNode] at hcheck
      match a, hm, hcheck with
      | .ret :: a', hm, hcheck =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
        obtain ⟨hat, hlen⟩ := hcheck
        cases hm with
        | @cons _ w _ S0 hw hm0 =>
          simp only [AVal.Matches] at hw
          subst w
          have hop : r.context.code.getOp r.pc = some (.jump .jump) := by
            rw [hcode]; exact getOp_of_jumpAt hat
          obtain ⟨r', hj, rest, hlt, hpn⟩ := run_of_jump hstops t (step_of_jumpOp hop)
          obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
          rcases r' with ⟨pc', ctx', st'⟩
          simp only at hpc pb rest hlt hpn
          subst hpc
          have hs' : st'.stack = S0 ++ base := by
            have := popBurn_stack pb
            rw [hs] at this
            simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using
              this.symm
          refine .inr ⟨List.mem_cons_self, st', S0, rest, hlt, .ret ρ hop hpn pb, hs', ?_⟩
          rw [← hlen]; exact (FrameMatches.length hm0).symm
      | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .const _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .unk :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .nonzero :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | pcAt p f =>
      simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨hat, rfl⟩, hrest⟩ := hcheck
      have hop : NextOp.At r.context.code r.pc (.plain .pc) := by
        show r.context.code.getOp r.pc = _; rw [hcode]; exact getOp_of_nextAt hat
      obtain ⟨s', hrun, hstep, rest, hlt, hpn⟩ := run_of_nextOp hstops t (step_of_next hop)
      have hstep' : NextOp.step ⟨r.pc, r.context, r.state⟩ (.plain .pc) = .next (r.pc + 1) s' := by
        rcases hstep with h | ⟨c', p', h⟩
        · exact h
        · exact absurd h ofHalt_ne_spawn
      have hs' : s'.stack = r.pc.toU256 :: S ++ base := by rw [pc_step_stack hstep', hs]; rfl
      have hlane' : TreeLaw rules f := hlane
      rcases IH rest hlt hcode hrules m _ f ρ (r.pc.toU256 :: S) base hlane' hrest hs'
          (List.Forall₂.cons rfl hm) with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
      · exact .inl (.pcAt hop hrun.toNextOpRun hpn (step_of_next hop) hstep' h)
      · refine .inr ⟨?_, s'', S'', t', by omega, .pcAt hop hrun.toNextOpRun hpn (step_of_next hop) hstep' hr, hs'', hlen⟩
        simpa only [List.mem_cons, reduceCtorEq, false_or] using hret
    | undefined =>
      simp only [checkNode, Option.isNone_iff_eq_none] at hcheck
      exact (run_not_undefined hstops t
        (step_of_getOp_none (by rw [hcode]; exact hcheck))).elim

/-! ### The lifting theorem -/

/-- A certificate decides `ProgNoMessage` by kernel evaluation of `fs.all treeNoMessage`. -/
theorem progNoMessage_of_all {fs : List SFunc} (h : fs.all treeNoMessage = true) :
    ProgNoMessage fs :=
  fun _ _ hg => List.all_eq_true.mp h _ (List.mem_of_getElem? hg)

/-- **The lifting theorem on the frame spine.** A stopping run `t` of certified bytes from pc `0`
is a spine-indexed synthetic run `SProg.RunSpine c ⟨r, .ok ex, t⟩`. -/
theorem lift_sound_spine {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {r : Frame.Running} (hlaw : ProgMessageLaw r.context.block.rules c.prog)
    {ex : Frame.Exit} (hcode : r.context.code = code) (hpc : r.pc = 0)
    (hstops : Stops ex) (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunSpine c ⟨r, .ok ex, t⟩ := by
  cases c with
  | nil => simp only [Cert.check, List.all_nil, Bool.and_true, Bool.false_eq_true] at hc
  | cons p c' =>
    rcases p with ⟨e, f⟩
    have hstart : e.pc = 0 ∧ e.frame = [] := by
      simp only [Cert.check, Bool.and_eq_true, beq_iff_eq, List.beq_nil_eq,
        List.isEmpty_iff] at hc
      exact hc.1
    have hck := Cert.checked_of_check hc 0 e f rfl rfl
    rw [hstart.1, hstart.2, ← hpc] at hck
    have hlane : TreeLaw r.context.block.rules f := lane_prog hlaw (k := 0) rfl
    rcases node_sound_spine (Cert.checked_of_check hc) hstops hlaw (ownSteps t + 1) t (by omega)
        hcode rfl e.rets [] f 0 [] r.state.stack hlane hck rfl .nil with h | ⟨hret, -⟩
    · exact ⟨f, rfl, h⟩
    · simp only [List.not_mem_nil] at hret

/-- **The lifting theorem, located.** A run `t` of certified bytes from pc `0` that stops
(finishes or reverts), and that is a visit of a run `T` (any frame at any depth of `T`, or `T`
itself), is a run of the certified program in which every lifted step is located in `T`
(`StepIn T`): it is the first step of one of `T`'s visits, so a call step's child is one of
`T`'s calls (`Blanc/Lift/FrameBridge.lean`). On every fork; the frame's initial stack is the
untouched base of the recursion, so it may be anything. A certificate with a message node also
needs, under the frame's rules, the stack law of each message operation it contains
(`ProgMessageLaw`): `STATICCALL`'s is Jaune's, the others are owed by Jaune. -/
theorem lift_sound_in {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {r : Frame.Running} (hlaw : ProgMessageLaw r.context.block.rules c.prog) {T : Frame.Run.Node}
    {ex : Frame.Exit} (hcode : r.context.code = code) (hpc : r.pc = 0)
    (hstops : Stops ex) (t : Frame.Run r (.exit (.ok ex))) (hloc : VisitOf T ⟨r, .ok ex, t⟩) :
    SProg.RunP (StepIn T) c.prog r.context r.state ex := by
  obtain ⟨f, hf, hspine⟩ := lift_sound_spine hc hlaw hcode hpc hstops t
  exact ⟨f, hf, hspine.toRunP hloc (fun _ => rfl)⟩

/-- `lift_sound_in` with the run itself as the root: every lifted step is the first step of one
of the run's own visits. -/
theorem lift_sound_located {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {r : Frame.Running} (hlaw : ProgMessageLaw r.context.block.rules c.prog)
    {ex : Frame.Exit} (hcode : r.context.code = code) (hpc : r.pc = 0)
    (hstops : Stops ex) (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) c.prog r.context r.state ex :=
  lift_sound_in hc hlaw hcode hpc hstops t (VisitOf.self t)

/-- `lift_sound_located` with the message law discharged by `ProgMessageLaw.of_all`: a checked
certificate alone lifts every stopping run from pc `0` to a located run of its program. -/
theorem lift_sound_located_checked {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {r : Frame.Running} {ex : Frame.Exit} (hcode : r.context.code = code) (hpc : r.pc = 0)
    (hstops : Stops ex) (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) c.prog r.context r.state ex :=
  lift_sound_located hc ProgMessageLaw.of_all hcode hpc hstops t

/-- **The lifting theorem.** A run of certified bytes from pc `0` that stops (finishes or
reverts) is a run of the certified program, on every fork: `lift_sound_located` with the
location forgotten. -/
theorem lift_sound {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {r : Frame.Running} (hlaw : ProgMessageLaw r.context.block.rules c.prog)
    {ex : Frame.Exit} (hcode : r.context.code = code) (hpc : r.pc = 0)
    (hstops : Stops ex) (t : Frame.Run r (.exit (.ok ex))) :
    SProg.Run c.prog r.context r.state ex :=
  (lift_sound_located hc hlaw hcode hpc hstops t).mono StepIn.run

/-- `lift_sound` for a certificate with no message node, on every fork, with no premise. -/
theorem lift_sound_noMessage {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    (hno : c.prog.all treeNoMessage = true)
    {r : Frame.Running} {ex : Frame.Exit} (hcode : r.context.code = code) (hpc : r.pc = 0)
    (hstops : Stops ex) (t : Frame.Run r (.exit (.ok ex))) :
    SProg.Run c.prog r.context r.state ex :=
  lift_sound hc (ProgMessageLaw.of_noMessage (progNoMessage_of_all hno)) hcode hpc hstops t

end Blanc.Lift
