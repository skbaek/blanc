import Blanc.Lift.Eval
import Blanc.Lift.EvalPlace
import Blanc.Lift.Quiet
import Blanc.Lift.Sound

/-!
# Running a lifted tree forward from its evaluation

`Cert.eval_forth`: if the entry tree of a checked certificate evaluates to an end that finishes or
reverts, the bytes do the same whenever the gas covers the bound and the call rule is live.

`Cert.check` does not ask that jumps go to `JUMPDEST`s, since a run that happened says so itself.
Running forward must know it: `Cert.jumpsBy ok q` walks the trees with the checker's frames and
asks `ok` of every jump target and every return address. `ok` is any test that implies Jaune's
`jumpable`; `destsOk` checks a sorted list of targets against the bytes in one pass, which keeps
the evaluation of a large certificate linear (`Cert.runs_of_dests`).
-/

namespace Blanc.Lift

open Jaune

/-! ## Jump targets -/

/-- Every jump of the tree, checked with the frame `a`, goes to a target that passes `ok`. The
frames are those of `checkNode`, and a side of a decided `JUMPI` that no run reaches is skipped. -/
def jumpsNode (ok : Nat → Bool) (es : List Entry) : List AVal → SFunc → Bool
  | a, .next n f =>
    match absNext n a with
    | some a' => (nextFrames n f a').all fun b => jumpsNode ok es b f
    | none => false
  | _, .last _ => true
  | a, .dest f => jumpsNode ok es a f
  | a, .branch f g =>
    match a with
    | .const t :: v :: a' =>
      (v.jumps? == some true || jumpsNode ok es a' f) &&
        (v.jumps? == some false || (ok t.toNat && jumpsNode ok es a' g))
    | _ => false
  | a, .branchTo f _ =>
    match a with
    | .const t :: v :: a' =>
      (v.jumps? == some false || ok t.toNat) && (v.jumps? == some true || jumpsNode ok es a' f)
    | _ => false
  | a, .jump _ =>
    match a with
    | .const t :: _ => ok t.toNat
    | _ => false
  | a, .callNext k f =>
    match a, es[k]? with
    | .const t :: a', some e =>
      ok t.toNat &&
        match e.frame.findIdx? (· == .ret) with
        | some i =>
          match a'[i]? with
          | some (.const r) =>
            ok r.toNat &&
              jumpsNode ok es (List.replicate e.rets .unk ++ a'.drop e.frame.length) f
          | _ => false
        | none => true
    | _, _ => false
  | _, .ret => true
  | a, .pcAt p f => jumpsNode ok es (.const p.toU256 :: a) f
  | _, .undefined => true

/-- Every jump of the certificate goes to a target that passes `ok`. -/
def Cert.jumpsBy (ok : Nat → Bool) (q : Cert) : Bool :=
  List.all q fun x => jumpsNode ok q.entries x.1.frame x.2

/-- The positions of a sorted list are all `JUMPDEST`s that start an instruction. The walk is at
position `p` with `skip` bytes of push data still to pass. -/
def destsFrom : List UInt8 → Nat → Nat → List Nat → Bool
  | _, _, _, [] => true
  | [], _, _, _ :: _ => false
  | _ :: bs, skip + 1, p, d :: ds => destsFrom bs skip (p + 1) (d :: ds)
  | b :: bs, 0, p, d :: ds =>
    if d == p then b == 0x5b && destsFrom bs (pushWidth b) (p + 1) ds
    else destsFrom bs (pushWidth b) (p + 1) (d :: ds)

/-- `ds` is a sorted list of jump destinations of `code`, checked in one pass. -/
def destsOk (code : ByteArray) (ds : List Nat) : Bool := destsFrom code.data.toList 0 0 ds

private theorem starts_eqs : ∃ g : List UInt8 → Nat → List Bool,
    (∀ code : ByteArray, opStarts code = g code.data.toList 0) ∧
    (∀ b bs n, g (b :: bs) (n + 1) = false :: g bs n) ∧
    ∀ b bs, g (b :: bs) 0 = true :: g bs (pushWidth b) :=
  ⟨_, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

private theorem destsFrom_sound {g : List UInt8 → Nat → List Bool}
    (skipped : ∀ b bs n, g (b :: bs) (n + 1) = false :: g bs n)
    (starts : ∀ b bs, g (b :: bs) 0 = true :: g bs (pushWidth b)) :
    ∀ (bs : List UInt8) (skip p : Nat) (ds : List Nat), destsFrom bs skip p ds = true →
      ∀ d ∈ ds, ∃ i, d = p + i ∧ bs[i]? = some 0x5b ∧ (g bs skip).getD i false = true := by
  intro bs
  induction bs with
  | nil =>
    intro skip p ds ok d hd
    cases ds with
    | nil => cases hd
    | cons => simp only [destsFrom, Bool.false_eq_true] at ok
  | cons b bs ih =>
    intro skip p ds ok d hd
    cases ds with
    | nil => cases hd
    | cons e ds =>
      cases skip with
      | succ skip =>
        obtain ⟨i, rfl, byte, start⟩ := ih skip (p + 1) (e :: ds) ok d hd
        refine ⟨i + 1, by omega, byte, ?_⟩
        rw [skipped]
        exact start
      | zero =>
        simp only [destsFrom] at ok
        have later : ∀ {ds : List Nat}, destsFrom bs (pushWidth b) (p + 1) ds = true → d ∈ ds →
            ∃ i, d = p + i ∧ (b :: bs)[i]? = some 0x5b ∧
              (g (b :: bs) 0).getD i false = true := by
          intro ds ok hd
          obtain ⟨i, rfl, byte, start⟩ := ih _ _ _ ok d hd
          refine ⟨i + 1, by omega, byte, ?_⟩
          rw [starts]
          exact start
        split at ok
        · rename_i here
          simp only [Bool.and_eq_true, beq_iff_eq] at ok here
          rcases List.mem_cons.mp hd with rfl | hd
          · refine ⟨0, here, congrArg some ok.1, ?_⟩
            rw [starts]
            rfl
          · exact later ok.2 hd
        · exact later ok hd

/-- The one-pass check is right about every position it lists. -/
theorem jumpable_of_destsOk {code : ByteArray} {ds : List Nat} (ok : destsOk code ds = true)
    {k : Nat} (mem : ds.contains k = true) : jumpable code k = true := by
  obtain ⟨g, whole, skipped, starts⟩ := starts_eqs
  obtain ⟨i, same, byte, start⟩ :=
    destsFrom_sound skipped starts _ _ _ _ ok k (List.contains_iff_mem.mp mem)
  rw [Nat.zero_add] at same
  subst same
  rw [Array.getElem?_toList] at byte
  obtain ⟨inside, value⟩ := Array.getElem?_eq_some_iff.mp byte
  rw [jumpable_eq_jumpdestOk]
  unfold jumpdestOk opStartAt
  rw [whole, dite_eq_left (show k < code.size from inside)]
  exact decide_eq_true ⟨value, start⟩

/-! ## Memory only grows -/

private theorem memGas_mono {a b : Core} (grows : a.memory.size ≤ b.memory.size) :
    a.memGas ≤ b.memGas := calculateMemoryGasCost_mono grows

theorem Core.callDone_grows (a : Core) (flag : U256) (out : Bytes) :
    a.memory.size ≤ (a.callDone flag out).memory.size := by
  unfold Core.callDone
  split
  · refine Nat.le_trans ?_ (memSize_write _ _ _)
    exact memorySizeAfterAccesses_ge _ _
  · exact Nat.le_refl _

variable {R : CallRule} {fs : List SFunc} {W : World} {ctx : CallContext}

/-- The memory of an evaluation costs no less at the end than at the start. -/
theorem SFunc.Eval.grows {a : Core} {f : SFunc} {e : End} {c : Nat} {H : List Act}
    (ev : SFunc.Eval R fs W ctx a f e c H) (goes : e ≠ .stuck) : a.memGas ≤ e.memGas := by
  induction ev with
  | next quiet _ ih | keccak _ quiet _ ih => exact Nat.le_trans (memGas_mono quiet.grows) (ih goes)
  | call _ _ _ _ ih => exact Nat.le_trans (memGas_mono (Core.callDone_grows _ _ _)) (ih goes)
  | refused | revertStuck | undefined | forget => exact absurd rfl goes
  | pcAt _ _ ih | dest _ ih | zero _ _ ih | succ _ _ _ ih | toZero _ _ ih | toSucc _ _ _ _ ih
  | jump _ _ _ ih | callHalt _ _ _ _ ih | weaken _ _ _ ih => exact ih goes
  | ret => exact Nat.le_refl _
  | callRet _ _ _ _ callee ih => exact Nat.le_trans (callee End.noConfusion) (ih goes)
  | stop fits => exact calculateMemoryGasCost_mono fits
  | return_ _ fits | revert _ fits =>
    exact calculateMemoryGasCost_mono (Nat.le_trans (memorySizeAfterAccess_ge _ _ _) fits)

/-! ## Steps -/

/-- The bytes from `r` do what the end says. `A`, `ρ`, `m` and `base` are the checker's frame, the
return address, the number of results and the stack below the frame; `paid` is what the memory has
cost before. -/
private def Forth (W : World) (ctx : CallContext) (ρ : U256) (m : Nat) (base : List U256)
    (A : List AVal) (r : Frame.Running) (paid c : Nat) (e : End) : Prop :=
  match e with
  | .returned b => .ret ∈ A ∧ ∃ t S', Nonempty (Frame.Run.Prefix r ⟨ρ.toNat, ctx, t⟩) ∧ b.At W t ∧
      r.state.machine.gasLeft + paid ≤ t.machine.gasLeft + b.memGas + c ∧
      t.machine.gasLeft ≤ r.state.machine.gasLeft ∧ b.stack = S' ++ base ∧ S'.length = m
  | .stuck => True
  | .finished out size => ∃ x, Nonempty (Frame.Run r (.exit (.ok x))) ∧
      (End.finished out size).Exits W x ∧
      r.state.machine.gasLeft + paid ≤ x.state.machine.gasLeft + calculateMemoryGasCost size + c
  | .reverted out size => ∃ x, Nonempty (Frame.Run r (.exit (.ok x))) ∧
      (End.reverted out size).Exits W x ∧
      r.state.machine.gasLeft + paid ≤ x.state.machine.gasLeft + calculateMemoryGasCost size + c

private theorem Forth.after {ρ : U256} {m : Nat} {base : List U256} {A A' : List AVal}
    {r r' : Frame.Running} {paid paid' c k : Nat} {e : End}
    (rest : Forth W ctx ρ m base A' r' paid' k e) (first : Nonempty (Frame.Run.Prefix r r'))
    (rets : ¬ e.Halts → AVal.ret ∈ A' → AVal.ret ∈ A)
    (gas : r.state.machine.gasLeft + paid ≤ r'.state.machine.gasLeft + paid' + c)
    (less : r'.state.machine.gasLeft ≤ r.state.machine.gasLeft) :
    Forth W ctx ρ m base A r paid (c + k) e := by
  obtain ⟨p⟩ := first
  cases e with
  | stuck => trivial
  | returned b =>
    obtain ⟨ret, t, S', ⟨q⟩, at_, gas', less', stack, len⟩ := rest
    exact ⟨rets id ret, t, S', ⟨Frame.Run.append p q⟩, at_, by omega, by omega, stack, len⟩
  | finished out size | reverted out size =>
    obtain ⟨x, ⟨q⟩, exits, gas'⟩ := rest
    exact ⟨x, ⟨Frame.Run.append p q⟩, exits, by omega⟩

/-- A step at one place is the step at every place, except for `PC`. -/
theorem NextOp.step_moves {n : NextOp} (free : nextPcFree n = true) (s : Frame.State)
    (pc pc' : Nat) :
    (∀ t, NextOp.step ⟨pc, ctx, s⟩ n = .next (pc + n.size) t →
      NextOp.step ⟨pc', ctx, s⟩ n = .next (pc' + n.size) t) ∧
    ∀ child pending, NextOp.step ⟨pc, ctx, s⟩ n = .spawn child pending (pc + n.size) →
      NextOp.step ⟨pc', ctx, s⟩ n = .spawn child pending (pc' + n.size) := by
  have halt : ∀ x, (∀ t, Step.ofHalt (pc + n.size) x = .next (pc + n.size) t →
        Step.ofHalt (pc' + n.size) x = .next (pc' + n.size) t) ∧
      ∀ child pending, Step.ofHalt (pc + n.size) x = .spawn child pending (pc + n.size) →
        Step.ofHalt (pc' + n.size) x = .spawn child pending (pc' + n.size) := by
    intro x
    cases x with
    | error => exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
    | ok => exact ⟨fun _ h => (by cases h; rfl), fun _ _ h => (by cases h)⟩
  cases n with
  | message x =>
    simp only [NextOp.step]
    cases MessageOp.step ctx s x with
    | done res => exact halt res
    | spawn child pending => exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h; rfl)⟩
  | plain op =>
    have same : PlainOp.step ⟨pc', ctx, s⟩ op = PlainOp.step ⟨pc, ctx, s⟩ op := by
      cases op <;> first | cases free; done | rfl
    simp only [NextOp.step, same]
    exact halt _
  | _ => exact halt _

theorem run_prefix {pc : Nat} {n : NextOp} {s t : Frame.State}
    (at_ : NextOp.At ctx.code pc n) (free : nextPcFree n = true) (run : NodeRun ctx s n t) :
    Nonempty (Frame.Run.Prefix ⟨pc, ctx, s⟩ ⟨pc + n.size, ctx, t⟩) := by
  have here := step_of_next (r := ⟨pc, ctx, s⟩) at_
  cases run with
  | next pc₀ h =>
    rw [(NextOp.step_moves free s pc₀ pc).1 _ h] at here
    exact ⟨.next here (.stop _)⟩
  | callDone pc₀ h entered resumed =>
    rw [(NextOp.step_moves free s pc₀ pc).2 _ _ h] at here
    exact ⟨.callDone here entered resumed (.stop _)⟩
  | callRan pc₀ h entered child resumed =>
    rw [(NextOp.step_moves free s pc₀ pc).2 _ _ h] at here
    exact ⟨.callRan here entered child.some resumed (.stop _)⟩

/-- The checker's frame after a step that happened. -/
private theorem forth_node {ok : Nat → Bool} {es : List Entry} {m pc : Nat} {A : List AVal}
    {n : NextOp} {f : SFunc} {ρ : U256} {S base : List U256} {s t : Frame.State}
    (check : checkNode ctx.code es m pc A (.next n f) = true)
    (jumps : jumpsNode ok es A (.next n f) = true) (stack : s.machine.stack = S ++ base)
    (frame : FrameMatches ρ A S) (run : NodeRun ctx s n t) :
    Nonempty (Frame.Run.Prefix ⟨pc, ctx, s⟩ ⟨pc + n.size, ctx, t⟩) ∧ ∃ A' S',
      (AVal.ret ∈ A' → AVal.ret ∈ A) ∧ checkNode ctx.code es m (pc + n.size) A' f = true ∧
      jumpsNode ok es A' f = true ∧ t.machine.stack = S' ++ base ∧ FrameMatches ρ A' S' := by
  simp only [checkNode, Bool.and_eq_true] at check
  simp only [jumpsNode] at jumps
  obtain ⟨⟨at_, free⟩, check⟩ := check
  cases next : absNext n A with
  | none => rw [next] at check; cases check
  | some A' =>
    rw [next] at check jumps
    obtain ⟨b, hb, rets, S', stack', frame'⟩ := nextFrames_sound
      (fun x _ => messageStackLaw_all _ x) next frame stack run f
    exact ⟨run_prefix (getOp_of_nextAt at_) free run, b, S', rets,
      List.all_eq_true.mp check b hb, List.all_eq_true.mp jumps b hb, stack', frame'⟩

/-- Where the two instructions of a call are. -/
private theorem call_places {code : ByteArray} {es : List Entry} {m pc : Nat} {A : List AVal}
    {f : SFunc}
    (check : checkNode code es m pc A (.next (.plain .gas) (.next (.message .staticcall) f)) = true) :
    nextAt code pc (.plain .gas) = true ∧ nextAt code (pc + 1) (.message .staticcall) = true := by
  simp only [checkNode, Bool.and_eq_true] at check
  obtain ⟨⟨here, _⟩, check⟩ := check
  cases next : absNext (.plain .gas) A with
  | none => rw [next] at check; cases check
  | some A' =>
    rw [next] at check
    obtain ⟨b, hb⟩ : ∃ b, b ∈ nextFrames (.plain .gas) (.next (.message .staticcall) f) A' :=
      ⟨A', List.mem_singleton.mpr rfl⟩
    have rest := List.all_eq_true.mp check b hb
    simp only [Bool.and_eq_true] at rest
    exact ⟨here, rest.1.1⟩

theorem return_forth {s : Frame.State} {off n : U256} {S : List U256}
    (stack : s.machine.stack = off :: n :: S)
    (gas : calculateMemoryGasCost (s.machine.memory.extend off.toNat n.toNat).size ≤
      s.machine.gasLeft + calculateMemoryGasCost s.machine.memory.size) :
    ∃ t, HaltOp.step ctx s .return_ =
        .ok (.finished (s.machine.memory.read off.toNat n.toNat).1 t) ∧
      HaltOp.step ctx s .revert =
        .ok (.reverted (s.machine.memory.read off.toNat n.toNat).1 t) ∧
      t.world = s.world ∧ s.machine.gasLeft + calculateMemoryGasCost s.machine.memory.size =
        t.machine.gasLeft + calculateMemoryGasCost
          (s.machine.memory.extend off.toNat n.toNat).size := by
  have more : calculateMemoryGasCost s.machine.memory.size ≤
      calculateMemoryGasCost (s.machine.memory.extend off.toNat n.toNat).size :=
    calculateMemoryGasCost_mono (memorySizeAfterAccess_ge _ _ _)
  have enough : calculateMemoryGasCost
      (memorySizeAfterAccesses s.machine.memory.size [(off.toNat, n.toNat)]) -
      calculateMemoryGasCost s.machine.memory.size ≤ s.machine.gasLeft :=
    Nat.sub_le_of_le_add gas
  refine ⟨{ s with machine := { s.machine with
      stack := S
      gasLeft := s.machine.gasLeft - (calculateMemoryGasCost
        (memorySizeAfterAccesses s.machine.memory.size [(off.toNat, n.toNat)]) -
        calculateMemoryGasCost s.machine.memory.size)
      memory := (s.machine.memory.read off.toNat n.toNat).2 } }, ?_, ?_, rfl, ?_⟩
  · simp only [HaltOp.step, Frame.Exit.catchHalt, Frame.State.popToNat,
      Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas,
      Machine.popToNat, Machine.pop, stack, Frame.State.withMachine, Machine.memoryExpansionCost,
      Machine.chargeGas, safeSub, enough, bind, Except.bind, pure, Except.pure,
      Machine.readMemory, ↓reduceIte]
  · simp only [HaltOp.step, Frame.Exit.catchHalt, Frame.State.popToNat,
      Frame.State.liftMachineValue, Frame.State.liftMachine, Frame.State.chargeGas,
      Machine.popToNat, Machine.pop, stack, Frame.State.withMachine, Machine.memoryExpansionCost,
      Machine.chargeGas, safeSub, enough, bind, Except.bind, pure, Except.pure,
      Machine.readMemory, ↓reduceIte]
  · have same : calculateMemoryGasCost
        (memorySizeAfterAccesses s.machine.memory.size [(off.toNat, n.toNat)]) =
        calculateMemoryGasCost (s.machine.memory.extend off.toNat n.toNat).size := rfl
    rw [same] at enough
    change _ = s.machine.gasLeft - (_ - _) + _
    rw [same]
    omega

/-- A core after its stack was replaced and gas burned. -/
private theorem Core.At.wordPost {a : Core} {s : Frame.State} (at_ : a.At W s) (S : List U256)
    (c : Nat) : Core.At W { a with stack := S } (Blanc.Lift.wordPost s S c) :=
  ⟨rfl, at_.memory, at_.returnData, at_.world⟩

private theorem cons_split {d : U256} {S T base : List U256} {v : AVal} {A : List AVal} {ρ : U256}
    (stack : d :: S = T ++ base) (frame : FrameMatches ρ (v :: A) T) :
    v.Matches ρ d ∧ ∃ T', S = T' ++ base ∧ FrameMatches ρ A T' := by
  cases frame with
  | cons first rest =>
    obtain ⟨rfl, same⟩ := List.cons.inj stack
    exact ⟨first, _, same, rest⟩

/-- One jump, or one other step that burns `g` and leaves the stack `T`. -/
private theorem Forth.burn {ρ : U256} {m : Nat} {base T : List U256} {A A' : List AVal}
    {pc pc' : Nat} {s : Frame.State} {paid k g : Nat} {e : End}
    (rest : Forth W ctx ρ m base A' ⟨pc', ctx, Blanc.Lift.wordPost s T g⟩ paid k e)
    (stepped : step ⟨pc, ctx, s⟩ = .ok (.next pc' (Blanc.Lift.wordPost s T g)))
    (enough : g ≤ s.machine.gasLeft) (rets : ¬ e.Halts → AVal.ret ∈ A' → AVal.ret ∈ A) :
    Forth W ctx ρ m base A ⟨pc, ctx, s⟩ paid (g + k) e := by
  refine rest.after ⟨.next stepped (.stop _)⟩ rets ?_ (Nat.sub_le _ _)
  change s.machine.gasLeft + paid ≤ (s.machine.gasLeft - g) + paid + g
  omega

/-- What the checker asks of the fall-through side of a `JUMPI` holds on the condition 0. -/
private theorem fall_succ {ρ : U256} {v : AVal} {P : Prop} (zero : v.Matches ρ 0)
    (h : v.jumps? = some true ∨ P) : P := by
  rcases h with h | h
  · cases v with
    | const w =>
      simp only [AVal.Matches] at zero
      simp only [AVal.jumps?, ← zero, bne_self_eq_false, Option.some.injEq, Bool.false_eq_true] at h
    | nonzero => exact absurd rfl zero
    | ret | unk => simp only [AVal.jumps?, reduceCtorEq] at h
  · exact h

/-! ## The recursion -/

private theorem forth_claim {ok : Nat → Bool} {q : Cert} (checked : Cert.Checked ctx.code q)
    (jumpsAll : ∀ (k : Nat) (e : Entry) (f : SFunc), q.entries[k]? = some e → q.prog[k]? = some f →
      jumpsNode ok q.entries e.frame f = true)
    (okJumps : ∀ k, ok k = true → jumpable ctx.code k = true) {V : Frame.Running → Prop}
    (placed : Place V) (live : R.LiveAt V W ctx) {B : Nat}
    (fits : ∀ {a out c H}, R.answers a out c H → B ≤ 2 ^ 256)
    {a : Core} {f : SFunc} {e : End} {c : Nat} {H : List Act}
    (ev : SFunc.Eval R q.prog W ctx a f e c H) :
    ∀ {pc m : Nat} {A : List AVal} {ρ : U256} {S base : List U256} {s : Frame.State},
      checkNode ctx.code q.entries m pc A f = true → jumpsNode ok q.entries A f = true →
      a.stack = S ++ base → FrameMatches ρ A S → (AVal.ret ∈ A → ok ρ.toNat = true) →
      a.At W s → s.machine.gasLeft < B → c + e.memGas ≤ s.machine.gasLeft + a.memGas →
      V ⟨pc, ctx, s⟩ →
      Forth W ctx ρ m base A ⟨pc, ctx, s⟩ a.memGas c e := by
  induction ev with
  | @next a b n f e c k H quiet rest ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows := rest.grows stuck
    obtain ⟨t, step, at', paid, less⟩ := quiet.forth s at_ (by omega)
    obtain ⟨first, A', S', rets', check', jumps', stack', frame'⟩ :=
      forth_node check jumps (at_.stack.trans stack) frame (.next pc (step pc))
    exact (ih check' jumps' (at'.stack.symm.trans stack') frame' (rets ∘ rets') at'
      (Nat.lt_of_le_of_lt less word) (by omega) (placed.goes first on)).after first (fun _ => rets') paid less
  | @keccak a b off size T f e c k H top quiet rest ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows := rest.grows stuck
    obtain ⟨t, step, at', paid, less⟩ := quiet.forth s at_ (by omega)
    obtain ⟨first, A', S', rets', check', jumps', stack', frame'⟩ :=
      forth_node check jumps (at_.stack.trans stack) frame (.next pc (step pc))
    exact (ih check' jumps' (at'.stack.symm.trans stack') frame' (rets ∘ rets') at'
      (Nat.lt_of_le_of_lt less word) (by omega) (placed.goes first on)).after first (fun _ => rets') paid less
  | @call a out f e c k H H' answer _ rest _ ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows := rest.grows stuck
    obtain ⟨here, there⟩ := call_places check
    obtain ⟨step, t, run, at', paid, less⟩ := live answer on (getOp_of_nextAt here)
      (getOp_of_nextAt there) at_ (Nat.lt_of_lt_of_le word (fits answer)) (by omega)
    obtain ⟨⟨p₁⟩, A₁, S₁, rets₁, check₁, jumps₁, stack₁, frame₁⟩ :=
      forth_node check jumps (at_.stack.trans stack) frame (.next pc step)
    obtain ⟨⟨p₂⟩, A₂, S₂, rets₂, check₂, jumps₂, stack₂, frame₂⟩ :=
      forth_node check₁ jumps₁ stack₁ frame₁ (.of_nextOpRun run)
    exact (ih check₂ jumps₂ (at'.stack.symm.trans stack₂) frame₂ (rets ∘ rets₁ ∘ rets₂) at'
      (Nat.lt_of_le_of_lt less word) (by omega)
      (placed.goes ⟨Frame.Run.append p₁ p₂⟩ on)).after ⟨Frame.Run.append p₁ p₂⟩
        (fun _ => rets₁ ∘ rets₂) paid less
  | refused | revertStuck | undefined | forget => intros; trivial
  | @pcAt a p f e k H room rest ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows : a.memGas ≤ e.memGas := rest.grows stuck
    simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨⟨here, rfl⟩, check⟩ := check
    have enough : 2 ≤ s.machine.gasLeft := by omega
    have stepped := Forward.step_context (r := ⟨p, ctx, s⟩) (op := .pc) (c := 2) rfl
      (getOp_of_nextAt here) enough (by rw [at_.stack]; exact room)
    have rets' : AVal.ret ∈ (.const p.toU256 :: A) → AVal.ret ∈ A := fun h => by
      simpa only [List.mem_cons, reduceCtorEq, false_or] using h
    refine Forth.burn (g := 2) (ih check jumps (S := p.toU256 :: S) (congrArg _ stack)
      (.cons rfl frame) (rets ∘ rets') (at_.stack ▸ at_.wordPost _ 2)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word) ?_ (placed.goes ⟨.next stepped (.stop _)⟩ on)) stepped enough (fun _ => rets')
    change k + e.memGas ≤ (s.machine.gasLeft - 2) + a.memGas
    omega
  | @dest a f e k H rest ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows : a.memGas ≤ e.memGas := rest.grows stuck
    simp only [checkNode, Bool.and_eq_true] at check
    have enough : 1 ≤ s.machine.gasLeft := by omega
    have stepped := Forward.step_jumpdest (r := ⟨pc, ctx, s⟩) (getOp_of_jumpAt check.1) enough
    refine Forth.burn (g := 1) (ih check.2 jumps stack frame rets
      (by have := at_.wordPost s.machine.stack 1; rw [at_.stack] at this ⊢; exact this)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word) ?_ (placed.goes ⟨.next stepped (.stop _)⟩ on)) stepped enough (fun _ => id)
    change k + e.memGas ≤ (s.machine.gasLeft - 1) + a.memGas
    omega
  | @zero a d T f g e k H top rest ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows : a.memGas ≤ e.memGas := rest.grows stuck
    have enough : 10 ≤ s.machine.gasLeft := by omega
    simp only [checkNode] at check
    split at check
    case h_2 => cases check
    rename_i t v A'
    simp only [jumpsNode, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at check jumps
    obtain ⟨⟨here, falls⟩, taken⟩ := check
    obtain ⟨rfl, S₁, stack₁, frame₁⟩ := cons_split (top.symm.trans stack) frame
    obtain ⟨cond, S₂, stack₂, frame₂⟩ := cons_split stack₁ frame₁
    have rets' : AVal.ret ∈ A' → AVal.ret ∈ (.const d :: v :: A') := fun h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have stepped := Forward.step_jumpi_fall (r := ⟨pc, ctx, s⟩) (getOp_of_jumpAt here)
      (at_.stack.trans top) enough
    refine Forth.burn (g := 10) (ih (fall_succ cond falls) (fall_succ cond jumps.1) stack₂ frame₂
      (rets ∘ rets') (at_.wordPost T 10) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word) ?_
      (placed.goes ⟨.next stepped (.stop _)⟩ on)) stepped enough (fun _ => rets')
    change k + e.memGas ≤ (s.machine.gasLeft - 10) + a.memGas
    omega
  | @succ a d w T f g e k H hw top rest ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows : a.memGas ≤ e.memGas := rest.grows stuck
    have enough : 10 ≤ s.machine.gasLeft := by omega
    simp only [checkNode] at check
    split at check
    case h_2 => cases check
    rename_i t v A'
    simp only [jumpsNode, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at check jumps
    obtain ⟨⟨here, falls⟩, taken⟩ := check
    obtain ⟨rfl, S₁, stack₁, frame₁⟩ := cons_split (top.symm.trans stack) frame
    obtain ⟨cond, S₂, stack₂, frame₂⟩ := cons_split stack₁ frame₁
    have rets' : AVal.ret ∈ A' → AVal.ret ∈ (.const d :: v :: A') := fun h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    obtain ⟨target, jumps⟩ := taken_succ cond hw jumps.2
    have stepped := Forward.step_jumpi_taken (r := ⟨pc, ctx, s⟩) (getOp_of_jumpAt here)
      (at_.stack.trans top) hw (okJumps _ target) enough
    refine Forth.burn (g := 10) (ih (taken_succ cond hw taken) jumps stack₂ frame₂
      (rets ∘ rets') (at_.wordPost T 10) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word) ?_
      (placed.goes ⟨.next stepped (.stop _)⟩ on)) stepped enough (fun _ => rets')
    change k + e.memGas ≤ (s.machine.gasLeft - 10) + a.memGas
    omega
  | @toZero a d T f i e k H top rest ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows : a.memGas ≤ e.memGas := rest.grows stuck
    have enough : 10 ≤ s.machine.gasLeft := by omega
    simp only [checkNode] at check
    split at check
    case h_2 => cases check
    rename_i t v A' entry known
    simp only [jumpsNode, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at check jumps
    obtain ⟨⟨here, taken⟩, falls⟩ := check
    obtain ⟨rfl, S₁, stack₁, frame₁⟩ := cons_split (top.symm.trans stack) frame
    obtain ⟨cond, S₂, stack₂, frame₂⟩ := cons_split stack₁ frame₁
    have rets' : AVal.ret ∈ A' → AVal.ret ∈ (.const d :: v :: A') := fun h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have stepped := Forward.step_jumpi_fall (r := ⟨pc, ctx, s⟩) (getOp_of_jumpAt here)
      (at_.stack.trans top) enough
    refine Forth.burn (g := 10) (ih (fall_succ cond falls) (fall_succ cond jumps.2) stack₂ frame₂
      (rets ∘ rets') (at_.wordPost T 10) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word) ?_
      (placed.goes ⟨.next stepped (.stop _)⟩ on)) stepped enough (fun _ => rets')
    change k + e.memGas ≤ (s.machine.gasLeft - 10) + a.memGas
    omega
  | @toSucc a d w T f g i e k H hw lookup top rest ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows : a.memGas ≤ e.memGas := rest.grows stuck
    have enough : 10 ≤ s.machine.gasLeft := by omega
    simp only [checkNode] at check
    split at check
    case h_2 => cases check
    rename_i t v A' entry known
    simp only [jumpsNode, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at check jumps
    obtain ⟨⟨here, taken⟩, falls⟩ := check
    obtain ⟨rfl, S₁, stack₁, frame₁⟩ := cons_split (top.symm.trans stack) frame
    obtain ⟨cond, S₂, stack₂, frame₂⟩ := cons_split stack₁ frame₁
    have rets' : AVal.ret ∈ A' → AVal.ret ∈ (.const d :: v :: A') := fun h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    obtain ⟨⟨place, results⟩, goes⟩ := taken_succ cond hw taken
    have stepped := Forward.step_jumpi_taken (r := ⟨pc, ctx, s⟩) (getOp_of_jumpAt here)
      (at_.stack.trans top) hw (okJumps _ (taken_succ cond hw jumps.1)) enough
    have check' := checked _ _ _ known lookup
    rw [results, place] at check'
    have rets'' := rets' ∘ ret_mem_of_gotoCompat goes
    refine Forth.burn (g := 10) (ih check' (jumpsAll _ _ _ known lookup) stack₂
      (frameMatches_gotoCompat goes frame₂) (rets ∘ rets'') (at_.wordPost T 10)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word) ?_ (placed.goes ⟨.next stepped (.stop _)⟩ on)) stepped enough (fun _ => rets'')
    change k + e.memGas ≤ (s.machine.gasLeft - 10) + a.memGas
    omega
  | @jump a d T f i e k H lookup top rest ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows : a.memGas ≤ e.memGas := rest.grows stuck
    have enough : 8 ≤ s.machine.gasLeft := by omega
    simp only [checkNode] at check
    split at check
    case h_2 => cases check
    rename_i t A' entry known
    simp only [jumpsNode, Bool.and_eq_true, beq_iff_eq] at check jumps
    obtain ⟨⟨⟨here, place⟩, results⟩, goes⟩ := check
    obtain ⟨rfl, S₁, stack₁, frame₁⟩ := cons_split (top.symm.trans stack) frame
    have stepped := Forward.step_jump (r := ⟨pc, ctx, s⟩) (getOp_of_jumpAt here)
      (at_.stack.trans top) (okJumps _ jumps) enough
    have check' := checked _ _ _ known lookup
    rw [results, place] at check'
    have rets' : AVal.ret ∈ entry.frame → AVal.ret ∈ (.const d :: A') := fun h =>
      List.mem_cons_of_mem _ (ret_mem_of_gotoCompat goes h)
    refine Forth.burn (g := 8) (ih check' (jumpsAll _ _ _ known lookup) stack₁
      (frameMatches_gotoCompat goes frame₁) (rets ∘ rets') (at_.wordPost T 8)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word) ?_ (placed.goes ⟨.next stepped (.stop _)⟩ on)) stepped enough (fun _ => rets')
    change k + e.memGas ≤ (s.machine.gasLeft - 8) + a.memGas
    omega
  | @ret a d T top =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    have enough : 8 ≤ s.machine.gasLeft := by
      change 8 + a.memGas ≤ _ at gas
      omega
    simp only [checkNode] at check
    split at check
    case h_2 => cases check
    rename_i A'
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    obtain ⟨rfl, S₁, stack₁, frame₁⟩ := cons_split (top.symm.trans stack) frame
    have stepped := Forward.step_jump (r := ⟨pc, ctx, s⟩) (getOp_of_jumpAt check.1)
      (at_.stack.trans top) (okJumps _ (rets List.mem_cons_self)) enough
    refine ⟨List.mem_cons_self, _, S₁, ⟨.next stepped (.stop _)⟩, at_.wordPost T 8, ?_,
      Nat.sub_le _ _, stack₁, frame₁.length.symm.trans check.2⟩
    change s.machine.gasLeft + a.memGas ≤ (s.machine.gasLeft - 8) + a.memGas + 8
    omega
  | @callHalt a d T i f g e k H lookup top halts rest ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows : a.memGas ≤ e.memGas := rest.grows stuck
    have enough : 8 ≤ s.machine.gasLeft := by omega
    simp only [checkNode] at check
    split at check
    case h_2 => cases check
    rename_i t A' f₀ entry known
    simp only [jumpsNode, known, Bool.and_eq_true, beq_iff_eq] at check jumps
    obtain ⟨⟨⟨here, place⟩, _⟩, callee⟩ := check
    obtain ⟨target, jumps⟩ := jumps
    obtain ⟨rfl, S₁, stack₁, frame₁⟩ := cons_split (top.symm.trans stack) frame
    have stepped := Forward.step_jump (r := ⟨pc, ctx, s⟩) (getOp_of_jumpAt here)
      (at_.stack.trans top) (okJumps _ target) enough
    have check' := checked _ _ _ known lookup
    rw [place] at check'
    have inner : ∃ ρ' sf sr, S₁ = sf ++ sr ∧ FrameMatches ρ' entry.frame sf ∧
        (AVal.ret ∈ entry.frame → ok ρ'.toNat = true) := by
      cases found : entry.frame.findIdx? (· == .ret) with
      | none =>
        rw [found] at callee
        obtain ⟨sf, sr, split, frame', -⟩ := frameMatches_callCompat callee frame₁
        exact ⟨_, sf, sr, split, frame', fun h => absurd h (ret_not_mem_of_findIdx_none found)⟩
      | some j =>
        rw [found] at callee jumps
        dsimp only at callee jumps
        split at callee
        case h_2 => cases callee
        rename_i back at_j
        simp only [at_j, Bool.and_eq_true] at callee jumps
        obtain ⟨sf, sr, split, frame', -⟩ := frameMatches_callCompat callee.1 frame₁
        exact ⟨_, sf, sr, split, frame', fun _ => jumps.1⟩
    obtain ⟨ρ', sf, sr, rfl, frame', rets'⟩ := inner
    have done := ih (m := entry.rets) (base := sr ++ base) check' (jumpsAll _ _ _ known lookup)
      (stack₁.trans (List.append_assoc _ _ _)) frame' rets' (at_.wordPost T 8)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word) (by
        change k + e.memGas ≤ (s.machine.gasLeft - 8) + a.memGas
        omega) (placed.goes ⟨.next stepped (.stop _)⟩ on)
    have done := Forth.burn (A := entry.frame) done stepped enough (fun _ => id)
    cases e with
    | returned => exact halts.elim
    | stuck => trivial
    | finished | reverted => exact done
  | @callRet a b d T i f g e c k H H' lookup top call rest callee ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    by_cases stuck : e = .stuck
    · subst stuck; trivial
    have grows₁ : a.memGas ≤ b.memGas := call.grows End.noConfusion
    have grows₂ := rest.grows stuck
    have enough : 8 ≤ s.machine.gasLeft := by omega
    simp only [checkNode] at check
    split at check
    case h_2 => cases check
    rename_i t A' f₀ entry known
    simp only [jumpsNode, known, Bool.and_eq_true, beq_iff_eq] at check jumps
    obtain ⟨⟨⟨here, place⟩, _⟩, inner⟩ := check
    obtain ⟨target, jumps⟩ := jumps
    obtain ⟨rfl, S₁, stack₁, frame₁⟩ := cons_split (top.symm.trans stack) frame
    have stepped := Forward.step_jump (r := ⟨pc, ctx, s⟩) (getOp_of_jumpAt here)
      (at_.stack.trans top) (okJumps _ target) enough
    have check' := checked _ _ _ known lookup
    rw [place] at check'
    have run := fun {ρ' : U256} {sf sr : List U256} (split : S₁ = sf ++ sr)
        (frame' : FrameMatches ρ' entry.frame sf)
        (rets' : AVal.ret ∈ entry.frame → ok ρ'.toNat = true) =>
      Forth.burn (A := entry.frame) (callee (m := entry.rets) (base := sr ++ base) check'
        (jumpsAll _ _ _ known lookup)
        (stack₁.trans ((congrArg (· ++ base) split).trans (List.append_assoc _ _ _))) frame' rets'
        (at_.wordPost T 8) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word) (by
          change c + b.memGas ≤ (s.machine.gasLeft - 8) + a.memGas
          omega) (placed.goes ⟨.next stepped (.stop _)⟩ on)) stepped enough (fun _ => id)
    cases found : entry.frame.findIdx? (· == .ret) with
    | none =>
      rw [found] at inner
      obtain ⟨sf, sr, split, frame', -⟩ := frameMatches_callCompat inner frame₁
      have absent := ret_not_mem_of_findIdx_none found
      exact absurd (run split frame' fun h => absurd h absent).1 absent
    | some j =>
      rw [found] at inner jumps
      dsimp only at inner jumps
      split at inner
      case h_2 => cases inner
      rename_i back at_j
      simp only [at_j, Bool.and_eq_true] at inner jumps
      obtain ⟨sf, sr, split, frame', beyond⟩ := frameMatches_callCompat inner.1 frame₁
      obtain ⟨-, t, S', first, at', paid, less, stack', len⟩ := run split frame' fun _ => jumps.1
      have frame'' : FrameMatches ρ (List.replicate entry.rets .unk ++ A'.drop entry.frame.length)
          (S' ++ sr) := by
        rw [← len]
        exact List.rel_append (frameMatches_unk_length S') beyond
      have rets' : AVal.ret ∈ List.replicate entry.rets .unk ++ A'.drop entry.frame.length →
          AVal.ret ∈ (.const d :: A') := by
        intro h
        rcases List.mem_append.mp h with h | h
        · simp only [List.mem_replicate, ne_eq, reduceCtorEq, and_false] at h
        · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop h)
      exact (ih inner.2 jumps.2 (stack'.trans (List.append_assoc _ _ _).symm) frame''
        (rets ∘ rets') at' (Nat.lt_of_le_of_lt less word) (by
          change s.machine.gasLeft + a.memGas ≤ t.machine.gasLeft + b.memGas + (8 + c) at paid
          omega) (placed.goes first on)).after first (fun _ => rets') paid less
  | @stop a size fits =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    have stepped := step_of_halt (r := ⟨pc, ctx, s⟩) (getOp_of_haltAt check)
    refine ⟨.finished [] s, ⟨.halt stepped⟩, ⟨rfl, at_.world⟩, ?_⟩
    have more : a.memGas ≤ calculateMemoryGasCost size := calculateMemoryGasCost_mono fits
    change s.machine.gasLeft + a.memGas ≤ s.machine.gasLeft + calculateMemoryGasCost size + 0
    omega
  | @return_ a off n T size top fits =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    have more := calculateMemoryGasCost_mono fits
    change 0 + calculateMemoryGasCost size ≤ s.machine.gasLeft + calculateMemoryGasCost _ at gas
    rw [← at_.memory] at more gas
    obtain ⟨t, returns, -, world, paid⟩ := return_forth (ctx := ctx) (at_.stack.trans top) (by omega)
    have stepped := step_of_halt (r := ⟨pc, ctx, s⟩) (getOp_of_haltAt check)
    rw [returns] at stepped
    refine ⟨_, ⟨.halt stepped⟩, ⟨by rw [at_.memory], world ▸ at_.world⟩, ?_⟩
    change s.machine.gasLeft + calculateMemoryGasCost a.memory.size ≤
      t.machine.gasLeft + calculateMemoryGasCost size + 0
    rw [← at_.memory]
    omega
  | @revert a off n T size top fits =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    have more := calculateMemoryGasCost_mono fits
    change 0 + calculateMemoryGasCost size ≤ s.machine.gasLeft + calculateMemoryGasCost _ at gas
    rw [← at_.memory] at more gas
    obtain ⟨t, -, reverts, -, paid⟩ := return_forth (ctx := ctx) (at_.stack.trans top) (by omega)
    have stepped := step_of_halt (r := ⟨pc, ctx, s⟩) (getOp_of_haltAt check)
    rw [reverts] at stepped
    refine ⟨_, ⟨.halt stepped⟩, congrArg (fun m : Memory => (m.read _ _).1) at_.memory, ?_⟩
    change s.machine.gasLeft + calculateMemoryGasCost a.memory.size ≤
      t.machine.gasLeft + calculateMemoryGasCost size + 0
    rw [← at_.memory]
    omega
  | @weaken a f e c k H H' _ more _ ih =>
    intro pc m A ρ S base s check jumps stack frame rets at_ word gas on
    have done := (ih check jumps stack frame rets at_ word (by omega) on).after
      (paid := a.memGas) (c := k - c) ⟨.stop _⟩ (fun _ => id) (Nat.le_add_right _ _) (Nat.le_refl _)
    rwa [Nat.sub_add_cancel more] at done

/-! ## The theorem -/

/-- **The code runs `q` forward**: it has the certificate `q`, and every jump of `q` goes to a
`JUMPDEST`. `Cert.runs_of_dests` proves it by evaluation. -/
def Cert.Runs (code : ByteArray) (q : Cert) : Prop :=
  Cert.check code q = true ∧
    ∃ ok : Nat → Bool, q.jumpsBy ok = true ∧ ∀ k, ok k = true → jumpable code k = true

/-- From a sorted list of targets that the bytes confirm in one pass. -/
theorem Cert.runs_of_dests {code : ByteArray} {q : Cert} {ds : List Nat}
    (check : Cert.check code q = true) (dests : destsOk code ds = true)
    (jumps : q.jumpsBy ds.contains = true) : Cert.Runs code q :=
  ⟨check, _, jumps, fun _ => jumpable_of_destsOk dests⟩

/-- `Cert.eval_forth` and `Cert.eval_forth_alone` together: the gas is below a bound that every call
can take. -/
private theorem forth_within {code : ByteArray} {q : Cert} (runs : Cert.Runs code q)
    (hcode : ctx.code = code) {V : Frame.Running → Prop} (place : Place V)
    (live : R.LiveAt V W ctx) {B : Nat} (fits : ∀ {a out c H}, R.answers a out c H → B ≤ 2 ^ 256)
    {a : Core} {f : SFunc} {e : End} {c : Nat} {H : List Act}
    (entry : q.prog[0]? = some f) (ev : SFunc.Eval R q.prog W ctx a f e c H) {s : Frame.State}
    (on : V ⟨0, ctx, s⟩) (at_ : a.At W s) (word : s.machine.gasLeft < B)
    (gas : c + e.memGas ≤ s.machine.gasLeft + a.memGas)
    (halts : (∃ out size, e = .finished out size) ∨ ∃ out size, e = .reverted out size) :
    ∃ x, Frame.run ⟨0, ctx, s⟩ = .ok x ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + c := by
  subst hcode
  obtain ⟨check, ok, jumps, okJumps⟩ := runs
  cases q with
  | nil => cases entry
  | cons first others =>
    obtain ⟨en, f'⟩ := first
    cases Option.some.inj entry
    have checked := Cert.checked_of_check check
    have jumpsAll : ∀ (k : Nat) (e : Entry) (g : SFunc),
        (Cert.entries ((en, f') :: others))[k]? = some e →
        (Cert.prog ((en, f') :: others))[k]? = some g →
        jumpsNode ok (Cert.entries ((en, f') :: others)) e.frame g = true :=
      fun k e g he hg => List.all_eq_true.mp jumps _ (cert_pair_mem _ k e g he hg)
    have start : en.pc = 0 ∧ en.frame = [] := by
      simp only [Cert.check, Bool.and_eq_true, beq_iff_eq] at check
      exact check.1
    have check₀ := checked 0 en f' rfl rfl
    have jumps₀ := jumpsAll 0 en f' rfl rfl
    rw [start.1, start.2] at check₀
    rw [start.2] at jumps₀
    have done := forth_claim checked jumpsAll okJumps place live fits ev (ρ := 0) (S := []) check₀ jumps₀ rfl
      .nil (fun h => (List.not_mem_nil h).elim) at_ word gas on
    rcases halts with ⟨out, size, rfl⟩ | ⟨out, size, rfl⟩
    all_goals
      obtain ⟨x, ran, exits, left⟩ := done
      exact ⟨x, (Frame.run_iff _ _).mp ran, exits, left⟩

/-- **Running a certified program forward from its evaluation.** The gas is below `2 ^ 256`, as in
every real frame, because `GAS` pushes a word. The exit has at least the gas the bound leaves. The
calls need to answer only where `V` holds: take `Place.anywhere`, `trivial` and `live.at` if they
answer everywhere, and `Place.visited T` for what is known of the calls of one run. -/
theorem Cert.eval_forth {code : ByteArray} {q : Cert} (runs : Cert.Runs code q)
    (hcode : ctx.code = code) {V : Frame.Running → Prop} (place : Place V)
    (live : R.LiveAt V W ctx) {a : Core} {f : SFunc} {e : End} {c : Nat} {H : List Act}
    (entry : q.prog[0]? = some f) (ev : SFunc.Eval R q.prog W ctx a f e c H) {s : Frame.State}
    (on : V ⟨0, ctx, s⟩) (at_ : a.At W s) (word : s.machine.gasLeft < 2 ^ 256)
    (gas : c + e.memGas ≤ s.machine.gasLeft + a.memGas)
    (halts : (∃ out size, e = .finished out size) ∨ ∃ out size, e = .reverted out size) :
    ∃ x, Frame.run ⟨0, ctx, s⟩ = .ok x ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + c := by
  exact forth_within runs hcode place live (fun _ => Nat.le_refl _) entry ev on at_ word gas halts

/-- `Cert.eval_forth` where the program makes no call. It takes any gas. -/
theorem Cert.eval_forth_alone {code : ByteArray} {q : Cert} (runs : Cert.Runs code q)
    (hcode : ctx.code = code) {a : Core} {f : SFunc} {e : End} {c : Nat} {H : List Act}
    (entry : q.prog[0]? = some f) (ev : SFunc.Eval .none q.prog W ctx a f e c H) {s : Frame.State}
    (at_ : a.At W s) (gas : c + e.memGas ≤ s.machine.gasLeft + a.memGas)
    (halts : (∃ out size, e = .finished out size) ∨ ∃ out size, e = .reverted out size) :
    ∃ x, Frame.run ⟨0, ctx, s⟩ = .ok x ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + c :=
  forth_within (R := .none) runs hcode Place.anywhere (fun no => False.elim no) False.elim entry ev
    trivial at_ (Nat.lt_succ_self _) gas halts

end Blanc.Lift
