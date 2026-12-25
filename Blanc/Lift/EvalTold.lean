import Blanc.Lift.EvalCallsForth
import Blanc.Lift.NodeKinds

/-!
# Evaluations that tell everything a run did

`Cert.eval_back` finds every act that an evaluation lists in the run. The converse needs an
evaluation that leaves nothing out, and `SFunc.Eval` may: `weaken` drops acts and `forget` drops an
end. `SFunc.EvalAll` is the same relation without the two, but for a rule that raises the gas bound.
Its instructions must neither hash nor call outside the rules for that.

`Cert.eval_told`: in a frame of `T` that finished, every item of its activity is told by the acts of
such an evaluation (`Act.Tells`): each `KECCAK256` hashed bytes that are listed, and each call has a
listed target and input. This holds at any depth: a call rule must say the same of the code it calls
(`CallRule.ToldIn`), which a rule for a callee of unknown code cannot.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry

/-- The acts of `H` tell this item: it is a `KECCAK256` of listed bytes or another instruction, or a
call to a listed target, as that target, with the listed input. -/
def Act.Tells (H : List Act) : Item → Prop
  | .step before => before.getOp = some (.next (.plain .keccak256)) → ∃ off size S,
      before.state.machine.stack = off :: size :: S ∧
      .hash (before.state.machine.memory.read off.toNat size.toNat).1 ∈ H
  | .call made _ _ => ∃ target input, .call target input ∈ H ∧
      made.message.codeAddress = some target ∧ made.message.context.recipient = target ∧
      made.message.context.calldata = input

theorem Act.Tells.mono {H H' : List Act} (sub : H ⊆ H') : ∀ {i : Item}, Tells H i → Tells H' i
  | .step _, told => fun op => let ⟨off, size, S, stack, h⟩ := told op; ⟨off, size, S, stack, sub h⟩
  | .call .., ⟨target, input, h, rest⟩ => ⟨target, input, sub h, rest⟩

/-! ## The relation -/

/-- An instruction that neither hashes nor opens a frame. -/
def NextOp.silent : NextOp → Bool
  | .message _ | .plain .keccak256 => false
  | _ => true

/-- `SFunc.Eval`, telling everything. -/
inductive SFunc.EvalAll (R : CallRule) (fs : List SFunc) (W : World) (ctx : CallContext) :
    Core → SFunc → End → Nat → List Act → Prop
  | next {a b : Core} {n : NextOp} {f : SFunc} {e : End} {c k : Nat} {H : List Act} :
      NextOp.silent n = true → Quiet W ctx a n c b → SFunc.EvalAll R fs W ctx b f e k H →
      SFunc.EvalAll R fs W ctx a (.next n f) e (c + k) H
  | keccak {a b : Core} {off size : U256} {S : List U256} {f : SFunc} {e : End} {c k : Nat}
      {H : List Act} :
      a.stack = off :: size :: S → Quiet W ctx a (.plain .keccak256) c b →
      SFunc.EvalAll R fs W ctx b f e k H →
      SFunc.EvalAll R fs W ctx a (.next (.plain .keccak256) f) e (c + k)
        (.hash (a.memory.read off.toNat size.toNat).1 :: H)
  | call {a : Core} {out : Bytes} {f : SFunc} {e : End} {c k : Nat} {H H' : List Act} :
      R.answers a out c H →
      (∀ out', SFunc.Eval R fs W ctx (a.callDone 0 out') f .stuck 0 []) →
      SFunc.EvalAll R fs W ctx (a.callDone 1 out) f e k H' →
      SFunc.EvalAll R fs W ctx a (.next (.plain .gas) (.next (.message .staticcall) f)) e (c + k)
        (H ++ H')
  | pcAt {a : Core} {p : Nat} {f : SFunc} {e : End} {k : Nat} {H : List Act} :
      a.stack.length < 1024 →
      SFunc.EvalAll R fs W ctx { a with stack := p.toU256 :: a.stack } f e k H →
      SFunc.EvalAll R fs W ctx a (.pcAt p f) e (2 + k) H
  | dest {a : Core} {f : SFunc} {e : End} {k : Nat} {H : List Act} :
      SFunc.EvalAll R fs W ctx a f e k H → SFunc.EvalAll R fs W ctx a (.dest f) e (1 + k) H
  | zero {a : Core} {d : U256} {S : List U256} {f g : SFunc} {e : End} {k : Nat} {H : List Act} :
      a.stack = d :: 0 :: S → SFunc.EvalAll R fs W ctx { a with stack := S } f e k H →
      SFunc.EvalAll R fs W ctx a (.branch f g) e (10 + k) H
  | succ {a : Core} {d w : U256} {S : List U256} {f g : SFunc} {e : End} {k : Nat}
      {H : List Act} :
      w ≠ 0 → a.stack = d :: w :: S → SFunc.EvalAll R fs W ctx { a with stack := S } g e k H →
      SFunc.EvalAll R fs W ctx a (.branch f g) e (10 + k) H
  | toZero {a : Core} {d : U256} {S : List U256} {f : SFunc} {i : Nat} {e : End} {k : Nat}
      {H : List Act} :
      a.stack = d :: 0 :: S → SFunc.EvalAll R fs W ctx { a with stack := S } f e k H →
      SFunc.EvalAll R fs W ctx a (.branchTo f i) e (10 + k) H
  | toSucc {a : Core} {d w : U256} {S : List U256} {f g : SFunc} {i : Nat} {e : End} {k : Nat}
      {H : List Act} :
      w ≠ 0 → fs[i]? = some g → a.stack = d :: w :: S →
      SFunc.EvalAll R fs W ctx { a with stack := S } g e k H →
      SFunc.EvalAll R fs W ctx a (.branchTo f i) e (10 + k) H
  | jump {a : Core} {d : U256} {S : List U256} {f : SFunc} {i : Nat} {e : End} {k : Nat}
      {H : List Act} :
      fs[i]? = some f → a.stack = d :: S → SFunc.EvalAll R fs W ctx { a with stack := S } f e k H →
      SFunc.EvalAll R fs W ctx a (.jump i) e (8 + k) H
  | ret {a : Core} {d : U256} {S : List U256} :
      a.stack = d :: S → SFunc.EvalAll R fs W ctx a .ret (.returned { a with stack := S }) 8 []
  | callRet {a b : Core} {d : U256} {S : List U256} {i : Nat} {f g : SFunc} {e : End} {c k : Nat}
      {H H' : List Act} :
      fs[i]? = some g → a.stack = d :: S →
      SFunc.EvalAll R fs W ctx { a with stack := S } g (.returned b) c H →
      SFunc.EvalAll R fs W ctx b f e k H' →
      SFunc.EvalAll R fs W ctx a (.callNext i f) e (8 + c + k) (H ++ H')
  | callHalt {a : Core} {d : U256} {S : List U256} {i : Nat} {f g : SFunc} {e : End} {k : Nat}
      {H : List Act} :
      fs[i]? = some g → a.stack = d :: S → e.Halts →
      SFunc.EvalAll R fs W ctx { a with stack := S } g e k H →
      SFunc.EvalAll R fs W ctx a (.callNext i f) e (8 + k) H
  | stop {a : Core} {size : Nat} :
      a.memory.size ≤ size → SFunc.EvalAll R fs W ctx a (.last .stop) (.finished [] size) 0 []
  | return_ {a : Core} {off n : U256} {S : List U256} {size : Nat} :
      a.stack = off :: n :: S → (a.memory.extend off.toNat n.toNat).size ≤ size →
      SFunc.EvalAll R fs W ctx a (.last .return_)
        (.finished (a.memory.read off.toNat n.toNat).1 size) 0 []
  /-- The bound may be raised. -/
  | raise {a : Core} {f : SFunc} {e : End} {c k : Nat} {H : List Act} :
      SFunc.EvalAll R fs W ctx a f e c H → c ≤ k → SFunc.EvalAll R fs W ctx a f e k H

variable {R : CallRule} {W : World} {ctx : CallContext}

theorem SFunc.EvalAll.toEval {fs : List SFunc} {a : Core} {f : SFunc} {e : End} {c : Nat}
    {H : List Act} (ev : SFunc.EvalAll R fs W ctx a f e c H) : SFunc.Eval R fs W ctx a f e c H := by
  induction ev with
  | next _ quiet _ ih => exact .next quiet ih
  | keccak stack quiet _ ih => exact .keccak stack quiet ih
  | call answer failed _ ih => exact .call answer failed ih
  | pcAt room _ ih => exact .pcAt room ih
  | dest _ ih => exact .dest ih
  | zero stack _ ih => exact .zero stack ih
  | succ hw stack _ ih => exact .succ hw stack ih
  | toZero stack _ ih => exact .toZero stack ih
  | toSucc hw lookup stack _ ih => exact .toSucc hw lookup stack ih
  | jump lookup stack _ ih => exact .jump lookup stack ih
  | ret stack => exact .ret stack
  | callRet lookup stack _ _ callee ih => exact .callRet lookup stack callee ih
  | callHalt lookup stack halts _ ih => exact .callHalt lookup stack halts ih
  | stop fits => exact .stop fits
  | return_ stack fits => exact .return_ stack fits
  | raise _ more ih => exact .weaken ih more (List.Subset.refl _)

/-! ## The items of a node -/

private abbrev items (nd : Frame.Run.Node) : List Item := everywhere (tried nd.run)

/-- The items from a node on: its step, what it called, and the items from the next node on. -/
private theorem items_of_node {T nd nx : Frame.Run.Node} (visit : VisitOf T nd)
    (next : nd.parentNext = some nx) {i : Item} (listed : i ∈ items nd) :
    i = .step nd.start ∨ i ∈ items nx ∨ ∃ f p pc, step nd.start = .ok (.spawn f p pc) ∧
      ((∃ made inside after, i = .call made inside after ∧ made.message = f.message) ∨
        ∃ n, VisitOf T n ∧ enter f = .run n.start ∧ i ∈ items n) := by
  rcases nd with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases next
  | next stepped rest =>
    cases next
    rw [items, tried, everywhere] at listed
    exact (List.mem_cons.mp listed).imp id .inl
  | callDone stepped entered resumed rest =>
    cases next
    rw [items, tried, everywhere, everywhere, everywhere, List.nil_append] at listed
    rcases List.mem_cons.mp listed with first | listed
    · exact .inl first
    rcases List.mem_cons.mp listed with rfl | listed
    · exact .inr (.inr ⟨_, _, _, stepped, .inl ⟨_, _, _, rfl, rfl⟩⟩)
    · exact .inr (.inl listed)
  | @callRan _ f p pc cr raw _ _ stepped entered child resumed rest =>
    cases next
    rw [items, tried, everywhere, everywhere] at listed
    rcases List.mem_cons.mp listed with first | listed
    · exact .inl first
    rcases List.mem_cons.mp listed with rfl | listed
    · exact .inr (.inr ⟨_, _, _, stepped, .inl ⟨_, _, _, rfl, rfl⟩⟩)
    rcases List.mem_append.mp listed with inner | listed
    · refine .inr (.inr ⟨_, _, _, stepped, .inr ⟨⟨cr, raw, child⟩, ?_, entered, inner⟩⟩)
      obtain ⟨n, seen, start⟩ :=
        (Place.visited T).enters ⟨_, visit, rfl⟩ stepped entered
      subst start
      rw [node_eq n child] at seen
      exact seen
    · exact .inr (.inl listed)

/-- A node whose instruction is no message and no hash tells nothing. -/
private theorem items_silent {T nd nx : Frame.Run.Node} {H : List Act} (visit : VisitOf T nd)
    (next : nd.parentNext = some nx)
    (message : ∀ x, nd.start.context.code.getOp nd.start.pc ≠ some (.next (.message x)))
    (hash : nd.start.context.code.getOp nd.start.pc ≠ some (.next (.plain .keccak256)))
    {i : Item} (listed : i ∈ items nd) : Act.Tells H i ∨ i ∈ items nx := by
  rcases items_of_node visit next listed with rfl | rest | ⟨f, p, pc, stepped, _⟩
  · exact .inl fun op => (hash op).elim
  · exact .inr rest
  · obtain ⟨x, op⟩ := step_spawn_getOp stepped
    exact (message x op).elim

private theorem items_jump {T nd nx : Frame.Run.Node} {H : List Act} {j : JumpOp}
    (visit : VisitOf T nd) (next : nd.parentNext = some nx)
    (op : nd.start.context.code.getOp nd.start.pc = some (.jump j)) {i : Item}
    (listed : i ∈ items nd) : Act.Tells H i ∨ i ∈ items nx :=
  items_silent visit next (fun x h => by rw [op] at h; cases h) (fun h => by rw [op] at h; cases h)
    listed

private theorem items_last {nd : Frame.Run.Node} {H : List Act} {l : HaltOp}
    (last : nd.parentNext = none)
    (op : nd.start.context.code.getOp nd.start.pc = some (.halt l)) {i : Item}
    (listed : i ∈ items nd) : Act.Tells H i := by
  rcases nd with ⟨r, out, run⟩
  cases run with
  | next | callDone | callRan => cases last
  | callDoneEnd stepped | callRanEnd stepped =>
    obtain ⟨x, message⟩ := step_spawn_getOp stepped
    cases op.symm.trans message
  | halt =>
    rw [items, tried, everywhere, everywhere] at listed
    cases List.mem_singleton.mp listed
    exact fun hash => by cases op.symm.trans hash

/-! ## Calls -/

/-- **A call rule that tells everything**: the acts it lists tell the call that a site made, and all
that the callee did. -/
def CallRule.ToldIn (R : CallRule) (T : Frame.Run.Node) (W : World) (ctx : CallContext) : Prop :=
  ∀ {a out c H}, R.answers a out c H → ∀ {s s' t f p}, a.At W s →
    SiteIn T ctx s (.plain .gas) s' → SiteIn T ctx s' (.message .staticcall) t →
    (a.callDone 1 out).At W t → MessageOp.step ctx s' .staticcall = .spawn f p →
    (∃ target input, .call target input ∈ H ∧ f.message.codeAddress = some target ∧
      f.message.context.recipient = target ∧ f.message.context.calldata = input) ∧
    ∀ n, VisitOf T n → enter f = .run n.start → ∀ i ∈ everywhere (tried n.run), Act.Tells H i

/-- The call that a site with a reply made. -/
private theorem replied_at {T : Frame.Run.Node} {a : Core} {target : Address} {input out : Bytes}
    {s s' t : Frame.State} {f : Frame} {p : Pending} (asks : a.Asks target input)
    (rules : ctx.block.rules.stateGas = .none)
    (direct : getDelegatedCodeAddress (W.state.get target).code = .none) (at_ : a.At W s)
    (gas : SiteIn T ctx s (.plain .gas) s') (call : SiteIn T ctx s' (.message .staticcall) t)
    (done : (a.callDone 1 out).At W t) (spawn : MessageOp.step ctx s' .staticcall = .spawn f p) :
    ∃ out', Replied T W ctx target input out' f := by
  rcases staticcall_back asks rules direct at_ gas call with ⟨out', failed⟩ | ⟨out', f', _, replied, p', spawn'⟩
  · obtain ⟨callee, ii, size, oi, os, rest, stack, _⟩ := asks
    have same := done.stack.symm.trans failed.stack
    unfold Core.callDone at same
    rw [stack] at same
    exact absurd (List.cons.inj same).1 (by decide)
  · cases spawn.symm.trans spawn'
    exact ⟨out', replied⟩

private theorem Replied.message {T : Frame.Run.Node} {target : Address} {input out : Bytes}
    {f : Frame} (replied : Replied T W ctx target input out f) :
    f.message.codeAddress = some target ∧ f.message.context.recipient = target ∧
      f.message.context.calldata = input :=
  ⟨replied.codeAddress, by rw [replied.context]; rfl, by rw [replied.context]; rfl⟩

/-- A rule that lists just the calls it makes to precompiles tells everything. -/
theorem CallRule.told_of_precompile {T : Frame.Run.Node} (rules : ctx.block.rules.stateGas = .none)
    (asks : ∀ {a out c H}, R.answers a out c H → ∃ target input, a.Asks target input ∧
      .call target input ∈ H ∧ ctx.block.rules.isPrecompile target ∧
      getDelegatedCodeAddress (W.state.get target).code = .none) : R.ToldIn T W ctx := by
  intro a out c H answer s s' t f p at_ gas call done spawn
  obtain ⟨target, input, asks, listed, native, direct⟩ := asks answer
  obtain ⟨_, replied⟩ := replied_at asks rules direct at_ gas call done spawn
  refine ⟨⟨target, input, listed, replied.message⟩, fun n _ entered => ?_⟩
  have dispatch : (!f.message.disablePrecompiles &&
      f.message.context.block.rules.isPrecompile target) = true := by
    rw [replied.enabled, replied.context, Bool.not_false, Bool.true_and, decide_eq_true_eq]
    exact native
  have value : f.message.context.value = 0 := by
    rw [replied.context]
    rfl
  rw [enter_precompile replied.kind value replied.codeAddress dispatch] at entered
  cases entered

theorem CallRule.sha256_told {T : Frame.Run.Node} (rules : ctx.block.rules.stateGas = .none)
    (native : ctx.block.rules.isPrecompile 2)
    (direct : getDelegatedCodeAddress (W.state.get 2).code = .none) :
    CallRule.sha256.ToldIn T W ctx := CallRule.told_of_precompile rules <| by
  rintro a out c H ⟨input, asks, _, _, rfl⟩
  exact ⟨2, input, asks, List.mem_cons_self, native, direct⟩

theorem CallRule.modexp_told {T : Frame.Run.Node} {prices : ForkRules}
    (rules : ctx.block.rules.stateGas = .none) (native : ctx.block.rules.isPrecompile 5)
    (direct : getDelegatedCodeAddress (W.state.get 5).code = .none) :
    (CallRule.modexp prices).ToldIn T W ctx := CallRule.told_of_precompile rules <| by
  rintro a out c H ⟨b, e, m, asks, _, _, rfl⟩
  exact ⟨5, _, asks, List.mem_cons_self, native, direct⟩

theorem CallRule.pointEvaluation_told {T : Frame.Run.Node}
    (rules : ctx.block.rules.stateGas = .none) (native : ctx.block.rules.isPrecompile 10)
    (direct : getDelegatedCodeAddress (W.state.get 10).code = .none) :
    CallRule.pointEvaluation.ToldIn T W ctx := CallRule.told_of_precompile rules <| by
  rintro a out c H ⟨input, asks, _, _, _, rfl⟩
  exact ⟨10, input, asks, List.mem_cons_self, native, direct⟩

theorem CallRule.none_told {T : Frame.Run.Node} : CallRule.none.ToldIn T W ctx := fun h => h.elim

theorem CallRule.ToldIn.or {R R' : CallRule} {T : Frame.Run.Node} (left : R.ToldIn T W ctx)
    (right : R'.ToldIn T W ctx) : (R.or R').ToldIn T W ctx := by
  rintro a out c H (h | h)
  exacts [left h, right h]

/-- `E` tells everything that the frames of `T` in the context `cctx` do, if they start from an empty
machine in a world that keeps `W` and finish. For a lifted program this is `Cert.calleeTold`. -/
def CalleeTold (E : CallContext → End → Nat → List Act → Prop) (T : Frame.Run.Node) (W : World)
    (cctx : CallContext) : Prop :=
  ∀ {e : End} {c : Nat} {H : List Act}, E cctx e c H →
    ∀ {r : Frame.Running} {out : Bytes} {t : Frame.State}
      (run : Frame.Run r (.exit (.ok (.finished out t)))), r.context = cctx → r.pc = 0 →
      Core.At W ⟨[], .empty, []⟩ r.state → VisitOf T ⟨r, _, run⟩ →
      ∀ i ∈ everywhere (tried run), Act.Tells H i

theorem CallRule.contract_told {T : Frame.Run.Node} {target : Address}
    {E : CallContext → End → Nat → List Act → Prop} (rules : ctx.block.rules.stateGas = .none)
    (code : ¬ ctx.block.rules.isPrecompile target)
    (direct : getDelegatedCodeAddress (W.state.get target).code = .none)
    (told : ∀ input, CalleeTold E T W (staticContext W ctx target input)) :
    (CallRule.contract W ctx target E).ToldIn T W ctx := by
  rintro a out c H ⟨input, size, k, K, asks, ev, rfl, rfl⟩ s s' t f p at_ gas call done spawn
  obtain ⟨out', replied⟩ := replied_at asks rules direct at_ gas call done spawn
  refine ⟨⟨target, input, List.mem_cons_self, replied.message⟩, fun n _ entered i listed => ?_⟩
  obtain ⟨r, t', run, entered', context, pc, start, visit⟩ := replied.finished code
  cases entered.symm.trans entered'
  rw [node_eq n run] at listed
  exact (told input ev run context pc start visit i listed).mono (List.subset_cons_self _ _)

/-! ## The theorem -/

private theorem told_of_spine {q : Cert} {T : Frame.Run.Node} (sound : R.SoundIn (SiteIn T) (Act.In T) W ctx)
    (told : R.ToldIn T W ctx) {a : Core} {f : SFunc} {e : End} {c : Nat} {H : List Act}
    (ev : SFunc.EvalAll R q.prog W ctx a f e c H) :
    ∀ {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ex : Frame.Exit},
      nd.start.context = ctx → VisitOf T nd → (endN = none → nd.exit = .ok ex) →
      (endOf ex endN).Goes → a.At W nd.start.state → SFunc.RunSpine q nd f endN →
      ∀ i ∈ items nd, Act.Tells H i ∨ ∃ nx, endN = some nx ∧ i ∈ items nx := by
  -- The node after `nd`, in the same frame.
  have on : ∀ {nd nx : Frame.Run.Node} {endN : Option Frame.Run.Node} {ex : Frame.Exit},
      nd.parentNext = some nx → nd.start.context = ctx → (endN = none → nd.exit = .ok ex) →
      nx.start.context = ctx ∧ (endN = none → nx.exit = .ok ex) := fun next context exit =>
    ⟨(parentNext_context next).1.trans context, fun h => (parentNext_context next).2.trans (exit h)⟩
  induction ev with
  | @next a b n f e c k H silent quiet _ ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | next op run next _ rest =>
      obtain ⟨context', exit'⟩ := on next context exit
      rcases items_silent visit next (fun x h => by
          cases Option.some.inj (op.symm.trans h); cases silent) (fun h => by
          cases Option.some.inj (op.symm.trans h); cases silent) listed with here | later
      · exact .inl here
      · exact ih context' (visit.next next) exit' goes (quiet.back _ _ at_ (context ▸ run)) rest i later
  | @keccak a b off size S f e c k H stack quiet _ ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | next op run next _ rest =>
      obtain ⟨context', exit'⟩ := on next context exit
      rcases items_of_node visit next listed with rfl | later | ⟨_, _, _, stepped, _⟩
      · refine .inl fun _ => ⟨off, size, S, at_.stack.trans stack, ?_⟩
        rw [at_.memory]
        exact List.mem_cons_self
      · exact (ih context' (visit.next next) exit' goes (quiet.back _ _ at_ (context ▸ run)) rest i
          later).imp (·.mono (List.subset_cons_self _ _)) id
      · obtain ⟨x, op'⟩ := step_spawn_getOp stepped
        cases Option.some.inj (op.symm.trans op')
  | @call a out f e c k H H' answer failed _ ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | next op run next _ rest =>
    cases rest with
    | next op' run' next' _ rest =>
      rename_i nx _ nx' _
      obtain ⟨context', exit'⟩ := on next context exit
      obtain ⟨context'', exit''⟩ := on next' context' exit'
      have visit' := visit.next next
      have visit'' := visit'.next next'
      have gas : SiteIn T ctx nd.start.state (.plain .gas) nx.start.state :=
        ⟨context ▸ run, nd, nx, visit, context, rfl, context ▸ op, next, rfl⟩
      have call : SiteIn T ctx nx.start.state (.message .staticcall) nx'.start.state :=
        ⟨context' ▸ run', nx, nx', visit', context', rfl, context' ▸ op', next', rfl⟩
      rcases sound.answers answer at_ gas call with ⟨done, _⟩ | ⟨out', flag0⟩
      · rcases items_silent visit next (fun x h => by cases Option.some.inj (op.symm.trans h))
          (fun h => by cases Option.some.inj (op.symm.trans h)) listed with here | listed
        · exact .inl here
        rcases items_of_node visit' next' listed with rfl | later | ⟨g, p, pc, stepped, inner⟩
        · exact .inl fun h => by cases Option.some.inj (op'.symm.trans h)
        · exact (ih context'' visit'' exit'' goes done rest i later).imp
            (·.mono (List.subset_append_right _ _)) id
        · have spawn : MessageOp.step ctx nx.start.state .staticcall = .spawn g p := by
            rw [step_of_next op'] at stepped
            rw [← context']
            have stepped := Except.ok.inj stepped
            simp only [NextOp.step] at stepped
            cases out : MessageOp.step nx.start.context nx.start.state .staticcall with
            | done x => rw [out] at stepped; cases x <;> cases stepped
            | spawn g' p' => rw [out] at stepped; cases stepped; rfl
          obtain ⟨⟨target, input, member, same⟩, deeper⟩ := told answer at_ gas call done spawn
          refine .inl (Act.Tells.mono (List.subset_append_left _ _) ?_)
          rcases inner with ⟨made, inside, after, rfl, message⟩ | ⟨n, seen, entered, listed⟩
          · exact ⟨target, input, member, message ▸ same⟩
          · exact deeper n seen entered i listed
      · have run := sites_of_spine rest visit'' exit''
        rw [context''] at run
        have impossible := ((failed out').back sound SiteIn.run SiteIn.hashed flag0 run goes).1
        cases endN <;> exact impossible.elim
  | @pcAt a p f e k H room _ ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | pcAt op run next _ stepped rest =>
      obtain ⟨context', exit'⟩ := on next context exit
      rcases items_silent visit next (fun x h => by cases Option.some.inj (op.symm.trans h))
          (fun h => by cases Option.some.inj (op.symm.trans h)) listed with here | later
      · exact .inl here
      · rw [context] at stepped
        exact ih context' (visit.next next) exit' goes (at_.pc stepped) rest i later
  | dest _ ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | dest op next burn rest =>
      obtain ⟨context', exit'⟩ := on next context exit
      exact (items_jump visit next op listed).elim .inl
        (ih context' (visit.next next) exit' goes (at_.burn burn) rest i)
  | zero stack _ ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | zero d op next pop rest =>
      obtain ⟨context', exit'⟩ := on next context exit
      exact (items_jump visit next op listed).elim .inl
        (ih context' (visit.next next) exit' goes (at_.pop2 stack pop).2 rest i)
    | succ d w hw _ _ pop => exact (hw (at_.pop2 stack pop).1.symm).elim
  | succ hw stack _ ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | succ d w _ op next pop rest =>
      obtain ⟨context', exit'⟩ := on next context exit
      exact (items_jump visit next op listed).elim .inl
        (ih context' (visit.next next) exit' goes (at_.pop2 stack pop).2 rest i)
    | zero d _ _ pop => exact (hw (at_.pop2 stack pop).1).elim
  | toZero stack _ ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | toZero d op next pop rest =>
      obtain ⟨context', exit'⟩ := on next context exit
      exact (items_jump visit next op listed).elim .inl
        (ih context' (visit.next next) exit' goes (at_.pop2 stack pop).2 rest i)
    | toSucc d w hw _ _ _ pop => exact (hw (at_.pop2 stack pop).1.symm).elim
  | toSucc hw lookup stack _ ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | toSucc d w _ lookup' op next pop rest =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      obtain ⟨context', exit'⟩ := on next context exit
      exact (items_jump visit next op listed).elim .inl
        (ih context' (visit.next next) exit' goes (at_.pop2 stack pop).2 rest i)
    | toZero d _ _ pop => exact (hw (at_.pop2 stack pop).1).elim
  | jump lookup stack _ ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | jump d lookup' op next pop rest =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      obtain ⟨context', exit'⟩ := on next context exit
      exact (items_jump visit next op listed).elim .inl
        (ih context' (visit.next next) exit' goes (at_.pop1 stack pop) rest i)
  | ret stack =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | ret d op next pop =>
      exact (items_jump visit next op listed).imp id fun later => ⟨_, rfl, later⟩
  | callRet lookup stack callee _ calleeIh ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | callHalt d lookup' op next pop inner =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      obtain ⟨context', exit'⟩ := on next context exit
      have run := sites_of_spine inner (visit.next next) exit'
      rw [context'] at run
      exact (callee.toEval.back sound SiteIn.run SiteIn.hashed (at_.pop1 stack pop) run goes).1.elim
    | callRet d _ lookup' op next pop inner _ rest =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      obtain ⟨context', exit'⟩ := on next context exit
      have run := sites_of_spine (ex := ex) inner (visit.next next) (fun h => by cases h)
      rw [context'] at run
      have back := (callee.toEval.back sound SiteIn.run SiteIn.hashed (at_.pop1 stack pop) run
        trivial).1
      obtain ⟨same, exits⟩ := inner.end_context
      rcases items_jump visit next op listed with here | listed
      · exact .inl here
      rcases calleeIh (endN := some _) (ex := ex) context' (visit.next next) (fun h => by cases h) trivial
          (at_.pop1 stack pop) inner i listed with here | ⟨mid, ⟨⟩, later⟩
      · exact .inl (here.mono (List.subset_append_left _ _))
      · exact (ih (same.trans context') (inner.visitOf (visit.next next))
          (fun h => exits.trans (exit' h)) goes back rest i later).imp
            (·.mono (List.subset_append_right _ _)) id
  | @callHalt a d₀ S i₀ f g e k H lookup stack halts inner ih =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | callHalt d lookup' op next pop rest =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      obtain ⟨context', exit'⟩ := on next context exit
      exact (items_jump visit next op listed).elim .inl
        (ih context' (visit.next next) exit' goes (at_.pop1 stack pop) rest i)
    | callRet d _ lookup' op next pop rest =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      obtain ⟨context', _⟩ := on next context exit
      have run := sites_of_spine (ex := ex) rest (visit.next next) (fun h => by cases h)
      rw [context'] at run
      have back := (inner.toEval.back sound SiteIn.run SiteIn.hashed (at_.pop1 stack pop) run
        trivial).1
      cases e
      case returned => exact halts.elim
      all_goals exact back.elim
  | stop | return_ =>
    intro nd endN ex context visit exit goes at_ spine i listed
    cases spine with
    | last op _ last _ => exact .inl (items_last last op listed)
  | raise _ _ ih => exact ih

/-- **An evaluation that leaves nothing out tells all that a frame did.** The frame is one of `T`,
runs certified code from pc `0`, and finished, at whatever gas. -/
theorem Cert.eval_told {code : ByteArray} {q : Cert} (check : Cert.check code q = true)
    {T : Frame.Run.Node} {r : Frame.Running} {out : Bytes} {t : Frame.State}
    (sound : R.SoundIn (SiteIn T) (Act.In T) W r.context) (told : R.ToldIn T W r.context)
    (hcode : r.context.code = code) (hpc : r.pc = 0) {a : Core} (at_ : a.At W r.state) {f : SFunc}
    (entry : q.prog[0]? = some f) {e : End} {c : Nat} {H : List Act}
    (ev : SFunc.EvalAll R q.prog W r.context a f e c H)
    (run : Frame.Run r (.exit (.ok (.finished out t)))) (here : VisitOf T ⟨r, _, run⟩) :
    ∀ i ∈ everywhere (tried run), Act.Tells H i := by
  obtain ⟨g, entry', spine⟩ :=
    lift_sound_spine check ProgMessageLaw.of_all hcode hpc (ex := .finished out t) trivial run
  obtain rfl := Option.some.inj (entry.symm.trans entry')
  intro i listed
  rcases told_of_spine (endN := none) sound told ev rfl here (fun _ => rfl) trivial at_ spine i listed with
    told | ⟨_, ⟨⟩, _⟩
  exact told

/-- `Cert.evaluates`, telling everything. -/
def Cert.evaluatesAll (q : Cert) (R : CallContext → CallRule) (W : World) (cctx : CallContext)
    (e : End) (c : Nat) (H : List Act) : Prop :=
  ∃ f, q.prog[0]? = some f ∧ SFunc.EvalAll (R cctx) q.prog W cctx ⟨[], .empty, []⟩ f e c H

theorem Cert.evaluatesAll.evaluates {q : Cert} {R : CallContext → CallRule} {cctx : CallContext}
    {e : End} {c : Nat} {H : List Act} (ev : q.evaluatesAll R W cctx e c H) :
    q.evaluates R W cctx e c H :=
  let ⟨f, entry, ev⟩ := ev
  ⟨f, entry, ev.toEval⟩

theorem Cert.calleeTold {code : ByteArray} {q : Cert} {R : CallContext → CallRule}
    {cctx : CallContext} (check : Cert.check code q = true) {T : Frame.Run.Node}
    (hcode : cctx.code = code) (sound : (R cctx).SoundIn (SiteIn T) (Act.In T) W cctx)
    (told : (R cctx).ToldIn T W cctx) : CalleeTold (q.evaluatesAll R W) T W cctx := by
  rintro e c H ⟨f, entry, ev⟩ r out t run rfl hpc at_ visit
  exact Cert.eval_told check sound told hcode hpc at_ entry ev run visit

end Blanc.Lift
