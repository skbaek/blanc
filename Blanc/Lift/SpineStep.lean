import Blanc.Lift.SpineHashes

/-! # World-carrying steps between call and finish boundaries -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A continuation property that transfers backwards over a step which cannot call out,
finish the frame, or write persistent storage. -/
class SpineStep (R : Frame.Run.Node → Option Frame.Run.Node → Prop) : Prop where
  step {nd nx : Frame.Run.Node} {op : Op} {endN : Option Frame.Run.Node}
    (hop : nd.start.getOp = some op) (quiet : OpQuiet (some op) = true)
    (noStore : op ≠ .next (.plain .sstore)) (next : nd.parentNext = some nx) :
    R nx endN → R nd endN

/-- A continuation property that transfers backwards over a step which cannot call out, finish the
frame, write persistent storage, or append a log. Every `SpineStep` is one; a property of the
logs (`WithLogs`, `Blanc/Lift/LogStep.lean`) is only this. The walk lemmas below need no more. -/
class LoglessStep (R : Frame.Run.Node → Option Frame.Run.Node → Prop) : Prop where
  step {nd nx : Frame.Run.Node} {op : Op} {endN : Option Frame.Run.Node}
    (hop : nd.start.getOp = some op) (quiet : OpQuiet (some op) = true)
    (noStore : op ≠ .next (.plain .sstore)) (noLog : ∀ n, op ≠ .next (.plain (.log n)))
    (next : nd.parentNext = some nx) : R nx endN → R nd endN

instance {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R] : LoglessStep R where
  step hop quiet noStore _ next := walk.step hop quiet noStore next

instance [o : SpineOrigin] {P Q : Frame.Run.Node → Prop} : SpineStep (@SpineSegAt o P Q) where
  step hop _ hne hn h := SpineSegAt.step_non_sstore hop hne hn h

/-- The instructions strictly before the second node contain no call or frame finish. -/
def QuietPrefix (first last : Frame.Run.Node) : Prop :=
  ∃ pre, pre ++ Frame.Run.spine last.run = Frame.Run.spine first.run ∧
    ∀ n ∈ pre, (IsCallNode n || IsFinishNode n) = false

theorem QuietPrefix.refl (n : Frame.Run.Node) : QuietPrefix n n :=
  ⟨[], rfl, fun _ h => by cases h⟩

theorem QuietPrefix.suffix {a b : Frame.Run.Node} (h : QuietPrefix a b) :
    Frame.Run.spine b.run <:+ Frame.Run.spine a.run := ⟨h.choose, h.choose_spec.1⟩

theorem QuietPrefix.trans {a b c : Frame.Run.Node} (h : QuietPrefix a b) (k : QuietPrefix b c) :
    QuietPrefix a c := by
  obtain ⟨p, eqp, hp⟩ := h
  obtain ⟨q, eqq, hq⟩ := k
  refine ⟨p ++ q, by rw [List.append_assoc, eqq, eqp], ?_⟩
  intro n hn
  exact (List.mem_append.mp hn).elim (hp n) (hq n)

theorem QuietPrefix.step {a b : Frame.Run.Node} (hn : a.parentNext = some b)
    (quiet : OpQuiet a.start.getOp = true) : QuietPrefix a b :=
  ⟨[a], (spine_of_parentNext_some hn).symm, by
    intro n h
    cases List.mem_singleton.mp h
    rw [isCallNode_of_opQuiet quiet, isFinishNode_of_opQuiet quiet]; rfl⟩

theorem QuietPrefix.findCall {a b : Frame.Run.Node} (h : QuietPrefix a b) :
    (Frame.Run.spine a.run).find? IsCallNode = (Frame.Run.spine b.run).find? IsCallNode := by
  obtain ⟨p, eq, hp⟩ := h
  have skip : p.find? IsCallNode = none := List.find?_eq_none.mpr (fun n hn call => by
    have quiet := hp n hn
    rw [call, Bool.true_or] at quiet
    cases quiet)
  rw [← eq, List.find?_append, skip, Option.none_or]

theorem QuietPrefix.boundary {a b m : Frame.Run.Node} (h : QuietPrefix a b)
    (mem : m ∈ Frame.Run.spine a.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    m ∈ Frame.Run.spine b.run := by
  obtain ⟨p, eq, hp⟩ := h
  rw [← eq, List.mem_append] at mem
  exact mem.resolve_left (fun hm => Bool.noConfusion ((hp _ hm).symm.trans bound))

/-- Returning from a checked internal tree crosses no segment boundary. -/
theorem SFunc.RunSpine.quietPrefix {c : Cert} {entry : Nat → Bool} {a b : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunSpine c a f (some b))
    (closure : ∀ i g, entry i = true → c.prog[i]? = some g → g.internalOnly entry = true)
    (good : f.internalOnly entry = true) : QuietPrefix a b := by
  have start : (⟨some a⟩ : SpineOrigin).At a := fun root hr => by cases Option.some.inj hr; exact List.suffix_rfl
  obtain ⟨p, eq⟩ := hs.returnAt start a rfl
  refine ⟨p, eq, ?_⟩
  intro n hn
  cases bound : IsCallNode n || IsFinishNode n with
  | false => rfl
  | true =>
    have mem : n ∈ Frame.Run.spine a.run := eq ▸ List.mem_append_left _ hn
    obtain ⟨_, he, later⟩ := hs.return_before_boundary closure good mem bound
    cases Option.some.inj he
    obtain ⟨i, hi, atI⟩ := List.getElem_of_mem hn
    obtain ⟨j, hj, atJ⟩ := List.getElem_of_mem later
    have left : (Frame.Run.spine a.run)[i]? = some n := by
      rw [← eq, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, atI]
    have right : (Frame.Run.spine a.run)[p.length + j]? = some n := by
      rw [← eq, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hj, atJ]
    have unique := spine_index_unique a.run left right
    omega

/-- Carry the quiet prefix from a chosen origin through a continuation proof. -/
def WithQuietPrefix (origin : Frame.Run.Node) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
    (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop := QuietPrefix origin nd → R nd endN

instance {origin : Frame.Run.Node} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R] :
    SpineStep (WithQuietPrefix origin R) where
  step hop quiet ns hn cont pre := walk.step hop quiet ns hn
    (cont (pre.trans (QuietPrefix.step hn (hop ▸ quiet))))

/-- A walk towards a designated call or finish can establish any proposition while
keeping its current position on the original frame's spine. -/
def BeforeBoundary (F m : Frame.Run.Node) (goal : Prop) (nd : Frame.Run.Node)
    (_ : Option Frame.Run.Node) : Prop :=
  Frame.Run.spine nd.run <:+ Frame.Run.spine F.run → m ∈ Frame.Run.spine nd.run →
    (IsCallNode m || IsFinishNode m) = true → goal

instance {F m : Frame.Run.Node} {G : Prop} : SpineStep (BeforeBoundary F m G) where
  step hop quiet _ hn h loc ahead bound := by
    rw [spine_of_parentNext_some hn] at loc ahead
    apply h ((List.suffix_cons _ _).trans loc) _ bound
    rcases List.mem_cons.mp ahead with rfl | later
    · rw [← hop] at quiet
      rw [isCallNode_of_opQuiet quiet, isFinishNode_of_opQuiet quiet] at bound
      cases bound
    · exact later

/-- Transfer a goal through a call to a checked internal function. The continuation may
use the actual callee run, its return node, and the call instruction's stack transition. -/
theorem BeforeBoundary.callNext {F m nd : Frame.Run.Node} {G : Prop} {c : Cert}
    {entry : Nat → Bool} {i : Nat} {g f : SFunc} {endN : Option Frame.Run.Node}
    (closure : ∀ j t, entry j = true → c.prog[j]? = some t → t.internalOnly entry = true)
    (found : c.prog[i]? = some g) (good : g.internalOnly entry = true)
    (hs : SFunc.RunSpine c nd (.callNext i f) endN)
    (k : ∀ nx mid d, nd.parentNext = some nx → PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunSpine c nx g (some mid) → SFunc.RunSpine c mid f endN → BeforeBoundary F m G mid endN) :
    BeforeBoundary F m G nd endN := by
  intro loc ahead bound
  obtain ⟨nx, mid, d, hn, pb, subrun, _, afterMid, cont⟩ :=
    hs.internalCall_before_boundary closure found good ahead bound
  have ha : (⟨some F⟩ : SpineOrigin).At nd := fun root hr => by
    cases Option.some.inj hr
    exact loc
  exact k nx mid d hn pb subrun cont ((subrun.returnAt (ha.next hn)) F rfl) afterMid bound


/-- A checked internal helper keeps the quiet prefix and the caller's world. Its
specification supplies the stack and memory facts for the resumed caller. -/
theorem WithQuietPrefix.readCall {origin F m nd : Frame.Run.Node} {G : Prop} {c : Cert}
    {i : Nat} {g f : SFunc} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {dest : U256} {args : List U256} {entry : Nat → Bool} {mask : List Bool} {Q : Frame.Run.Node → Prop}
    (closure : ∀ j t, entry j = true → c.prog[j]? = some t → t.internalOnly entry = true)
    (found : c.prog[i]? = some g) (good : g.internalOnly entry = true)
    (worldClosed : entriesNoWorldWrite c.prog mask = true) (keeps : g.noWorldWrite mask = true)
    (hs : SFunc.RunSpine c nd (.callNext i f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dest :: args) (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (spec : ∀ inner mid, SFunc.RunSpine c inner g (some mid) → inner.start.context = ctx →
      inner.start.state.stack = args → inner.start.state.memory.ByteEq M → inner.start.state.world = W → Q mid)
    (k : ∀ mid, SFunc.RunSpine c mid f endN → mid.start.context = ctx → Q mid → mid.start.state.world = W →
      WithQuietPrefix origin (BeforeBoundary F m G) mid endN) :
    WithQuietPrefix origin (BeforeBoundary F m G) nd endN := by
  intro pre
  have quiet : OpQuiet nd.start.getOp = true := by
    change OpQuiet (nd.start.context.code.getOp nd.start.pc) = true
    cases hs with
    | callHalt _ _ hop _ _ _ | callRet _ _ _ hop _ _ _ _ _ => rw [hop]; rfl
  refine BeforeBoundary.callNext closure found good hs ?_
  intro inner mid d hn pb subrun cont
  have ctxEq := (parentNext_context hn).1.trans hc
  have st := pb.stack_eq
  rw [hst, List.singleton_append] at st
  have mem : inner.start.state.memory.ByteEq M :=
    fun j => (congrArg (fun mem => mem.byteAt j) pb.memory_eq).trans (hm j)
  exact k mid cont (subrun.end_context.1.trans ctxEq) (spec inner mid subrun ctxEq (List.cons.inj st).2.symm mem (pb.world_eq.trans hw))
    ((subrun.world_eq_of_tree worldClosed keeps).trans (pb.world_eq.trans hw))
    ((pre.trans (.step hn quiet)).trans (subrun.quietPrefix closure good))

/-- Enter the actual subrun at a call instruction. Its caller's continuation becomes
available precisely when the subrun returns, including for callees that can call out. -/
theorem BeforeBoundary.enterCall {F m nd : Frame.Run.Node} {G : Prop} {c : Cert}
    {i : Nat} {g f : SFunc} {endN : Option Frame.Run.Node}
    (found : c.prog[i]? = some g) (hs : SFunc.RunSpine c nd (.callNext i f) endN)
    (k : ∀ nx d ek, nd.parentNext = some nx → PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunSpine c nx g ek → (∀ mid, ek = some mid → SFunc.RunSpine c mid f endN) →
      BeforeBoundary F m G nx ek) : BeforeBoundary F m G nd endN := by
  cases hs with
  | callHalt d hg hop hn pb subrun =>
    cases Option.some.inj (hg.symm.trans found)
    exact SpineStep.step (R := BeforeBoundary F m G) hop rfl (by intro h; cases h) hn
      (k _ d none hn pb subrun (fun _ h => by cases h))
  | @callRet _ nx mid _ _ _ _ _ d _ hg hop hn pb subrun _ cont =>
    cases Option.some.inj (hg.symm.trans found)
    exact SpineStep.step (R := BeforeBoundary F m G) hop rfl (by intro h; cases h) hn
      (k nx d (some mid) hn pb subrun (fun _ h => by cases Option.some.inj h; exact cont))

/-- Follow a resolved jump to its checked program entry. -/
theorem cpsStep_jump {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : LoglessStep R]
    {c : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {idx : Nat} {f : SFunc} {ctx : CallContext}
    {M : Memory} {W : World} {d : U256} {rest : List U256}
    (entry : c.prog[idx]? = some f) (hs : SFunc.RunSpine c nd (.jump idx) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = d :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | jump _ hg hop hn pb run =>
    cases Option.some.inj (hg.symm.trans entry)
    have st := pb.stack_eq
    rw [hst, List.singleton_append] at st
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hn (k _ run ((Blanc.Lift.parentNext_context hn).1.trans hc)
      (List.cons.inj st).2.symm (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j))
      (pb.world_eq.trans hw))

section CpsWorld

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : LoglessStep R] {ctx : CallContext} {mem : Memory} {W : Jaune.World}

theorem cpsStep_push {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_push hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsStep_dup {i : Fin 16} {st : List U256} {v : U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hmem', hw'⟩ := step_dup hv' hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hst] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsStep_swap {i : Fin 16} {x y : U256} {xs : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_swap hst hy hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsStep_pop {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .pop) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_pop hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsStep_unary {op : PlainOp} {fn : U256 → U256} {cost : Nat} {x : U256} {rest : List U256}
    (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_unary hf hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (fun h => hne (by cases h; rfl))
      (fun _ h => by cases h; cases hf) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsStep_binary {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_binary hf hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (fun h => hne (by cases h; rfl))
      (fun _ h => by cases h; cases hf) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsStep_binary_shift {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} (hne : op ≠ .sstore)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_binary_shift hf hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (fun h => hne (by cases h; rfl))
      (fun _ h => by cases h; cases hf) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsStep_mload {i : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_mload hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [Memory.wordAt_eq_of_agreeOn (hmem.agreeOn i.toNat (i.toNat + 32))] at hst'
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' hc' hst' (hmem'.trans hmem) (hw'.trans hw))

theorem cpsStep_mstore {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_mstore hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hmw : _ := fun j =>
      (congrArg (fun m => m.byteAt j) hmem').trans (byteEq_write hmem i.toNat x.toBytes j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' hc' hst' hmw (hw'.trans hw))

theorem cpsStep_mstore_opaque {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx (mem' : Memory), SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem' →
      nx.start.state.world = W → mem'.ByteEq (mem.write i.toNat x.toBytes) →
      R nx endN) :
    R nd endN :=
  cpsStep_mstore hs hctx hst hmem hw fun nx hs' hc' hst' hm' hw' =>
    k nx (mem.write i.toNat x.toBytes) hs' hc' hst' hm' hw' (fun _ => rfl)

theorem cpsStep_keccak256 {i sz : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .keccak256) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = i :: sz :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakBytes (mem.read i.toNat sz.toNat).1 :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_keccak256 hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have readEq : (nd.start.state.memory.read i.toNat sz.toNat).1 = (mem.read i.toNat sz.toNat).1 :=
      Memory.read_eq_of_agreeOn (hmem.agreeOn _ _)
    rw [readEq] at hst'
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' hc' hst' (hmem'.trans hmem) (hw'.trans hw))

/-- `SLOAD` reads the word stored at the key in the world carried so far. -/
theorem cpsStep_sload {skey : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = skey :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (Jaune.State.get W.state ctx.recipient).storage.get skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_sload hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hw, hctx] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsStep_tload {skey : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .tload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = skey :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (W.transientStorage.getD ctx.recipient .empty).get skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_tload hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hw, hctx] at hst'
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

theorem cpsStep_dest
    (hs : SFunc.RunSpine c nd (.dest f) endN) (hctx : nd.start.context = ctx) {st : List U256}
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hs1 : _ := (Burn.stack_eq hb).trans hst
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (Burn.memory_eq hb)).trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' hc' hs1 hm1 ((Burn.world_eq hb).trans hw))

theorem cpsStep_branch {g : SFunc} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.branch f g) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (kz _ hw0 hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))
  | succ d' w' hwnz hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (knz _ (by rw [hweq]; exact hwnz) hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))

theorem cpsStep_branchTo {idx : Nat} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.branchTo f idx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN)
    (knz : ∀ nx g, w ≠ 0 → c.prog[idx]? = some g → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) :
    R nd endN := by
  cases hs with
  | toZero d' hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (kz _ hw0 hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (knz _ _ (by rw [hweq]; exact hwnz) hg hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))

/-- A context word is pushed without changing memory or world. -/
theorem cpsStep_contextWord {op : PlainOp} {word : CallContext → U256} {st : List U256}
    (plainOnly : op ≠ .sstore ∧ ∀ n, op ≠ .log n)
    (effect : ∀ {cx : CallContext} {s s' : Frame.State}, NextOp.Run cx s (.plain op) s' →
      s'.stack = word cx :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world)
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = word ctx :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := effect hrun
    rw [hst, hctx] at hst'
    exact walk.step hop rfl (fun h => plainOnly.1 (NextOp.plain.inj (Op.next.inj h)))
      (fun n h => plainOnly.2 n (NextOp.plain.inj (Op.next.inj h))) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst'
        (fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)) (hw'.trans hw))

theorem cpsStep_caller {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .caller) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.caller.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN :=
  cpsStep_contextWord (by decide) (word := fun cx => cx.caller.toU256) step_caller hs hctx hst hmem hw k

theorem cpsStep_calldataload {offset : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .calldataload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = offset :: rest) (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD offset.toNat 32 0) :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_calldataload hst hrun
    rw [hctx] at hst'
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst'
        (fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)) (hw'.trans hw))

/-- An internal return pops its destination and resumes the original caller. -/
theorem cpsStep_ret {d : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd .ret endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, endN = some nx → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | ret d' hop hn pb =>
    have stack := pb.stack_eq
    rw [hst, List.singleton_append] at stack
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hn (k _ rfl ((parentNext_context hn).1.trans hc)
      (List.cons.inj stack).2.symm (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j))
      (pb.world_eq.trans hw))

end CpsWorld

syntax "step_spine" : tactic

open Lean in
macro_rules
  | `(tactic| step_spine) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cpsStep_push $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_dup $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_swap $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_binary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_mstore $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_mload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_unary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_pop $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_dest $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_binary_shift (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_keccak256 $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_sload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_caller $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw))

/-- Repeats `step_spine` (exact memory writes, the world carried) until a control-flow boundary. -/
macro "step_spine_all" : tactic => `(tactic| repeat step_spine)


/-- A straight step or a read of call value, calldata size, or a calldata word. -/
syntax "step_spine_input" : tactic

open Lean in
macro_rules
  | `(tactic| step_spine_input) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      first
      | step_spine
      | (apply cpsStep_tload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_contextWord (by decide) (word := CallContext.value) step_callvalue $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_contextWord (by decide) (word := fun cx => cx.calldata.length.toU256) step_calldatasize $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsStep_calldataload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw))

end Blanc.Lift
