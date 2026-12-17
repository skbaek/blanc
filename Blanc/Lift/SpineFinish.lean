import Blanc.Lift.SpineStoreWalk
import Blanc.Lift.SpineHashes
import Blanc.Lift.SpinePred
import Blanc.Lift.SpineTransient

/-! # Walking to where a frame finishes, and to its calls

Contract-neutral. `FinishAhead Q C nd` says: every node of `nd`'s spine that finishes the frame
(`STOP`, `RETURN`: `IsFinishNode`) satisfies `Q`, and every node that spawns a call satisfies `C`
with its spawn. A finishing node is the frame's last node, and a node that spawns runs a message
operation, so every other node passes it on (`SpineStep`, `SpineCut`); a walk over a prefix run
(`SFunc.RunPrefix`) states `Q` only at the `STOP` or `RETURN` leaves and `C` only at the message
operations it reaches, and crosses a helper whose tree has no such leaf (`SFunc.noFinish`, decided
over the helper and what it calls) without looking inside.

* `FinishAhead.revert`, `FinishAhead.last`, `FinishAhead.message`: the leaves and the calls.
* `cpsPre_tstore`: a `TSTORE` on a prefix run, the stored word read back.
* `SFunc.RunPrefix.finishAhead_of_tree`: a region with no finishing leaf.
* `FinishAhead.call`: an internal helper with no finishing leaf, crossed to its return
  (`callAny`, `callKept`: the stack unread; `callKept` keeps the world).
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- Every finishing node of `nd`'s spine satisfies `Q`, and every spawning node `C`. -/
def FinishAhead (Q : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop) (nd : Frame.Run.Node)
    (_ : Option Frame.Run.Node) : Prop :=
  ∀ x ∈ Frame.Run.spine nd.run, (IsFinishNode x = true → Q x) ∧ ∀ s, nodeSpawn x = some s → C x s

/-- A finishing node is the frame's last node. -/
theorem isFinishNode_parentNext {x : Frame.Run.Node} (h : IsFinishNode x = true) : x.parentNext = none := by
  rcases x with ⟨r, out, run⟩
  cases run with
  | halt => rfl
  | next | callDone | callRan | callDoneEnd | callRanEnd => cases h

/-- A node whose operation is not a halt does not finish the frame. -/
theorem not_finish_of_op {x : Frame.Run.Node} {op : Option Op}
    (hop : x.start.context.code.getOp x.start.pc = op) (notHalt : ∀ l, op ≠ some (.halt l)) :
    IsFinishNode x = false := by
  cases h : IsFinishNode x
  · rfl
  · obtain ⟨l, hl⟩ := isFinishNode_getOp h
    exact absurd (hop.symm.trans hl) (notHalt l)

/-- A `REVERT` node does not finish the frame, whatever its run. -/
theorem not_finish_of_revert {x : Frame.Run.Node}
    (hop : x.start.context.code.getOp x.start.pc = some (.halt .revert)) : IsFinishNode x = false := by
  cases h : IsFinishNode x
  · rfl
  · obtain ⟨o, s, hex⟩ := isFinishNode_exit h
    rcases x with ⟨r, out, t⟩
    have hs : step r = (HaltOp.step r.context r.state .revert).map Step.exit := by
      unfold step
      rw [show r.getOp = some (.halt .revert) from hop]
    have same := (prefix_of_halt t hs).2
    change out = .ok (.finished o s) at hex
    rw [hex] at same
    exact absurd same.symm haltRun_revert_ne_finished

/-- A node whose operation is not a message operation spawns nothing. -/
theorem not_spawn_of_op {x : Frame.Run.Node} {op : Option Op}
    (hop : x.start.context.code.getOp x.start.pc = op) (notMsg : ∀ m, op ≠ some (.next (.message m)))
    (s : Spawn) : nodeSpawn x ≠ some s := fun sp => by
  obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
  exact notMsg m (hop.symm.trans hm)

/-- A step at a jump operation keeps the transient storage. -/
theorem transient_of_jump {nd nx : Frame.Run.Node} {j : JumpOp}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.jump j)) (next : nd.parentNext = some nx) :
    nx.start.state.world.transientStorage = nd.start.state.world.transientStorage := by
  apply quiet_parentNext_transient _ next (by rw [hop]; intro h; cases h)
  cases hc : IsCallNode nd
  · rfl
  · obtain ⟨m, hm⟩ := isCallNode_getOp hc
    rw [hop] at hm
    cases hm

/-- A step at a non-message operation other than `TSTORE` keeps the transient storage. -/
theorem transient_of_next {nd nx : Frame.Run.Node} {n : NextOp}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next n)) (notMsg : ∀ m, n ≠ .message m)
    (notT : n ≠ .plain .tstore) (next : nd.parentNext = some nx) :
    nx.start.state.world.transientStorage = nd.start.state.world.transientStorage := by
  apply quiet_parentNext_transient _ next (by rw [hop]; intro h; exact notT (Op.next.inj (Option.some.inj h)))
  cases hc : IsCallNode nd
  · rfl
  · obtain ⟨m, hm⟩ := isCallNode_getOp hc
    rw [hop] at hm
    exact (notMsg m (Op.next.inj (Option.some.inj hm))).elim

section

variable {Q : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- Neither a finishing node nor a spawning one. -/
private theorem plainHere {x : Frame.Run.Node} {op : Option Op}
    (hop : x.start.context.code.getOp x.start.pc = op) (notHalt : ∀ l, op ≠ some (.halt l))
    (notMsg : ∀ m, op ≠ some (.next (.message m))) :
    (IsFinishNode x = true → Q x) ∧ ∀ s, nodeSpawn x = some s → C x s :=
  ⟨(fun fin => by rw [not_finish_of_op hop notHalt] at fin; cases fin),
    fun s sp => (not_spawn_of_op hop notMsg s sp).elim⟩

private theorem finishAhead_cons {nd nx : Frame.Run.Node} {e e' : Option Frame.Run.Node}
    (next : nd.parentNext = some nx)
    (spawns : ∀ s, nodeSpawn nd = some s → C nd s) (k : FinishAhead Q C nx e) :
    FinishAhead Q C nd e' := by
  intro x hx
  rw [spine_of_parentNext_some next] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · refine ⟨fun fin => ?_, spawns⟩
    rw [isFinishNode_parentNext fin] at next
    cases next
  · exact k x hx

private theorem finishAhead_end {nd : Frame.Run.Node} {e : Option Frame.Run.Node}
    (last : nd.parentNext = none) (here : (IsFinishNode nd = true → Q nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s) :
    FinishAhead Q C nd e := by
  intro x hx
  rw [spine_of_parentNext_none last] at hx
  cases List.mem_singleton.mp hx
  exact here

/-- A node at a non-message operation spawns nothing. -/
private theorem quietSpawns {nd : Frame.Run.Node} {op : Op} (hop : nd.start.getOp = some op)
    (quiet : OpQuiet (some op) = true) : ∀ s, nodeSpawn nd = some s → C nd s :=
  fun s sp => (not_spawn_of_op hop (fun m h => by rw [Option.some.inj h] at quiet; cases quiet) s sp).elim

instance : SpineStep (FinishAhead Q C) where
  step hop quiet _ next k := finishAhead_cons next (quietSpawns hop quiet) k

instance : SpineCut (FinishAhead Q C) where
  cut hop quiet _ last := finishAhead_end last
    (plainHere hop (fun l h => by rw [Option.some.inj h] at quiet; cases quiet)
      (fun m h => by rw [Option.some.inj h] at quiet; cases quiet))

/-- When `Q` and `C` always hold, so does `FinishAhead`. -/
theorem FinishAhead.of_all {nd : Frame.Run.Node} {e : Option Frame.Run.Node} (hq : ∀ x, Q x)
    (hc : ∀ x s, C x s) : FinishAhead Q C nd e :=
  fun x _ => ⟨fun _ => hq x, fun s _ => hc x s⟩

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- A `REVERT` leaf finishes nothing and spawns nothing. -/
theorem FinishAhead.revert (run : SFunc.RunPrefix c nd (.last .revert) endN) : FinishAhead Q C nd endN := by
  have here (hop : nd.start.context.code.getOp nd.start.pc = some (.halt .revert)) :
      (IsFinishNode nd = true → Q nd) ∧ ∀ s, nodeSpawn nd = some s → C nd s :=
    ⟨(fun fin => by rw [not_finish_of_revert hop] at fin; cases fin),
      fun s sp => (not_spawn_of_op hop (fun _ h => by cases h) s sp).elim⟩
  cases run with
  | cut hop hpn => exact finishAhead_end hpn (here hop)
  | last hop _ hpn _ => exact finishAhead_end hpn (here hop)

/-- A halting leaf: `Q` of its node if it finishes. -/
theorem FinishAhead.last {l : HaltOp} (run : SFunc.RunPrefix c nd (.last l) endN)
    (here : IsFinishNode nd = true → Q nd) : FinishAhead Q C nd endN := by
  cases run with
  | cut hop hpn => exact finishAhead_end hpn ⟨here, fun s sp => (not_spawn_of_op hop (fun _ h => by cases h) s sp).elim⟩
  | last hop _ hpn _ => exact finishAhead_end hpn ⟨here, fun s sp => (not_spawn_of_op hop (fun _ h => by cases h) s sp).elim⟩

/-- A message operation: `C` of its spawn; the walk goes on after it. -/
theorem FinishAhead.message {op : MessageOp} (run : SFunc.RunPrefix c nd (.next (.message op) f) endN)
    (atNode : ∀ s, nodeSpawn nd = some s → C nd s)
    (k : ∀ nx, nd.parentNext = some nx →
      NextOp.Run nd.start.context nd.start.state (.message op) nx.start.state →
      SFunc.RunPrefix c nx f endN → FinishAhead Q C nx endN) : FinishAhead Q C nd endN := by
  cases run with
  | cut hop hpn =>
    exact finishAhead_end hpn ⟨(fun fin => by
      rw [not_finish_of_op hop (fun _ h => by cases h)] at fin
      cases fin), atNode⟩
  | next _ hrun hpn _ hs' => exact finishAhead_cons hpn atNode (k _ hpn hrun hs')

/-- Any non-message operation, its effect unread but for the transient storage, which it keeps
unless it is a `TSTORE`. -/
theorem FinishAhead.next {n : NextOp} (notMsg : ∀ m, n ≠ .message m)
    (run : SFunc.RunPrefix c nd (.next n f) endN)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = nd.start.context →
      (n ≠ .plain .tstore →
        nx.start.state.world.transientStorage = nd.start.state.world.transientStorage) →
      FinishAhead Q C nx endN) :
    FinishAhead Q C nd endN := by
  cases run with
  | cut hop hpn =>
    exact finishAhead_end hpn (plainHere hop (fun _ h => by cases h)
      (fun m h => notMsg m (Op.next.inj (Option.some.inj h))))
  | next hop _ hpn _ hs' =>
    exact finishAhead_cons hpn (fun s sp => (not_spawn_of_op (op := some (.next n)) hop
      (fun m h => notMsg m (Op.next.inj (Option.some.inj h))) s sp).elim)
      (k _ hs' (parentNext_context hpn).1 (fun notT => transient_of_next hop notMsg notT hpn))

/-- A conditional jump, its condition unread: both ways on. -/
theorem FinishAhead.branch {g : SFunc} (run : SFunc.RunPrefix c nd (.branch f g) endN)
    (kz : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = nd.start.context →
      nx.start.state.world.transientStorage = nd.start.state.world.transientStorage → FinishAhead Q C nx endN)
    (knz : ∀ nx, SFunc.RunPrefix c nx g endN → nx.start.context = nd.start.context →
      nx.start.state.world.transientStorage = nd.start.state.world.transientStorage → FinishAhead Q C nx endN) :
    FinishAhead Q C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
  | zero _ hop hpn _ hs' =>
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
      (kz _ hs' (parentNext_context hpn).1 (transient_of_jump hop hpn))
  | succ _ _ _ hop hpn _ hs' =>
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
      (knz _ hs' (parentNext_context hpn).1 (transient_of_jump hop hpn))

/-- A jump into a checked entry, the stack unread. -/
theorem FinishAhead.jump {idx : Nat} (entry : c.prog[idx]? = some f)
    (run : SFunc.RunPrefix c nd (.jump idx) endN)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = nd.start.context →
      nx.start.state.world.transientStorage = nd.start.state.world.transientStorage → FinishAhead Q C nx endN) :
    FinishAhead Q C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
  | jump _ hg hop hpn _ hs' =>
    cases Option.some.inj (hg.symm.trans entry)
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
      (k _ hs' (parentNext_context hpn).1 (transient_of_jump hop hpn))

/-- A `JUMPDEST`. -/
theorem FinishAhead.dest (run : SFunc.RunPrefix c nd (.dest f) endN)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = nd.start.context →
      nx.start.state.world.transientStorage = nd.start.state.world.transientStorage → FinishAhead Q C nx endN) :
    FinishAhead Q C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
  | dest hop hpn _ hs' =>
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
      (k _ hs' (parentNext_context hpn).1 (transient_of_jump hop hpn))

end

/-! ### A `TSTORE`, the stored word read back -/

section

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : LoglessStep R] [cutR : SpineCut R]
  {ctx : CallContext} {mem : Memory}

/-- A `TSTORE` of `val` at `key`: where the frame goes on, the recipient's transient word at `key`
is `val`. -/
theorem cpsPre_tstore {key val : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .tstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = key :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq mem →
      (nx.start.state.world.transientStorage.getD ctx.recipient .empty).get key = val → R nx endN) :
    R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', -, stored, -⟩ := step_tstore_world hst hrun
    rw [hctx] at stored
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst'
        (fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)) stored)

end

/-! ### Regions with no finishing leaf -/

/-- Decides conservatively that no path through `f` finishes the frame (every halting leaf is a
`REVERT`) and, unless `calls`, that none runs a message operation; through entries in `mask`. -/
def SFunc.noFinish (calls : Bool) (mask : List Bool) : SFunc → Bool
  | .next (.message _) f => calls && f.noFinish calls mask
  | .next _ f => f.noFinish calls mask
  | .pcAt _ f => f.noFinish calls mask
  | .dest f => f.noFinish calls mask
  | .branch f g => f.noFinish calls mask && g.noFinish calls mask
  | .branchTo f k => f.noFinish calls mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && f.noFinish calls mask
  | .last l => l == .revert
  | .ret => true
  | .undefined => true

/-- Checks that `mask` marks entries closed under calls and jumps with no finishing leaf (and,
unless `calls`, no message operation). -/
def entriesNoFinish (calls : Bool) (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k =>
      !mask.getD k false || (fs[k]?.elim false (SFunc.noFinish calls mask))

theorem entry_noFinish {calls : Bool} {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesNoFinish calls fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.noFinish calls mask = true := by
  unfold entriesNoFinish at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

section

variable {Q : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop} {calls : Bool}

/-- The head operation of a tree with no finishing leaf. -/
private theorem headOp_noFinish {mask : List Bool} {f : SFunc} (hf : f.noFinish calls mask = true)
    (hcalls : calls = true → ∀ x s, C x s) {x : Frame.Run.Node}
    (hop : x.start.context.code.getOp x.start.pc = f.headOp) :
    (IsFinishNode x = true → Q x) ∧ ∀ s, nodeSpawn x = some s → C x s := by
  cases f with
  | last l =>
    simp only [SFunc.noFinish, beq_iff_eq] at hf
    subst hf
    exact ⟨(fun fin => by rw [not_finish_of_revert hop] at fin; cases fin),
      fun s sp => (not_spawn_of_op hop (fun _ h => by cases h) s sp).elim⟩
  | next n f =>
    refine ⟨(fun fin => by rw [not_finish_of_op hop (fun _ h => by cases h)] at fin; cases fin), ?_⟩
    cases n with
    | message m =>
      simp only [SFunc.noFinish, Bool.and_eq_true] at hf
      exact fun s _ => hcalls hf.1 x s
    | _ => exact fun s sp => (not_spawn_of_op hop (fun _ h => by cases h) s sp).elim
  | undefined =>
    exact ⟨(fun fin => by rw [not_finish_of_op hop (fun _ h => by cases h)] at fin; cases fin),
      fun s sp => (not_spawn_of_op hop (fun _ h => by cases h) s sp).elim⟩
  | _ =>
    exact ⟨(fun fin => by rw [not_finish_of_op hop (fun _ h => by cases h)] at fin; cases fin),
      fun s sp => (not_spawn_of_op hop (fun _ h => by cases h) s sp).elim⟩

/-- **A region with no finishing leaf** (and no call, unless `C` always holds) passes `FinishAhead`
to its continuation. -/
theorem SFunc.RunPrefix.finishAhead_of_tree {c : Cert} {mask : List Bool}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hent : entriesNoFinish calls c.prog mask = true) (hcalls : calls = true → ∀ x s, C x s)
    (hs : SFunc.RunPrefix c nd f endN) (hf : f.noFinish calls mask = true)
    (hend : ∀ mid, endN = some mid → FinishAhead Q C mid none) :
    FinishAhead Q C nd endN := by
  have jumpSpawns {x : Frame.Run.Node} {j : JumpOp}
      (hop : x.start.context.code.getOp x.start.pc = some (.jump j)) :
      ∀ s, nodeSpawn x = some s → C x s :=
    fun s sp => (not_spawn_of_op hop (fun _ h => by cases h) s sp).elim
  induction hs with
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.noFinish, Bool.and_eq_true] at hf
    exact finishAhead_cons hpn (jumpSpawns hop) (ih hf.1 hend)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.noFinish, Bool.and_eq_true] at hf
    exact finishAhead_cons hpn (jumpSpawns hop) (ih hf.2 hend)
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.noFinish, Bool.and_eq_true] at hf
    exact finishAhead_cons hpn (jumpSpawns hop) (ih hf.1 hend)
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [SFunc.noFinish, Bool.and_eq_true] at hf
    exact finishAhead_cons hpn (jumpSpawns hop) (ih (entry_noFinish hent hf.2 hg) hend)
  | last hop _ hpn _ =>
    exact finishAhead_end hpn (headOp_noFinish hf hcalls hop)
  | @next nd nx n f endN hAt _ hpn _ _ ih =>
    cases n with
    | message m =>
      simp only [SFunc.noFinish, Bool.and_eq_true] at hf
      exact finishAhead_cons hpn (fun s _ => hcalls hf.1 nd s) (ih hf.2 hend)
    | _ =>
      exact finishAhead_cons hpn (fun s sp => (not_spawn_of_op hAt (fun _ h => by cases h) s sp).elim)
        (ih hf hend)
  | dest hop hpn _ _ ih => exact finishAhead_cons hpn (jumpSpawns hop) (ih hf hend)
  | jump _ hg hop hpn _ _ ih =>
    simp only [SFunc.noFinish] at hf
    exact finishAhead_cons hpn (jumpSpawns hop) (ih (entry_noFinish hent hf hg) hend)
  | ret _ hop hpn _ => exact finishAhead_cons hpn (jumpSpawns hop) (hend _ rfl)
  | callHalt _ hg hop hpn _ _ ih =>
    simp only [SFunc.noFinish, Bool.and_eq_true] at hf
    exact finishAhead_cons hpn (jumpSpawns hop) (ih (entry_noFinish hent hf.1 hg) (fun _ h => by cases h))
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [SFunc.noFinish, Bool.and_eq_true] at hf
    exact finishAhead_cons hpn (jumpSpawns hop)
      (ih1 (entry_noFinish hent hf.1 hg) (fun _ h => by cases Option.some.inj h; exact ih2 hf.2 hend))
  | pcAt hAt _ hpn _ _ _ ih =>
    exact finishAhead_cons hpn (fun s sp => (not_spawn_of_op hAt (fun _ h => by cases h) s sp).elim)
      (ih hf hend)
  | cut hop hpn => exact finishAhead_end hpn (headOp_noFinish hf hcalls hop)

/-- **Cross an internal helper with no finishing leaf.** If it returns, the walk goes on at the
return node `mid`, with the helper's certified run from its entry node `nx` (which follows the
call's `JUMP`, so has the caller's world and the stack below the jump target), and `mid`'s stack
the helper's results on the caller's stack below the helper's frame. -/
theorem FinishAhead.call {c : Cert} {mask : List Bool} {nd : Frame.Run.Node}
    {f g : SFunc} {endN : Option Frame.Run.Node} {idx : Nat} {e : Entry} {d : U256} {rest : List U256}
    (hent : entriesNoFinish calls c.prog mask = true) (hcalls : calls = true → ∀ x s, C x s)
    (hmk : mask.getD idx false = true)
    (found : c.prog[idx]? = some g) (entry : c.entries[idx]? = some e)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN) (hst : nd.start.state.stack = d :: rest)
    (k : ∀ nx mid, SFunc.RunSpine c nx g (some mid) → nx.start.state.world = nd.start.state.world →
      nx.start.state.stack = rest → mid.start.context = nd.start.context →
      (∃ S1 : List U256, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      SFunc.RunPrefix c mid f endN → FinishAhead Q C mid endN) :
    FinishAhead Q C nd endN := by
  have hg := entry_noFinish hent hmk found
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
  | callHalt _ hg' hop next _ subrun =>
    cases Option.some.inj (hg'.symm.trans found)
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) next
      (subrun.finishAhead_of_tree hent hcalls hg (fun _ h => by cases h))
  | @callRet _ nx mid _ e' _ _ _ _ he hg' hop next burn subrun hstack cont =>
    cases Option.some.inj (hg'.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack := (List.cons.inj st).2.symm
    have midCtx := subrun.end_context.1.trans (parentNext_context next).1
    obtain ⟨S1, len, stack⟩ := hstack
    rw [enterStack] at stack
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) next
      (subrun.finishAhead_of_tree (endN := some mid) hent hcalls hg (fun _ h => by
        cases Option.some.inj h
        exact k nx mid subrun.toSpine burn.world_eq enterStack midCtx ⟨S1, len, stack⟩ cont))

/-- **Cross an internal helper with no finishing leaf**, the stack unread: the walk goes on at its
return node, in the caller's context. -/
theorem FinishAhead.callAny {c : Cert} {mask : List Bool} {nd : Frame.Run.Node}
    {f g : SFunc} {endN : Option Frame.Run.Node} {idx : Nat}
    (hent : entriesNoFinish calls c.prog mask = true) (hcalls : calls = true → ∀ x s, C x s)
    (hmk : mask.getD idx false = true) (found : c.prog[idx]? = some g)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN)
    (k : ∀ mid, SFunc.RunPrefix c mid f endN → mid.start.context = nd.start.context →
      FinishAhead Q C mid endN) :
    FinishAhead Q C nd endN := by
  have hg := entry_noFinish hent hmk found
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
  | callHalt _ hg' hop next _ subrun =>
    cases Option.some.inj (hg'.symm.trans found)
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) next
      (subrun.finishAhead_of_tree hent hcalls hg (fun _ h => by cases h))
  | @callRet _ nx mid _ e' _ _ _ _ he hg' hop next burn subrun hstack cont =>
    cases Option.some.inj (hg'.symm.trans found)
    have midCtx := subrun.end_context.1.trans (parentNext_context next).1
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) next
      (subrun.finishAhead_of_tree (endN := some mid) hent hcalls hg (fun _ h => by
        cases Option.some.inj h
        exact k mid cont midCtx))

/-- **Cross an internal helper with no finishing leaf that writes no world**, the stack unread: the
walk goes on at its return node, in the caller's context and world. -/
theorem FinishAhead.callKept {c : Cert} {mask wmask : List Bool} {nd : Frame.Run.Node}
    {f g : SFunc} {endN : Option Frame.Run.Node} {idx : Nat}
    (hent : entriesNoFinish calls c.prog mask = true) (hcalls : calls = true → ∀ x s, C x s)
    (hmk : mask.getD idx false = true) (hwent : entriesNoWorldWrite c.prog wmask = true)
    (hwm : wmask.getD idx false = true) (found : c.prog[idx]? = some g)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN)
    (k : ∀ mid, SFunc.RunPrefix c mid f endN → mid.start.context = nd.start.context →
      mid.start.state.world = nd.start.state.world → FinishAhead Q C mid endN) :
    FinishAhead Q C nd endN := by
  have hg := entry_noFinish hent hmk found
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
  | callHalt _ hg' hop next _ subrun =>
    cases Option.some.inj (hg'.symm.trans found)
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) next
      (subrun.finishAhead_of_tree hent hcalls hg (fun _ h => by cases h))
  | @callRet _ nx mid _ e' _ _ _ _ he hg' hop next burn subrun hstack cont =>
    cases Option.some.inj (hg'.symm.trans found)
    have midCtx := subrun.end_context.1.trans (parentNext_context next).1
    have midWorld := (subrun.toSpine.world_eq_of_entry hwent hwm found).trans burn.world_eq
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) next
      (subrun.finishAhead_of_tree (endN := some mid) hent hcalls hg (fun _ h => by
        cases Option.some.inj h
        exact k mid cont midCtx midWorld))

end

/-! ### Entering an internal helper -/

section

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {Q : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- Enter an internal helper, keeping its return continuation (`Ahead.enterCall`). -/
theorem FinishAhead.enterCall {idx : Nat} {g : SFunc} {ctx : CallContext} {mem : Memory} {W : World}
    {d : U256} {rest : List U256} (found : c.prog[idx]? = some g)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunPrefix c nx g ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunPrefix c mid f endN) → FinishAhead Q C nx ek) :
    FinishAhead Q C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := FinishAhead Q C) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) next
      (k _ none subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw) (fun _ h => by cases h))
  | @callRet _ nx mid _ e _ _ _ d _ hg hop next burn subrun _ cont =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := FinishAhead Q C) hop rfl (by intro h; cases h) next
      (k nx (some mid) subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw)
        (fun _ h => by cases Option.some.inj h; exact cont))

end

end Blanc.Lift
