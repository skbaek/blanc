import Blanc.Chain.FrameFacts
import Blanc.Chain.History

/-!
# A static call keeps every protected account, at the call site

General facts about Jaune's calls (goal `blanc-uniswap-line-v1`, episode
mac-uni-owed-a-20261128), stated for any frame step, not for a contract:

* `create_spawn_not_static`: a creation child is never static (`createMessage` clears the flag),
  so a static child is a call;
* `static_child_keeps`: a static child that succeeds, whether it finished at entry or ran code,
  hands back a world that keeps, from the child's entered world, the whole transient storage and
  the storage, code and nonce of every account protected there (`ProtectedKept`). This is
  `static_run_keeps` (J2's proved form) carried across the child's entry (a value transfer keeps
  protected accounts) and its settlement (a call's settlement keeps the exit world);
* `spawnOf_valid`: what a history visit's spawn (`spawnOf`) records is such a call step.

The **strong form** (every account the child touches, protected or not) is not proved here; see
`Blanc/Uniswap/V4/Proof/OwedStatic.lean` for what it needs.
-/

namespace Blanc.Chain

open Jaune

/-! ## A creation child is not static -/

/-- What a message operation's spawn says of its static flag: a creation child is not static. -/
def CreateNotStaticPost : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.kind = .create → f.message.context.isStatic = false

theorem createNotStatic_ofExcept {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk (fun _ => True) CreateNotStaticPost x) : CreateNotStaticPost (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error p => trivial
  | ok o => exact hx

theorem prepareCall_createNotStatic (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) (code : ByteArray) (disablePrecompiles : Bool) :
    CreateNotStaticPost (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · apply createNotStatic_ofExcept
    exact walkAny' fun _ => trivial
  · intro hk; cases hk

theorem prepareCallAmsterdam_createNotStatic (ctx : CallContext) (state : StateGasRules)
    (s : Frame.State) (gas reservoir : Nat) (value : U256) (caller target codeAddress : Address)
    (transfersValue isStaticcall : Bool) (inputIndex inputSize outputIndex outputSize : Nat)
    (code : ByteArray) (disablePrecompiles newAccountCharged insufficientBalance : Bool) :
    CreateNotStaticPost (prepareCallAmsterdam.step ctx state
      s gas reservoir value caller target codeAddress transfersValue isStaticcall inputIndex
      inputSize outputIndex outputSize code disablePrecompiles newAccountCharged insufficientBalance) := by
  unfold prepareCallAmsterdam.step
  split
  · apply createNotStatic_ofExcept
    exact walkAny' fun _ => trivial
  · intro hk; cases hk

theorem prepareCreate_createNotStatic (ctx : CallContext) (s : Frame.State) (endowment : U256)
    (address : Address) (offset size : Nat) :
    CreateNotStaticPost (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply createNotStatic_ofExcept
  refine walkAny' fun _ => ?_
  refine walkAny' fun _ => ?_
  dsimp only
  split
  · exact walkAny' fun _ => trivial
  · split
    · exact walkAny' fun _ => trivial
    · intro _; rfl

theorem prepareCreateAmsterdam_createNotStatic (ctx : CallContext) (rules : StateGasRules)
    (s : Frame.State) (endowment : U256) (address : Address) (offset size : Nat) :
    CreateNotStaticPost (prepareCreateAmsterdam.step ctx rules s endowment address offset size) := by
  unfold prepareCreateAmsterdam.step
  apply createNotStatic_ofExcept
  dsimp only
  split
  · exact walkAny' fun _ => trivial
  · have jp : ∀ u : Frame.State, Walk (fun _ => True) CreateNotStaticPost
        (match u.withholdCreateGas with
        | (createGas, s_2) =>
          if (s_2.account address).nonce ≠ 0 ∨ (s_2.account address).code.size ≠ 0 then do
            let s ← Frame.State.push 0 (s_2.incrementNonce ctx.recipient)
            pure (MessageOp.Outcome.done (Except.ok s))
          else
            match s_2.drainStateGasReservoir with
            | (reservoir, s_3) =>
              pure (MessageOp.Outcome.spawn
                { message := { createMessage ctx createGas endowment address
                    (s.memory.data.sliceD offset size 0) with stateGasGrant := reservoir },
                  checkpoint := s_3.incrementNonce ctx.recipient }
                ⟨.create address, decide (((Frame.State.recordAccountRead ctx.block.rules address
                  ((Frame.State.recordAccountRead ctx.block.rules ctx.recipient
                    (s.withReturnData [])).addAccessedAddress address)).account address).isEmpty)⟩)) := by
      intro u
      split
      split
      · exact walkAny' fun _ => trivial
      · split
        intro _; rfl
    split
    · exact walkAny' fun u => jp u
    · exact walkAny' fun u => jp u

local macro "create_static_walk" : tactic => `(tactic| repeat' (first
  | (with_reducible apply walkAny'; intro a; try (guard_hyp a : _ × _; rcases a with ⟨_, _⟩); try dsimp only)
  | (exact prepareCall_createNotStatic ..)
  | (exact prepareCallAmsterdam_createNotStatic ..)
  | (exact prepareCreate_createNotStatic ..)
  | (exact prepareCreateAmsterdam_createNotStatic ..)
  | (with_reducible apply createNotStatic_ofExcept)
  | (exact (trivial : True))
  | trivial
  | split))

theorem MessageOp.step_createNotStatic (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp) :
    CreateNotStaticPost (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step]
  all_goals create_static_walk

/-- **A creation child is never static**, so a static child is a call. -/
theorem create_spawn_not_static {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hk : child.message.kind = .create) :
    child.message.context.isStatic = false := by
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have h := MessageOp.step_createNotStatic r.context r.state x
  rw [hx] at h
  exact h hk

/-- A static child of a step is a call. -/
theorem static_spawn_call {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hst : child.message.context.isStatic = true) :
    child.message.kind = .call := by
  cases hk : child.message.kind with
  | call => rfl
  | create => rw [create_spawn_not_static hs hk] at hst; cases hst

/-! ## A static child keeps the protected accounts -/

/-- **A static call keeps every protected account, from its entered world.** For a child spawned
by a step, that finished at entry with `res` or ran code (`cr`, its run to `raw`) and settled to
`res`: when it is static and `res` is a success with world `w'`, `w'` keeps, from the child's entered
world, the transient storage and every protected account's storage, code and nonce. -/
theorem static_child_keeps {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hst : child.message.context.isStatic = true)
    {res : Except Fault Frame.Result}
    (hrun : enter child = .done res ∨
      ∃ (cr : Frame.Running) (raw : Except Fault Frame.Exit), Nonempty (Frame.Run cr (.exit raw)) ∧
        enter child = .run cr ∧ res = raw >>= settle child)
    {out : Bytes} {gas : Nat} {sg : StateGasMeter} {w' : World} {sub : Substate} {trail : Trail}
    (hres : res = .ok (.success out gas sg w' sub trail)) :
    ProtectedKept child.enteredWorld w' := by
  have hk := static_spawn_call hs hst
  have hent : child.enteredWorld = child.checkpoint.world := by
    unfold Frame.enteredWorld; rw [hk]
  rw [hent]
  rcases hrun with hd | ⟨cr, raw, ⟨t⟩, he, hr⟩
  · subst hres
    exact transfer_protectedKept ((enter_call_world hk).2 out gas sg w' sub trail hd)
  · have hentry := transfer_protectedKept ((enter_call_world hk).1 cr he)
    have hcst : cr.context.isStatic = true := by rw [Frame.enter_run_context he]; exact hst
    rw [hres] at hr
    obtain ⟨e, hraw, hsettle⟩ := Except.bind_eq_ok hr.symm
    rw [(settle_world hsettle).1 hk]
    exact hentry.trans (static_run_keeps cr raw t hcst e hraw)

/-- **What a visit's spawn records** (`spawnOf`): the visit's step spawned the child, which
finished at entry with the spawn's result or ran code and settled to it. -/
theorem spawnOf_valid {v : Frame.Run.Visit} {sp : Spawn} (h : spawnOf v = some sp) :
    (∃ p pc, step v.node.start = .ok (.spawn sp.child p pc)) ∧
      (enter sp.child = .done sp.result ∨
        ∃ (cr : Frame.Running) (raw : Except Fault Frame.Exit), Nonempty (Frame.Run cr (.exit raw)) ∧
          enter sp.child = .run cr ∧ sp.result = raw >>= settle sp.child) := by
  rcases v with ⟨⟨start, exit, run⟩, path, kept, frameStart, enclosing⟩
  cases run with
  | halt hs => simp only [spawnOf, Frame.Run.Node.head, reduceCtorEq] at h
  | next hs rest => simp only [spawnOf, Frame.Run.Node.head, reduceCtorEq] at h
  | callDone hs he hr rest =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at h
    subst h
    exact ⟨⟨_, _, hs⟩, .inl he⟩
  | callRan hs he t hr rest =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at h
    subst h
    exact ⟨⟨_, _, hs⟩, .inr ⟨_, _, ⟨t⟩, he, rfl⟩⟩
  | callDoneEnd hs he hr =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at h
    subst h
    exact ⟨⟨_, _, hs⟩, .inl he⟩
  | callRanEnd hs he t hr =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at h
    subst h
    exact ⟨⟨_, _, hs⟩, .inr ⟨_, _, ⟨t⟩, he, rfl⟩⟩

/-- **A visit's static spawn keeps the protected accounts** (`spawnOf` form of
`static_child_keeps`). -/
theorem spawnOf_static_keeps {v : Frame.Run.Visit} {sp : Spawn} (h : spawnOf v = some sp)
    (hst : sp.child.message.context.isStatic = true)
    {out : Bytes} {gas : Nat} {sg : StateGasMeter} {w' : World} {sub : Substate} {trail : Trail}
    (hres : sp.result = .ok (.success out gas sg w' sub trail)) :
    ProtectedKept sp.child.enteredWorld w' := by
  obtain ⟨⟨_, _, hs⟩, hrun⟩ := spawnOf_valid h
  exact static_child_keeps hs hst hrun hres

/-- **A run's static call keeps the protected accounts** (`Frame.Run.calls` form). -/
theorem call_static_keeps {r : Frame.Running} {o : Except Fault Frame.Exit} {t : Frame.Run r (.exit o)}
    {c : Frame.Run.Call} (hc : c ∈ Frame.Run.calls t) (hst : c.child.message.context.isStatic = true)
    {out : Bytes} {gas : Nat} {sg : StateGasMeter} {w' : World} {sub : Substate} {trail : Trail}
    (hres : c.result = .ok (.success out gas sg w' sub trail)) :
    ProtectedKept c.child.enteredWorld w' := by
  obtain ⟨⟨_, _, hs⟩, hran⟩ := Frame.Run.calls_valid hc
  refine static_child_keeps hs hst ?_ hres
  cases hcr : c.ran with
  | none => rw [hcr] at hran; exact .inl hran
  | some n => rw [hcr] at hran; exact .inr ⟨n.start, n.exit, ⟨n.run⟩, hran.1, hran.2⟩

end Blanc.Chain
