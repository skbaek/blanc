import Blanc.Chain.CodeHistoryTop

/-!
# Code routing of a nested call without state gas

CALL and STATICCALL use the selected recipient's code unless it designates a
delegate. CALLCODE and DELEGATECALL retain the caller's storage recipient.
-/

namespace Blanc.Chain

open Jaune

private def SpawnProperty (P : Frame → Prop) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => P f

private theorem spawnProperty_ofExcept {P : Frame → Prop} {H : Frame.State → Prop}
    {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk H (SpawnProperty P) x) : SpawnProperty P (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error => trivial
  | ok => exact h

private theorem prepareCall_property {P : Frame → Prop}
    (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfer static : Bool) (ii il oi ol : Nat)
    (code : ByteArray) (disabled : Bool)
    (h : P ⟨callMessage ctx gas value caller target codeAddress transfer static
      (s.memory.data.sliceD ii il 0) code disabled, s.withReturnData []⟩) :
    SpawnProperty P (prepareCall.step ctx s gas value caller target codeAddress transfer static
      ii il oi ol code disabled) := by
  unfold prepareCall.step
  split
  · exact spawnProperty_ofExcept (walkAny' fun _ => trivial)
  · exact h

private theorem accessDelegation_direct_code {rules : ForkRules} {s : Frame.State}
    {a : Address} {code : ByteArray} (hcode : s.code a = code) (hnd : ¬ isValidDelegation code) :
    (rules.accessDelegation s a).2.2.1 = code := by
  have hd : getDelegatedCodeAddress code = none := by
    unfold getDelegatedCodeAddress
    rw [ite_eq_right hnd]
  unfold ForkRules.accessDelegation
  split
  · unfold GasSchedule.accessDelegation
    simp only [hcode, hd]
  · exact hcode

local macro "route_state" : tactic => `(tactic| first
  | assumption
  | (solve | simp only [WK, StateIs, accessDelegation_world, Frame.State.addAccessedAddress,
      Frame.State.withSubstate] at * <;> assumption)
  | exact True.intro)

local macro "route_walk" : tactic => `(tactic| repeat' first
  | (refine Walk.bind (wk_pop (by route_state)) ?_; intro ⟨_, _⟩ _; try dsimp only)
  | (refine Walk.bind (wk_popToAddress (by route_state)) ?_; intro ⟨_, _⟩ _; try dsimp only)
  | (refine Walk.bind (wk_popToNat (by route_state)) ?_; intro ⟨_, _⟩ _; try dsimp only)
  | (refine Walk.bind (wk_chargeGas _ (by route_state)) ?_; intro _ _; try dsimp only)
  | (refine Walk.bind (Walk.assert (by route_state)) ?_; intro _ _; try dsimp only)
  | (refine Walk.bind (wk_push _ (by route_state)) ?_; intro _ _; try dsimp only)
  | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
  | simp only [bind_ok'']
  | exact True.intro
  | dsimp only
  | split)

local macro "direct_routing" name:ident " for " op:term : command =>
  `(private theorem $name (ctx : CallContext) {s : Frame.State} {W : State} {a : Address}
      {code : ByteArray} (hw : WK (StateIs W) s) (hcode : W.getCode a = code)
      (hnd : ¬ isValidDelegation code) (hn : ctx.block.rules.stateGas = none) :
      SpawnProperty (fun f => f.message.context.recipient = a → f.message.context.code = code)
        (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step, hn]
    apply spawnProperty_ofExcept (H := WK (StateIs W))
    have hread (state : Frame.State) (hs : WK (StateIs W) state) : state.code a = code := by
      change state.world.state = W at hs
      change state.world.state.getCode a = code
      rw [hs, hcode]
    route_walk
    all_goals
      apply prepareCall_property
      intro h
      change _ = a at h
      subst a
      apply accessDelegation_direct_code _ hnd
      apply hread
      route_state)

direct_routing message_call_direct_code for .call
direct_routing message_staticcall_direct_code for .staticcall

local macro "inherited_routing" name:ident " for " op:term : command =>
  `(private theorem $name (ctx : CallContext) (s : Frame.State) (hn : ctx.block.rules.stateGas = none) :
      SpawnProperty (fun f => f.message.context.recipient = ctx.recipient) (MessageOp.step ctx s $op) := by
    have hw : WK (fun _ _ => True) s := trivial
    simp only [MessageOp.step, hn]
    apply spawnProperty_ofExcept (H := WK (fun _ _ => True))
    route_walk
    all_goals
      apply prepareCall_property
      rfl)

inherited_routing message_callcode_recipient for .callcode
inherited_routing message_delegatecall_recipient for .delegatecall

/-- A delegate call enters without a value move and keeps the parent block. -/
theorem delegatecall_spawn_fields {ctx : CallContext} {s : Frame.State} {f : Frame}
    {pending : Pending} (hn : ctx.block.rules.stateGas = none)
    (spawn : MessageOp.step ctx s .delegatecall = .spawn f pending) :
    f.message.kind = .call ∧ f.message.transfersValue = false ∧ f.message.context.block = ctx.block := by
  have post : SpawnProperty (fun child => child.message.kind = .call ∧
      child.message.transfersValue = false ∧ child.message.context.block = ctx.block)
      (MessageOp.step ctx s .delegatecall) := by
    have hw : WK (fun _ _ => True) s := trivial
    simp only [MessageOp.step, hn]
    apply spawnProperty_ofExcept (H := WK (fun _ _ => True))
    route_walk
    all_goals
      apply prepareCall_property
      exact ⟨rfl, rfl, rfl⟩
  rw [spawn] at post
  exact post

/-- The code a call-family child runs is the code stored at the address delegation resolution
selects, whether or not that resolution followed a designator. -/
private theorem accessDelegation_code_resolved (rules : ForkRules) (s : Frame.State) (adr : Address) :
    (rules.accessDelegation s adr).2.2.1 = s.code (rules.accessDelegation s adr).2.1 := by
  unfold ForkRules.accessDelegation
  split
  · unfold GasSchedule.accessDelegation
    dsimp only
    split <;> rfl
  · rfl

local macro "codeAddress_routing" name:ident " for " op:term : command =>
  `(private theorem $name (ctx : CallContext) {s : Frame.State} {W : State} {t : Address}
      {code : ByteArray} (hw : WK (StateIs W) s) (hcode : W.getCode t = code)
      (hn : ctx.block.rules.stateGas = none) :
      SpawnProperty (fun f => f.message.codeAddress = some t → f.message.context.code = code)
        (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step, hn]
    apply spawnProperty_ofExcept (H := WK (StateIs W))
    have hread (state : Frame.State) (hs : WK (StateIs W) state) : state.code t = code := by
      change state.world.state = W at hs
      change state.world.state.getCode t = code
      rw [hs, hcode]
    route_walk
    all_goals
      apply prepareCall_property
      intro h
      have h' := Option.some.inj h
      rw [accessDelegation_code_resolved]
      change Frame.State.code _ _ = _
      rw [h']
      apply hread
      route_state)

codeAddress_routing message_callcode_codeAddress_code for .callcode
codeAddress_routing message_delegatecall_codeAddress_code for .delegatecall

private theorem ofHalt_not_spawn (pc : Nat) (result : Except (ExceptionalHalt × Frame.State) Frame.State)
    (child : Frame) (pending : Pending) (dest : Nat) :
    Step.ofHalt pc result ≠ .spawn child pending dest := by
  cases result <;> intro h <;> cases h

/-- A spawned delegate call inherits the recipient whose storage the parent is executing in. -/
theorem delegatecall_spawn_recipient {ctx : CallContext} {s : Frame.State} {f : Frame}
    {pending : Pending} (hn : ctx.block.rules.stateGas = none)
    (spawn : MessageOp.step ctx s .delegatecall = .spawn f pending) :
    f.message.context.recipient = ctx.recipient := by
  have kept := message_delegatecall_recipient ctx s hn
  rw [spawn] at kept
  exact kept

/-- The first opcode of a spawning step and the exact message operation producing it. -/
theorem spawn_opcode {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f p pc)) :
    ∃ op, r.getOp = some (.next (.message op)) ∧ MessageOp.step r.context r.state op = .spawn f p := by
  unfold step at hs
  split at hs
  · cases hs
  · rename_i n hop
    have h := Except.ok.inj hs
    cases n with
    | message op =>
      refine ⟨op, hop, ?_⟩
      simp only [NextOp.step] at h
      cases hm : MessageOp.step r.context r.state op with
      | done result => rw [hm] at h; exact (ofHalt_not_spawn _ _ _ _ _ h).elim
      | spawn child pending => rw [hm] at h; cases h; rfl
    | push | plain | dupn | swapn | exchange =>
      exact (ofHalt_not_spawn _ _ _ _ _ h).elim
  · have h := Except.ok.inj hs
    unfold Step.ofJump at h
    split at h <;> cases h
  · rename_i op _
    cases he : HaltOp.step r.context r.state op <;> rw [he] at hs <;> cases hs

/-- A call can use the ordinary recipient route even when the stored code is empty.
The call kind rules out creation independently of the recipient's initial code. -/
theorem spawn_call_code_at_recipient {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {a : Address} {code : ByteArray} (hs : step r = .ok (.spawn f p pc))
    (hn : r.context.block.rules.stateGas = none) (ha : f.message.context.recipient = a)
    (hkind : f.message.kind = .call) (hc : r.state.world.state.getCode a = code)
    (hnd : ¬ isValidDelegation code)
    (hcall : r.context.recipient = a → r.getOp ≠ some (.next (.message .callcode)))
    (hdelegate : r.context.recipient = a → r.getOp ≠ some (.next (.message .delegatecall))) :
    f.message.context.code = code := by
  obtain ⟨op, hop, ho⟩ := spawn_opcode hs
  cases op with
  | call =>
    have h := @message_call_direct_code r.context r.state r.state.world.state a code rfl hc hnd hn
    rw [ho] at h
    exact h ha
  | staticcall =>
    have h := @message_staticcall_direct_code r.context r.state r.state.world.state a code rfl hc hnd hn
    rw [ho] at h
    exact h ha
  | callcode =>
    have h := message_callcode_recipient r.context r.state hn
    rw [ho] at h
    exact (hcall (h.symm.trans ha) hop).elim
  | delegatecall =>
    have h := message_delegatecall_recipient r.context r.state hn
    rw [ho] at h
    exact (hdelegate (h.symm.trans ha) hop).elim
  | create =>
    have h := message_create_kind r.context r.state
    rw [ho] at h
    cases h.symm.trans hkind
  | create2 =>
    have h := message_create2_kind r.context r.state
    rw [ho] at h
    cases h.symm.trans hkind

/-- A spawned child's code agrees with the code of its recipient when the recipient holds
nonempty nondelegating code and its caller does not delegate that account's context. -/
theorem spawn_code_at_recipient {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {a : Address} {code : ByteArray} (hs : step r = .ok (.spawn f p pc))
    (hn : r.context.block.rules.stateGas = none) (ha : f.message.context.recipient = a)
    (hsize : code.size ≠ 0) (hc : r.state.world.state.getCode a = code)
    (hnd : ¬ isValidDelegation code)
    (hcall : r.context.recipient = a → r.getOp ≠ some (.next (.message .callcode)))
    (hdelegate : r.context.recipient = a → r.getOp ≠ some (.next (.message .delegatecall))) :
    f.message.context.code = code := by
  have hnz : (r.state.world.state.get a).code.size ≠ 0 := by
    change (r.state.world.state.getCode a).size ≠ 0
    rwa [hc]
  have hkind : f.message.kind = .call := (create_recipient_ne hs hnz).resolve_right (fun h => h ha)
  exact spawn_call_code_at_recipient hs hn ha hkind hc hnd hcall hdelegate

/-- **A delegating spawn**: a `DELEGATECALL` or `CALLCODE` child keeps its caller's storage
recipient and runs the code stored, where it is spawned, at its code address. -/
theorem delegate_spawn_route {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f p pc)) (hn : r.context.block.rules.stateGas = none)
    (hop : r.getOp = some (.next (.message .delegatecall)) ∨
      r.getOp = some (.next (.message .callcode))) :
    f.message.context.recipient = r.context.recipient ∧
      ∀ t, f.message.codeAddress = some t →
        f.message.context.code = r.state.world.state.getCode t := by
  obtain ⟨op, hop', ho⟩ := spawn_opcode hs
  rcases hop with h | h <;> rw [h] at hop' <;> cases hop'
  · refine ⟨?_, fun t ht => ?_⟩
    · have k := message_delegatecall_recipient r.context r.state hn
      rw [ho] at k
      exact k
    · have k := @message_delegatecall_codeAddress_code r.context r.state r.state.world.state t _ rfl
        rfl hn
      rw [ho] at k
      exact k ht
  · refine ⟨?_, fun t ht => ?_⟩
    · have k := message_callcode_recipient r.context r.state hn
      rw [ho] at k
      exact k
    · have k := @message_callcode_codeAddress_code r.context r.state r.state.world.state t _ rfl
        rfl hn
      rw [ho] at k
      exact k ht

end Blanc.Chain
