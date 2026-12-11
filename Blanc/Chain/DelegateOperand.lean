import Blanc.Chain.CodeHistoryRoute

/-!
# A `DELEGATECALL`'s code address, from its target operand

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC pre-Cancun history, part 2 (b)). A lift
certificate states the target of a `DELEGATECALL` as an operand: the second stack word where the
instruction runs. `delegatecall_spawn_codeAddress`: without state gas, a `DELEGATECALL` whose
target operand is `t`, at an address holding non-designator code, spawns a child whose code address
is `t` (the EIP-7702 resolution follows a designator only).
-/

namespace Blanc.Chain

open Jaune

private def SpawnHas (P : Frame → Prop) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => P f

private theorem spawnHas_ofExcept {P : Frame → Prop} {H : Frame.State → Prop}
    {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk H (SpawnHas P) x) : SpawnHas P (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error => trivial
  | ok => exact h

private theorem prepareCall_has {P : Frame → Prop}
    (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfer static : Bool) (ii il oi ol : Nat)
    (code : ByteArray) (disabled : Bool)
    (h : P ⟨callMessage ctx gas value caller target codeAddress transfer static
      (s.memory.data.sliceD ii il 0) code disabled, s.withReturnData []⟩) :
    SpawnHas P (prepareCall.step ctx s gas value caller target codeAddress transfer static
      ii il oi ol code disabled) := by
  unfold prepareCall.step
  split
  · exact spawnHas_ofExcept (walkAny' fun _ => trivial)
  · exact h

private theorem accessDelegation_direct_address {rules : ForkRules} {s : Frame.State}
    {a : Address} {code : ByteArray} (hcode : s.code a = code) (hnd : ¬ isValidDelegation code) :
    (rules.accessDelegation s a).2.1 = a := by
  have hd : getDelegatedCodeAddress code = none := by
    unfold getDelegatedCodeAddress
    rw [ite_eq_right hnd]
  unfold ForkRules.accessDelegation
  split
  · unfold GasSchedule.accessDelegation
    simp only [hcode, hd]
  · rfl

local macro "operand_state" : tactic => `(tactic| first
  | assumption
  | (solve | simp only [WK, StateIs, accessDelegation_world, Frame.State.addAccessedAddress,
      Frame.State.withSubstate] at * <;> assumption)
  | exact True.intro)

local macro "operand_walk" : tactic => `(tactic| repeat' first
  | (refine Walk.bind (wk_pop (by operand_state)) ?_; intro ⟨_, _⟩ _; try dsimp only)
  | (refine Walk.bind (wk_popToAddress (by operand_state)) ?_; intro ⟨_, _⟩ _; try dsimp only)
  | (refine Walk.bind (wk_popToNat (by operand_state)) ?_; intro ⟨_, _⟩ _; try dsimp only)
  | (refine Walk.bind (wk_chargeGas _ (by operand_state)) ?_; intro _ _; try dsimp only)
  | (refine Walk.bind (Walk.assert (by operand_state)) ?_; intro _ _; try dsimp only)
  | (refine Walk.bind (wk_push _ (by operand_state)) ?_; intro _ _; try dsimp only)
  | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
  | simp only [bind_ok'']
  | exact True.intro
  | dsimp only
  | split)

/-- **A `DELEGATECALL` goes to its target operand**: without state gas, if the stack where it runs
is `gas :: t :: rest` and `t` holds non-designator code, the child it spawns has code address `t`. -/
theorem delegatecall_spawn_codeAddress {ctx : CallContext} {s : Frame.State} {f : Frame}
    {pending : Pending} (hn : ctx.block.rules.stateGas = none) {gas : U256} {t : Address}
    {rest : List U256} (hstack : s.machine.stack = gas :: t.toU256 :: rest) {code : ByteArray}
    (hcode : s.world.state.getCode t = code) (hnd : ¬ isValidDelegation code)
    (h : MessageOp.step ctx s .delegatecall = .spawn f pending) :
    f.message.codeAddress = some t := by
  let W := s.world.state
  let s1 := s.withMachine { s.machine with stack := t.toU256 :: rest }
  let s2 := s1.withMachine { s1.machine with stack := rest }
  have h1 : s.pop = .ok (gas, s1) := by
    unfold Frame.State.pop Frame.State.liftMachineValue Machine.pop
    rw [hstack]
  have h2 : s1.popToAddress = .ok (t, s2) := by
    unfold Frame.State.popToAddress Frame.State.liftMachineValue Machine.popToAddress Machine.pop
    dsimp only [s1, Frame.State.withMachine]
    rw [toAddress_toU256]
    rfl
  have hw : WK (StateIs W) s2 := rfl
  have hread (state : Frame.State) (hs : WK (StateIs W) state) : state.code t = code := by
    change state.world.state = W at hs
    change state.world.state.getCode t = code
    rw [hs, hcode]
  have key : SpawnHas (fun f => f.message.codeAddress = some t) (MessageOp.step ctx s .delegatecall) := by
    simp only [MessageOp.step, hn]
    rw [h1, bind_ok'']
    dsimp only
    rw [h2, bind_ok'']
    dsimp only
    apply spawnHas_ofExcept (H := WK (StateIs W))
    operand_walk
    all_goals
      apply prepareCall_has
      change some _ = some t
      rw [accessDelegation_direct_address (hread _ (by operand_state)) hnd]
  rw [h] at key
  exact key

end Blanc.Chain
