import Blanc.Lift.UniswapV4.PoolManager.DonateEntry
import Blanc.Lift.CallBoundary
import Blanc.Chain.FrameFacts

/-! The child of the call instruction inside the inner donation hook helper, and the packet selector. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private theorem nodeSpawn_step {nd : Frame.Run.Node} {sp : Spawn} (hsp : nodeSpawn nd = some sp) :
    ∃ pending pc, step nd.start = .ok (.spawn sp.child pending pc) := by
  rcases nd with ⟨start, out, run⟩
  cases run <;> simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at hsp
  all_goals
    obtain ⟨rfl⟩ := Option.some.inj hsp
    exact ⟨_, _, by assumption⟩

/-- The exact child at a donation hook site receives the zero-value call packet in this node's
memory and starts from this node's world. -/
theorem donate_hook_child {nd : Frame.Run.Node} {sp : Spawn}
    {g target input size : U256} {rest : List U256} {mem : Memory}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)))
    (hst : nd.start.state.stack = g :: target :: 0 :: input :: size :: 0 :: 0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hn : nd.start.context.block.rules.stateGas = none)
    (hsp : nodeSpawn nd = some sp) :
    sp.child.message.context.recipient = target.toAddress ∧
      sp.child.message.context.value = 0 ∧
      sp.child.message.context.calldata = (mem.read input.toNat size.toNat).1 ∧
      sp.child.enteredWorld = nd.start.state.world := by
  obtain ⟨pending, pc, hstep⟩ := nodeSpawn_step hsp
  rw [step_of_next hop] at hstep
  have hout := Except.ok.inj hstep
  dsimp only [NextOp.step] at hout
  have hcall : MessageOp.step nd.start.context nd.start.state .call = .spawn sp.child pending := by
    cases h : MessageOp.step nd.start.context nd.start.state .call with
    | done ex =>
      rw [h] at hout
      cases ex with
      | error e => cases e; cases hout
      | ok post => cases hout
    | spawn child pend =>
      rw [h] at hout
      cases hout
      rfl
  obtain ⟨_, _, _, htarget, hvalue, hcd, hw, _, _, _, _⟩ :=
    message_step_spawn_eq_of_call hst hn hcall
  refine ⟨htarget, hvalue, ?_, hw⟩
  rw [hcd, Memory.read_eq_of_agreeOn (hm.agreeOn _ _)]

/-- The packet's selector is the first four bytes, including when the next field shares the
first memory word. -/
theorem donate_hook_packet_selector {mem : Memory} {off size : Nat} {sel : Bytes}
    (hsize : 4 ≤ size) (hp : (mem.read off 4).1 = sel) :
    calldataSelector (mem.read off size).1 = (Bytes.toU256 sel).toNat := by
  have hlen := Memory.read_length mem off 4
  have hs : (mem.read off size).1 = (mem.read off 4).1 ++ (mem.read (off + 4) (size - 4)).1 := by
    rw [← Memory.read_append, Nat.add_sub_of_le hsize]
  unfold calldataSelector
  rw [hs, List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
    List.take_of_length_le (Nat.le_of_eq hlen), hp]

end Blanc.Lift.UniswapV4.PoolManager
