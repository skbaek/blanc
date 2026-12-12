import Blanc.Chain.EcrecoverResult
import Blanc.Chain.SpineCallRecord
import Blanc.Lift.SpineCall
import Blanc.Lift.StaticCallRoute
import Blanc.Composition.Uniswap.V4.Usdc.FrameInterface

/-! # The result of USDC's recovery call

The precompile either leaves a cleared output word at zero or fills it
with an address. In the second case the call record supplies the witness
required by the history argument for any nonzero signer. -/

namespace Blanc.V4.Usdc.Authorization

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline

private theorem recoveryRules {fork : Fork} (scope : UsdcForkScope fork) :
    fork.ruleSet.stateGas = none ∧ fork.ruleSet.delegationEnabled = false ∧
    fork.ruleSet.isPrecompile 1 := by
  simp only [UsdcForkScope, usdcForks, List.mem_cons, List.not_mem_nil, or_false] at scope
  rcases scope with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

variable {F x y : Frame.Run.Node} {s : Spawn}

theorem recoveryBytes (scope : UsdcForkScope x.start.context.block.fork)
    (asUsdc : RunsAs usdc x.start.context = true)
    (mem : x ∈ Frame.Run.spine F.run) (op : x.start.getOp = some (.next (.message .staticcall)))
    (spawn : nodeSpawn x = some s) (kind : s.child.message.kind = .call)
    (target : s.child.message.context.recipient = 1)
    {out : Bytes} {gas : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (success : s.result = .ok (.success out gas meter w sub trail)) :
    out = [] ∨ ∃ a, out = addrWord a ∧ (a ≠ 0 → RecoveredTo F a) := by
  obtain ⟨c, found, site, child, result⟩ := spine_call_record mem spawn
  obtain ⟨legacy, direct, native⟩ := recoveryRules scope
  obtain ⟨code, done, dispatch⟩ := staticcall_precompile (F := F) found
    (by rw [site]; exact op) (by rw [site]; exact legacy) (by rw [site]; exact direct)
    (by rw [site, child, target]; exact native)
  rw [child, target] at code dispatch
  rw [child, result, success] at done
  rcases enter_ecrecover_output kind code dispatch done with empty | ⟨a, bytes⟩
  · exact .inl empty
  refine .inr ⟨a, bytes, fun ne => ⟨c, found, by rw [site]; exact asUsdc,
    by rw [child]; exact code, ⟨gas, meter, w, sub, trail, ?_⟩, ne⟩⟩
  rw [result, success, bytes, addrWord]

theorem recoveryWord {gas target ii size oi os : U256} {rest : List U256}
    (scope : UsdcForkScope x.start.context.block.fork)
    (asUsdc : RunsAs usdc x.start.context = true)
    (mem : x ∈ Frame.Run.spine F.run) (op : x.start.getOp = some (.next (.message .staticcall)))
    (next : x.parentNext = some y)
    (args : x.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (one : target.toAddress = 1) (word : os.toNat = 32)
    (zero : x.start.state.memory.wordAt oi.toNat = 0) :
    y.start.state.stack = 0 :: rest ∨
    y.start.state.stack = 1 :: rest ∧
      (y.start.state.memory.wordAt oi.toNat = 0 ∨
        ∃ a, y.start.state.memory.wordAt oi.toNat = a.toU256 ∧ RecoveredTo F a) := by
  rcases staticCallNode_effects op next (recoveryRules scope).1 args with
    ⟨fail, _⟩ | ⟨sp, spawn, kind, _, _, dest, _, _, stack, memory, _, _, _, _, result⟩
  · exact .inl fail
  refine .inr ⟨stack, ?_⟩
  rw [memory, word]
  rcases recoveryBytes scope asUsdc mem op spawn kind (dest.trans one) result with
    empty | ⟨a, bytes, recovered⟩
  · left
    rw [empty, List.take_nil, Memory.wordAt_write_disjoint _ oi.toNat oi.toNat [] (.inl (Nat.le_refl _))]
    refine Eq.trans (Memory.wordAt_eq_of_agreeOn ?_) zero
    intro j _ _
    exact Memory.byteAt_extends _ _ _
  · rw [bytes, addrWord, List.take_of_length_le (by rw [U256.length_toBytes]), Memory.wordAt_write_self]
    by_cases ne : a = 0
    · exact .inl (by rw [ne]; rfl)
    · exact .inr ⟨a, rfl, recovered ne⟩

end Blanc.V4.Usdc.Authorization
