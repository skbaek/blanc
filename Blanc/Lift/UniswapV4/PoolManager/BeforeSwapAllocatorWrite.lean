import Blanc.Lift.UniswapV4.PoolManager.CallSites

/-! # The packet allocator's final memory write -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def allocatorWritePreds : List (Nat × Nat) := [(0x2e6e, 0x2e6d), (0x2e6d, 0x2e6b)]

private theorem allocatorWritePreds_ok :
    startsAllAt (predOkT allocatorWritePreds) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- Immediately before returning, the allocator writes its new free-memory pointer to word 64. -/
theorem packetAllocator_return_write {F returned : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hr : returned ∈ Frame.Run.spine F.run) (hreturned : returned.start.pc = 0x2e6e) :
    ∃ before ∈ Frame.Run.spine F.run, before.start.pc = 0x2e6b ∧
      ∀ (ptr : U256) (rest : List U256), before.start.state.stack = ptr :: rest →
        returned.start.state.stack = rest ∧
        returned.start.state.memory = before.start.state.memory.write 64 ptr.toBytes := by
  obtain ⟨store, hstore, storeNext, storePc, storeCode⟩ :=
    spine_backT allocatorWritePreds_ok hcode hpc hr hreturned
      (by decide) (p0 := 0x2e6d) ⟨by decide, by decide +kernel⟩
  obtain ⟨before, hbefore, pushNext, pushPc, pushCode⟩ :=
    spine_backT allocatorWritePreds_ok hcode hpc hstore storePc
      (by decide) (p0 := 0x2e6b) ⟨by decide, by decide +kernel⟩
  refine ⟨before, hbefore, pushPc, ?_⟩
  intro ptr rest stack
  have pushRun := run_of_parentNext pushNext pushCode
    (n := .push [0x40] (by decide)) (by rw [pushPc]; decide +kernel)
  have push := step_push pushRun
  have storeStack : store.start.state.stack = (64 : U256) :: ptr :: rest := by
    rw [push.1, stack]
    rfl
  have storeRun := run_of_parentNext storeNext storeCode
    (n := .plain .mstore) (by rw [storePc]; decide +kernel)
  obtain ⟨resultStack, resultMemory, _⟩ := step_mstore storeStack storeRun
  have offset : (64 : U256).toNat = 64 := by decide
  exact ⟨resultStack, by rw [resultMemory, push.2.1, offset]⟩

end Blanc.Lift.UniswapV4.PoolManager
