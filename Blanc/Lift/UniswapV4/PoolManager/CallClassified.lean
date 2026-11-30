import Blanc.Lift.UniswapV4.PoolManager.TransferSite
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn
import Blanc.Lift.UniswapV4.PoolManager.UnlockSite
import Blanc.Lift.UniswapV4.PoolManager.HookCallSite
import Blanc.Lift.UniswapV4.PoolManager.HookPackets

/-!
# A manager frame's children: classified, static, or at the two callback sites

Goal `blanc-uniswap-line-v1`, unit F6 (`RuleBook.CallFacts.classifies`), at frame level, for every
run of a manager frame (finished, reverted, halted or faulted), on a fork without state gas and
with the visits' memory potentials below `2 ^ 63`:

* `managerFrame_transfer_site`: the child of the `CALL` at `0x3341` matches `Sent.transfer`
  (`managerFrame_transfer_input` with the way into the branch, `transferBranch_pred`).
* `managerFrame_classified_cb`: every child is classified or static, except a non-static frame's
  `CALL` at `0x234b` (`unlockCallback`) or `0x3f37` (a hook callback). It extends
  `managerFrame_classified_off` (`CallSites.lean`) by the transfer site.
* `managerFrame_unlock_site`: the child of the `CALL` at `0x234b` matches `Sent.unlockCallback`
  of the frame's caller (`managerFrame_unlock_input`, `UnlockSite.lean`).
* `managerFrame_classified_hook`: every child is classified or static, except a non-static
  frame's `CALL` at `0x3f37` (a hook callback).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- **The ERC-20 `transfer` site is `Sent.transfer`**, in a non-static manager frame. -/
theorem managerFrame_transfer_site {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hrec : F.start.context.recipient = Blanc.V4.manager)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hns : F.start.context.isStatic = false) {v : Frame.Run.Visit} {sp : Spawn}
    (hx : v.node ∈ Frame.Run.spine F.run) (hp : v.node.start.pc = 0x3341)
    (hsp : spawnOf v = some sp) : ∃ role : Blanc.V4.Sent, role.Matches v sp := by
  have hctx : v.node.start.context = F.start.context := spine_context_of_mem hx
  have hin : ∀ z ∈ Frame.Run.spine F.run, z.start.pc = 0x32ea →
      ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some z ∧ y.start.pc = 0x3218 ∧
        ∃ t w rest, y.start.state.stack = t :: w :: rest ∧ t.toNat = 0x32ea ∧ w ≠ 0 :=
    fun z hz hzp => transferBranch_pred (by rw [hcode, code_eq_managerCode]) hpc hz hzp
  obtain ⟨recipient, amount, hk, htg, hne, hcal, hval, hst, hcd⟩ :=
    managerFrame_transfer_input hcode hpc hpot hin hx hp (by rw [hctx]; exact hn) hsp
  refine ⟨.transfer sp.child.message.context.recipient recipient amount,
    by rw [hctx]; exact hrec, by rw [hcal, hctx]; exact hrec, hk,
    sentOpcode_call (by rw [hctx]; exact hcode) (.inr (.inl hp)), ⟨htg, rfl⟩, hne,
    by rw [hst, hctx, hns], hval, hcd⟩

/-- **Every child of a manager frame is classified or static**, in every run, except a
non-static frame's `CALL` at `0x234b` (`unlockCallback`) or `0x3f37` (a hook callback). -/
theorem managerFrame_classified_cb {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hrec : F.start.context.recipient = Blanc.V4.manager)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ (v : Frame.Run.Visit) (sp : Spawn), v.node = x →
      spawnOf v = some sp →
      (∃ role : Blanc.V4.Sent, role.Matches v sp) ∨ sp.child.message.context.isStatic = true ∨
        (F.start.context.isStatic = false ∧ (x.start.pc = 0x234b ∨ x.start.pc = 0x3f37)) := by
  intro x hx v sp hv hsp
  rcases managerFrame_classified_off hcode hpc hn hrec x hx v sp hv hsp with h | h | ⟨hs, hp⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases hp with hp | hp | hp
    · subst hv
      exact .inl (managerFrame_transfer_site hcode hpc hn hrec hpot hs hx hp hsp)
    · exact .inr (.inr ⟨hs, .inl hp⟩)
    · exact .inr (.inr ⟨hs, .inr hp⟩)

/-- **The `unlockCallback` site is `Sent.unlockCallback`** of the frame's caller. -/
theorem managerFrame_unlock_site {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hrec : F.start.context.recipient = Blanc.V4.manager)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    {v : Frame.Run.Visit} {sp : Spawn} (hx : v.node ∈ Frame.Run.spine F.run)
    (hp : v.node.start.pc = 0x234b) (hsp : spawnOf v = some sp) :
    ∃ role : Blanc.V4.Sent, role.Matches v sp := by
  have hctx : v.node.start.context = F.start.context := spine_context_of_mem hx
  obtain ⟨hk, htg, hrc, hcal, hval, -, hsel⟩ :=
    managerFrame_unlock_input hcode hpc hpot hx hp (by rw [hctx]; exact hn) hsp
  refine ⟨.unlockCallback F.start.context.caller, by rw [hctx]; exact hrec,
    by rw [hcal, hctx]; exact hrec, hk,
    sentOpcode_call (by rw [hctx]; exact hcode) (.inr (.inr (.inl hp))), ⟨htg, hrc⟩,
    by rw [hctx], hval, hsel⟩

/-- **Every child of a manager frame is classified or static**, in every run, except a
non-static frame's `CALL` at `0x3f37` (a hook callback). -/
theorem managerFrame_classified_hook {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hrec : F.start.context.recipient = Blanc.V4.manager)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ (v : Frame.Run.Visit) (sp : Spawn), v.node = x →
      spawnOf v = some sp →
      (∃ role : Blanc.V4.Sent, role.Matches v sp) ∨ sp.child.message.context.isStatic = true ∨
        (F.start.context.isStatic = false ∧ x.start.pc = 0x3f37) := by
  intro x hx v sp hv hsp
  rcases managerFrame_classified_cb hcode hpc hn hrec hpot x hx v sp hv hsp with h | h | ⟨hs, hp⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases hp with hp | hp
    · subst hv
      exact .inl (managerFrame_unlock_site hcode hpc hn hrec hpot hx hp hsp)
    · exact .inr (.inr ⟨hs, hp⟩)

/-- A helper's packet determines the hook role of its spawned child. -/
theorem managerFrame_hook_site_of_packets {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hrec : F.start.context.recipient = Blanc.V4.manager)
    (packets : ∀ entry ∈ Frame.Run.spine F.run, entry.start.pc = 0x3f25 → HookPacketAtEntry entry)
    {v : Frame.Run.Visit} {sp : Spawn} (hx : v.node ∈ Frame.Run.spine F.run)
    (hp : v.node.start.pc = 0x3f37) (hsp : spawnOf v = some sp) :
    ∃ role : Blanc.V4.Sent, role.Matches v sp := by
  have hctx := spine_context_of_mem hx
  obtain ⟨entry, he, hepc, fields⟩ :=
    managerFrame_hook_input_from_entry hcode hpc hx hp (by rw [hctx]; exact hn) hsp
  obtain ⟨callback, target, data, ret, rest, hs, hsel, hkey⟩ := packets entry he hepc
  obtain ⟨hk, ht, hr, hcaller, hv, hcd⟩ := fields target data ret rest hs
  refine ⟨.hook (Blanc.V4.calldataKey sp.child.message.context.calldata 1) callback,
    by rw [hctx]; exact hrec, by rw [hcaller, hctx]; exact hrec, hk,
    sentOpcode_call (by rw [hctx]; exact hcode) (.inr (.inr (.inr hp))),
    ⟨?_, ?_⟩, hv, ?_, rfl⟩
  · rw [hcd, hkey]
    exact ht
  · rw [hcd, hkey]
    exact hr
  · rw [hcd]
    exact hsel

/-- Classify every outgoing child once the caller walks establish the hook packets. -/
theorem managerFrame_classified_of_hookPackets {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hrec : F.start.context.recipient = Blanc.V4.manager)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (packets : ∀ entry ∈ Frame.Run.spine F.run, entry.start.pc = 0x3f25 → HookPacketAtEntry entry) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ (v : Frame.Run.Visit) (sp : Spawn), v.node = x →
      spawnOf v = some sp → (∃ role : Blanc.V4.Sent, role.Matches v sp) ∨
        sp.child.message.context.isStatic = true := by
  intro x hx v sp hv hsp
  rcases managerFrame_classified_hook hcode hpc hn hrec hpot x hx v sp hv hsp with h | h | ⟨_, hp⟩
  · exact .inl h
  · exact .inr h
  · subst hv
    exact .inl (managerFrame_hook_site_of_packets hcode hpc hn hrec packets hx hp hsp)

/-- Every child of a manager frame matches a registered send role or is static. -/
theorem managerFrame_classified {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hrec : F.start.context.recipient = Blanc.V4.manager)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ (v : Frame.Run.Visit) (sp : Spawn), v.node = x →
      spawnOf v = some sp → (∃ role : Blanc.V4.Sent, role.Matches v sp) ∨
        sp.child.message.context.isStatic = true :=
  managerFrame_classified_of_hookPackets hcode hpc hn hrec hpot
    (managerFrame_hookPackets (hcode.trans code_eq_managerCode.symm) hpc hpot)

end Blanc.Lift.UniswapV4.PoolManager
