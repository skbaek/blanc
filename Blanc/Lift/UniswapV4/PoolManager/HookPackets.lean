import Blanc.Lift.UniswapV4.PoolManager.AfterHookPackets
import Blanc.Lift.UniswapV4.PoolManager.AfterLiquidityHookPacket
import Blanc.Lift.UniswapV4.PoolManager.AfterSwapHookPacket
import Blanc.Lift.UniswapV4.PoolManager.BeforeLiquidityDonateFinalizer
import Blanc.Lift.UniswapV4.PoolManager.BeforeLiquidityHookPacket
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapHookPacket
import Blanc.Lift.UniswapV4.PoolManager.DonateHookPacket
import Blanc.Lift.UniswapV4.PoolManager.HookCallIn
import Blanc.Lift.UniswapV4.PoolManager.InitHookAssembly

/-! # Recover the hook packet at every entry into the manager's hook helper -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem directHook_packet_at_entry {F alloc entry : Frame.Run.Node}
    {ptr size saved dest newPtr : U256} {stack : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (ha : alloc ∈ Frame.Run.spine F.run) (hpAlloc : alloc.start.pc = 0x1f61)
    (hpEntry : entry.start.pc = 0x3f25)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (allocStack : alloc.start.state.stack = dest :: ptr :: size :: saved :: stack)
    (entryStack : entry.start.state.stack = stack)
    (allocMem : entry.start.state.memory.ByteEq (alloc.start.state.memory.write 64 newPtr.toBytes))
    (entryReach : entry ∈ Frame.Run.spine alloc.run) :
    HookPacketAtEntry entry := by
  obtain ⟨origin, ho, hpOrigin, _, _, _, _, _, originStack, packetStack, dataBound, finalMem, reaches⟩ :=
    directHook_packet_of_allocator hcode hpc ha hpAlloc hpot allocStack entryStack allocMem entryReach
  obtain ⟨call, hc, k, inner, body, site, enters, found, run, steps, frame⟩ :=
    origin_1f36_callee hcode hpc ho hpOrigin
  simp only [origin1f36Sites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with added | removed | afterDonate | beforeDonate
  · exact beforeLiquidity_packet_of_finalizer (add := true) hcode hpc hpEntry hpot
      ⟨call, hc, k, inner, body, List.mem_singleton.mpr added, enters, found, run, steps, frame⟩
      originStack packetStack dataBound finalMem reaches
  · exact beforeLiquidity_packet_of_finalizer (add := false) hcode hpc hpEntry hpot
      ⟨call, hc, k, inner, body, List.mem_singleton.mpr removed, enters, found, run, steps, frame⟩
      originStack packetStack dataBound finalMem reaches
  · exact donate_packet_of_finalizer (after := true) hcode hpc hpEntry hpot
      ⟨call, hc, k, inner, body, List.mem_singleton.mpr afterDonate, enters, found, run, steps, frame⟩
      originStack packetStack dataBound finalMem reaches
  · exact donate_packet_of_finalizer (after := false) hcode hpc hpEntry hpot
      ⟨call, hc, k, inner, body, List.mem_singleton.mpr beforeDonate, enters, found, run, steps, frame⟩
      originStack packetStack dataBound finalMem reaches

/-- Each entry of the shared hook helper has the packet of the actual callback executed by this frame. -/
theorem managerFrame_hookPackets {F : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∀ entry ∈ Frame.Run.spine F.run, entry.start.pc = 0x3f25 → HookPacketAtEntry entry := by
  intro entry he hpEntry
  obtain ⟨caller, hc, hnext, site, callerStack, -⟩ := hookHelper_pred hcode hpc he hpEntry
  obtain ⟨_, stack, -⟩ := callerStack
  rw [List.contains_iff_mem] at site
  simp only [hookHelperSites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with allocatorJump | swapJump | finalizerJump
  · obtain ⟨alloc, ha, allocSite, _, _, _, _, _, _, allocStack, entryStack, entryMem, reaches⟩ :=
      initHook_fromAllocator hcode hpc hc allocatorJump hnext
    simp only [hookAllocator12aaSites, List.mem_cons, List.not_mem_nil, or_false] at allocSite
    rcases allocSite with afterInit | beforeInit | direct
    · exact afterInit_packet_at_entry hcode hpc ha (congrArg Prod.fst afterInit) hpEntry reaches
        allocStack entryStack entryMem hpot
    · exact beforeInit_packet_at_entry hcode hpc ha (congrArg Prod.fst beforeInit) hpEntry reaches
        allocStack entryStack entryMem hpot
    · exact directHook_packet_at_entry hcode hpc ha (congrArg Prod.fst direct) hpEntry hpot allocStack
        entryStack entryMem reaches
  · exact beforeSwap_packet_at_entry hcode hpc hc swapJump hnext hpEntry hpot
  · obtain ⟨origin, ho, hpOrigin, _, _, _, _, _, _, _, _, originStack, allocRet, entryStack,
      dataBound, finalMem, reaches⟩ := afterHook_packet_fromFinalizer hcode hpc hc finalizerJump hnext stack hpot
    simp only [afterHookAllocatorContinuations, List.mem_cons, List.not_mem_nil, or_false] at allocRet
    rcases allocRet with added | removed | swapped
    · exact afterLiquidity_packet_of_finalizer (add := true) hcode hpc ho hpOrigin hpEntry hpot
        originStack added entryStack dataBound finalMem reaches
    · exact afterLiquidity_packet_of_finalizer (add := false) hcode hpc ho hpOrigin hpEntry hpot
        originStack removed entryStack dataBound finalMem reaches
    · exact afterSwap_packet_of_finalizer hcode hpc ho hpOrigin hpEntry hpot originStack swapped
        entryStack dataBound finalMem reaches

end Blanc.Lift.UniswapV4.PoolManager
