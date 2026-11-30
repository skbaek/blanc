import Blanc.Lift.SpineStep
import Blanc.Lift.UniswapV4.PoolManager.HookCallSite
import Blanc.Lift.UniswapV4.PoolManager.SwapAfterPacket

/-!
# Shared `HookPacketAtEntry` assembly and `hpot`-based `c44` bounds

Provides two reusable building blocks for discharging `HookPacketAtEntry` without any
`Frame.rawFinished` / `Stops` premise:

1. **Potential-based `c44` / `MSTORE` / `CALLDATACOPY` bounds**:
   - `mstore_addr_lt_of_potential`: any `MSTORE` on a frame spine with `memoryPotential < 2^63`
     satisfies `addr.toNat + 32 < 2^63` (giving `data.toNat < 2^63` at packet size/selector writes).
   - `calldatacopy_bounds_of_potential`: any nonempty `CALLDATACOPY` satisfies `d.toNat + sz.toNat < 2^63`.
   - `c44_bounds_of_potential`: from `SFunc.RunSpine cert nd t_306c_c44 (some mid)` and `hpot`
     (no `Stops`), derives `dst.toNat < 2^63` and `len.toNat < 2^63` (hence `< 2^100` for
     `c44_prefix_spec`).

2. **Shared `HookPacketAtEntry` assembly** (`hookPacketAtEntry_of_reads`,
   `hookPacketAtEntry_of_words`): assembles `HookPacketAtEntry entry` from stack shape,
   `data.toNat < 2^63`, packet size `≥ 196`, 4-byte selector read, and `key.hooks` word at
   `data.toNat + 0xc4`, reusing `donate_hook_packet_selector`, `hookSelector_write`,
   `calldataWord_read`, `Memory.agreeOn_write_of_ge`/`lt`, `Blanc.V4.calldataKey`, and
   `HookCallback.selector`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4

/-! ### Potential-based memory bounds without `Stops` -/

/-- Any `MSTORE` step whose successor's memory potential is below `2^63` writes at an address
below `2^63 - 32`. -/
theorem mstore_addr_lt_of_potential {z z' : Frame.Run.Node} {addr val : U256} {rest : List U256}
    (hrun : NextOp.Run z.start.context z.start.state (.plain .mstore) z'.start.state)
    (hst : z.start.state.stack = addr :: val :: rest)
    (hpot : Machine.memoryPotential z'.start.state.machine < 2 ^ 63) :
    addr.toNat + 32 < 2 ^ 63 := by
  have hstep := step_mstore hst hrun
  have hsz : addr.toNat + val.toBytes.length ≤ z'.start.state.memory.size := by
    rw [hstep.2.1]
    exact memory_size_write_ge z.start.state.memory addr.toNat (by
      intro hnil
      have hlen := U256.length_toBytes val
      rw [hnil, List.length_nil] at hlen
      cases hlen)
  rw [U256.length_toBytes] at hsz
  have hlt := memory_size_lt_of_potential hpot
  change z'.start.state.memory.size < 2 ^ 63 at hlt
  omega

private theorem sliceD_write_bounds_of_potential {z' : Frame.Run.Node} (m : Memory)
    (src : List UInt8) (d o sz : Nat) (hmem : z'.start.state.memory = m.write d (src.sliceD o sz 0))
    (hnz : sz ≠ 0) (hpot : Machine.memoryPotential z'.start.state.machine < 2 ^ 63) :
    d + sz < 2 ^ 63 := by
  let bs := src.sliceD o sz 0
  have hbsLen : bs.length = sz := List.takeD_length _ _ _
  have hbsNe : bs ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hbsLen
    exact hnz hbsLen.symm
  have hsz : d + bs.length ≤ z'.start.state.memory.size := by
    rw [hmem]
    exact memory_size_write_ge m d hbsNe
  rw [hbsLen] at hsz
  have hlt := memory_size_lt_of_potential hpot
  change z'.start.state.memory.size < 2 ^ 63 at hlt
  omega

/-- Any nonempty `CALLDATACOPY` step whose successor's memory potential is below `2^63` satisfies
`d.toNat + sz.toNat < 2^63`. -/
theorem calldatacopy_bounds_of_potential {z z' : Frame.Run.Node} {d o sz : U256} {rest : List U256}
    (hrun : NextOp.Run z.start.context z.start.state (.plain .calldatacopy) z'.start.state)
    (hst : z.start.state.stack = d :: o :: sz :: rest) (hnz : sz.toNat ≠ 0)
    (hpot : Machine.memoryPotential z'.start.state.machine < 2 ^ 63) :
    d.toNat + sz.toNat < 2 ^ 63 :=
  sliceD_write_bounds_of_potential z.start.state.memory z.start.context.calldata d.toNat o.toNat sz.toNat
    (step_calldatacopy hst hrun).2.1 hnz hpot

/-- Any nonempty `RETURNDATACOPY` step whose successor's memory potential is below `2^63` satisfies
`d.toNat + sz.toNat < 2^63`. -/
theorem returndatacopy_bounds_of_potential {z z' : Frame.Run.Node} {d o sz : U256} {rest : List U256}
    (hrun : NextOp.Run z.start.context z.start.state (.plain .returndatacopy) z'.start.state)
    (hst : z.start.state.stack = d :: o :: sz :: rest) (hnz : sz.toNat ≠ 0)
    (hpot : Machine.memoryPotential z'.start.state.machine < 2 ^ 63) :
    d.toNat + sz.toNat < 2 ^ 63 :=
  sliceD_write_bounds_of_potential z.start.state.memory z.start.state.machine.returnData d.toNat o.toNat sz.toNat
    (step_returndatacopy hst hrun).2.1 hnz hpot

private theorem spine_next_step {nd : Frame.Run.Node} {n : NextOp} {f : SFunc}
    {endN : Option Frame.Run.Node} (hs : SFunc.RunSpine cert nd (.next n f) endN) :
    ∃ nx, nd.parentNext = some nx ∧ NextOp.Run nd.start.context nd.start.state n nx.start.state ∧
      SFunc.RunSpine cert nx f endN := by
  cases hs with
  | next _ hrun hpn _ tail => exact ⟨_, hpn, hrun, tail⟩

private theorem spine_dest_step {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.dest f) endN) :
    ∃ nx, nd.parentNext = some nx ∧ nx.start.state.stack = nd.start.state.stack ∧
      SFunc.RunSpine cert nx f endN := by
  cases hs with
  | dest _ hpn hb tail => exact ⟨_, hpn, hb.machine.stack.symm, tail⟩

private theorem spine_push_step {nd : Frame.Run.Node} {bs : Bytes} {h : bs.length ≤ 32}
    {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.push bs h) f) endN) :
    ∃ nx, nd.parentNext = some nx ∧ nx.start.state.stack = bs.toU256 :: nd.start.state.stack ∧
      SFunc.RunSpine cert nx f endN := by
  obtain ⟨nx, hpn, hrun, tail⟩ := spine_next_step hs
  exact ⟨nx, hpn, (step_push hrun).1, tail⟩

private theorem spine_dup_step {nd : Frame.Run.Node} {i : Fin 16} {v : U256}
    {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.dup i)) f) endN)
    (hi : nd.start.state.stack[i.val]? = some v) :
    ∃ nx, nd.parentNext = some nx ∧ nx.start.state.stack = v :: nd.start.state.stack ∧
      SFunc.RunSpine cert nx f endN := by
  obtain ⟨nx, hpn, hrun, tail⟩ := spine_next_step hs
  exact ⟨nx, hpn, (step_dup hi hrun).1, tail⟩

private theorem spine_swap_step {nd : Frame.Run.Node} {i : Fin 16} {x y : U256} {xs : List U256}
    {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.swap i)) f) endN)
    (hst : nd.start.state.stack = x :: xs) (hi : xs[i.val]? = some y) :
    ∃ nx, nd.parentNext = some nx ∧
      nx.start.state.stack = y :: xs.set i.val x ∧ SFunc.RunSpine cert nx f endN := by
  obtain ⟨nx, hpn, hrun, tail⟩ := spine_next_step hs
  exact ⟨nx, hpn, (step_swap hst hi hrun).1, tail⟩

private theorem spine_add_step {nd : Frame.Run.Node} {x y : U256} {rest : List U256}
    {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain .add) f) endN)
    (hst : nd.start.state.stack = x :: y :: rest) :
    ∃ nx, nd.parentNext = some nx ∧
      nx.start.state.stack = (x + y) :: rest ∧ SFunc.RunSpine cert nx f endN := by
  obtain ⟨nx, hpn, hrun, tail⟩ := spine_next_step hs
  exact ⟨nx, hpn, (step_binary (op := .add) rfl hst hrun).1, tail⟩

private theorem mem_spine_of_parentNext {nd nx : Frame.Run.Node} (hpn : nd.parentNext = some nx) :
    nx ∈ Frame.Run.spine nd.run := by
  rw [spine_of_parentNext_some hpn]
  exact List.mem_cons_of_mem _ (spine_self_mem nx)

/-- A length bound derived from the memory potential of the observed copy run. -/
def CopyLengthBound (len : U256) (node : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  (∀ z ∈ Frame.Run.spine node.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) →
  len.toNat < 2 ^ 63

instance (len : U256) : SpineStep (CopyLengthBound len) where
  step _ _ _ next bound potential :=
    bound (fun z hz => potential z (spine_mem_spine_trans (mem_spine_of_parentNext next) hz))

/-- **Potential-based bounds for `c44` (`t_306c_c44`) without `Stops`**: if a spine run of `c44`
reaches `some mid` (or even just through its `CALLDATACOPY`) while all spine nodes have
`memoryPotential < 2^63`, then `dst.toNat < 2^63` and `len.toNat < 2^63` (and hence `< 2^100`). -/
theorem c44_bounds_of_potential {nd mid : Frame.Run.Node} {off len dst ret : U256}
    {rest : List U256} (hs : SFunc.RunSpine cert nd t_306c_c44 (some mid))
    (hst : nd.start.state.stack = off :: len :: dst :: ret :: rest)
    (hpot : ∀ z ∈ Frame.Run.spine nd.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    dst.toNat < 2 ^ 63 ∧ len.toNat < 2 ^ 63 := by
  dsimp only [t_306c_c44] at hs
  obtain ⟨n1, p1, s1, hs⟩ := spine_dest_step hs
  rw [hst] at s1
  obtain ⟨n2, p2, s2, hs⟩ := spine_push_step hs
  rw [s1] at s2
  obtain ⟨n3, p3, s3, hs⟩ := spine_dup_step hs (by rw [s2]; rfl)
  rw [s2] at s3
  obtain ⟨n4, p4, s4, hs⟩ := spine_push_step hs
  rw [s3] at s4
  obtain ⟨n5, p5, s5, hs⟩ := spine_swap_step hs s4 rfl
  obtain ⟨n6, p6, s6, hs⟩ := spine_swap_step hs s5 rfl
  obtain ⟨n7, p7, s7, hs⟩ := spine_push_step hs
  rw [s6] at s7
  obtain ⟨n8, p8, s8, hs⟩ := spine_swap_step hs s7 rfl
  obtain ⟨n9, p9, s9, hs⟩ := spine_dup_step hs (by rw [s8]; rfl)
  rw [s8] at s9
  obtain ⟨n10, p10, s10, hs⟩ := spine_dup_step hs (by rw [s9]; rfl)
  rw [s9] at s10
  obtain ⟨n11, p11, r11, hs⟩ := spine_next_step hs
  have h11Mem : n11 ∈ Frame.Run.spine nd.run :=
    spine_mem_spine_trans (mem_spine_of_parentNext p1)
      (spine_mem_spine_trans (mem_spine_of_parentNext p2)
      (spine_mem_spine_trans (mem_spine_of_parentNext p3)
      (spine_mem_spine_trans (mem_spine_of_parentNext p4)
      (spine_mem_spine_trans (mem_spine_of_parentNext p5)
      (spine_mem_spine_trans (mem_spine_of_parentNext p6)
      (spine_mem_spine_trans (mem_spine_of_parentNext p7)
      (spine_mem_spine_trans (mem_spine_of_parentNext p8)
      (spine_mem_spine_trans (mem_spine_of_parentNext p9)
      (spine_mem_spine_trans (mem_spine_of_parentNext p10)
        (mem_spine_of_parentNext p11))))))))))
  have hdst32 : dst.toNat + 32 < 2 ^ 63 :=
    mstore_addr_lt_of_potential r11 s10 (hpot n11 h11Mem)
  have hdst : dst.toNat < 2 ^ 63 := by omega
  have s11 := (step_mstore s10 r11).1
  obtain ⟨n12, p12, s12, hs⟩ := spine_dup_step hs (by rw [s11]; rfl)
  rw [s11] at s12
  obtain ⟨n13, p13, s13, hs⟩ := spine_dup_step hs (by rw [s12]; rfl)
  rw [s12] at s13
  obtain ⟨n14, p14, s14, hs⟩ := spine_add_step hs s13
  obtain ⟨n15, p15, r15, -⟩ := spine_next_step hs
  have h15Mem : n15 ∈ Frame.Run.spine nd.run :=
    spine_mem_spine_trans h11Mem
      (spine_mem_spine_trans (mem_spine_of_parentNext p12)
      (spine_mem_spine_trans (mem_spine_of_parentNext p13)
      (spine_mem_spine_trans (mem_spine_of_parentNext p14)
        (mem_spine_of_parentNext p15))))
  refine ⟨hdst, ?_⟩
  by_cases hlen0 : len.toNat = 0
  · rw [hlen0]; decide
  · have hcopy := calldatacopy_bounds_of_potential r15 s14 hlen0 (hpot n15 h15Mem)
    omega

/-- Convenience corollary for `c44_prefix_spec` (`< 2^100`). -/
theorem c44_bounds_lt_100 {nd mid : Frame.Run.Node} {off len dst ret : U256}
    {rest : List U256} (hs : SFunc.RunSpine cert nd t_306c_c44 (some mid))
    (hst : nd.start.state.stack = off :: len :: dst :: ret :: rest)
    (hpot : ∀ z ∈ Frame.Run.spine nd.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    dst.toNat < 2 ^ 100 ∧ len.toNat < 2 ^ 100 := by
  obtain ⟨hd, hl⟩ := c44_bounds_of_potential hs hst hpot
  exact ⟨Nat.lt_trans hd (by decide), Nat.lt_trans hl (by decide)⟩

/-! ### Shared `HookPacketAtEntry` assembly -/

/-- Reading four bytes from a memory agreeing with `M.write off word.toBytes` on `[off, off + 4)`
recovers the four leading bytes of `word`. -/
theorem hookSelector_agreeOn {M N : Memory} {off : Nat} {word : U256}
    (hag : N.AgreeOn off (off + 4) (M.write off word.toBytes)) :
    (N.read off 4).1 = word.toBytes.take 4 :=
  (Memory.read_eq_of_agreeOn hag).trans (hookSelector_write M off word)

/-- Assemble `HookPacketAtEntry` from the helper stack, a nonwrapping selector offset,
packet size `≥ 196`, four-byte selector read, and hook address word at `data.toNat + 0xc4`. -/
theorem hookPacketAtEntry_of_reads_no_wrap {entry : Frame.Run.Node}
    (callback : Blanc.V4.HookCallback) (target data ret : U256) (rest : List U256)
    (sel : Bytes)
    (hstack : entry.start.state.stack = target :: data :: ret :: rest)
    (hdata : data.toNat + 32 < 2 ^ 256)
    (hsize : 196 ≤ (entry.start.state.memory.wordAt data.toNat).toNat)
    (hsel : (entry.start.state.memory.read (data.toNat + 32) 4).1 = sel)
    (hselEq : (Bytes.toU256 sel).toNat = callback.selector)
    (hhooks : (entry.start.state.memory.wordAt (data.toNat + 0xc4)).toAddress = target.toAddress) :
    HookPacketAtEntry entry := by
  have hadd : (data + Bytes.toU256 [0x20]).toNat = data.toNat + 32 := by
    rw [show (Bytes.toU256 [0x20] : U256) = Nat.toU256 32 from by decide,
      U256.toNat_add_toU256_of_lt hdata]
  refine ⟨callback, target, data, ret, rest, hstack, ?_, ?_⟩
  · rw [hadd]
    exact (donate_hook_packet_selector (by omega) hsel).trans hselEq
  · unfold Blanc.V4.calldataKey
    dsimp only
    rw [hadd, calldataWord_read _ _ _ 5 (by omega),
      show data.toNat + 32 + (4 + 32 * 5) = data.toNat + 0xc4 by omega,
      wordAddr_eq_toAddress]
    exact hhooks

/-- **Shared `HookPacketAtEntry` assembly**: from the helper entry's stack, `data.toNat < 2^63`,
packet size `≥ 196`, four-byte selector read, and hook address word at `data.toNat + 0xc4`. -/
theorem hookPacketAtEntry_of_reads {entry : Frame.Run.Node}
    (callback : Blanc.V4.HookCallback) (target data ret : U256) (rest : List U256)
    (sel : Bytes)
    (hstack : entry.start.state.stack = target :: data :: ret :: rest)
    (hdata : data.toNat < 2 ^ 63)
    (hsize : 196 ≤ (entry.start.state.memory.wordAt data.toNat).toNat)
    (hsel : (entry.start.state.memory.read (data.toNat + 32) 4).1 = sel)
    (hselEq : (Bytes.toU256 sel).toNat = callback.selector)
    (hhooks : (entry.start.state.memory.wordAt (data.toNat + 0xc4)).toAddress = target.toAddress) :
    HookPacketAtEntry entry :=
  hookPacketAtEntry_of_reads_no_wrap callback target data ret rest sel hstack (by omega) hsize hsel hselEq hhooks

/-- **Word-level `HookPacketAtEntry` assembly**: given the selector word written at `data.toNat + 32`
and the hook word at `data.toNat + 0xc4` preserved into `entry.start.state.memory` (for instance via
`Memory.agreeOn_write_of_ge` / `Memory.agreeOn_write_of_lt` across subsequent packet writes and
allocation), concludes `HookPacketAtEntry entry`. -/
theorem hookPacketAtEntry_of_words {entry : Frame.Run.Node} {M : Memory}
    (callback : Blanc.V4.HookCallback) (target data ret selWord hookWord : U256)
    (rest : List U256)
    (hstack : entry.start.state.stack = target :: data :: ret :: rest)
    (hdata : data.toNat < 2 ^ 63)
    (hsize : 196 ≤ (entry.start.state.memory.wordAt data.toNat).toNat)
    (hagSel : entry.start.state.memory.AgreeOn (data.toNat + 32) (data.toNat + 36)
      (M.write (data.toNat + 32) selWord.toBytes))
    (hselEq : (Bytes.toU256 (selWord.toBytes.take 4)).toNat = callback.selector)
    (hwordHooks : entry.start.state.memory.wordAt (data.toNat + 0xc4) = hookWord)
    (hhooks : hookWord.toAddress = target.toAddress) :
    HookPacketAtEntry entry :=
  hookPacketAtEntry_of_reads callback target data ret rest (selWord.toBytes.take 4) hstack hdata hsize
    (hookSelector_agreeOn hagSel) hselEq (by rw [hwordHooks]; exact hhooks)

/-- Writing a 32-byte word at `0x40` (or `data.toNat`) preserves an ABI packet region
`[data.toNat + 32, hi)` whenever `0x60 ≤ data.toNat + 32` (or `data.toNat + 32 ≤ data.toNat + 32`). -/
theorem agreeOn_packet_after_alloc_writes (M : Memory) (data hi : Nat) (szWord freeWord : U256)
    (hdata : 0x40 ≤ data) :
    ((M.write data szWord.toBytes).write 64 freeWord.toBytes).AgreeOn (data + 32) hi M :=
  (Memory.agreeOn_write_of_lt _ (data + 32) hi 64 freeWord.toBytes
    (by rw [U256.length_toBytes]; omega)).trans
    (Memory.agreeOn_write_of_lt _ (data + 32) hi data szWord.toBytes
      (by rw [U256.length_toBytes]))

end Blanc.Lift.UniswapV4.PoolManager
