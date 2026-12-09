import Blanc.Lift.UniswapV4.PoolManager.SwapStores
import Blanc.Lift.UniswapV4.PoolManager.PositionWriteSlice

/-!
# Slice 3 (`swap`): from the entry to the pool id, and the exported attribution

The swap entry `c236` (pc `0x4ff`) decodes the `PoolKey` from calldata (`c133`), the swap
parameters and the hook data (`c151`, `c134`), checks the lock (`TLOAD`) and the delegate-call
guard (`c135`), and hashes the key (`keccak256(key, 0xa0)`): the pool id. This module walks that
prefix in the CPS style of slice 1 and hands the rest of the run to the checked abstract
interpretation of `SwapStores` (`swapTail_spineSeg`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- Calldata carries a `swap(key, params, hookData)` call naming the pool `key`. -/
def SwapCall (cd : Bytes) (key : PoolKey) : Prop :=
  calldataWord cd 0x04 = key.currency0.toU256 ∧
    calldataWord cd 0x24 = key.currency1.toU256 ∧
    calldataWord cd 0x44 = key.fee ∧
    calldataWord cd 0x64 = key.tickSpacing ∧
    calldataWord cd 0x84 = key.hooks.toU256

/-- `c151` (`alloc 0x60`): no `SSTORE`; on return `mem[0x40] := ptr + 0x60` (`< 2 ^ 64`). -/
theorem c151_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {ptr retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2df6_c151 endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = ptr :: retAddr :: rest) (hmem : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid =>
        mid.start.state.stack = rest ∧
          mid.start.state.memory.ByteEq (mem.write 0x40 (ptr + Nat.toU256 0x60).toBytes) ∧
          ptr.toNat ≤ (ptr + Nat.toU256 0x60).toNat ∧
          (ptr + Nat.toU256 0x60).toNat < 2 ^ 64)
      nd endN := by
  dsimp only [t_2df6_c151] at hs
  apply cps_dest hs hctx hst hmem; intro nx hs hc hst hm
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hwz hs hc hst hm
    rcases u256_or_eq_zero_iff.mp hwz with ⟨hgt, hlt⟩
    dsimp only [t_2e0e_c151] at hs
    step_cps_all
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    exact ⟨hst', hm', toNat_le_of_ltCheck_eq_zero hlt, toNat_lt_64_of_gtCheck_max64_eq_zero hgt⟩
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

/-- The decoded key's five words and the free pointer after `c133` from free pointer `0xa0`. -/
theorem c133_words {m mem : Memory} {cd : Bytes}
    (h : m.ByteEq ((((((mem.write 64 (Nat.toU256 160 + Nat.toU256 160).toBytes).write
      (Nat.toU256 160).toNat (calldataWord cd 4).toBytes).write
      ((Nat.toU256 160).toNat + 32) (calldataWord cd 36).toBytes).write
      ((Nat.toU256 160).toNat + 64) (calldataWord cd 68).toBytes).write
      ((Nat.toU256 160).toNat + 96) (calldataWord cd 100).toBytes).write
      ((Nat.toU256 160).toNat + 128) (calldataWord cd 132).toBytes)) :
    m.wordAt 0xa0 = calldataWord cd 4 ∧ m.wordAt 0xc0 = calldataWord cd 36 ∧
      m.wordAt 0xe0 = calldataWord cd 68 ∧ m.wordAt 0x100 = calldataWord cd 100 ∧
      m.wordAt 0x120 = calldataWord cd 132 ∧ m.wordAt 0x40 = Nat.toU256 0x140 := by
  have h160 : (Nat.toU256 160).toNat = 0xa0 := by decide
  rw [h160] at h
  have hw := fun i => Memory.wordAt_eq_of_byteEq h i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), Memory.wordAt_write_self]
  · rw [hw, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      show (0xc0 : Nat) = 0xa0 + 32 from rfl, Memory.wordAt_write_self]
  · rw [hw, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      show (0xe0 : Nat) = 0xa0 + 64 from rfl, Memory.wordAt_write_self]
  · rw [hw, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      show (0x100 : Nat) = 0xa0 + 96 from rfl, Memory.wordAt_write_self]
  · rw [hw, show (0x120 : Nat) = 0xa0 + 128 from rfl, Memory.wordAt_write_self]
  · rw [hw, Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), Memory.wordAt_write_self]
    decide

theorem c236_spec {nd : Frame.Run.Node} {ctx : CallContext} {sel : U256}
    {rest : List U256} {mem : Memory} {key : PoolKey}
    (hs : SFunc.RunSpine cert nd t_04ff_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hfmp : mem.wordAt 0x40 = Nat.toU256 0xa0)
    (hcall : SwapCall ctx.calldata key) :
    SpineSeg (fun w => SwapWriteSlot (poolId key) (SStoreKey w)) (fun _ => False) nd none := by
  dsimp only [t_04ff_c236] at hs
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_0505_c236] at hs
    step_slice_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_0530_c236] at hs
      step_slice_all
      refine cps_callNext hs hc hst hm
        (fun nx' g' endK hg' hs' hc' hst' hm' => by
          rw [show cert.prog[133]? = some t_2e81_c133 from rfl] at hg'
          obtain ⟨rfl⟩ := Option.some.inj hg'
          exact c133_spec hs' hc' hst' hm' (by rw [hfmp]; decide))
        fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
      obtain ⟨hst133, hm133, _, _, _, _, _, _, _⟩ := hq
      rw [hfmp] at hst133 hm133
      obtain ⟨hk0, hk1, hk2, hk3, hk4, hf1⟩ := c133_words hm133
      clear hm133
      have hs := hs2
      have hc := hmctx
      have hst := hst133
      have hm := Memory.byteEq_refl mid.start.state.memory
      dsimp only [t_0538_c236] at hs
      step_slice_all
      apply cps_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_0563_c236] at hs
        step_slice_all
        rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl, hf1] at hst
        norm_stack hst
        refine cps_callNext hs hc hst hm
          (fun nx' g' endK hg' hs' hc' hst' hm' => by
            rw [show cert.prog[151]? = some t_2df6_c151 from rfl] at hg'
            obtain ⟨rfl⟩ := Option.some.inj hg'
            exact c151_spec hs' hc' hst' hm')
          fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs2' => ?_
        obtain ⟨hst151, hm151, _, _⟩ := hq2
        have hs := hs2'
        have hc := hmctx2
        have hst := hst151
        have hm := hm151
        dsimp only [t_056f_c236] at hs
        step_slice_all
        clear hst151 hm151
        apply cps_branch hs hc hst hm
        · intro nx _ hs hc hst hm
          dsimp only [t_057c_c236] at hs
          step_slice_all
          apply cps_branch hs hc hst hm
          · intro nx _ hs hc hst hm
            dsimp only [t_05a9_c236] at hs
            step_slice_all
            apply cps_branch hs hc hst hm
            · intro nx _ hs hc hst hm
              dsimp only [t_05c3_c236] at hs
              step_slice_all
              refine cps_callNext hs hc hst hm
                (fun nx' g' endK hg' hs' hc' hst' hm' => by
                  rw [show cert.prog[134]? = some t_2f4d_c134 from rfl] at hg'
                  obtain ⟨rfl⟩ := Option.some.inj hg'
                  exact c134_spec hs' hc' hst' hm')
                fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs3 => ?_
              obtain ⟨hst134, hm134, _⟩ := hq3
              have hs := hs3
              have hc := hmctx3
              have hst := hst134
              have hm := hm134
              dsimp only [t_05d0_c236] at hs
              step_slice_all
              apply cps_branch hs hc hst hm
              rotate_left
              · intro nx _ hs _ _ _
                exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok
                  (by decide +kernel) (fun _ h => by cases h)) (fun _ h => by cases h)
              · intro nx _ hs hc hst hm
                dsimp only [t_05fb_c236] at hs
                step_slice_all
                refine cps_callNext_noSStore_noMem_0 (frameLen := 1) rfl (by decide +kernel)
                  (by decide +kernel) (by decide +kernel) rfl
                  hs hc hst hm fun nx hs hc hst hm => ?_
                dsimp only [t_0602_c236] at hs
                step_slice_all
                apply cps_branch hs hc hst hm
                · intro nx _ hs hc hst hm
                  dsimp only [t_0609_c236] at hs
                  apply cps_push hs hc hst hm; intro nx hs hc hst hm
                  apply cps_dup hs hc hst rfl hm; intro nx hs hc hst hm
                  apply cps_keccak256 hs hc hst hm; intro nx hs hc hst hm
                  change SFunc.RunSpine cert nx SwapKeys.swapTail none at hs
                  clear * - hs hst hm hk0 hk1 hk2 hk3 hk4 hcall
                  norm_stack hst
                  have h160 : (Nat.toU256 160).toNat = 0xa0 := by decide
                  have h320 : (Nat.toU256 320).toNat = 0x140 := by decide
                  have h352 : (Nat.toU256 320 + Bytes.toU256 [32]).toNat = 0x160 := by decide
                  have h384 : (Nat.toU256 320 + Bytes.toU256 [64]).toNat = 0x180 := by decide
                  rw [h160, show (Bytes.toU256 [160]).toNat = 0xa0 from rfl, h320, h352, h384] at hst
                  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := hcall
                  rw [hc0] at hk0; rw [hc1] at hk1; rw [hc2] at hk2; rw [hc3] at hk3; rw [hc4] at hk4
                  rw [Memory.read_eq_of_agreeOn
                    (Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ 0x180 _ (by omega))
                      (Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ 0x160 _ (by omega))
                        (Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ 0x140 _ (by omega))
                          (Memory.agreeOn_write_of_lt _ _ _ 64 _ (by rw [U256.length_toBytes]; omega))))),
                    Memory.read_five_words_eq _ 0xa0 hk0 hk1 hk2 hk3 hk4] at hst
                  exact swapTail_spineSeg hs hst
                · intro nx _ hs _ _ _
                  exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok
                    (by decide +kernel) (fun _ h => by cases h)) (fun _ h => by cases h)
            · intro nx _ hs _ _ _
              exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok
                (by decide +kernel) (fun _ h => by cases h)) (fun _ h => by cases h)
          · intro nx _ hs _ _ _
            exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok
              (by decide +kernel) (fun _ h => by cases h)) (fun _ h => by cases h)
        · intro nx _ hs _ _ _
          exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok
            (by decide +kernel) (fun _ h => by cases h)) (fun _ h => by cases h)
      · intro nx _ hs _ _ _
        exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel)
          (fun _ h => by cases h)) (fun _ h => by cases h)
    · intro nx _ hs _ _ _
      exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel)
        (fun _ h => by cases h)) (fun _ h => by cases h)
  · intro nx _ hs _ _ _
    exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel)
      (fun _ h => by cases h)) (fun _ h => by cases h)

/-- The dispatcher (`c0`) sends a call with `swap`'s selector to `c236`; on the way it stores
nothing. -/
theorem c0_swap_spec {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {key : PoolKey}
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hsel : calldataWord ctx.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hcall : SwapCall ctx.calldata key) :
    SpineSeg (fun w => SwapWriteSlot (poolId key) (SStoreKey w)) (fun _ => False) nd none := by
  dsimp only [t_0000_c0] at hs
  step_slice_nom_all
  refine cps_mstore_opaque hs hc hst hm fun nx m0 hs hc hst hm hm0 => ?_
  rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl] at hm0
  have hm0_40 : m0.wordAt 0x40 = Nat.toU256 0xa0 := by
    rw [Memory.wordAt_eq_of_byteEq hm0, Memory.wordAt_write_self]; decide
  step_slice_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs _ _ _
    exact SpineSeg.of_noSStore (hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel)
      (fun _ h => by cases h)) (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_0012_c0] at hs
  step_slice_all
  rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [0xe0]).toNat = 0xe0 from rfl]
    at hst
  rw [hsel] at hst
  norm_stack hst
  refine cps_branch hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ hw _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0023_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_002f_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_003a_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0045_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0050_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_005b_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0066_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0071_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_007c_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0087_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0092_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_009d_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00a8_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00b3_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00be_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00c9_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00d4_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00df_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00ea_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_00f5_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0100_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_010b_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0116_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0121_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_012c_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0137_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0142_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_014d_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0158_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun nx _ hs hc hst hm => ?_)
    (fun _ _ hw _ _ _ _ _ => absurd (by decide) hw)
  dsimp only [t_0163_c0] at hs; step_slice_all
  refine cps_branchTo hs hc hst hm (fun _ hw _ _ _ _ => absurd hw (by decide)) ?_
  intro nx g _ hg hs hc hst hm
  rw [show cert.prog[236]? = some t_04ff_c236 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact c236_spec hs hc hst hm hm0_40 hcall

/-! ### Exported slice 3 store attribution (J10 form) -/

/-- **Every in-frame persistent `SSTORE` along a stopping PoolManager `swap` frame writes a word
of the pool the calldata names** (`slot0`, `feeGrowthGlobal0/1X128`, `liquidity`, word 1 or 2 of
one of its tick records) **or a `protocolFeesAccrued` word**, whether or not it changes the word. -/
theorem swap_spine_stores_attributed {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = []) {key : PoolKey}
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hcall : SwapCall r.context.calldata key)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, IsSStoreNode w → SwapWriteSlot (poolId key) (SStoreKey w) := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  exact (c0_swap_spec hsp rfl hst0 (Memory.byteEq_refl _) hsel hcall).spineSStore

/-- Any store executed directly inside a PoolManager `swap` frame at any depth of a run (a
`swap` reentered from a hook included) writes a word of the pool that frame's calldata names, or
a `protocolFeesAccrued` word. -/
theorem swap_nested_store_attributed {r : Frame.Running}
    {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    {v₀ : Frame.Run.Visit} (hv₀ : v₀ ∈ Frame.Run.visits t) (hfs₀ : v₀.frameStart = true)
    (hcode : v₀.node.start.context.code = code) (hpc : v₀.node.start.pc = 0)
    {ex : Frame.Exit} (hexit : v₀.node.exit = .ok ex) (hstops : Stops ex)
    (hst0 : v₀.node.start.state.stack = []) {key : PoolKey}
    (hsel : calldataWord v₀.node.start.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hcall : SwapCall v₀.node.start.context.calldata key)
    {target : Address} (s : FrameStore t target) (hpath : s.path = v₀.path) :
    SwapWriteSlot (poolId key) s.key := by
  rcases v₀ with ⟨nd₀, path₀, kept₀, fs₀⟩
  rcases nd₀ with ⟨r₀, out₀, run₀⟩
  simp only at hexit hcode hpc hst0 hsel hcall hpath ⊢
  subst hexit
  have hv : s.visit ∈ Frame.Run.visits t := List.getElem_mem s.idx.isLt
  have hmem := mem_spine_of_visit_same_path hv₀ hfs₀ hv hpath
  exact swap_spine_stores_attributed hcode hpc hstops hst0 hsel hcall run₀ s.node hmem s.isSStore

/-- Any kept store (`s.Kept root`) executed directly inside a PoolManager `swap` frame of a root
execution writes a word of the pool that frame's calldata names, or a `protocolFeesAccrued`
word. The frame's stopping exit is not assumed: a kept store's frame committed
(`FrameStore.kept_frame_stops`). -/
theorem swap_kept_store_attributed (root : TopLevel.Execution)
    {v₀ : Frame.Run.Visit} (hv₀ : v₀ ∈ Frame.Run.visits root.run) (hfs₀ : v₀.frameStart = true)
    (hcode : v₀.node.start.context.code = code) (hpc : v₀.node.start.pc = 0)
    (hst0 : v₀.node.start.state.stack = []) {key : PoolKey}
    (hsel : calldataWord v₀.node.start.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (hcall : SwapCall v₀.node.start.context.calldata key)
    {target : Address} (s : FrameStore root.run target) (hkept : s.Kept root)
    (hpath : s.path = v₀.path) :
    SwapWriteSlot (poolId key) s.key := by
  obtain ⟨ex, hexit, hstops⟩ := FrameStore.kept_frame_stops root hv₀ s hkept hpath
  exact swap_nested_store_attributed root.run hv₀ hfs₀ hcode hpc hexit hstops hst0 hsel hcall s hpath

/-! ### The transient stores of a `swap` frame -/

open Blanc.Lift.Keys SwapKeys in
theorem revert000f_ok :
    checkK cert.entries swapDispatchAnn anyKey okT ⟨[.top], .top, .top⟩ t_000f_c0 = true := by
  decide +kernel

open Blanc.Lift.Keys SwapKeys in
/-- **The checked store keys of a stopping PoolManager `swap` frame**, for any `SSTORE` key test
`okS` the dispatcher's annotation checks: the dispatcher's prefix is walked by hand; from the
selector on, the checked interpretation covers the dispatcher's ladder, the `swap` entry and
everything it calls. Every key is matched under the byte strings the frame hashed before it. -/
theorem swap_frame_storeKeysOk {okS : SVal → Bool}
    (hent : entriesK cert.prog cert.entries swapDispatchAnn okS okT = true)
    (hrev : checkK cert.entries swapDispatchAnn okS okT ⟨[.top], .top, .top⟩ t_000f_c0 = true)
    (htail : checkK cert.entries swapDispatchAnn okS okT dispatchStart dispatchTail = true)
    {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (t : Frame.Run r (.exit (.ok ex))) :
    StoreKeysOk 0 [] okS okT ⟨r, .ok ex, t⟩ := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  · dsimp only [t_0000_c0] at hsp
    have hs0 : (⟨r, .ok ex, t⟩ : Frame.Run.Node).start.state.stack = [] := hst0
    have hc0 : (⟨r, .ok ex, t⟩ : Frame.Run.Node).start.context = r.context := rfl
    generalize (⟨r, .ok ex, t⟩ : Frame.Run.Node) = n0 at hsp hs0 hc0 ⊢
    refine StoreKeysOk.of_next hsp (by decide) (by decide) fun n1 h1 c1 hs => ?_
    have s1 := (step_push h1).1; rw [hs0] at s1
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun n2 h2 c2 hs => ?_
    have s2 := (step_dup (by rw [s1]; rfl) h2).1; rw [s1] at s2
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun n3 h3 c3 hs => ?_
    have s3 := (step_push h3).1; rw [s2] at s3
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun n4 h4 c4 hs => ?_
    have s4 := (step_mstore s3 h4).1
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun n5 h5 c5 hs => ?_
    have s5 := (step_push h5).1; rw [s4] at s5
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun n6 h6 c6 hs => ?_
    have s6 := (step_calldatasize h6).1; rw [s5] at s6
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun n7 h7 c7 hs => ?_
    have s7 := (step_binary (f := U256.ltCheck) rfl s6 h7).1
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun n8 h8 c8 hs => ?_
    have s8 := (step_unary (f := (U256.eqCheck · 0)) rfl s7 h8).1
    refine StoreKeysOk.of_next hs (by decide) (by decide) fun n9 h9 c9 hs => ?_
    have s9 := (step_push h9).1; rw [s8] at s9
    refine StoreKeysOk.of_branch hs (fun nx d pb _ hs => ?_) (fun nx d w _ pb cx hs => ?_)
    · have sx := pb.stack_eq; rw [s9] at sx
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at sx
      exact SFunc.RunSpine.keys_of_tree hent hs hrev
        ⟨⟨[Bytes.toU256 [160]], [], by rw [← sx.2.2]; rfl, .cons trivial .nil⟩, trivial, trivial⟩
        (fun _ h => by cases h)
    · have sx := pb.stack_eq; rw [s9] at sx
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at sx
      dsimp only [t_0012_c0] at hs
      refine StoreKeysOk.of_dest hs fun m0 b0 cm0 hs => ?_
      have t0 : m0.start.state.stack = [Bytes.toU256 [0xa0]] := by
        rw [b0.stack_eq, ← sx.2.2]
      refine StoreKeysOk.of_next hs (by decide) (by decide) fun m1 g1 cm1 hs => ?_
      have t1 := (step_push g1).1; rw [t0] at t1
      refine StoreKeysOk.of_next hs (by decide) (by decide) fun m2 g2 cm2 hs => ?_
      have t2 := (step_calldataload t1 g2).1
      refine StoreKeysOk.of_next hs (by decide) (by decide) fun m3 g3 cm3 hs => ?_
      have t3 := (step_push g3).1; rw [t2] at t3
      refine StoreKeysOk.of_next hs (by decide) (by decide) fun m4 g4 cm4 hs => ?_
      have t4 := (step_binary_shift (f := fun x y => y >>> x.toNat) rfl t3 g4).1
      change SFunc.RunSpine cert m4 dispatchTail none at hs
      have hcd : m1.start.context.calldata = r.context.calldata := by
        rw [cm1, cm0, cx, c9, c8, c7, c6, c5, c4, c3, c2, c1, hc0]
      have hsel' : Bytes.toU256 (m1.start.context.calldata.sliceD (Bytes.toU256 []).toNat 32 0) >>>
          (Bytes.toU256 [0xe0]).toNat = Nat.toU256 0xf3cd914c := by
        rw [hcd]; exact hsel
      rw [hsel'] at t4
      exact SFunc.RunSpine.keys_of_tree hent hs htail
        ⟨⟨[Nat.toU256 0xf3cd914c, _], _, t4, .cons rfl (.cons trivial .nil)⟩, trivial, trivial⟩
        (fun _ h => by cases h)

open Blanc.Lift.Keys SwapKeys in
/-- **Every in-frame transient store of a stopping PoolManager `swap` frame writes a
currency-delta slot or the nonzero-delta count**, whether or not it changes the slot
(`swap_frame_storeKeysOk` with every `SSTORE` key accepted). -/
theorem swap_spine_transient_attributed {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t,
      w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore)) →
        SwapTransientSlot (w.start.state.stack.headD 0) := by
  have hk := swap_frame_storeKeysOk swapDispatchAnn_ok revert000f_ok dispatchTail_ok hcode hpc
    hstops hst0 hsel t
  intro w hw hop
  obtain ⟨_, _, _, hkw⟩ := hk.keyOk_of_mem hw
  obtain ⟨v, hv, hm⟩ := hkw.2 hop
  exact okT_transientSlot hv hm

end Blanc.Lift.UniswapV4.PoolManager
