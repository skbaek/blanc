import Blanc.Composition.Lift.UniswapV4.PositionManager.SubscribeFrame
import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferLockCheck
import Blanc.Composition.Lift.UniswapV4.PositionManager.PermitKit
import Blanc.Lift.UniswapV4.PositionManager.Permit2Chains
import Blanc.Lift.AddressMask
import Blanc.Lift.SpineEnds

/-!
# Strengthened subscription walks for the subscriber invariant

Three focused walks over the deployed `subscribe` and `unsubscribe` entries (`cert`,
`SubscribeFrame`, `TransferLockCheck`, `PermitKit`):

1. **`subscribe_store_locked`**: every `SSTORE` of `subscribe` lies on the spine of a node of the
   frame where the manager is locked (`Blanc.V4.Locked`), once the manager's deployed code is
   installed and it is not a precompile.
2. **`unsubscribe_subOk`**: every `SSTORE` of `unsubscribe` either clears the low byte of the
   token's record word (`base = 9`) or writes the token's subscriber word (`base = 7`) in a world
   where the record word's low byte is already zero.
3. **`subscribe_pair`**: every `SSTORE` of `subscribe` writes the token's record word (`base = 9`)
   or its subscriber word (`base = 7`); strictly before the first store, only static calls run;
   if the subscriber argument is zero and address zero has no code, no node from the first store
   on spawns a child or finishes; if the subscriber argument is nonzero, no node between the first
   store and the second store spawns or finishes, right after the second store the subscriber word
   holds that nonzero address, and no `SSTORE` runs after it.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.SubscribePairWalk

open Jaune Blanc.Lift Blanc.Chain
open Blanc.Lift.UniswapV4.PositionManager
open Blanc.Lift.UniswapV4.PositionManager.SubscribeSites
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk
  (hashed word quiet_checked closed_checked FmpOk)
open Blanc.Lift.UniswapV4.PositionManager.TransferWalk
  (AtNode LockedAt lockedAt_iff addressCheckAt bumpPointerAt replyWordAt replySized lockReturnAt
    lockPacket pushedManager haltsAt highBytes and_highBytes_mod)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.PermitWalk (cpsPre_extcodesize_eq)
open Blanc.Lift.UniswapV4.PoolManager (SelectorRoute findSelector)

/-! ## Shared bit, routing, and store-free helpers -/

/-- `0x0c0e` writes `(old & ~mask160) | (sub & mask160)`, whose address bits are `sub.toAddress`. -/
theorem subWord_toAddress (old sub : U256) :
    ((old.and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])).or
      (((Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat) - Bytes.toU256 [1]).and sub)).toAddress =
      sub.toAddress := by
  have c1 : (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).toNat = (2 ^ 96 - 1) <<< 160 := by
    decide
  have c2 : ((Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat) - Bytes.toU256 [1]).toNat = 2 ^ 160 - 1 := by
    decide
  have hmod :
      ((old.and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])).or
        (((Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat) - Bytes.toU256 [1]).and sub)).toNat %
        2 ^ 160 = sub.toNat % 2 ^ 160 := by
    rw [U256.toNat_or, U256.toNat_and, U256.toNat_and, c1, c2]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 160
    · rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
        Nat.testBit_shiftLeft, decide_eq_false (show ¬ i ≥ 160 by omega), Bool.false_and, Bool.and_false,
        Bool.false_or, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
  apply Address.toU256_inj
  rw [← mask160_eq_toAddress_toU256, ← mask160_eq_toAddress_toU256]
  apply U256.toNat_inj
  have hmask : (Nat.toU256 (2 ^ 160 - 1)).toNat = 2 ^ 160 - 1 := by decide
  change (U256.and _ _).toNat = (U256.and _ _).toNat
  rw [U256.toNat_and, U256.toNat_and, hmask,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  exact hmod

private theorem and_mask160_toAddress (sub : U256) :
    (sub.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1])).toAddress =
      sub.toAddress := by
  have c2 : ((Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat) - Bytes.toU256 [1]).toNat = 2 ^ 160 - 1 := by
    decide
  apply Address.toU256_inj
  rw [← mask160_eq_toAddress_toU256, ← mask160_eq_toAddress_toU256]
  apply U256.toNat_inj
  have hmask : (Nat.toU256 (2 ^ 160 - 1)).toNat = 2 ^ 160 - 1 := by decide
  change (U256.and _ _).toNat = (U256.and _ _).toNat
  rw [U256.toNat_and, U256.toNat_and, U256.toNat_and, hmask, c2,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem lowByteClear_eq_highBytes :
    Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0] = highBytes := by
  decide +kernel

private theorem lowByteClear_mod (v : U256) :
    ((Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0]).and v).toNat %
      2 ^ 8 = 0 := by
  rw [lowByteClear_eq_highBytes]
  have hcomm : highBytes.and v = v.and highBytes := WordBits.U256.and_comm _ _
  rw [hcomm]
  exact and_highBytes_mod v

private def subStoreFreeMask : List Bool :=
  (List.range cert.prog.length).map fun i =>
    [2, 6, 27, 30, 31, 32, 33, 112, 116, 118, 122, 137, 138, 139, 142, 143, 155, 157, 163, 166,
      167, 169, 170, 171, 202, 209, 231, 236, 245, 246].contains i

private theorem subStoreFree_checked : entriesNoSStore cert.prog subStoreFreeMask = true := by
  decide +kernel

private theorem routeSubscribe : Nonempty (SelectorRoute SubscribeEntry.subscribe.selector t_0032_c0 343) := by
  have found : (findSelector SubscribeEntry.subscribe.selector 60 t_0032_c0).map Subtype.val = some 343 := by
    decide +kernel
  cases routeEq : findSelector SubscribeEntry.subscribe.selector 60 t_0032_c0 with
  | none => rw [routeEq] at found; cases found
  | some route =>
    have eq : route.val = 343 := by
      rw [routeEq, Option.map_some, Option.some.injEq] at found
      exact found
    exact ⟨eq ▸ route.property⟩

private theorem routeUnsubscribe : Nonempty (SelectorRoute SubscribeEntry.unsubscribe.selector t_0032_c0 362) := by
  have found : (findSelector SubscribeEntry.unsubscribe.selector 60 t_0032_c0).map Subtype.val = some 362 := by
    decide +kernel
  cases routeEq : findSelector SubscribeEntry.unsubscribe.selector 60 t_0032_c0 with
  | none => rw [routeEq] at found; cases found
  | some route =>
    have eq : route.val = 362 := by
      rw [routeEq, Option.map_some, Option.some.injEq] at found
      exact found
    exact ⟨eq ▸ route.property⟩

private theorem ne_first_sub : SubscribeEntry.subscribe.selector ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a] := by
  decide

private theorem ne_first_unsub : SubscribeEntry.unsubscribe.selector ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a] := by
  decide

/-! ## 1. `subscribe` stores only after the manager's lock reads zero -/

/-- Every store of `subscribe` lies on the spine of a node where `Blanc.V4.Locked` holds. -/
def SubStoreLocked (F x : Frame.Run.Node) : Prop :=
  ∃ g, g ∈ Frame.Run.spine F.run ∧ x ∈ Frame.Run.spine g.run ∧ LockedAt g

private theorem decodeBytesAt {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {off cds ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 157 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x02, 0xb7] :: off :: cds :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid (a b : U256), SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = a :: b :: rest → mid.start.state.memory.ByteEq mem →
      mid.start.state.world = W → AtNode F g x S C mid endN) : AtNode F g x S C nd endN := by
  apply AtNode.enterCall (show cert.prog[157]? = some t_02b7_c157 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_02b7_c157] at hs
  repeat step_spine_input
  simp only [List.set] at hst
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_02c4_c157] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      dsimp only [t_02d6_c157] at hs
      repeat step_spine_input
      apply cpsPre_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        dsimp only [t_02e4_c157] at hs
        apply cpsPre_ret hs hc hst hm hw
        intro mid he hc hst hm hw
        exact k mid _ _ (tail mid he) hc hst hm hw
      · intro nx _ hs _ _ _ _
        exact haltsAt hs (by decide +kernel) (by decide +kernel)
    · intro nx _ hs _ _ _ _
      exact haltsAt hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

private theorem maskManagerLocal :
    ((Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat) - Bytes.toU256 [1]).and managerWord = managerWord := by
  decide +kernel

/-- `TransferLockCheck.lockCheckLocked` with trivial call obligation `C := fun _ _ => True`. -/
private theorem lockCheckLockedAny {S : Frame.Run.Node → Prop}
    {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {ret : U256} {rest : List U256}
    (rules : ctx.block.rules.stateGas = none)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (notPrecompile : ¬ ctx.block.rules.isPrecompile managerWord.toAddress)
    (pointer : mem.wordAt 64 = 0x80)
    (hs : SFunc.RunPrefix cert nd (.callNext 163 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x2f, 0x9c] :: managerWord :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid v gl, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = v :: rest → gl ∈ Frame.Run.spine F.run → (v = 0 → LockedAt gl) →
      AtNode F gl x S (fun _ _ => True) mid endN) : AtNode F g x S (fun _ _ => True) nd endN := by
  apply AtNode.enterCall (show cert.prog[163]? = some t_2f9c_c163 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_2f9c_c163] at hs
  repeat step_spine_input
  apply cpsPre_gas hs hc hst hm hw
  intro nx v hs hc hst hm hw
  apply TransferWalk.AtNode.anchor
  intro loc
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, pointer] at hst hm
  rw [TransferWalk.maskManager] at hst
  dsimp only [List.set] at hst
  have inF : nx ∈ Frame.Run.spine F.run := loc.mem (spine_self_mem _)
  have hop : nx.start.context.code.getOp nx.start.pc = some (.next (.message .staticcall)) := by
    cases hs with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  have word := @TransferLockReply.lockReply_word nx
  have hstG := hst
  have hcG := hc
  have hwG := hw
  apply TransferWalk.AtNode.staticcallReply hs hc rules hst hm
  · intro _ _ _ _ _
    trivial
  · intro ny hs hc _ arms
    rcases arms with ⟨hst, -⟩ | ⟨sp, spawn, -, -, data, -, hst, memory, g', meter, sub, trail, result⟩
    · obtain ⟨_, hm⟩ : ∃ m, ny.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
      obtain ⟨_, hw⟩ : ∃ w, ny.start.state.world = w := ⟨_, rfl⟩
      repeat step_spine_input
      apply cpsPre_branch hs hc hst hm hw
      · intro _ zero _ _ _ _ _
        exact absurd zero (by decide)
      · intro _ _ hs _ _ _ _
        exact haltsAt hs (by decide +kernel) (by decide +kernel)
    · obtain ⟨rdLen, rdWord⟩ := word hop hstG (hcG ▸ rules) (hwG ▸ installed) (hcG ▸ notPrecompile)
        (lockPacket mem) ⟨sp, spawn, data, g', meter, _, sub, trail, result⟩
      obtain ⟨rd, hrd⟩ : ∃ rd, ny.start.state.machine.returnData = rd := ⟨_, rfl⟩
      rw [hrd] at rdLen rdWord memory
      have hm : ny.start.state.memory.ByteEq (((mem.write (U256.toNat 128)
          (Bytes.toU256 [241, 53, 186, 170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0]).toBytes).write (128 + Bytes.toU256 [4]).toNat
          (Bytes.toU256 [192, 144, 252, 70, 131, 98, 76, 252, 56, 132, 233, 216, 222, 94, 202, 19, 47,
            45, 14, 192, 98, 175, 247, 93, 67, 192, 70, 93, 92, 238, 171, 35]).toBytes).write
          (U256.toNat 128) (rd.take (Bytes.toU256 [32]).toNat)) := by
        rw [memory]
        exact byteEq_write (fun j => (Memory.byteAt_extends _ _ j).trans (hm j)) _ _
      obtain ⟨_, hw⟩ : ∃ w, ny.start.state.world = w := ⟨_, rfl⟩
      apply WithReply.here
      rw [hrd]
      repeat step_spine_input
      apply cpsPre_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        dsimp only [t_3004_c163] at hs
        repeat step_spine_input
        apply cpsPre_branch hs hc hst hm hw
        · intro _ zero _ _ _ _ _
          exact absurd zero (by decide)
        · intro nx _ hs hc hst hm hw
          dsimp only [t_3010_c163] at hs
          repeat step_spine_input
          refine cpsPre_returndatasize_reply (out := rd) hs hc hst hm hw ?_
          intro nx hs hc hst hm hw
          rw [rdLen] at hst
          dsimp only [List.set] at hst
          repeat step_spine_input
          apply cpsPre_branch hs hc hst hm hw
          · intro nx _ hs hc hst hm hw
            refine WithReply.drop ?_
            dsimp only [t_3020_c163] at hs
            repeat step_spine_input
            apply bumpPointerAt hs hc hst hm hw
            intro nx np hs hc hst hm hw
            dsimp only [t_2f7a_c163] at hs
            repeat step_spine_input
            apply replyWordAt hs hc hst hm hw
            intro nx hs hc hst hm hw
            dsimp only [t_3029_c163] at hs
            repeat step_spine_input
            refine cpsPre_jump (show cert.prog[30]? = some t_300a_c30 from rfl) hs hc hst hm hw ?_
            intro nx hs hc hst _ _
            refine lockReturnAt hs hc hst (fun mid v' hs hc hst zero => k mid v' _ hs hc hst inF
              (fun z => ?_)) tail
            have w0 := zero z
            have whole : List.take 32 rd = rd := List.take_of_length_le (by omega)
            have back : ∀ M : Memory, ((M.write (U256.toNat 128) rd).read (U256.toNat 128) 32).1 = rd :=
              fun M => by
                have r := Memory.read_write_exact M (U256.toNat 128) rd
                rwa [rdLen] at r
            rw [Memory.wordAt_write_disjoint _ _ _ _ (by left; rw [U256.length_toBytes]; decide)] at w0
            unfold Memory.wordAt at w0
            rw [show (Bytes.toU256 [32]).toNat = 32 from rfl, whole, back] at w0
            rw [whole] at rdWord
            exact rdWord.symm.trans w0
          · intro _ big _ _ _ _ _
            exact absurd big (by decide)
      · intro _ _ hs _ _ _ _
        exact WithReply.drop (haltsAt hs (by decide +kernel) (by decide +kernel))

/-- **Every `SSTORE` of `subscribe` lies after a node where the manager is locked**, when the
manager's deployed code is installed and it is not a precompile. -/
theorem subscribe_store_locked {F : Frame.Run.Node} {mem : Memory}
    (rules : F.start.context.block.rules.stateGas = none)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = SubscribeEntry.subscribe.selector)
    (installed : (F.start.state.world.state.get managerWord.toAddress).code = PoolManager.code)
    (notPrecompile : ¬ F.start.context.block.rules.isPrecompile managerWord.toAddress)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hst : F.start.state.stack = [])
    (hm : F.start.state.memory.ByteEq mem) :
    ∀ x ∈ Frame.Run.spine F.run, IsSStoreNode x →
      ∃ g ∈ Frame.Run.spine F.run, x ∈ Frame.Run.spine g.run ∧ Blanc.V4.Locked g.start.state.world := by
  intro x hx st
  have walk : ∀ nd : Frame.Run.Node,
      nd.start.context = F.start.context →
      SFunc.RunPrefix cert nd t_0000_c0 none →
      nd.start.state.stack = [] →
      nd.start.state.memory.ByteEq mem →
      nd.start.state.world = F.start.state.world →
      AtNode F F x (SubStoreLocked F) (fun _ _ => True) nd none := by
    intro nd hc hs hst hm hw
    obtain ⟨route⟩ := routeSubscribe
    dsimp only [t_0000_c0] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs _ _ _ _
      exact haltsAt hs (by decide +kernel) (by decide +kernel)
    · intro nx _ hs hc hst hm hw
      dsimp only [t_0022_c0] at hs
      repeat step_spine_input
      rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
      apply cpsPre_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        refine route.enterPrefix (show cert.prog[343]? = some t_0254_c343 from rfl) hs hc hst hm hw ?_
        intro nx hs hc hst hm hw
        dsimp only [t_0254_c343] at hs
        repeat step_spine_input
        refine cpsPre_jump (show cert.prog[84]? = some t_0e72_c84 from rfl) hs hc hst hm hw ?_
        intro nx hs hc hst hm hw
        dsimp only [t_0e72_c84] at hs
        repeat step_spine_input
        apply cpsPre_branch hs hc hst hm hw
        · intro nx _ hs hc hst hm hw
          dsimp only [t_0e7f_c84] at hs
          repeat step_spine_input
          apply addressCheckAt hs hc hst hm hw
          intro nx hs hc hst hm hw
          dsimp only [t_0e8d_c84] at hs
          repeat step_spine_input
          apply cpsPre_branch hs hc hst hm hw
          · intro nx _ hs hc hst hm hw
            dsimp only [t_0ea0_c84] at hs
            repeat step_spine_input
            apply decodeBytesAt hs hc hst hm hw
            intro nx _ _ hs hc hst hm hw
            dsimp only [t_0ead_c84] at hs
            repeat step_spine_input
            simp only [List.set] at hst
            rw [pushedManager] at hst
            have ptr : (mem.write (Bytes.toU256 [64]).toNat (Bytes.toU256 [128]).toBytes).wordAt 64 = 0x80 := by
              rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, Memory.wordAt_write_self]
              rfl
            apply lockCheckLockedAny rules installed notPrecompile ptr hs hc hst hm hw
            intro mid v gl hs hc hst glF lockedOf
            have hw : mid.start.state.world = mid.start.state.world := rfl
            have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
            dsimp only [t_0ed9_c84] at hs
            repeat step_spine_input
            apply cpsPre_branch hs hc hst hm hw
            · intro nx zero _ _ _ _ _
              intro inGl _ later
              exact ⟨fun _ => ⟨gl, glF, spine_mem_spine_trans inGl later, lockedOf zero⟩, fun _ _ => trivial⟩
            · intro nx _ hs _ _ _ _
              exact haltsAt hs (by decide +kernel) (by decide +kernel)
          · intro nx _ hs _ _ _ _
            exact haltsAt hs (by decide +kernel) (by decide +kernel)
        · intro nx _ hs _ _ _ _
          exact haltsAt hs (by decide +kernel) (by decide +kernel)
      · intro _ nonzero _ _ _ _ _
        exact (ne_first_sub (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim
  obtain ⟨g, gF, inG, locked⟩ := (walk F rfl hs hst hm rfl (spine_self_mem F) List.suffix_rfl hx).1 st
  exact ⟨g, gF, inG, lockedAt_iff.mp locked⟩

/-! ## 2. `unsubscribe` clears the record's low byte before writing the subscriber word -/

/-- **A store of `unsubscribe`**: either the record word (`base = 9`) written with low byte zero,
or the subscriber word (`base = 7`) written when the record word's low byte is already zero. -/
def UnsubStore (F x : Frame.Run.Node) : Prop :=
  ∃ tok : U256, tok = Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0) ∧
    tok.toBytes ++ (9 : U256).toBytes ∈ hashed F ∧
    tok.toBytes ++ (7 : U256).toBytes ∈ hashed F ∧
    ((SStoreKey x = keccakTwoWords tok 9 ∧ (SStoreVal x).toNat % 2 ^ 8 = 0) ∨
      (SStoreKey x = keccakTwoWords tok 7 ∧
        ((x.start.state.world.state.get F.start.context.recipient).storage.get
          (keccakTwoWords tok 9)).toNat % 2 ^ 8 = 0))

/-- Pass a store-free internal call for `Ahead F S (fun _ _ => True)` without stepping inside it. -/
private theorem ahead_callNoSStore {F nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {idx : Nat} {g f : SFunc} {e : Entry} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {d : U256} {rest : List U256}
    (found : cert.prog[idx]? = some g) (entry : cert.entries[idx]? = some e)
    (free : g.noSStore subStoreFreeMask = true)
    (hs : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = ctx →
      mid.start.state.stack = out ++ rest.drop e.frame.length →
      SFunc.RunPrefix cert mid f endN → Ahead F S (fun _ _ => True) mid endN) :
    Ahead F S (fun _ _ => True) nd endN := by
  cases hs with
  | cut hop hpn => exact SpineCut.cut (R := Ahead F S (fun _ _ => True)) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    refine SpineStep.step (R := Ahead F S (fun _ _ => True)) hop rfl (by intro h; cases h) next ?_
    intro _ y hy
    exact ⟨fun st => (subrun.noSStore_of_tree (P := fun _ => False) subStoreFree_checked free (fun _ h => by cases h) y hy st).elim,
      fun _ _ => trivial⟩
  | @callRet _ nx mid _ e' _ _ _ d he hg hop next burn subrun hstack cont =>
    cases Option.some.inj (hg.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack : nx.start.state.stack = rest := (List.cons.inj st).2.symm
    have enterCtx := (parentNext_context next).1.trans hc
    obtain ⟨out, len, stack⟩ := hstack
    rw [enterStack] at stack
    have midCtx := subrun.end_context.1.trans enterCtx
    have tailAhead := k mid out len midCtx stack cont
    refine SpineStep.step (R := Ahead F S (fun _ _ => True)) hop rfl (by intro h; cases h) next ?_
    intro loc y hy
    have midInNx : mid ∈ Frame.Run.spine nx.run :=
      Permit2.runSpine_end_mem subrun.toSpine mid rfl
    have midLoc : Frame.Run.spine mid.run <:+ Frame.Run.spine F.run :=
      (spine_suffix_of_mem midInNx).trans loc
    refine ⟨fun store => ?_, fun _ _ => trivial⟩
    exact subrun.noSStore_of_tree subStoreFree_checked free
      (fun m hm z hz stz => by
        cases Option.some.inj hm
        exact (tailAhead midLoc z hz).1 stz) y hy store

private theorem unsubBody {F nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {tok ret : U256} {rest : List U256}
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0))
    (hs : SFunc.RunPrefix cert nd t_315e_c189 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → SpineSStoreP mid (UnsubStore F)) :
    Ahead F (UnsubStore F) (fun _ _ => True) nd ek := by
  dsimp only [t_315e_c189] at hs
  iterate 16 step_spine
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen7
  step_spine_all
  refine Ahead.enterCall (show cert.prog[122]? = some t_0b3b_c122 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_0b3b_c122] at hs
  step_spine_all
  refine cpsPre_ret (R := Ahead F (UnsubStore F) (fun _ _ => True)) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  change Ahead F (UnsubStore F) (fun _ _ => True) mid ek
  dsimp only [t_317b_c189] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branch (R := Ahead F (UnsubStore F) (fun _ _ => True)) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3184_c189] at hs
    iterate 9 step_spine
    simp only [List.set] at hst
    apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen9
    iterate 5 step_spine
    simp only [List.set] at hst
    refine Ahead.store hs (fun _ => ⟨tok, tokArg, seen9, seen7, Or.inl ⟨by
      simp only [SStoreKey, hst, List.headD_cons]; rfl, by
      simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
      exact lowByteClear_mod _⟩⟩) ?_
    intro nx hpn run hs
    obtain ⟨hst, hm', -, written, -, -, -⟩ := step_sstore_world hst run
    rw [hc] at written
    have infoLow : ((nx.start.state.world.state.get F.start.context.recipient).storage.get
        (keccakTwoWords tok 9)).toNat % 2 ^ 8 = 0 := by
      rw [show (Bytes.toU256 [9] : U256) = 9 from rfl] at written
      rw [written]
      exact lowByteClear_mod _
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    generalize hw : nx.start.state.world = W1 at infoLow
    show Ahead F (UnsubStore F) (fun _ _ => True) nx ek
    iterate 10 step_spine
    apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw _
    step_spine_all
    refine Ahead.enterCall (show cert.prog[204]? = some t_0c56_c204 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    dsimp only [t_0c56_c204] at hs
    iterate 6 step_spine
    simp only [List.set] at hst
    refine Ahead.store hs (fun _ => ⟨tok, tokArg, seen9, seen7, Or.inr ⟨by
      simp only [SStoreKey, hst, List.headD_cons]; rfl, by
      rw [hw]; exact infoLow⟩⟩) ?_
    intro nx hpn run hs
    obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    have hw : nx.start.state.world = nx.start.state.world := rfl
    refine cpsPre_ret (R := Ahead F (UnsubStore F) (fun _ _ => True)) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont mid same
    intro _ y hy
    exact ⟨fun st => hs.noSStore_of_tree subStoreFree_checked (by decide +kernel) k y hy st,
      fun _ _ => trivial⟩
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)

/-- **Every `SSTORE` of `unsubscribe` satisfies `UnsubStore`**: either it clears the low byte of
`positionInfo[tok]`, or it writes `subscriber[tok]` when `positionInfo[tok]`'s low byte is already
zero. -/
theorem unsubscribe_subOk {F : Frame.Run.Node} {mem : Memory}
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = SubscribeEntry.unsubscribe.selector)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hst : F.start.state.stack = [])
    (hm : F.start.state.memory.ByteEq mem) :
    ∀ x ∈ Frame.Run.spine F.run, IsSStoreNode x → UnsubStore F x := by
  have walk : ∀ nd : Frame.Run.Node,
      nd.start.context = F.start.context →
      SFunc.RunPrefix cert nd t_0000_c0 none →
      nd.start.state.stack = [] →
      nd.start.state.memory.ByteEq mem →
      Ahead F (UnsubStore F) (fun _ _ => True) nd none := by
    intro nd hc hs hst hm
    obtain ⟨route⟩ := routeUnsubscribe
    have hw : nd.start.state.world = nd.start.state.world := rfl
    dsimp only [t_0000_c0] at hs
    repeat step_spine_input
    refine cpsPre_branch (R := Ahead F (UnsubStore F) (fun _ _ => True)) hs hc hst hm hw ?_ ?_
    · intro nx _ hs _ _ _ _
      exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
    · intro nx _ hs hc hst hm hw
      dsimp only [t_0022_c0] at hs
      repeat step_spine_input
      rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
      refine cpsPre_branch (R := Ahead F (UnsubStore F) (fun _ _ => True)) hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        refine route.enterPrefix (show cert.prog[362]? = some t_01f5_c362 from rfl) hs hc hst hm hw ?_
        intro nx hs hc hst hm hw
        dsimp only [t_01f5_c362] at hs
        step_spine_all
        refine cpsPre_jump (show cert.prog[103]? = some t_1c28_c103 from rfl) hs hc hst hm hw ?_
        intro nx hs hc hst hm hw
        dsimp only [t_1c28_c103] at hs
        repeat step_spine_input
        refine cpsPre_branch (R := Ahead F (UnsubStore F) (fun _ _ => True)) hs hc hst hm hw ?_ ?_
        swap
        · intro nx _ hs _ _ _ _
          exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
        intro nx _ hs hc hst hm hw
        dsimp only [t_1c35_c103] at hs
        repeat step_spine_input
        refine ahead_callNoSStore (show cert.prog[163]? = some t_2f9c_c163 from rfl) rfl
          (by decide +kernel) hs hc hst ?_
        intro mid out len hc hst hs
        match out, len with
        | [v], _ =>
          simp only [List.drop, List.cons_append, List.nil_append] at hst
          have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
          have hw : mid.start.state.world = mid.start.state.world := rfl
          dsimp only [t_1c60_c103] at hs
          step_spine_all
          refine cpsPre_branch (R := Ahead F (UnsubStore F) (fun _ _ => True)) hs hc hst hm hw ?_ ?_
          swap
          · intro nx _ hs _ _ _ _
            exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
          intro nx _ hs hc hst hm hw
          dsimp only [t_1c65_c103] at hs
          step_spine_all
          refine ahead_callNoSStore (show cert.prog[167]? = some t_32b6_c167 from rfl) rfl
            (by decide +kernel) hs hc hst ?_
          intro mid out len hc hst hs
          match out, len with
          | [v'], _ =>
            simp only [List.drop, List.cons_append, List.nil_append] at hst
            have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
            have hw : mid.start.state.world = mid.start.state.world := rfl
            dsimp only [t_1c6e_c103] at hs
            step_spine_all
            refine cpsPre_branch (R := Ahead F (UnsubStore F) (fun _ _ => True)) hs hc hst hm hw ?_ ?_
            swap
            · intro nx _ hs _ _ _ _
              exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
            intro nx _ hs hc hst hm hw
            dsimp only [t_1c74_c103] at hs
            step_spine_all
            refine Ahead.enterCall (show cert.prog[189]? = some t_315e_c189 from rfl) hs hc hst hm hw ?_
            intro nx ek' hs hc hst hm hw cont
            refine unsubBody rfl hs hc hst hm hw ?_
            intro mid same y hy st
            exact ((cont mid same).noSStore_of_tree (P := fun _ => False) subStoreFree_checked (by decide +kernel)
              (fun _ h => by cases h) y hy st).elim
      · intro _ nonzero _ _ _ _ _
        exact (ne_first_unsub (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim
  intro x hx st
  exact (walk F rfl hs hst hm List.suffix_rfl x hx).1 st

/-! ## 3. `subscribe` pairs its record and subscriber writes and rejects codeless zero -/

/-- No node on `nd`'s spine spawns a child, finishes cleanly, or executes `SSTORE`. -/
def QuietNoFinish (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  ∀ x ∈ Frame.Run.spine nd.run, nodeSpawn x = none ∧ IsFinishNode x = false ∧ ¬ IsSStoreNode x

private theorem nodeSpawn_none_of_op {x : Frame.Run.Node} {op : Op}
    (hop : x.start.context.code.getOp x.start.pc = some op)
    (notMsg : ∀ m, op ≠ .next (.message m)) : nodeSpawn x = none := by
  cases h : nodeSpawn x with
  | none => rfl
  | some sp =>
    obtain ⟨m, hm⟩ := nodeSpawn_getOp h
    exact (notMsg m (Option.some.inj (hop.symm.trans hm))).elim

private theorem isFinishNode_of_not_halt {x : Frame.Run.Node} {op : Op}
    (hop : x.start.context.code.getOp x.start.pc = some op)
    (nh : ∀ l, op ≠ .halt l) : IsFinishNode x = false := by
  cases h : IsFinishNode x with
  | false => rfl
  | true =>
    obtain ⟨l, hl⟩ := isFinishNode_getOp h
    exact (nh l (Option.some.inj (hop.symm.trans hl))).elim

private theorem isFinishNode_of_revert {x : Frame.Run.Node}
    (hop : x.start.context.code.getOp x.start.pc = some (.halt .revert)) : IsFinishNode x = false := by
  cases h : IsFinishNode x with
  | false => rfl
  | true =>
    unfold IsFinishNode at h
    split at h
    · rename_i out s head
      rcases x with ⟨r, raw, run⟩
      cases run with
      | halt stepped =>
        have hstep : step r = .ok (.exit (.finished out s)) := by
          cases Frame.Run.Head.halt.inj head
          exact stepped
        unfold step at hstep
        rw [show r.getOp = some (.halt .revert) from hop] at hstep
        dsimp only [HaltOp.step, Frame.Exit.catchHalt, bind, Except.bind, pure, Except.pure] at hstep
        cases h1 : r.state.popToNat with
        | error e => rw [h1] at hstep; cases hstep
        | ok a =>
          rw [h1] at hstep
          dsimp only at hstep
          cases h2 : a.2.popToNat with
          | error e => rw [h2] at hstep; cases hstep
          | ok b =>
            rw [h2] at hstep
            dsimp only at hstep
            cases h3 : b.2.chargeGas (b.2.memoryExpansionCost [(a.1, b.1)]) with
            | error e => rw [h3] at hstep; cases hstep
            | ok c => rw [h3] at hstep; cases hstep
      | next | callDone | callRan | callDoneEnd | callRanEnd => cases head
    · cases h

private theorem quietNoFinish_cons {nd nx : Frame.Run.Node} {e : Option Frame.Run.Node}
    (hnext : nd.parentNext = some nx)
    (here : nodeSpawn nd = none ∧ IsFinishNode nd = false ∧ ¬ IsSStoreNode nd)
    (rest : QuietNoFinish nx e) : QuietNoFinish nd e := by
  intro x hx
  rw [spine_of_parentNext_some hnext] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact here
  · exact rest x hx

private theorem quietNoFinish_last {nd : Frame.Run.Node} {e : Option Frame.Run.Node}
    (last : nd.parentNext = none)
    (here : nodeSpawn nd = none ∧ IsFinishNode nd = false ∧ ¬ IsSStoreNode nd) :
    QuietNoFinish nd e := by
  intro x hx
  rw [spine_of_parentNext_none last, List.mem_singleton] at hx
  subst hx
  exact here

private instance : SpineStep QuietNoFinish where
  step {nd _ _ _} hop quiet noStore hnext k := by
    have hop' : nd.start.context.code.getOp nd.start.pc = some _ := hop
    refine quietNoFinish_cons hnext ⟨?_, ?_, ?_⟩ k
    · exact nodeSpawn_none_of_op hop' (fun m e => by subst e; cases quiet)
    · exact isFinishNode_of_opQuiet (by rw [hop']; exact quiet)
    · exact fun st => noStore (Option.some.inj (hop.symm.trans st.1))

private instance : SpineCut QuietNoFinish where
  cut {nd _} hop quiet noStore last := by
    have hop' : nd.start.context.code.getOp nd.start.pc = some _ := hop
    refine quietNoFinish_last last ⟨?_, ?_, ?_⟩
    · exact nodeSpawn_none_of_op hop' (fun m e => by subst e; cases quiet)
    · exact isFinishNode_of_opQuiet (by rw [hop']; exact quiet)
    · exact fun st => noStore (Option.some.inj (hop.symm.trans st.1))

private theorem quietNoFinish_revert {nd : Frame.Run.Node} {e : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix cert nd (.last .revert) e) : QuietNoFinish nd e := by
  cases hs with
  | cut hop last =>
    refine quietNoFinish_last last ⟨nodeSpawn_none_of_op hop (fun _ h => by cases h),
      isFinishNode_of_revert hop, fun st => by rw [st.1] at hop; cases hop⟩
  | last hop _ last _ =>
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.halt .revert) := hop
    refine quietNoFinish_last last ⟨nodeSpawn_none_of_op hop' (fun _ h => by cases h),
      isFinishNode_of_revert hop', fun st => by rw [st.1] at hop'; cases hop'⟩

private theorem quietNoFinish_panic {nd : Frame.Run.Node} {e : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {st : List U256}
    (hs : SFunc.RunPrefix cert nd t_06a9_c6 e) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : QuietNoFinish nd e := by
  dsimp only [t_06a9_c6] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[116]? = some t_0660_c116 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0660_c116] at hs
  step_spine_all
  exact quietNoFinish_revert hs

/-- After Store 2 (`0x0c0e`) in `subscribe`, when `sub.toAddress = 0` and address `0` has no code,
`t_0f50_c84` reaches `EXTCODESIZE(0) = 0` and reverts at `t_3364_c170` with no spawns, finishes, or
stores. -/
private theorem afterStore2_zero_reverts {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {sub a b c d e f : U256} {rest : List U256}
    (subZero : sub.toAddress = 0) (noCode : (W.state.get 0).code.size = 0)
    (hs : SFunc.RunPrefix cert nd t_0f50_c84 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: c :: d :: e :: sub :: f :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) :
    QuietNoFinish nd none := by
  dsimp only [t_0f50_c84] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_enterCall (R := QuietNoFinish) (fun _ _ _ h => h)
    (show cert.prog[169]? = some t_2495_c169 from rfl) hs hc hst hm hw ?_
  intro nx ek1 hs hc hst hm hw cont1
  dsimp only [t_2495_c169] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_enterCall (R := QuietNoFinish) (fun _ _ _ h => h)
    (show cert.prog[166]? = some t_23c0_c166 from rfl) hs hc hst hm hw ?_
  intro nx ek2 hs hc hst hm hw cont2
  dsimp only [t_23c0_c166] at hs
  iterate 14 step_spine
  simp only [List.set] at hst
  refine cpsPre_calldatacopy (R := QuietNoFinish) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_ret (R := QuietNoFinish) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont2 mid same
  change QuietNoFinish mid ek1
  dsimp only [t_0339_c2] at hs
  step_spine_all
  refine cpsPre_ret (R := QuietNoFinish) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont1 mid same
  change QuietNoFinish mid none
  dsimp only [t_0f89_c84] at hs
  step_spine_all
  refine cpsPre_enterCall (R := QuietNoFinish) (fun _ _ _ h => h)
    (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek3 hs hc hst hm hw cont3
  dsimp only [t_06ae_c118] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branchTo (R := QuietNoFinish) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_06eb_c118] at hs
    step_spine_all
    refine cpsPre_ret (R := QuietNoFinish) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont3 mid same
    change QuietNoFinish mid none
    dsimp only [t_0fb5_c84] at hs
    step_spine_all
    refine cpsPre_enterCall (R := QuietNoFinish) (fun _ _ _ h => h)
      (show cert.prog[170]? = some t_334b_c170 from rfl) hs hc hst hm hw ?_
    intro nx ek4 hs hc hst hm hw _
    dsimp only [t_334b_c170] at hs
    step_spine_all
    refine cpsPre_extcodesize_eq (R := QuietNoFinish) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    rw [subZero, noCode] at hst
    step_spine_all
    refine cpsPre_branch (R := QuietNoFinish) hs hc hst hm hw ?_ ?_
    · intro _ zero _ _ _ _ _
      exact absurd zero (by decide)
    · intro nx _ hs hc hst hm hw
      dsimp only [t_3364_c170] at hs
      step_spine_all
      exact quietNoFinish_revert hs
  · intro nx g _ found hs hc hst hm hw
    cases Option.some.inj (found.symm.trans (show cert.prog[6]? = some t_06a9_c6 from rfl))
    exact quietNoFinish_panic hs hc hst hm hw

/-- **The paired-write and zero-rejection guarantee of a `subscribe` frame `F`**:
either `F` executes no `SSTORE` at all, or at its first `SSTORE` (`w1`):
1. strictly before `w1`, no `SSTORE` runs and every spawn is static;
2. on `w1`'s spine, every `SSTORE` writes `keccakTwoWords tok 9` or `keccakTwoWords tok 7`
   (both preimages hashed by `F`);
3. if `sub.toAddress = 0` and address `0` has no code at `w1`, no node on `w1`'s spine spawns or
   finishes;
4. if `sub.toAddress ≠ 0`, either no node on `w1`'s spine spawns or finishes, or there is
   `nx2 ∈ spine w1.run` with no spawns or finishes strictly before `nx2`,
   `((nx2.start.state.world.state.get F.start.context.recipient).storage.get (keccakTwoWords tok 7)).toAddress = sub.toAddress`,
   and no `SSTORE` on `nx2`'s spine. -/
def SubPairOk (F : Frame.Run.Node) : Prop :=
  (∀ x ∈ Frame.Run.spine F.run, ¬ IsSStoreNode x) ∨
  ∃ (tok sub : U256) (w1 : Frame.Run.Node),
    tok = Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0) ∧
    sub = Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0) ∧
    w1 ∈ Frame.Run.spine F.run ∧
    tok.toBytes ++ (9 : U256).toBytes ∈ hashed F ∧
    tok.toBytes ++ (7 : U256).toBytes ∈ hashed F ∧
    (∀ x ∈ Frame.Run.spine F.run, x ∉ Frame.Run.spine w1.run →
      ¬ IsSStoreNode x ∧ ∀ s, nodeSpawn x = some s → s.child.message.context.isStatic = true) ∧
    (∀ x ∈ Frame.Run.spine w1.run, IsSStoreNode x →
      SStoreKey x = keccakTwoWords tok 9 ∨ SStoreKey x = keccakTwoWords tok 7) ∧
    (sub.toAddress = 0 → (w1.start.state.world.state.get 0).code.size = 0 →
      ∀ x ∈ Frame.Run.spine w1.run, nodeSpawn x = none ∧ IsFinishNode x = false) ∧
    (sub.toAddress ≠ 0 →
      (∀ x ∈ Frame.Run.spine w1.run, nodeSpawn x = none ∧ IsFinishNode x = false) ∨
      ∃ nx2 ∈ Frame.Run.spine w1.run,
        (∀ x ∈ Frame.Run.spine w1.run, x ∉ Frame.Run.spine nx2.run →
          nodeSpawn x = none ∧ IsFinishNode x = false) ∧
        ((nx2.start.state.world.state.get F.start.context.recipient).storage.get
          (keccakTwoWords tok 7)).toAddress = sub.toAddress ∧
        (∀ x ∈ Frame.Run.spine nx2.run, ¬ IsSStoreNode x))

/-- Walk goal from `nd` to the frame's end, establishing `SubPairOk`-like facts on `nd`'s spine. -/
private def PreSub1 (F nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  Frame.Run.spine nd.run <:+ Frame.Run.spine F.run →
  (∀ x ∈ Frame.Run.spine nd.run, ¬ IsSStoreNode x) ∨
  ∃ (tok sub : U256) (w1 : Frame.Run.Node),
    tok = Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0) ∧
    sub = Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0) ∧
    w1 ∈ Frame.Run.spine nd.run ∧
    tok.toBytes ++ (9 : U256).toBytes ∈ hashed F ∧
    tok.toBytes ++ (7 : U256).toBytes ∈ hashed F ∧
    (∀ x ∈ Frame.Run.spine nd.run, x ∉ Frame.Run.spine w1.run →
      ¬ IsSStoreNode x ∧ ∀ s, nodeSpawn x = some s → s.child.message.context.isStatic = true) ∧
    (∀ x ∈ Frame.Run.spine w1.run, IsSStoreNode x →
      SStoreKey x = keccakTwoWords tok 9 ∨ SStoreKey x = keccakTwoWords tok 7) ∧
    (sub.toAddress = 0 → (w1.start.state.world.state.get 0).code.size = 0 →
      ∀ x ∈ Frame.Run.spine w1.run, nodeSpawn x = none ∧ IsFinishNode x = false) ∧
    (sub.toAddress ≠ 0 →
      (∀ x ∈ Frame.Run.spine w1.run, nodeSpawn x = none ∧ IsFinishNode x = false) ∨
      ∃ nx2 ∈ Frame.Run.spine w1.run,
        (∀ x ∈ Frame.Run.spine w1.run, x ∉ Frame.Run.spine nx2.run →
          nodeSpawn x = none ∧ IsFinishNode x = false) ∧
        ((nx2.start.state.world.state.get F.start.context.recipient).storage.get
          (keccakTwoWords tok 7)).toAddress = sub.toAddress ∧
        (∀ x ∈ Frame.Run.spine nx2.run, ¬ IsSStoreNode x))

private theorem preSub1_step {F nd nx : Frame.Run.Node} {e : Option Frame.Run.Node}
    (hnext : nd.parentNext = some nx)
    (noSt : ¬ IsSStoreNode nd)
    (static : ∀ s, nodeSpawn nd = some s → s.child.message.context.isStatic = true)
    (rest : PreSub1 F nx e) : PreSub1 F nd e := by
  intro loc
  have locNx : Frame.Run.spine nx.run <:+ Frame.Run.spine F.run := by
    rw [spine_of_parentNext_some hnext] at loc
    exact (List.suffix_cons _ _).trans loc
  rcases rest locNx with none | ⟨tok, sub, w1, htok, hsub, w1In, h9, h7, pre, stores, zero, nz⟩
  · left
    intro x hx
    rw [spine_of_parentNext_some hnext] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact noSt
    · exact none x hx
  · right
    refine ⟨tok, sub, w1, htok, hsub, by rw [spine_of_parentNext_some hnext]; exact List.mem_cons_of_mem _ w1In,
      h9, h7, ?_, stores, zero, nz⟩
    intro x hx notIn
    rw [spine_of_parentNext_some hnext] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨noSt, static⟩
    · exact pre x hx notIn

private theorem preSub1_noStore {F nd : Frame.Run.Node} {e : Option Frame.Run.Node}
    (h : ∀ x ∈ Frame.Run.spine nd.run, ¬ IsSStoreNode x) : PreSub1 F nd e :=
  fun _ => Or.inl h

private instance {F : Frame.Run.Node} : SpineStep (PreSub1 F) where
  step {nd _ _ _} hop quiet noStore hnext k :=
    preSub1_step hnext (fun st => noStore (Option.some.inj (hop.symm.trans st.1)))
      (fun s sp => by
        obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
        have hop' : nd.start.context.code.getOp nd.start.pc = some _ := hop
        rw [hop'] at hm
        cases Option.some.inj hm
        cases quiet) k

private instance {F : Frame.Run.Node} : SpineCut (PreSub1 F) where
  cut hop _ noStore last :=
    preSub1_noStore fun x hx st => by
      rw [spine_of_parentNext_none last, List.mem_singleton] at hx
      subst hx
      exact noStore (Option.some.inj (hop.symm.trans st.1))

private theorem preSub1_closed {F nd : Frame.Run.Node} {f : SFunc} {e : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix cert nd f e) (free : f.noSStore subStoreFreeMask = true)
    (endNone : e = none) : PreSub1 F nd e := by
  subst endNone
  exact preSub1_noStore fun x hx st =>
    (hs.noSStore_of_tree (P := fun _ => False) subStoreFree_checked free (fun _ h => by cases h) x hx st).elim

private theorem preSub1_mappingHash {F nd : Frame.Run.Node} {f : SFunc} {e : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {key base : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .keccak256) f) e)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunPrefix cert nx f e → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → key.toBytes ++ base.toBytes ∈ hashed F → PreSub1 F nx e) :
    PreSub1 F nd e := by
  intro loc
  have seen : key.toBytes ++ base.toBytes ∈ hashed F := by
    have op : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .keccak256)) := by
      cases hs with
      | cut hop _ => exact hop
      | next hop _ _ _ _ => exact hop
    have raw := nodeHash_keccak op hst
    have readEq : (nd.start.state.memory.read 0 64).1 = (mem.read 0 64).1 :=
      Memory.read_eq_of_agreeOn (hm.agreeOn _ _)
    have hAt : hashedAt? (bare nd) = some (key.toBytes ++ base.toBytes) := by
      unfold nodeHash at raw
      cases hi : hashedAt? (bare nd) with
      | none => rw [hi] at raw; cases raw
      | some bs =>
        rw [hi, Option.toList_some, List.singleton_inj,
          show (0 : U256).toNat = 0 from rfl, show (64 : U256).toNat = 64 from rfl,
          readEq, input] at raw
        exact congrArg some raw
    exact List.mem_filterMap.mpr ⟨nd, loc.subset (spine_self_mem nd), hAt⟩
  exact cpsPre_keccak256 (R := PreSub1 F) hs hc hst hm hw (fun nx hs' hc' hst' hm' hw' => by
    change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at hst'
    rw [input] at hst'
    exact k nx hs' hc' hst' hm' hw' seen) loc

/-- Walk a store-free, static-only call (such as `t_2f9c_c163`, `t_32b6_c167`, `t_0b3b_c122`) inside
`PreSub1`. -/
private theorem preSub1_callQuiet {F nd : Frame.Run.Node} {idx : Nat} {g f : SFunc} {e : Entry}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {d : U256} {rest : List U256}
    (found : cert.prog[idx]? = some g) (entry : cert.entries[idx]? = some e)
    (free : g.noSStore subStoreFreeMask = true)
    (staticOnly : ∀ nx ek, nx.start.context = ctx → SFunc.RunPrefix cert nx g ek →
      (∀ x ∈ Frame.Run.spine nx.run, (∀ m, ek = some m → x ∉ Frame.Run.spine m.run) →
        ∀ s, nodeSpawn x = some s → s.child.message.context.isStatic = true))
    (hs : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = ctx →
      mid.start.state.stack = out ++ rest.drop e.frame.length →
      SFunc.RunPrefix cert mid f endN → PreSub1 F mid endN) :
    PreSub1 F nd endN := by
  cases hs with
  | cut hop hpn => exact SpineCut.cut (R := PreSub1 F) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    exact SpineStep.step (R := PreSub1 F) hop rfl (by intro h; cases h) next
      (preSub1_noStore fun x hx st =>
        (subrun.noSStore_of_tree (P := fun _ => False) subStoreFree_checked free (fun _ h => by cases h) x hx st).elim)
  | @callRet _ nx mid _ e' _ _ _ d he hg hop next burn subrun hstack cont =>
    cases Option.some.inj (hg.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack : nx.start.state.stack = rest := (List.cons.inj st).2.symm
    have enterCtx := (parentNext_context next).1.trans hc
    obtain ⟨out, len, stack⟩ := hstack
    rw [enterStack] at stack
    have midCtx := subrun.end_context.1.trans enterCtx
    have tailPre := k mid out len midCtx stack cont
    refine SpineStep.step (R := PreSub1 F) hop rfl (by intro h; cases h) next ?_
    intro loc
    have midInNx : mid ∈ Frame.Run.spine nx.run := Permit2.runSpine_end_mem subrun.toSpine mid rfl
    have midLoc : Frame.Run.spine mid.run <:+ Frame.Run.spine F.run :=
      (spine_suffix_of_mem midInNx).trans loc
    have subNoStore : ∀ x ∈ Frame.Run.spine nx.run, x ∉ Frame.Run.spine mid.run → ¬ IsSStoreNode x := by
      intro x hx notMid stx
      have := subrun.noSStore_of_tree (P := fun z => z ∈ Frame.Run.spine mid.run) subStoreFree_checked free
        (fun m hm z hz _ => by cases Option.some.inj hm; exact hz) x hx stx
      exact notMid this
    rcases tailPre midLoc with none | ⟨tok, sub, w1, htok, hsub, w1In, h9, h7, pre, stores, zero, nz⟩
    · left
      intro x hx stx
      by_cases xm : x ∈ Frame.Run.spine mid.run
      · exact none x xm stx
      · exact subNoStore x hx xm stx
    · right
      refine ⟨tok, sub, w1, htok, hsub, spine_mem_spine_trans midInNx w1In, h9, h7, ?_, stores, zero, nz⟩
      intro x hx notW1
      by_cases xm : x ∈ Frame.Run.spine mid.run
      · exact pre x xm notW1
      · exact ⟨subNoStore x hx xm, staticOnly nx (some mid) enterCtx subrun x hx (fun m hm => by cases Option.some.inj hm; exact xm)⟩

/-- Helper: every spawn in `t_2f9c_c163` (`exttload`) is a `STATICCALL`. -/
private def OnlyStaticBefore (ek : Option Frame.Run.Node) (nd : Frame.Run.Node)
    (_ : Option Frame.Run.Node) : Prop :=
  ∀ x ∈ Frame.Run.spine nd.run, (∀ m, ek = some m → x ∉ Frame.Run.spine m.run) →
    ∀ s, nodeSpawn x = some s → s.child.message.context.isStatic = true

private instance {ek : Option Frame.Run.Node} : SpineStep (OnlyStaticBefore ek) where
  step {nd _ _ _} hop quiet _ hnext k := fun x hx notM s sp => by
    rw [spine_of_parentNext_some hnext] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
      have hop' : x.start.context.code.getOp x.start.pc = some _ := hop
      rw [hop'] at hm
      cases Option.some.inj hm
      cases quiet
    · exact k x hx notM s sp

private instance {ek : Option Frame.Run.Node} : SpineCut (OnlyStaticBefore ek) where
  cut {nd _} hop quiet _ last := fun x hx _ s sp => by
    rw [spine_of_parentNext_none last, List.mem_singleton] at hx
    subst hx
    obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
    have hop' : x.start.context.code.getOp x.start.pc = some _ := hop
    rw [hop'] at hm
    cases Option.some.inj hm
    cases quiet

private def subQuietMask : List Bool :=
  (List.range cert.prog.length).map fun i =>
    [1, 2, 6, 27, 30, 31, 32, 33, 112, 116, 118, 122, 137, 138, 139, 142, 143, 155, 157, 166, 167,
      169, 171, 202, 209, 231, 236, 246].contains i

private theorem subQuiet_checked : entriesAheadQuiet cert.prog subQuietMask = true := by
  decide +kernel

private theorem quiet_onlyStatic {nd : Frame.Run.Node} {f : SFunc} {ek : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix cert nd f ek) (q : f.aheadQuiet subQuietMask = true) :
    OnlyStaticBefore ek nd ek := by
  have noSpawn : Ahead nd (fun _ => True) (fun x _ => ∀ m, ek = some m → x ∈ Frame.Run.spine m.run) nd ek :=
    hs.ahead_of_quiet subQuiet_checked q (fun m hm _ y hy =>
      ⟨fun _ => trivial, fun _ _ m' hm' => by cases Option.some.inj (hm.symm.trans hm'); exact hy⟩)
  intro x hx notM s sp
  cases ek with
  | none =>
    have h := (noSpawn List.suffix_rfl x hx).2 s sp
    -- Actually `ek = none` means `C` is vacuously true above! Use `False` directly for `ek = none`:
    have noSpawnNone : Ahead nd (fun _ => True) (fun _ _ => False) nd none :=
      hs.ahead_of_quiet subQuiet_checked q (fun _ hm => by cases hm)
    exact ((noSpawnNone List.suffix_rfl x hx).2 s sp).elim
  | some m =>
    exact absurd ((noSpawn List.suffix_rfl x hx).2 s sp m rfl) (notM m rfl)

private theorem staticcall_spawn_stack {ctx : CallContext} {s : Frame.State} {child : Frame}
    {pending : Pending} (hn : ctx.block.rules.stateGas = none)
    (hsp : MessageOp.step ctx s .staticcall = .spawn child pending) :
    ∃ gas target ii size oi os rest,
      s.stack = gas :: target :: ii :: size :: oi :: os :: rest := by
  rcases s with ⟨⟨ops, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩
  any_goals
    simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
      Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
      Machine.popToAddress, Machine.pop, Frame.State.withMachine, MessageOp.Outcome.ofExcept,
      reduceCtorEq] at hsp
  exact ⟨a, b, c, d, e, f, rest, rfl⟩

private theorem staticcall_spawn_isStatic {ctx : CallContext} {s : Frame.State} {child : Frame}
    {pending : Pending} (hn : ctx.block.rules.stateGas = none)
    (hsp : MessageOp.step ctx s .staticcall = .spawn child pending) :
    child.message.context.isStatic = true := by
  obtain ⟨_, _, _, _, _, _, _, hst⟩ := staticcall_spawn_stack hn hsp
  exact staticcall_spawn_static hst hn hsp

/-- Every spawn of `t_2f9c_c163` (`exttload`) before its return is a `STATICCALL`. -/
private theorem query_onlyStatic {nd : Frame.Run.Node} {ek : Option Frame.Run.Node}
    (hn : nd.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_2f9c_c163 ek) : OnlyStaticBefore ek nd ek := by
  have hc : nd.start.context = nd.start.context := rfl
  have hm : nd.start.state.memory.ByteEq nd.start.state.memory := fun _ => rfl
  have hw : nd.start.state.world = nd.start.state.world := rfl
  -- Direct step down `t_2f9c_c163` (no stack assumptions needed for `OnlyStaticBefore`):
  have stepPlain : ∀ {n : Frame.Run.Node} {op : PlainOp} {f : SFunc},
      SFunc.RunPrefix cert n (.next (.plain op) f) ek →
      (∀ nx, n.parentNext = some nx → nx.start.context.block.rules.stateGas = none →
        SFunc.RunPrefix cert nx f ek → OnlyStaticBefore ek nx ek) →
      n.start.context.block.rules.stateGas = none →
      OnlyStaticBefore ek n ek := by
    intro n op f run k hn'
    cases run with
    | cut hop last =>
      intro x hx _ s sp
      rw [spine_of_parentNext_none last, List.mem_singleton] at hx
      subst hx
      obtain ⟨m, hm'⟩ := nodeSpawn_getOp sp
      rw [hop] at hm'
      cases Option.some.inj hm'
    | next hop _ hnext _ tail =>
      intro x hx notM s sp
      rw [spine_of_parentNext_some hnext] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨m, hm'⟩ := nodeSpawn_getOp sp
        rw [hop] at hm'
        cases Option.some.inj hm'
      · exact k _ hnext ((congrArg (fun c => c.block.rules.stateGas) (parentNext_context hnext).1).trans hn')
          tail x hx notM s sp
  have stepPush : ∀ {n : Frame.Run.Node} {bs : Bytes} {hb : bs.length ≤ 32} {f : SFunc},
      SFunc.RunPrefix cert n (.next (.push bs hb) f) ek →
      (∀ nx, n.parentNext = some nx → nx.start.context.block.rules.stateGas = none →
        SFunc.RunPrefix cert nx f ek → OnlyStaticBefore ek nx ek) →
      n.start.context.block.rules.stateGas = none →
      OnlyStaticBefore ek n ek := by
    intro n bs hb f run k hn'
    cases run with
    | cut hop last =>
      intro x hx _ s sp
      rw [spine_of_parentNext_none last, List.mem_singleton] at hx
      subst hx
      obtain ⟨m, hm'⟩ := nodeSpawn_getOp sp
      rw [hop] at hm'
      cases Option.some.inj hm'
    | next hop _ hnext _ tail =>
      intro x hx notM s sp
      rw [spine_of_parentNext_some hnext] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨m, hm'⟩ := nodeSpawn_getOp sp
        rw [hop] at hm'
        cases Option.some.inj hm'
      · exact k _ hnext ((congrArg (fun c => c.block.rules.stateGas) (parentNext_context hnext).1).trans hn')
          tail x hx notM s sp
  have stepDest : ∀ {n : Frame.Run.Node} {f : SFunc},
      SFunc.RunPrefix cert n (.dest f) ek →
      (∀ nx, n.parentNext = some nx → nx.start.context.block.rules.stateGas = none →
        SFunc.RunPrefix cert nx f ek → OnlyStaticBefore ek nx ek) →
      n.start.context.block.rules.stateGas = none →
      OnlyStaticBefore ek n ek := by
    intro n f run k hn'
    cases run with
    | cut hop last =>
      intro x hx _ s sp
      rw [spine_of_parentNext_none last, List.mem_singleton] at hx
      subst hx
      obtain ⟨m, hm'⟩ := nodeSpawn_getOp sp
      rw [hop] at hm'
      cases Option.some.inj hm'
    | dest hop hnext _ tail =>
      intro x hx notM s sp
      rw [spine_of_parentNext_some hnext] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨m, hm'⟩ := nodeSpawn_getOp sp
        rw [hop] at hm'
        cases Option.some.inj hm'
      · exact k _ hnext ((congrArg (fun c => c.block.rules.stateGas) (parentNext_context hnext).1).trans hn')
          tail x hx notM s sp
  dsimp only [t_2f9c_c163] at hs
  apply stepDest hs _ hn; intro _ _ hn hs
  apply stepPush hs _ hn; intro _ _ hn hs
  apply stepPush hs _ hn; intro _ _ hn hs
  apply stepPush hs _ hn; intro _ _ hn hs
  apply stepPush hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPush hs _ hn; intro _ _ hn hs
  apply stepPush hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPush hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPush hs _ hn; intro _ _ hn hs
  apply stepPush hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  apply stepPlain hs _ hn; intro _ _ hn hs
  cases hs with
  | cut hop last =>
    intro x hx _ s sp
    rw [spine_of_parentNext_none last, List.mem_singleton] at hx
    subst hx
    obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
    exact staticcall_spawn_isStatic hn actual
  | next hop _ hnext _ tail =>
    intro x hx notM s sp
    rw [spine_of_parentNext_some hnext] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
      exact staticcall_spawn_isStatic hn actual
    · exact quiet_onlyStatic tail (by decide +kernel) x hx notM s sp

/-- Walk from Store 1 (`t_0f10_c84`) through Store 2 (`t_0c0e_c168`) and `t_0f50_c84` to produce
the second disjunct of `SubPairOk`. -/
private def AfterStore1 (F : Frame.Run.Node) (tok sub : U256) (w1 : Frame.Run.Node)
    (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  (∀ x ∈ Frame.Run.spine nd.run, IsSStoreNode x →
    SStoreKey x = keccakTwoWords tok 9 ∨ SStoreKey x = keccakTwoWords tok 7) ∧
  (sub.toAddress = 0 → (w1.start.state.world.state.get 0).code.size = 0 →
    ∀ x ∈ Frame.Run.spine nd.run, nodeSpawn x = none ∧ IsFinishNode x = false) ∧
  (sub.toAddress ≠ 0 →
    (∀ x ∈ Frame.Run.spine nd.run, nodeSpawn x = none ∧ IsFinishNode x = false) ∨
    ∃ nx2 ∈ Frame.Run.spine nd.run,
      (∀ x ∈ Frame.Run.spine nd.run, x ∉ Frame.Run.spine nx2.run →
        nodeSpawn x = none ∧ IsFinishNode x = false) ∧
      ((nx2.start.state.world.state.get F.start.context.recipient).storage.get
        (keccakTwoWords tok 7)).toAddress = sub.toAddress ∧
      (∀ x ∈ Frame.Run.spine nx2.run, ¬ IsSStoreNode x))

private theorem afterStore1_cons {F w1 nd nx : Frame.Run.Node} {tok sub : U256}
    {e : Option Frame.Run.Node} (hnext : nd.parentNext = some nx)
    (st : IsSStoreNode nd → SStoreKey nd = keccakTwoWords tok 9 ∨ SStoreKey nd = keccakTwoWords tok 7)
    (noSp : nodeSpawn nd = none) (noFin : IsFinishNode nd = false)
    (rest : AfterStore1 F tok sub w1 nx e) : AfterStore1 F tok sub w1 nd e := by
  obtain ⟨stores, zero, nz⟩ := rest
  refine ⟨fun x hx stx => ?_, fun sz nc x hx => ?_, fun snz => ?_⟩
  · rw [spine_of_parentNext_some hnext] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact st stx
    · exact stores x hx stx
  · rw [spine_of_parentNext_some hnext] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨noSp, noFin⟩
    · exact zero sz nc x hx
  · rcases nz snz with all | ⟨nx2, inNx, pre, subAt, noSt⟩
    · left
      intro x hx
      rw [spine_of_parentNext_some hnext] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨noSp, noFin⟩
      · exact all x hx
    · right
      refine ⟨nx2, by rw [spine_of_parentNext_some hnext]; exact List.mem_cons_of_mem _ inNx,
        fun x hx notIn => ?_, subAt, noSt⟩
      rw [spine_of_parentNext_some hnext] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨noSp, noFin⟩
      · exact pre x hx notIn

private theorem afterStore1_last {F w1 nd : Frame.Run.Node} {tok sub : U256}
    {e : Option Frame.Run.Node} (last : nd.parentNext = none)
    (st : IsSStoreNode nd → SStoreKey nd = keccakTwoWords tok 9 ∨ SStoreKey nd = keccakTwoWords tok 7)
    (noSp : nodeSpawn nd = none) (noFin : IsFinishNode nd = false) :
    AfterStore1 F tok sub w1 nd e := by
  refine ⟨fun x hx stx => ?_, fun _ _ x hx => ?_, fun _ => Or.inl fun x hx => ?_⟩ <;>
    (rw [spine_of_parentNext_none last, List.mem_singleton] at hx; subst hx)
  · exact st stx
  · exact ⟨noSp, noFin⟩
  · exact ⟨noSp, noFin⟩

private instance {F w1 : Frame.Run.Node} {tok sub : U256} : SpineStep (AfterStore1 F tok sub w1) where
  step {nd _ _ _} hop quiet noStore hnext k :=
    let hop' : nd.start.context.code.getOp nd.start.pc = some _ := hop
    afterStore1_cons hnext
      (fun st => (noStore (Option.some.inj (hop.symm.trans st.1))).elim)
      (nodeSpawn_none_of_op hop' (fun m e => by subst e; cases quiet))
      (isFinishNode_of_opQuiet (by rw [hop']; exact quiet)) k

private instance {F w1 : Frame.Run.Node} {tok sub : U256} : SpineCut (AfterStore1 F tok sub w1) where
  cut {nd _} hop quiet noStore last :=
    let hop' : nd.start.context.code.getOp nd.start.pc = some _ := hop
    afterStore1_last last
      (fun st => (noStore (Option.some.inj (hop.symm.trans st.1))).elim)
      (nodeSpawn_none_of_op hop' (fun m e => by subst e; cases quiet))
      (isFinishNode_of_opQuiet (by rw [hop']; exact quiet))

/-- **`subscribe` pairs its record and subscriber writes and rejects codeless address zero**:
given a `subscribe` frame whose recipient is not address `0` (in particular `Posm.addr`), its
spine satisfies `SubPairOk F`. -/
theorem subscribe_pair {F : Frame.Run.Node} {mem : Memory}
    (rules : F.start.context.block.rules.stateGas = none)
    (recipNZ : F.start.context.recipient ≠ 0)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = SubscribeEntry.subscribe.selector)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hst : F.start.state.stack = [])
    (hm : F.start.state.memory.ByteEq mem) : SubPairOk F := by
  have walk : ∀ nd : Frame.Run.Node,
      nd.start.context = F.start.context →
      SFunc.RunPrefix cert nd t_0000_c0 none →
      nd.start.state.stack = [] →
      nd.start.state.memory.ByteEq mem →
      PreSub1 F nd none := by
    intro nd hc hs hst hm
    obtain ⟨route⟩ := routeSubscribe
    have hw : nd.start.state.world = nd.start.state.world := rfl
    dsimp only [t_0000_c0] at hs
    repeat step_spine_input
    refine cpsPre_branch (R := PreSub1 F) hs hc hst hm hw ?_ ?_
    · intro nx _ hs _ _ _ _
      exact preSub1_closed hs (by decide +kernel) rfl
    · intro nx _ hs hc hst hm hw
      dsimp only [t_0022_c0] at hs
      repeat step_spine_input
      rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
      refine cpsPre_branch (R := PreSub1 F) hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        refine route.enterPrefix (show cert.prog[343]? = some t_0254_c343 from rfl) hs hc hst hm hw ?_
        intro nx hs hc hst hm hw
        dsimp only [t_0254_c343] at hs
        step_spine_all
        refine cpsPre_jump (show cert.prog[84]? = some t_0e72_c84 from rfl) hs hc hst hm hw ?_
        intro nx hs hc hst hm hw
        dsimp only [t_0e72_c84] at hs
        repeat step_spine_input
        refine cpsPre_branch (R := PreSub1 F) hs hc hst hm hw ?_ ?_
        swap
        · intro nx _ hs _ _ _ _
          exact preSub1_closed hs (by decide +kernel) rfl
        intro nx _ hs hc hst hm hw
        dsimp only [t_0e7f_c84] at hs
        repeat step_spine_input
        refine preSub1_callQuiet (show cert.prog[155]? = some t_0295_c155 from rfl) rfl
          (by decide +kernel) (fun _ _ _ run => quiet_onlyStatic run (by decide +kernel)) hs hc hst ?_
        intro mid out len hc hst hs
        match out, len with
        | [], _ =>
          dsimp only [List.length, List.drop, List.nil_append] at hst
          have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
          have hw : mid.start.state.world = mid.start.state.world := rfl
          dsimp only [t_0e8d_c84] at hs
          repeat step_spine_input
          generalize tokArg : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4]).toNat 32 0) = tok at hst
          generalize subArg : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [36]).toNat 32 0) = sub at hst
          refine cpsPre_branch (R := PreSub1 F) hs hc hst hm hw ?_ ?_
          swap
          · intro nx _ hs _ _ _ _
            exact preSub1_closed hs (by decide +kernel) rfl
          intro nx _ hs hc hst hm hw
          dsimp only [t_0ea0_c84] at hs
          repeat step_spine_input
          refine preSub1_callQuiet (show cert.prog[157]? = some t_02b7_c157 from rfl) rfl
            (by decide +kernel) (fun _ _ _ run => quiet_onlyStatic run (by decide +kernel)) hs hc hst ?_
          intro mid out len hc hst hs
          match out, len with
          | [dlen, doff], _ =>
            dsimp only [List.length, List.drop, List.cons_append, List.nil_append] at hst
            have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
            have hw : mid.start.state.world = mid.start.state.world := rfl
            dsimp only [t_0ead_c84] at hs
            step_spine_all
            simp only [List.set] at hst
            refine preSub1_callQuiet (show cert.prog[163]? = some t_2f9c_c163 from rfl) rfl
              (by decide +kernel) (fun nx _ hctx run => query_onlyStatic (hctx ▸ rules) run) hs hc hst ?_
            intro mid out len hc hst hs
            match out, len with
            | [v], _ =>
              dsimp only [List.length, List.drop, List.cons_append, List.nil_append] at hst
              have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
              have hw : mid.start.state.world = mid.start.state.world := rfl
              dsimp only [t_0ed9_c84] at hs
              step_spine_all
              refine cpsPre_branch (R := PreSub1 F) hs hc hst hm hw ?_ ?_
              swap
              · intro nx _ hs _ _ _ _
                exact preSub1_closed hs (by decide +kernel) rfl
              intro nx _ hs hc hst hm hw
              dsimp only [t_0ede_c84] at hs
              step_spine_all
              refine preSub1_callQuiet (show cert.prog[167]? = some t_32b6_c167 from rfl) rfl
                (by decide +kernel) (fun _ _ _ run => quiet_onlyStatic run (by decide +kernel)) hs hc hst ?_
              intro mid out len hc hst hs
              match out, len with
              | [v'], _ =>
                dsimp only [List.length, List.drop, List.cons_append, List.nil_append] at hst
                have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
                have hw : mid.start.state.world = mid.start.state.world := rfl
                dsimp only [t_0ee7_c84] at hs
                step_spine_all
                refine cpsPre_branch (R := PreSub1 F) hs hc hst hm hw ?_ ?_
                swap
                · intro nx _ hs _ _ _ _
                  exact preSub1_closed hs (by decide +kernel) rfl
                intro nx _ hs hc hst hm hw
                dsimp only [t_0eed_c84] at hs
                iterate 15 step_spine
                refine preSub1_mappingHash hs hc hst hm hw (readMapping _ _ _) ?_
                intro nx hs hc hst hm hw seen7
                step_spine_all
                refine preSub1_callQuiet (show cert.prog[122]? = some t_0b3b_c122 from rfl) rfl
                  (by decide +kernel) (fun _ _ _ run => quiet_onlyStatic run (by decide +kernel)) hs hc hst ?_
                intro mid out len hc hst hs
                match out, len with
                | [v''], _ =>
                  dsimp only [List.length, List.drop, List.cons_append, List.nil_append] at hst
                  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
                  have hw : mid.start.state.world = mid.start.state.world := rfl
                  dsimp only [t_0f09_c84] at hs
                  step_spine_all
                  refine cpsPre_branch (R := PreSub1 F) hs hc hst hm hw ?_ ?_
                  swap
                  · intro nx _ hs _ _ _ _
                    exact preSub1_closed hs (by decide +kernel) rfl
                  intro nx _ hs hc hst hm hw
                  dsimp only [t_0f10_c84] at hs
                  iterate 10 step_spine
                  simp only [List.set] at hst
                  refine preSub1_mappingHash hs hc hst hm hw (readMapping _ _ _) ?_
                  intro nx hs hc hst hm hw seen9
                  iterate 5 step_spine
                  simp only [List.set] at hst
                  intro locW1
                  right
                  refine ⟨tok, sub, nx, tokArg.symm, subArg.symm, spine_self_mem nx, seen9, seen7,
                    fun _ hx notIn => (notIn hx).elim, ?_⟩
                  have hAfter : AfterStore1 F tok sub nx nx none := by
                    clear * - recipNZ hs hc hst hm hw
                    set w1 := nx
                    have hkey1 : SStoreKey w1 = keccakTwoWords tok 9 := by
                      simp only [SStoreKey, hst, List.headD_cons]; rfl
                    cases hs with
                    | cut hop last =>
                      exact afterStore1_last last (fun _ => Or.inl hkey1)
                        (nodeSpawn_none_of_op hop (fun _ h => by cases h))
                        (isFinishNode_of_not_halt hop (fun _ h => by cases h))
                    | @next _ nx1 _ _ _ hop hrun hnext _ hs =>
                      refine afterStore1_cons hnext (fun _ => Or.inl hkey1)
                        (nodeSpawn_none_of_op hop (fun _ h => by cases h))
                        (isFinishNode_of_not_halt hop (fun _ h => by cases h)) ?_
                      obtain ⟨hst, hm', -, -, -, zeroKept1, -⟩ := step_sstore_world hst hrun
                      have h01 := zeroKept1 0 (by rw [hc]; exact Ne.symm recipNZ)
                      have hc := (parentNext_context hnext).1.trans hc
                      have hm := byteEq_of_eq hm' hm
                      generalize hw : nx1.start.state.world = W1 at h01
                      iterate 24 step_spine
                      simp only [List.set] at hst
                      refine cpsPre_keccak256 (R := AfterStore1 F tok sub w1) hs hc hst hm hw ?_
                      intro nx hs hc hst hm hw
                      change nx.start.state.stack = keccakBytes ((_ : Memory).read 0 64).1 :: _ at hst
                      rw [show (Bytes.toU256 []).toNat = 0 from rfl,
                        show (Bytes.toU256 [32]).toNat = 32 from rfl, readMapping] at hst
                      step_spine_all
                      refine cpsPre_enterCall (R := AfterStore1 F tok sub w1) (fun _ _ _ h => h)
                        (show cert.prog[168]? = some t_0c0e_c168 from rfl) hs hc hst hm hw ?_
                      intro nx ek' hs hc hst hm hw cont
                      dsimp only [t_0c0e_c168] at hs
                      iterate 14 step_spine
                      simp only [List.set] at hst
                      have hkey2 : SStoreKey nx = keccakTwoWords tok 7 := by
                        simp only [SStoreKey, hst, List.headD_cons]; rfl
                      cases hs with
                      | cut hop last =>
                        exact afterStore1_last last (fun _ => Or.inr hkey2)
                          (nodeSpawn_none_of_op hop (fun _ h => by cases h))
                          (isFinishNode_of_not_halt hop (fun _ h => by cases h))
                      | @next _ nx2 _ _ _ hop hrun hnext _ tail2 =>
                        refine afterStore1_cons hnext (fun _ => Or.inr hkey2)
                          (nodeSpawn_none_of_op hop (fun _ h => by cases h))
                          (isFinishNode_of_not_halt hop (fun _ h => by cases h)) ?_
                        obtain ⟨hst, hm', -, written2, -, zeroKept2, -⟩ := step_sstore_world hst hrun
                        have hc2 := (parentNext_context hnext).1.trans hc
                        rw [hc] at written2 zeroKept2
                        rw [show (Bytes.toU256 [7] : U256) = 7 from rfl] at written2
                        have hsubAddr := ((congrArg U256.toAddress written2).trans
                          (subWord_toAddress _ _)).trans (and_mask160_toAddress sub)
                        have h02 := ((zeroKept2 0 (Ne.symm recipNZ)).trans
                          (congrArg (fun w : World => w.state.get 0) hw)).trans h01
                        have hm2 := byteEq_of_eq hm' hm
                        generalize hw2 : nx2.start.state.world = W2 at hsubAddr h02
                        refine cpsPre_ret (R := AfterStore1 F tok sub w1) tail2 hc2 hst hm2 hw2 ?_
                        intro mid same hc hst hm hw
                        have hs := cont mid same
                        have noStMid : ∀ x ∈ Frame.Run.spine mid.run, ¬ IsSStoreNode x :=
                          fun x hx st => (hs.noSStore_of_tree (P := fun _ => False) subStoreFree_checked (by decide +kernel)
                            (fun _ h => by cases h) x hx st).elim
                        refine ⟨fun x hx st => (noStMid x hx st).elim, fun sz nc => ?_, fun snz => ?_⟩
                        · have nc2 : (W2.state.get 0).code.size = 0 := by
                            rw [h02]
                            exact nc
                          have qnf := afterStore2_zero_reverts sz nc2 hs hc hst hm hw
                          exact fun x hx => ⟨(qnf x hx).1, (qnf x hx).2.1⟩
                        · exact Or.inr ⟨mid, spine_self_mem mid, fun _ hx notIn => (notIn hx).elim,
                            by rw [hw]; exact hsubAddr, noStMid⟩
                  exact hAfter
      · intro _ nonzero _ _ _ _ _
        exact (ne_first_sub (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim
  exact walk F rfl hs hst hm List.suffix_rfl

end Blanc.Lift.UniswapV4.PositionManager.SubscribePairWalk
