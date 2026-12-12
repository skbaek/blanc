import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferEntries
import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferLockReply
import Blanc.Lift.ReturnDataStep

/-!
# The transfer guard binds the manager's lock word

The position manager's transfers read the manager's lock word through `lockCheck` (`0x2f9c`, a
`STATICCALL` of `exttload(lockSlot)`) and revert `PoolManagerMustBeLocked` unless it is zero.
`TransferWalk.lockCheck` hands its continuation an unnamed flag. This module walks the same code
again, with obligations of any shape, keeping the reply (`AtNode.staticcallReply`,
`TransferLockReply.lockReply_word`): the returned flag is zero only if the manager's transient
lock word is zero in the world at the `STATICCALL` node (`lockCheckLocked`).

It then threads that fact to every store of the three transfers (`transfer_frameLocked`): each
`SSTORE` meets `TransferStore` and lies after a node of the frame at which the manager is locked
(`TransferStoreLocked`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.TransferWalk

open Jaune Blanc.Lift Blanc.Chain
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe (lockSlot)

/-- The manager's transient lock word (`Lock.IS_UNLOCKED_SLOT`) in the world at node `g` is
zero: the manager is locked there. -/
def LockedAt (g : Frame.Run.Node) : Prop :=
  (g.start.state.world.transientStorage.getD managerWord.toAddress .empty).get lockSlot = 0

/-- **A transfer's store, after the guard**: `TransferStore`, and the store lies on the spine of a
node of the frame at which the manager is locked. -/
def TransferStoreLocked (F x : Frame.Run.Node) : Prop :=
  TransferStore F x ∧ ∃ g, g ∈ Frame.Run.spine F.run ∧ x ∈ Frame.Run.spine g.run ∧ LockedAt g

/-- `LockedAt` is the manager's `Locked` (`Blanc.V4.Locked`) in the world at the node. -/
theorem lockedAt_iff {g : Frame.Run.Node} : LockedAt g ↔ Blanc.V4.Locked g.start.state.world := by
  have addr : managerWord.toAddress = Blanc.V4.manager := by decide +kernel
  have slot : lockSlot = Blanc.V4.unlockedSlot.toU256 := by decide +kernel
  unfold LockedAt Blanc.V4.Locked tload
  rw [addr, slot]
  exact ⟨fun h => by rw [h]; rfl, fun h => U256.toNat_inj _ _ (h.trans rfl)⟩

/-- **Re-anchor the walk at the node it is at**: as `AtNode.from`, for a walk anchored anywhere. -/
theorem AtNode.anchor {F g x nd : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} {endN : Option Frame.Run.Node}
    (k : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run → AtNode F nd x S C nd endN) :
    AtNode F g x S C nd endN :=
  fun _ loc later => k loc (spine_self_mem nd) loc later

/-! ## The shared helpers, for obligations of any shape -/

section
variable {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- `addressCheck`, for any obligations. -/
theorem addressCheckAt {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {arg ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 155 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x02, 0x95] :: arg :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq mem → mid.start.state.world = W →
      AtNode F g x S C mid endN) : AtNode F g x S C nd endN := by
  apply AtNode.enterCall (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0295_c155] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_02a5_c155] at hs
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k mid (tail mid he) hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

/-- `decode3`, for any obligations. -/
theorem decode3At {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {size ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 162 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x0a, 0xb6] :: size :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = argWord ctx 68 :: argWord ctx 36 :: argWord ctx 4 :: rest →
      mid.start.state.memory.ByteEq mem → mid.start.state.world = W →
      AtNode F g x S C mid endN) : AtNode F g x S C nd endN := by
  apply AtNode.enterCall (show cert.prog[162]? = some t_0ab6_c162 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0ab6_c162] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0ac3_c162] at hs
    repeat step_spine_input
    apply addressCheckAt hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0ace_c162] at hs
    repeat step_spine_input
    apply addressCheckAt hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0adb_c162] at hs
    repeat step_spine_input
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k mid (tail mid he) hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

/-- `bumpPointer`, for any obligations, naming the memory it leaves: only the free-pointer word
(`0x40`) is written. -/
theorem bumpPointerAt {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 118 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x06, 0xae] :: a :: b :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid (np : U256), SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq (mem.write 64 np.toBytes) →
      mid.start.state.world = W → AtNode F g x S C mid endN) : AtNode F g x S C nd endN := by
  apply AtNode.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_06ae_c118] at hs
  repeat step_spine_input
  apply cpsPre_branchTo hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_06eb_c118] at hs
    repeat step_spine_input
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k mid _ (tail mid he) hc hst hm hw
  · intro nx g' _ found hs _ _ _ _
    cases Option.some.inj (found.symm.trans (show cert.prog[6]? = some t_06a9_c6 from rfl))
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

/-- `replyWord`, for any obligations, naming the word it returns: the memory word at `a`. -/
theorem replyWordAt {F g x nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory} {W : World} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd (.callNext 142 f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x2f, 0x8d] :: a :: b :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = mem.wordAt a.toNat :: rest → mid.start.state.memory.ByteEq mem →
      mid.start.state.world = W → AtNode F g x S C mid endN) : AtNode F g x S C nd endN := by
  apply AtNode.enterCall (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_2f8d_c142] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2f99_c142] at hs
    repeat step_spine_input
    apply cpsPre_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact k mid (tail mid he) hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

/-- `lockReturn`, for any obligations: the flag returned is zero only if the word below the top is. -/
theorem lockReturnAt {F g x nd : Frame.Run.Node} {f : SFunc} {ek endN : Option Frame.Run.Node}
    {ctx : CallContext} {v w ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_300a_c30 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v :: w :: ret :: rest)
    (k : ∀ mid v', SFunc.RunPrefix cert mid f endN → mid.start.context = ctx →
      mid.start.state.stack = v' :: rest → (v' = 0 → w = 0) → AtNode F g x S C mid endN)
    (tail : ∀ mid, ek = some mid → SFunc.RunPrefix cert mid f endN) : AtNode F g x S C nd ek := by
  obtain ⟨_, hm⟩ : ∃ m, nd.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
  obtain ⟨_, hw⟩ : ∃ w, nd.start.state.world = w := ⟨_, rfl⟩
  dsimp only [t_300a_c30] at hs
  repeat step_spine_input
  apply cpsPre_ret hs hc hst hm hw
  intro mid he hc hst _ _
  exact k mid _ (tail mid he) hc hst
    (fun z => U256.eqCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp z))

end

/-! ## The lock check, keeping the reply -/

/-- The address mask keeps the manager's word. -/
theorem maskManager :
    managerWord.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) =
      managerWord := by decide +kernel

/-- The lock check's packet: the selector word at `0x80`, the lock slot at `0x84`, read back as
`exttload(lockSlot)`'s call data. -/
theorem lockPacket (mem : Memory) :
    (((mem.write (0x80 : U256).toNat (Bytes.toU256 [241, 53, 186, 170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).toBytes).write
        ((0x80 : U256) + Bytes.toU256 [4]).toNat (Bytes.toU256 [192, 144, 252, 70, 131, 98, 76, 252,
        56, 132, 233, 216, 222, 94, 202, 19, 47, 45, 14, 192, 98, 175, 247, 93, 67, 192, 70, 93, 92,
        238, 171, 35]).toBytes).read (0x80 : U256).toNat (Bytes.toU256 [36]).toNat).1 =
      [0xf1, 0x35, 0xba, 0xaa] ++ lockSlot.toBytes := by
  rw [show (Bytes.toU256 [36]).toNat = 4 + 32 from rfl, Memory.read_append,
    read_write_ne _ _ _ _ _ (by right; decide), read4_write_self,
    show ((0x80 : U256) + Bytes.toU256 [4]).toNat = (0x80 : U256).toNat + 4 from rfl,
    show (32 : Nat) = (Bytes.toU256 [192, 144, 252, 70, 131, 98, 76, 252, 56, 132, 233, 216, 222,
      94, 202, 19, 47, 45, 14, 192, 98, 175, 247, 93, 67, 192, 70, 93, 92, 238, 171, 35]).toBytes.length
      from (U256.length_toBytes _).symm, Memory.read_write_exact]
  decide +kernel

/-- **The lock check binds the lock word** (`0x2f9c`): as `lockCheck`, with the manager as the
target, its deployed code installed and not a precompile, and the free pointer at `0x80`. The walk
goes on from the check's return anchored at the `STATICCALL` node `gl`, a node of the frame; the
flag returned is zero only if the manager is locked at `gl`. -/
theorem lockCheckLocked {S : Frame.Run.Node → Prop}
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
      AtNode F gl x S TransferCall mid endN) : AtNode F g x S TransferCall nd endN := by
  apply AtNode.enterCall (show cert.prog[163]? = some t_2f9c_c163 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_2f9c_c163] at hs
  repeat step_spine_input
  apply cpsPre_gas hs hc hst hm hw
  intro nx v hs hc hst hm hw
  apply AtNode.anchor
  intro loc
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, pointer] at hst hm
  rw [maskManager] at hst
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
  apply AtNode.staticcallReply hs hc rules hst hm
  · intro s _ static _ data
    refine ⟨?_, Or.inl static⟩
    rw [data, lockPacket]
    decide +kernel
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

/-! ## The transfers' stores lie after a locked node -/

/-- The manager's address word as the transfers push it. -/
theorem pushedManager :
    Bytes.toU256 [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x04, 0x44, 0x4c, 0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38, 0x0d, 0x2e, 0x3d,
      0xe0, 0x8a, 0x90] = managerWord := by decide +kernel

/-- **Past the guard**: a transfer walk from `nd`, anchored at `nd`, whose obligations are met;
anchored instead at a node `gl` of the frame at which the manager is locked, its stores meet
`TransferStoreLocked`. -/
theorem AtNode.lockedFrom {F gl x nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (inF : gl ∈ Frame.Run.spine F.run) (locked : LockedAt gl)
    (base : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run → Goal F nd x nd endN) :
    AtNode F gl x (TransferStoreLocked F) TransferCall nd endN := by
  intro inGl loc later
  obtain ⟨stores, calls⟩ := base loc (spine_self_mem _) loc later
  exact ⟨fun stored => ⟨stores stored, gl, inF, spine_mem_spine_trans inGl later, locked⟩, calls⟩

/-- **`transferFrom`, its stores after the guard**: as `transferFrom_body`, with the manager's
code installed and not a precompile, and the free pointer at `0x80`. -/
theorem transferFrom_bodyLocked {F x nd : Frame.Run.Node} {mem : Memory} {W : World}
    (rules : F.start.context.block.rules.stateGas = none)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (notPrecompile : ¬ F.start.context.block.rules.isPrecompile managerWord.toAddress)
    (pointer : mem.wordAt 64 = 0x80)
    (hs : SFunc.RunPrefix cert nd t_025e_c341 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [TransferEntry.transferFrom.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    AtNode F F x (TransferStoreLocked F) TransferCall nd none := by
  dsimp only [t_025e_c341] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[82]? = some t_0ae2_c82 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_0ae2_c82] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0ae8_c82] at hs
    repeat step_spine_input
    apply decode3At hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0af0_c82] at hs
    repeat step_spine_input
    rw [pushedManager] at hst
    apply lockCheckLocked rules installed notPrecompile pointer hs hc hst hm hw
    intro nx _ gl hs hc hst inF locked
    obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
    obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    dsimp only [t_0b1a_c82] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx zero hs hc hst hm hw
      refine AtNode.lockedFrom inF (locked zero) (fun loc => ?_)
      dsimp only [List.set] at hst
      exact fromGuard rules hs hc hst hm hw hw (loc.mem (spine_self_mem _)) rfl
    · intro nx _ hs _ _ _ _
      exact haltsAt hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

/-- **`safeTransferFrom` (four arguments), its stores after the guard**: as
`safeTransferFrom_body`, with the premises of `transferFrom_bodyLocked`. -/
theorem safeTransferFrom_bodyLocked {F x nd : Frame.Run.Node} {mem : Memory} {W : World}
    (rules : F.start.context.block.rules.stateGas = none)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (notPrecompile : ¬ F.start.context.block.rules.isPrecompile managerWord.toAddress)
    (pointer : mem.wordAt 64 = 0x80)
    (hs : SFunc.RunPrefix cert nd t_0245_c346 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [TransferEntry.safeTransferFrom.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    AtNode F F x (TransferStoreLocked F) TransferCall nd none := by
  dsimp only [t_0245_c346] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[87]? = some t_1161_c87 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1161_c87] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1167_c87] at hs
    repeat step_spine_input
    apply decode3At hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_116f_c87] at hs
    repeat step_spine_input
    rw [pushedManager] at hst
    apply lockCheckLocked rules installed notPrecompile pointer hs hc hst hm hw
    intro nx _ gl hs hc hst inF locked
    obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
    obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    dsimp only [t_1198_c87] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx zero hs hc hst hm hw
      refine AtNode.lockedFrom inF (locked zero) (fun loc => ?_)
      exact safeGuard rules hs hc hst hm hw hw (loc.mem (spine_self_mem _)) rfl
    · intro nx _ hs _ _ _ _
      exact haltsAt hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

/-- **`safeTransferFrom` (with data), its stores after the guard**: as
`safeTransferFromData_body`, with the premises of `transferFrom_bodyLocked`. -/
theorem safeTransferFromData_bodyLocked {F x nd : Frame.Run.Node} {mem : Memory} {W : World}
    (rules : F.start.context.block.rules.stateGas = none)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (notPrecompile : ¬ F.start.context.block.rules.isPrecompile managerWord.toAddress)
    (pointer : mem.wordAt 64 = 0x80)
    (hs : SFunc.RunPrefix cert nd t_01f0_c363 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [TransferEntry.safeTransferFromData.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    AtNode F F x (TransferStoreLocked F) TransferCall nd none := by
  dsimp only [t_01f0_c363] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[104]? = some t_1c7c_c104 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1c7c_c104] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1c82_c104] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      dsimp only [t_1c8e_c104] at hs
      repeat step_spine_input
      apply addressCheckAt hs hc hst hm hw
      intro nx hs hc hst hm hw
      dsimp only [t_1c99_c104] at hs
      repeat step_spine_input
      apply addressCheckAt hs hc hst hm hw
      intro nx hs hc hst hm hw
      dsimp only [t_1ca6_c104] at hs
      repeat step_spine_input
      apply cpsPre_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        dsimp only [t_1cbc_c104] at hs
        repeat step_spine_input
        apply AtNode.enterCall (show cert.prog[157]? = some t_02b7_c157 from rfl) hs hc hst hm hw
        intro nx ek hs hc hst hm hw tail
        dsimp only [t_02b7_c157] at hs
        repeat step_spine_input
        apply cpsPre_branch hs hc hst hm hw
        · intro nx _ hs hc hst hm hw
          dsimp only [t_02c4_c157] at hs
          repeat step_spine_input
          apply cpsPre_branch hs hc hst hm hw
          · intro nx small hs hc hst hm hw
            dsimp only [t_02d6_c157] at hs
            repeat step_spine_input
            apply cpsPre_branch hs hc hst hm hw
            · intro nx _ hs hc hst hm hw
              dsimp only [t_02e4_c157] at hs
              apply cpsPre_ret hs hc hst hm hw
              intro nx he hc hst hm hw
              have hs := tail nx he
              change AtNode F F x (TransferStoreLocked F) TransferCall nx none
              clear tail he
              dsimp only [t_1cc9_c104] at hs
              repeat xfer_step
              rw [pushedManager] at hst
              apply lockCheckLocked rules installed notPrecompile pointer hs hc hst hm hw
              intro nx _ gl hs hc hst inF locked
              obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
              obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
              dsimp only [t_1cf5_c104] at hs
              repeat step_spine_input
              apply cpsPre_branch hs hc hst hm hw
              · intro nx zero hs hc hst hm hw
                refine AtNode.lockedFrom inF (locked zero) (fun loc => ?_)
                have bound := U256.gtCheck_eq_zero_iff.mp small
                rw [U256.lt_iff_toNat_lt_toNat,
                  show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255]).toNat = 2 ^ 64 - 1 from rfl]
                  at bound
                exact dataGuard rules (by omega) hs hc hst hm hw hw (loc.mem (spine_self_mem _)) rfl
              · intro nx _ hs _ _ _ _
                exact haltsAt hs (by decide +kernel) (by decide +kernel)
            · intro nx _ hs _ _ _ _
              exact haltsAt hs (by decide +kernel) (by decide +kernel)
          · intro nx _ hs _ _ _ _
            exact haltsAt hs (by decide +kernel) (by decide +kernel)
        · intro nx _ hs _ _ _ _
          exact haltsAt hs (by decide +kernel) (by decide +kernel)
      · intro nx _ hs _ _ _ _
        exact haltsAt hs (by decide +kernel) (by decide +kernel)
    · intro nx _ hs _ _ _ _
      exact haltsAt hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

/-- **The transfer entries, their stores after the guard.** As `transfer_frame`, for a frame whose
world has the manager's deployed code installed at its address, not a precompile: every `SSTORE`
of the frame meets `TransferStore` and lies after a node of the frame at which the manager is
locked; every call sends what a transfer sends. -/
theorem transfer_frameLocked (e : TransferEntry) {F : Frame.Run.Node} {mem : Memory}
    (rules : F.start.context.block.rules.stateGas = none)
    (installed : (F.start.state.world.state.get managerWord.toAddress).code = PoolManager.code)
    (notPrecompile : ¬ F.start.context.block.rules.isPrecompile managerWord.toAddress)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = e.selector)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hst : F.start.state.stack = [])
    (hm : F.start.state.memory.ByteEq mem) :
    ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TransferStoreLocked F x) ∧ ∀ s, nodeSpawn x = some s → TransferCall x s := by
  intro x hx
  have pointer : (mem.write 64 (Bytes.toU256 [0x80]).toBytes).wordAt 64 = 0x80 :=
    Memory.wordAt_write_self _ _ _
  have walk : AtNode F F x (TransferStoreLocked F) TransferCall F none := by
    apply dispatchAt e selector hs rfl hst hm rfl
    intro nx hs hc hst hm hw
    cases e with
    | transferFrom =>
      exact transferFrom_bodyLocked rules installed notPrecompile pointer hs hc hst hm hw
    | safeTransferFrom =>
      exact safeTransferFrom_bodyLocked rules installed notPrecompile pointer hs hc hst hm hw
    | safeTransferFromData =>
      exact safeTransferFromData_bodyLocked rules installed notPrecompile pointer hs hc hst hm hw
  exact walk (spine_self_mem F) List.suffix_rfl hx

end Blanc.Lift.UniswapV4.PositionManager.TransferWalk
