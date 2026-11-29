import Blanc.Lift.UniswapV4.PoolManager.SwapInputPool

/-!
# The deployed `modifyLiquidity` entry: decoded input, pool guard, before-hook dispatch, position

The public liquidity-change entry up to the position write and its tick reads:
* `manager_modifyLiquidity_input`, `manager_modifyLiquidity_store_slots`: the ABI-decoded key
  and parameters (`liquidityInputKey`, `liquidityInputParams`) at the decoder's return;
* `manager_modifyLiquidity_parameters`: the parameter memory `liquidityInputMemory`;
* `manager_modifyLiquidity_pool`: the initialized-pool guard shared with swap;
* `manager_modifyLiquidity_before`: the before-liquidity hook flag (`liquidityBeforeFlag`) and
  its dispatch;
* `manager_modifyLiquidity_position_withoutBefore`: the position branch on a path without the
  before hook (`LiquidityBodyWords`, `positionInputMemory`).

Tick updates continue in `ModifyLiquidityTicks`; the before-hook call in `ModifyLiquidityHook`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The raw ABI words used for a liquidity change, before the statement's signed
tick and spacing interpretations. -/
def liquidityInputKey (cd : Bytes) : PoolKey :=
  ⟨(calldataWord cd 4).toAddress, (calldataWord cd 36).toAddress, calldataWord cd 68,
    calldataWord cd 100, (calldataWord cd 132).toAddress⟩

def liquidityInputParams (cd : Bytes) : ModifyLiquidityParams :=
  ⟨calldataWord cd 164, calldataWord cd 196, calldataWord cd 228, calldataWord cd 260⟩

private theorem liquidity_head_length {len : Nat} (four : 4 ≤ len) (sized : len < 2 ^ 128)
    (guard : (len.toU256 + (2 ^ 256 - 4 : Nat).toU256).sltCheck (320 : U256) = 0) :
    324 ≤ len := by
  have size := U256.sltCheck_eq_zero_iff.mp guard
  have val : (len.toU256 + (2 ^ 256 - 4 : Nat).toU256).toNat = len - 4 := by
    rw [U256.toNat_add, U256.toNat_toU256_of_lt (by omega), U256.toNat_toU256_of_lt (by decide)]
    unfold Nat.lowBits
    rw [show len + (2 ^ 256 - 4) = len - 4 + 2 ^ 256 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have signed : (len.toU256 + (2 ^ 256 - 4 : Nat).toU256).toInt = (len - 4 : Nat) := by
    unfold U256.toInt
    rw [val, ite_eq_left (by omega)]
  rw [signed, show (320 : U256).toInt = 320 by decide] at size
  omega

/-- The public liquidity entry verifies its ABI head and all three address words
before any external call. The continuation receives the same key used by storage. -/
theorem manager_modifyLiquidity_input {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) :
    let cd := F.start.context.calldata
    F.start.context.value = 0 ∧ ModifyLiquidityCall cd (liquidityInputKey cd) (liquidityInputParams cd) ∧
      ∃ mid, QuietPrefix F mid ∧ SFunc.RunSpine cert mid t_1488_c222 none ∧
        mid.start.context = F.start.context ∧ mid.start.state.world = F.start.state.world ∧
        mid.start.state.stack = [Nat.toU256 0xa0, Nat.toU256 0x5a6bcfda] ∧
        SwapInputKey cd mid.start.state.memory ∧ mid.start.state.memory.wordAt 64 = Nat.toU256 0x140 := by
  intro cd
  obtain ⟨last, lastAt, flag⟩ := spine_last_finish F.run finished
  have member : last ∈ Frame.Run.spine F.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [flag, Bool.or_true]
  refine manager_frame_selectSpine (R := SwapInputWalk F last _) (idx := 222) (fuel := 32)
    frame finished sized entry (by decide) (by decide +kernel) rfl ?_ (.refl _) List.suffix_rfl member bound
  intro nd hs hc hst hm hw
  dsimp only [t_144f_c222] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx noValue hs hc hst hm hw
  dsimp only [t_1455_c222] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx sizeGuard hs hc hst hm hw
  have initialFree : c0InitMem.wordAt 64 = Nat.toU256 0xa0 := by
    rw [c0InitMem, Memory.wordAt_write_self]
    decide
  have size := liquidity_head_length (manager_frame_dispatch frame finished sized).1 sized.1 sizeGuard
  dsimp only [t_1480_c222] at hs
  repeat step_spine_input
  refine WithQuietPrefix.readCall (g := t_2e81_c133) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c133_spec (P := fun _ => True) run cx st mem (by rw [initialFree]; decide)).2 _ rfl) ?_
  intro mid run ctx facts same
  obtain ⟨st, mem, _, _, w0, w1, w2, w3, w4⟩ := facts
  rw [initialFree] at st mem
  obtain ⟨k0, k1, k2, k3, k4, free⟩ := c133_words mem
  have canonical {x : U256} (clean : x &&& Nat.toU256 (2 ^ 160 - 1) = x) : x = x.toAddress.toU256 := by
    rw [← mask160_and_toAddress_toU256, show mask160 = Nat.toU256 (2 ^ 160 - 1) by decide, clean]
  intro pre _ _ _
  refine ⟨noValue, ⟨size, entry, canonical w0, canonical w1, rfl, rfl, canonical w4, rfl, rfl, rfl, rfl⟩,
    mid, pre, run, ctx, same, st, ⟨?_, k0, k1, k2, k3, k4, w3⟩, free⟩
  rw [Memory.read_five_words_eq _ 0xa0 k0 k1 k2 k3 k4]
  exact idPre_of_words w0 w1 w2 w3 w4

/-- Every persistent store in a successful public liquidity change is in the
calldata position's pool, ticks, bitmap, or position record. -/
theorem manager_modifyLiquidity_store_slots {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) :
    let cd := F.start.context.calldata
    let p := liquidityInputParams cd
    ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w →
      V4ModifyLiquidityWriteSlot (toPos (liquidityInputKey cd).toV4 F.start.context.caller p.tickLower p.tickUpper p.salt)
        (SStoreKey w).toNat := by
  obtain ⟨_, decoded, _⟩ := manager_modifyLiquidity_input frame finished sized entry
  rcases F with ⟨r, exit, run⟩
  cases exit with
  | error => cases finished
  | ok ex =>
    cases ex with
    | halted | reverted => cases finished
    | finished out sf =>
      exact modifyLiquidity_spine_stores_attributed_v4' (frame.code.trans code_eq_managerCode.symm)
        frame.entered.pc (by trivial) frame.noStateGas frame.entered.stack decoded run

/-- Parameter memory written by the public liquidity-change decoder. -/
def liquidityInputMemory (M : Memory) (cd : Bytes) : Memory :=
  let params := liquidityInputParams cd
  let allocated := M.write 64 (Nat.toU256 0x1c0).toBytes
  let lower := allocated.write 0x140 params.tickLower.toBytes
  let upper := lower.write 0x160 params.tickUpper.toBytes
  let amount := upper.write 0x180 params.liquidityDelta.toBytes
  amount.write 0x1a0 params.salt.toBytes

private theorem modifyLiquidity_decodeParams {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext}
    {M : Memory} {W : World} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_1488_c222 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Nat.toU256 0xa0 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) (free : M.wordAt 64 = Nat.toU256 0x140)
    (k : ∀ nx len off, SFunc.RunSpine cert nx t_153c_c222 none → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 0x140 :: len :: Nat.toU256 0xa0 :: off :: rest →
      nx.start.state.memory.ByteEq (liquidityInputMemory M ctx.calldata) → nx.start.state.world = W →
      len.toNat < 2 ^ 64 →
      (Bytes.toU256 [2]).signextend (liquidityInputParams ctx.calldata).tickLower = (liquidityInputParams ctx.calldata).tickLower →
      (Bytes.toU256 [2]).signextend (liquidityInputParams ctx.calldata).tickUpper = (liquidityInputParams ctx.calldata).tickUpper →
      (W.transientStorage.getD ctx.recipient .empty).get unlockedSlotU256 ≠ 0 → SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  dsimp only [t_1488_c222] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_14b3_c222] at hs
  repeat step_spine_input
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide, free] at hst
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_2dda_c143) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c143_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro mid hs hc result hw
  obtain ⟨hst, hm, _, _⟩ := result
  dsimp only [t_14bf_c222] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx low hs hc hst hm hw
  dsimp only [t_14cd_c222] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx high hs hc hst hm hw
  dsimp only [t_14dc_c222] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_1505_c222] at hs
  repeat step_spine_input
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_2f4d_c134) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c134_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro mid hs hc result hw
  obtain ⟨hst, hm, lenSmall⟩ := result
  dsimp only [t_1512_c222] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx lock run cx st mem world
  exact k nx _ _ run cx st mem world lenSmall (c133_spec_u256_sub_eq_zero low).symm
    (c133_spec_u256_sub_eq_zero high).symm (U256.eqCheck_eq_zero_iff.mp lock)

/-- Before any external hook, the deployed public entry checks the manager lock,
decodes both signed ticks and writes the complete parameter record. -/
theorem manager_modifyLiquidity_parameters {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) :
    let ctx := F.start.context
    let params := liquidityInputParams ctx.calldata
    V4.Unlocked F.start.state.world ∧ U256.signextend 2 params.tickLower = params.tickLower ∧
      U256.signextend 2 params.tickUpper = params.tickUpper ∧
      ∃ nd keyMem len off, QuietPrefix F nd ∧ SFunc.RunSpine cert nd t_153c_c222 none ∧
        nd.start.context = ctx ∧ nd.start.state.world = F.start.state.world ∧
        nd.start.state.stack = [Nat.toU256 0x140, len, Nat.toU256 0xa0, off, Nat.toU256 0x5a6bcfda] ∧
        SwapInputKey ctx.calldata keyMem ∧ nd.start.state.memory.ByteEq (liquidityInputMemory keyMem ctx.calldata) ∧
        len.toNat < 2 ^ 64 := by
  intro ctx params
  obtain ⟨_, _, mid, path, run, cx, same, st, key, free⟩ := manager_modifyLiquidity_input frame finished sized entry
  obtain ⟨last, lastAt, flag⟩ := spine_last_finish F.run finished
  have member : last ∈ Frame.Run.spine F.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [flag, Bool.or_true]
  refine modifyLiquidity_decodeParams (F := F) (m := last) run cx st (Memory.ByteEq.refl _) same free ?_
    path path.suffix (path.boundary member bound) bound
  intro nd len off run cx st mem world small low high lock pre _ _ _
  exact ⟨(v4_unlocked_eq_tload _).2 ((eq_of_beq frame.runsAs) ▸ lock),
    low, high, nd, _, len, off, pre, run, cx, world, st, key, mem, small⟩

open Blanc.Lift.WordBits

private theorem liquidityParams_key {cd : Bytes} {M : Memory} (key : SwapInputKey cd M) :
    SwapInputKey cd (liquidityInputMemory M cd) := by
  apply key.of_agreeOn
  unfold liquidityInputMemory
  exact (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans
    ((Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans
      ((Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans
        ((Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans
          (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)))))

private theorem liquidity_hashes {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {key : V4.PoolKey} {len off : U256} {rest : List U256} {p : Bytes}
    (run : SFunc.RunSpine cert nd t_1543_c222 none) (cx : nd.start.context = ctx)
    (stack : nd.start.state.stack = Nat.toU256 0x140 :: len :: Nat.toU256 0xa0 :: off :: rest)
    (mem : nd.start.state.memory.ByteEq M) (encoded : (M.read 0xa0 160).1 = key.idPre)
    (which : p = key.idPre ∨ p = V4.poolPre key) : SpineHist (NodeOb.hashedBefore p) [] nd := by
  apply SpineSegH.spineHist (Q := fun _ _ => False)
  have hs := run
  have hc := cx
  have hst := stack
  have hm := mem
  dsimp only [t_1543_c222] at hs
  step_h_nom_all
  apply cpsH_keccak256 hs hc hst hm
  intro nx hs hc hst hm
  change _ = keccakBytes (M.read 0xa0 160).1 :: _ at hst
  rw [encoded] at hst
  rcases which with rfl | rfl
  · apply SpineSegH.hashedBefore_of_mem
    exact List.mem_singleton.mpr encoded.symm
  · step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx M1 hs hc hst hm hm1 => ?_
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx M2 hs hc hst hm hm2 => ?_
    step_h_nom_all
    apply cpsH_keccak256 hs hc hst hm
    intro nx hs hc hst hm
    apply SpineSegH.hashedBefore_of_mem
    rw [scratch_pair_bytes hm1 hm2]
    apply List.mem_append_right
    apply List.mem_singleton.mpr
    unfold V4.poolPre V4.PoolKey.id mapPre
    change wordOf (keccakBytes _).toNat ++ wordOf 6 = _
    rw [wordOf_toNat]
    rfl

/-- Before the first hook, the public liquidity change has hashed the complete
pool key and mapping preimage, and checked the selected pool is initialized. -/
theorem manager_modifyLiquidity_pool {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true)
    (sized : V4.Proof.FrameSized F) (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    let key := V4.Proof.frameKey F
    key.idPre ∈ V4.Proof.segPreN F m ∧ V4.poolPre key ∈ V4.Proof.segPreN F m ∧
      V4.sqrtPrice F.start.state.world key ≠ 0 ∧ ∃ nd len off keyMem,
        QuietPrefix F nd ∧ SFunc.RunSpine cert nd t_1562_c222 none ∧ nd.start.context = F.start.context ∧
        nd.start.state.world = F.start.state.world ∧ len.toNat < 2 ^ 64 ∧
        nd.start.state.stack = [off, Nat.toU256 0x140, len, Nat.toU256 0xa0, keccakBytes key.idPre, Nat.toU256 0x5a6bcfda] ∧
        SwapInputKey F.start.context.calldata keyMem ∧
        nd.start.state.memory.ByteEq ((((liquidityInputMemory keyMem F.start.context.calldata).write 0
          (keccakBytes key.idPre).toBytes).write 32 (Bytes.toU256 [6]).toBytes).write 128 (liftBase key).toBytes) := by
  intro key
  obtain ⟨_, _, _, nd, keyMem, len, off, pre, run, cx, world, st, decoded, mem, small⟩ :=
    manager_modifyLiquidity_parameters frame finish sized entry
  let M := liquidityInputMemory keyMem F.start.context.calldata
  refine (show SwapInputWalk F m _ nd none from ?_) pre pre.suffix (pre.boundary member bound) bound
  have hs := run
  have hc := cx
  have hst := st
  have hm := mem
  have hw := world
  dsimp only [t_153c_c222] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_350f_c135) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ body cx st mem _ => swapAddress_guard body cx st mem) ?_
  intro atHash hs hc returned hw
  obtain ⟨hst, hm⟩ := returned
  have encoded : (M.read 0xa0 160).1 = key.idPre := (liquidityParams_key decoded).encoded
  have trace := fun (p : Bytes) (which : p = key.idPre ∨ p = V4.poolPre key) =>
    liquidity_hashes hs hc hst hm encoded which
  intro path loc ahead boundary
  have observed (p : Bytes) (which : p = key.idPre ∨ p = V4.poolPre key) : p ∈ V4.Proof.segPreN F m :=
    observedHash_mem_segment (trace p which) (path.suffix.subset (spine_self_mem atHash)) ahead boundary
  refine (show SwapInputWalk F m _ atHash none from ?_) path loc ahead boundary
  dsimp only [t_1543_c222] at hs
  iterate 4 step_spine
  change _ = keccakBytes (M.read 0xa0 160).1 :: _ at hst
  rw [encoded] at hst
  step_spine_all
  try norm_stack hst
  let scratch := (M.write 0 (keccakBytes key.idPre).toBytes).write 32 (Bytes.toU256 [6]).toBytes
  have digest : keccakBytes (scratch.read 0 64).1 = liftBase key :=
    keccak_scratch (m1 := M) (a := keccakBytes key.idPre) (b := Bytes.toU256 [6]) (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)
  change _ = Bytes.toU256 [0x35,0x76] :: (scratch.write 128 (keccakBytes (scratch.read 0 64).1).toBytes).wordAt 128 :: _ at hst
  change Memory.ByteEq _ (scratch.write 128 (keccakBytes (scratch.read 0 64).1).toBytes) at hm
  rw [show ((scratch.write 128 (keccakBytes (scratch.read 0 64).1).toBytes).wordAt 128) =
    keccakBytes (scratch.read 0 64).1 from Memory.wordAt_write_self _ _ _, digest] at hst
  rw [digest] at hm
  refine WithQuietPrefix.readCall (g := t_3576_c136) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ body cx st mem same => swapPrice_guard body cx st mem same (eq_of_beq frame.runsAs)) ?_
  intro final lastRun lastCtx facts lastWorld finalPath _ _ _
  obtain ⟨lastStack, lastMem, price⟩ := facts
  exact ⟨observed _ (Or.inl rfl), observed _ (Or.inr rfl), price,
    final, len, off, keyMem, finalPath, lastRun, lastCtx, lastWorld, small, lastStack, decoded, lastMem⟩

/-- The before-hook permission that applies to a signed liquidity change.
A zero change uses the remove-liquidity permission. -/
def liquidityBeforeFlag (amount : U256) : U256 := if 0 < amount.toInt then 0x800 else 0x200

/-- Each candidate retains the ABI arguments beneath its control words on the EVM stack. -/
inductive LiquidityBeforeTarget (ctx : CallContext) (raw amount : U256) (args : List U256) :
    SFunc → List U256 → Prop where
  | body (x y : U256) (skip : raw.toAddress = ctx.caller ∨ raw.and (liquidityBeforeFlag amount) = 0) :
      LiquidityBeforeTarget ctx raw amount args t_1587_c16 (x :: y :: args)
  | add (x : U256) (other : raw.toAddress ≠ ctx.caller) (positive : 0 < amount.toInt)
      (enabled : raw.and 0x800 ≠ 0) :
      LiquidityBeforeTarget ctx raw amount args t_1ef3_c31 (x :: raw :: raw.toAddress.toU256 :: args)
  | remove (other : raw.toAddress ≠ ctx.caller) (nonpos : amount.toInt ≤ 0)
      (enabled : raw.and 0x200 ≠ 0) :
      LiquidityBeforeTarget ctx raw amount args t_1f7f_c33 (raw.toAddress.toU256 :: args)

private theorem liquidityBefore_dispatch {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {ctx : CallContext} {W : World} {M : Memory}
    {off len pid sel raw amount : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_1562_c222 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: Nat.toU256 0x140 :: len :: Nat.toU256 0xa0 :: pid :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hook : M.wordAt 0x120 = raw) (delta : M.wordAt 0x180 = amount)
    (k : ∀ nx f st, LiquidityBeforeTarget ctx raw amount
        (off :: Nat.toU256 0x140 :: len :: Nat.toU256 0xa0 :: pid :: sel :: rest) f st →
      SFunc.RunSpine cert nx f none → nx.start.context = ctx → nx.start.state.stack = st →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → R nx none) : R nd none := by
  dsimp only [t_1562_c222] at hs
  step_spine_all
  try norm_stack hst
  change _ = _ :: (ctx.caller.toU256 - ((M.wordAt 0x120).and mask160)) :: M.wordAt 0x120 ::
    (M.wordAt 0x120).and mask160 :: _ at hst
  rw [hook, show raw.and mask160 = raw.toAddress.toU256 from mask160_and_toAddress_toU256 raw] at hst
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro nx same hs hc hst hm hw
    apply k _ _ _ (.body _ _ (.inl ?_)) hs hc hst hm hw
    exact Address.toU256_inj (U256.sub_eq_zero_iff'.mp same).symm
  intro nx different hs hc hst hm hw
  have other : raw.toAddress ≠ ctx.caller := fun eq => different (U256.sub_eq_zero_iff'.mpr (by rw [eq]))
  have skipTail {n : Frame.Run.Node} {x : U256}
      (skip : raw.and (liquidityBeforeFlag amount) = 0) (hs : SFunc.RunSpine cert n t_1f79_c34 none)
      (hc : n.start.context = ctx) (hst : n.start.state.stack =
        x :: off :: Nat.toU256 0x140 :: len :: Nat.toU256 0xa0 :: pid :: sel :: rest)
      (hm : n.start.state.memory.ByteEq M) (hw : n.start.state.world = W) : R n none := by
    dsimp only [t_1f79_c34] at hs
    step_spine_all
    apply cpsStep_jump (f := t_1f64_c32) rfl hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_1f64_c32] at hs
    step_spine_all
    apply cpsStep_jump (f := t_1587_c16) rfl hs hc hst hm hw
    intro nx hs hc hst hm hw
    exact k _ _ _ (.body _ _ (.inr skip)) hs hc hst hm hw
  dsimp only [t_1ede_c222] at hs
  step_spine_all
  try norm_stack hst
  change _ = _ :: (M.wordAt 0x180).sgtCheck 0 :: (M.wordAt 0x180).sgtCheck 0 ::
    (M.wordAt 0x180).sgtCheck 0 :: _ at hst
  rw [delta] at hst
  apply cpsStep_branch hs hc hst hm hw
  · intro nx nonpos hs hc hst hm hw
    have le : amount.toInt ≤ 0 := by
      have h := U256.sgtCheck_eq_zero_iff.mp nonpos
      change ¬ (0 : Int) < amount.toInt at h
      omega
    rw [nonpos] at hst
    dsimp only [t_1eed_c31] at hs
    step_spine_all
    refine cpsStep_branch hs hc hst hm hw (fun _ h => absurd h (by decide)) ?_
    intro nx _ hs hc hst hm hw
    dsimp only [t_1f6b_c31] at hs
    step_spine_all
    try norm_stack hst
    refine cpsStep_branch hs hc hst hm hw (fun _ h => absurd h (by decide)) ?_
    intro nx _ hs hc hst hm hw
    dsimp only [t_1fc8_c31] at hs
    step_spine_all
    apply cpsStep_jump (f := t_1f73_c33) rfl hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_1f73_c33] at hs
    step_spine_all
    apply cpsStep_branch hs hc hst hm hw
    · intro nx disabled hs hc hst hm hw
      apply skipTail ?_ hs hc hst hm hw
      rw [liquidityBeforeFlag, ite_eq_right (by omega)]
      exact U256.eqCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp disabled)
    · intro nx enabled hs hc hst hm hw
      apply k _ _ _ (.remove other le ?_) hs hc hst hm hw
      exact U256.eqCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp enabled)
  · intro nx pos hs hc hst hm hw
    have gt : 0 < amount.toInt := U256.sgtCheck_ne_zero_iff.mp pos
    dsimp only [t_1fd6_c222] at hs
    step_spine_all
    apply cpsStep_jump (f := t_1eed_c31) rfl hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_1eed_c31] at hs
    step_spine_all
    apply cpsStep_branch hs hc hst hm hw
    · intro nx enabled hs hc hst hm hw
      apply k _ _ _ (.add _ other gt ?_) hs hc hst hm hw
      exact U256.eqCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp enabled))
    · intro nx disabled hs hc hst hm hw
      have flags := U256.eqCheck_ne_zero_iff.mp disabled
      dsimp only [t_1f6b_c31] at hs
      step_spine_all
      try norm_stack hst
      refine cpsStep_branch hs hc hst hm hw ?_ (fun _ h => (pos (U256.eqCheck_ne_zero_iff.mp h)).elim)
      intro nx z hs hc hst hm hw
      dsimp only [t_1f73_c33] at hs
      step_spine_all
      refine cpsStep_branch hs hc hst hm hw ?_ (fun _ h => (h z).elim)
      intro nx _ hs hc hst hm hw
      apply skipTail ?_ hs hc hst hm hw
      rw [liquidityBeforeFlag, ite_eq_left gt]
      exact U256.eqCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp flags)

/-- Manager scratch memory after hashing the key and recording the pool storage base. -/
def liquidityPoolMemory (keyMem : Memory) (cd : Bytes) : Memory :=
  let key := V4.calldataKey cd 0
  (((liquidityInputMemory keyMem cd).write 0 (keccakBytes key.idPre).toBytes).write 32
    (Bytes.toU256 [6]).toBytes).write 128 (liftBase key).toBytes

/-- The public frame reaches the selected before-hook encoder or the position body
without a prior call or world change. The branch depends on the caller, the signed
liquidity change and the permission bit in the decoded hook word. -/
theorem manager_modifyLiquidity_before {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true)
    (sized : V4.Proof.FrameSized F) (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    let cd := F.start.context.calldata
    let key := V4.Proof.frameKey F
    let raw := calldataWord cd 132
    raw.toAddress = key.hooks ∧ key.idPre ∈ V4.Proof.segPreN F m ∧ V4.poolPre key ∈ V4.Proof.segPreN F m ∧
      V4.sqrtPrice F.start.state.world key ≠ 0 ∧ ∃ nd f len off keyMem,
        QuietPrefix F nd ∧ SFunc.RunSpine cert nd f none ∧ nd.start.context = F.start.context ∧
        nd.start.state.world = F.start.state.world ∧ len.toNat < 2 ^ 64 ∧
        LiquidityBeforeTarget F.start.context raw (liquidityInputParams cd).liquidityDelta
          [off, Nat.toU256 0x140, len, Nat.toU256 0xa0, keccakBytes key.idPre, Nat.toU256 0x5a6bcfda] f
          nd.start.state.stack ∧ SwapInputKey cd keyMem ∧ nd.start.state.memory.ByteEq (liquidityPoolMemory keyMem cd) := by
  intro cd key raw
  obtain ⟨hash, base, price, nd, len, off, keyMem, path, hs, hc, hw, small, hst, decoded, hm⟩ :=
    manager_modifyLiquidity_pool frame finish sized entry member bound
  refine ⟨?_, hash, base, price, ?_⟩
  · change raw.toAddress = wordAddr (Blanc.Chain.calldataWord cd 4)
    rw [← calldataWord_eq cd 4, wordAddr_eq_toAddress]
  let M := liquidityPoolMemory keyMem cd
  have hook : M.wordAt 0x120 = raw := by
    unfold M liquidityPoolMemory
    repeat rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    exact (liquidityParams_key decoded).hooks
  have delta : M.wordAt 0x180 = (liquidityInputParams cd).liquidityDelta := by
    unfold M liquidityPoolMemory
    repeat rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    unfold liquidityInputMemory
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)), Memory.wordAt_write_self]
  let G := ∃ nx f, QuietPrefix F nx ∧ SFunc.RunSpine cert nx f none ∧ nx.start.context = F.start.context ∧
    nx.start.state.world = F.start.state.world ∧ LiquidityBeforeTarget F.start.context raw
      (liquidityInputParams cd).liquidityDelta
      [off, Nat.toU256 0x140, len, Nat.toU256 0xa0, keccakBytes key.idPre, Nat.toU256 0x5a6bcfda] f
      nx.start.state.stack ∧ nx.start.state.memory.ByteEq M
  let _ : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  have walk : WithQuietPrefix F (fun _ _ => G) nd none :=
    liquidityBefore_dispatch hs hc hst hm hw hook delta (fun nx f st route run cx stack mem world pre =>
      ⟨nx, f, pre, run, cx, world, stack.symm ▸ route, mem⟩)
  obtain ⟨nx, f, pre, run, cx, world, route, mem⟩ := walk path
  exact ⟨nx, f, len, off, keyMem, pre, run, cx, world, small, route, decoded, mem⟩

/-- Six position fields allocated by the deployed liquidity body, in Solidity memory order. -/
def positionInputMemory (M : Memory) (base : U256) (owner : Address) (lower upper amount spacing salt : U256) : Memory :=
  let allocated := M.write 64 (base + Bytes.toU256 [0xc0]).toBytes
  let sender := allocated.write base.toNat owner.toU256.toBytes
  let lo := sender.write (base + Bytes.toU256 [0x20]).toNat lower.toBytes
  let hi := lo.write (base + Bytes.toU256 [0x40]).toNat upper.toBytes
  let delta := hi.write (base + Bytes.toU256 [0x60]).toNat (U256.signextend 15 amount).toBytes
  let step := delta.write (base + Bytes.toU256 [0x80]).toNat spacing.toBytes
  step.write (base + Bytes.toU256 [0xa0]).toNat salt.toBytes

private theorem liquidity_body_ticks {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {off len pid base lower upper amount spacing salt sel : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_15d0_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = (base + Bytes.toU256 [0xc0]) :: spacing :: salt :: pid :: Nat.toU256 0x140 ::
      off :: len :: upper :: amount :: lower :: Nat.toU256 0xa0 :: base :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine cert nx t_1630_c16 none → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 0x140 :: pid :: 0 :: off :: len :: upper :: amount :: lower ::
        Nat.toU256 0xa0 :: base :: sel :: rest → nx.start.state.memory.ByteEq (positionInputMemory M base ctx.caller lower upper amount spacing salt) →
      nx.start.state.world = W → lower.toInt < upper.toInt → -(887272 : Int) ≤ lower.toInt → upper.toInt ≤ 887272 →
      SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  dsimp only [t_15d0_c16] at hs
  step_spine_all
  try norm_stack hst
  apply cpsStep_branch hs hc hst hm hw
  · intro nx ordered hs hc hst hm hw
    have order : lower.toInt < upper.toInt :=
      U256.sltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp ordered)
    dsimp only [t_15ff_c16] at hs
    step_spine_all
    refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
    intro nx low hs hc hst hm hw
    have lowerBound := U256.sltCheck_eq_zero_iff.mp low
    dsimp only [t_1626_c16] at hs
    step_spine_all
    refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
    intro nx high hs hc hst hm hw
    have upperBound := U256.sgtCheck_eq_zero_iff.mp high
    change ¬ lower.toInt < -(887272 : Int) at lowerBound
    change ¬ (887272 : Int) < upper.toInt at upperBound
    exact k _ hs hc hst hm hw order (by omega) (by omega)
  · intro _ _ run _ _ _ _
    exact swapInput_reject run (by decide +kernel)

/-- The decoded words used by the position body after the optional call has returned. -/
structure LiquidityBodyWords (M : Memory) (base spacing : U256) (p : ModifyLiquidityParams) : Prop where
  free : M.wordAt 64 = base
  lower : U256.signextend 2 (M.wordAt 0x140) = p.tickLower
  upper : U256.signextend 2 (M.wordAt 0x160) = p.tickUpper
  delta : M.wordAt 0x180 = p.liquidityDelta
  salt : M.wordAt 0x1a0 = p.salt
  step : U256.signextend 2 (M.wordAt 0x100) = spacing

/-- The allocator's overflow guard on `base + n`: neither past `2^64 - 1` nor wrapped. -/
theorem liquidity_alloc_fits {base : U256} {n : Nat} (small : n < 2 ^ 64)
    (over : (base + Nat.toU256 n).gtCheck (Nat.toU256 0xffffffffffffffff) = 0)
    (wrap : (base + Nat.toU256 n).ltCheck base = 0) : base.toNat + n < 2 ^ 64 := by
  have hi := toNat_lt_64_of_gtCheck_max64_eq_zero over
  have lo := toNat_le_of_ltCheck_eq_zero wrap
  rw [U256.toNat_add, U256.toNat_toU256_of_lt (by omega)] at hi lo
  unfold Nat.lowBits at hi lo
  have := U256.toNat_lt base
  by_cases h : base.toNat + n < 2 ^ 256
  · rw [Nat.mod_eq_of_lt h] at hi; exact hi
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at lo; omega

/-- The position record's allocation guard. -/
theorem liquidity_record_fits {base : U256}
    (over : (base + Bytes.toU256 [192]).gtCheck (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255]) = 0)
    (wrap : (base + Bytes.toU256 [192]).ltCheck base = 0) : base.toNat + 0xc0 < 2 ^ 64 := by
  rw [show Bytes.toU256 [192] = Nat.toU256 0xc0 from rfl] at over wrap
  rw [show Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255] = Nat.toU256 0xffffffffffffffff by decide] at over
  exact liquidity_alloc_fits (by decide) over wrap

/-- The position body checks the signed liquidity downcast, allocates the caller-owned
record, and enforces the ordering and bounds of both ticks before looking up the position. -/
theorem liquidity_position_entry_bounded {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {off len pid base spacing x y sel : U256} {p : ModifyLiquidityParams} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_1587_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: off :: Nat.toU256 0x140 :: len :: Nat.toU256 0xa0 :: pid :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (words : LiquidityBodyWords M base spacing p)
    (k : ∀ nx, SFunc.RunSpine cert nx t_1630_c16 none → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 0x140 :: pid :: 0 :: off :: len :: p.tickUpper :: p.liquidityDelta ::
        p.tickLower :: Nat.toU256 0xa0 :: base :: sel :: rest →
      nx.start.state.memory.ByteEq (positionInputMemory M base ctx.caller p.tickLower p.tickUpper p.liquidityDelta spacing p.salt) →
      nx.start.state.world = W → Blanc.CL.toInt128 p.liquidityDelta.toInt = some p.liquidityDelta.toInt →
      p.tickLower.toInt < p.tickUpper.toInt → -(887272 : Int) ≤ p.tickLower.toInt → p.tickUpper.toInt ≤ 887272 →
      base.toNat + 0xc0 < 2 ^ 64 → SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  dsimp only [t_1587_c16] at hs
  step_spine_all
  try norm_stack hst
  change _ = _ :: M.wordAt 0x180 :: _ :: off :: len :: U256.signextend 2 (M.wordAt 0x160) ::
    Nat.toU256 0x140 :: U256.signextend 2 (M.wordAt 0x140) :: _ at hst
  rw [words.delta, words.upper, words.lower] at hst
  refine WithQuietPrefix.readCall (g := t_3785_c160) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ body cx st mem _ => (c160_spec (P := fun _ => True) body cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨_, ⟨rfl, castOK⟩, hst, hm⟩ := data
  dsimp only [t_15a5_c16] at hs
  step_spine_all
  try norm_stack hst
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide,
    show (Nat.toU256 0xa0 + Bytes.toU256 [96]).toNat = 0x100 by decide,
    show (Nat.toU256 0x140 + Bytes.toU256 [96]).toNat = 0x1a0 by decide,
    words.free, words.salt, show (Bytes.toU256 [2]).signextend (M.wordAt 0x100) = spacing from words.step] at hst
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx guard hs hc hst hm hw
  obtain ⟨over, wrap⟩ := u256_or_eq_zero_iff.mp guard
  have fits := liquidity_record_fits over wrap
  exact liquidity_body_ticks hs hc hst hm hw (fun n r c s m w o l h => k n r c s m w castOK o l h fits)

/-- The position body checks the signed liquidity downcast, allocates the caller-owned
record, and enforces the ordering and bounds of both ticks before looking up the position. -/
theorem liquidity_position_entry {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {off len pid base spacing x y sel : U256} {p : ModifyLiquidityParams} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_1587_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: off :: Nat.toU256 0x140 :: len :: Nat.toU256 0xa0 :: pid :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (words : LiquidityBodyWords M base spacing p)
    (k : ∀ nx, SFunc.RunSpine cert nx t_1630_c16 none → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 0x140 :: pid :: 0 :: off :: len :: p.tickUpper :: p.liquidityDelta ::
        p.tickLower :: Nat.toU256 0xa0 :: base :: sel :: rest →
      nx.start.state.memory.ByteEq (positionInputMemory M base ctx.caller p.tickLower p.tickUpper p.liquidityDelta spacing p.salt) →
      nx.start.state.world = W → Blanc.CL.toInt128 p.liquidityDelta.toInt = some p.liquidityDelta.toInt →
      p.tickLower.toInt < p.tickUpper.toInt → -(887272 : Int) ≤ p.tickLower.toInt → p.tickUpper.toInt ≤ 887272 →
      SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none :=
  liquidity_position_entry_bounded hs hc hst hm hw words (fun n r c s m w a b d e _ => k n r c s m w a b d e)

/-- The untouched manager memory at the first before-hook decision still holds the
callback packet's allocation pointer. -/
theorem liquidityPoolMemory_free (keyMem : Memory) (cd : Bytes) :
    (liquidityPoolMemory keyMem cd).wordAt 64 = Nat.toU256 0x1c0 := by
  unfold liquidityPoolMemory
  rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)),
    Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes])),
    Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
  unfold liquidityInputMemory
  iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
  exact Memory.wordAt_write_self _ _ _

private theorem liquidityBodyWords_entry {keyMem : Memory} {cd : Bytes} (decoded : SwapInputKey cd keyMem)
    (lo : U256.signextend 2 (liquidityInputParams cd).tickLower = (liquidityInputParams cd).tickLower)
    (hi : U256.signextend 2 (liquidityInputParams cd).tickUpper = (liquidityInputParams cd).tickUpper) :
    LiquidityBodyWords (liquidityPoolMemory keyMem cd) (Nat.toU256 0x1c0) (calldataWord cd 100) (liquidityInputParams cd) := by
  have keep (i : Nat) (large : 0xa0 ≤ i) :
      (liquidityPoolMemory keyMem cd).wordAt i = (liquidityInputMemory keyMem cd).wordAt i := by
    unfold liquidityPoolMemory
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))]
  refine ⟨liquidityPoolMemory_free _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keep _ (by decide)]
    unfold liquidityInputMemory
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rwa [Memory.wordAt_write_self]
  · rw [keep _ (by decide)]
    unfold liquidityInputMemory
    iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rwa [Memory.wordAt_write_self]
  · rw [keep _ (by decide)]
    unfold liquidityInputMemory
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)), Memory.wordAt_write_self]
  · rw [keep _ (by decide)]
    exact Memory.wordAt_write_self _ _ _
  · rw [keep _ (by decide), (liquidityParams_key decoded).spacing, decoded.cleanSpacing]

/-- When the before hook is skipped, the deployed public entry reaches the position
lookup with the actual calldata fields, an in-range signed liquidity change, ordered
ticks inside the protocol range, and the original manager world. -/
theorem manager_modifyLiquidity_position_withoutBefore {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0) :
    let ctx := F.start.context
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams ctx.calldata
    key.idPre ∈ V4.Proof.segPreN F m ∧ V4.poolPre key ∈ V4.Proof.segPreN F m ∧ V4.sqrtPrice F.start.state.world key ≠ 0 ∧
      Blanc.CL.toInt128 p.liquidityDelta.toInt = some p.liquidityDelta.toInt ∧
      -(887272 : Int) ≤ p.tickLower.toInt ∧ p.tickLower.toInt < p.tickUpper.toInt ∧ p.tickUpper.toInt ≤ 887272 ∧
      ∃ nd len off keyMem, QuietPrefix F nd ∧ SFunc.RunSpine cert nd t_1630_c16 none ∧ nd.start.context = ctx ∧
        nd.start.state.world = F.start.state.world ∧ len.toNat < 2^64 ∧ nd.start.state.stack =
          [Nat.toU256 0x140, keccakBytes key.idPre, 0, off, len, p.tickUpper, p.liquidityDelta, p.tickLower,
            Nat.toU256 0xa0, Nat.toU256 0x1c0, Nat.toU256 0x5a6bcfda] ∧ SwapInputKey ctx.calldata keyMem ∧
        nd.start.state.memory.ByteEq (positionInputMemory (liquidityPoolMemory keyMem ctx.calldata) (Nat.toU256 0x1c0)
          ctx.caller p.tickLower p.tickUpper p.liquidityDelta (calldataWord ctx.calldata 100) p.salt) := by
  intro ctx key p
  obtain ⟨addr, hash, base, price, nd, f, len, off, keyMem, path, run, cx, world, small, route, decoded, mem⟩ :=
    manager_modifyLiquidity_before frame finish sized entry member bound
  refine ⟨hash, base, price, ?_⟩
  generalize hst : nd.start.state.stack = st at route
  cases route with
  | body x y _ =>
    obtain ⟨_, lo, hi, _⟩ := manager_modifyLiquidity_parameters frame finish sized entry
    refine liquidity_position_entry (F := F) (m := m) run cx hst mem world
      (liquidityBodyWords_entry decoded lo hi) ?_ path path.suffix (path.boundary member bound) bound
    intro nx run cx stack mem world cast order low high pre _ _ _
    exact ⟨cast, low, order, high, nx, len, off, keyMem, pre, run, cx, world, small, stack, decoded, mem⟩
  | add _ other pos enabled =>
    exact (skip.elim (fun eq => other (addr.trans eq))
      (fun off => enabled (by rwa [liquidityBeforeFlag, ite_eq_left pos] at off))).elim
  | remove other le enabled =>
    exact (skip.elim (fun eq => other (addr.trans eq))
      (fun off => enabled (by rwa [liquidityBeforeFlag, ite_eq_right (Int.not_lt.mpr le)] at off))).elim

end Blanc.Lift.UniswapV4.PoolManager
