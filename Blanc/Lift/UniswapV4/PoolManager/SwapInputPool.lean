import Blanc.Lift.UniswapV4.PoolManager.SwapInputParams
import Blanc.Lift.UniswapV4.PoolManager.SwapExit
import Blanc.Lift.UniswapV4.PoolManager.SwapBitmapWords
import Blanc.Lift.UniswapV4.PoolManager.SwapBitmapTrace

/-! # The initialized-pool guard of deployed swap and liquidity entries -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain

private theorem swapAddress_guard {nd mid : Frame.Run.Node} {ctx : CallContext} {ret : U256}
    {rest : List U256} {M : Memory} (hs : SFunc.RunSpine cert nd t_350f_c135 (some mid))
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = ret :: rest) (hm : nd.start.state.memory.ByteEq M) :
    mid.start.state.stack = rest ∧ mid.start.state.memory.ByteEq M := by
  have result : SpineSegAt (fun _ => True) (fun x => x.start.state.stack = rest ∧ x.start.state.memory.ByteEq M)
      nd (some mid) := by
    have hw : nd.start.state.world = nd.start.state.world := rfl
    dsimp only [t_350f_c135] at hs
    step_spine_all
    refine cpsStep_contextWord (word := fun c => c.recipient.toU256) (by decide) step_address hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    step_spine_all
    refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide)).elim)
    intro nx _ hs hc hst hm hw
    exact cps_ret hs hst hm (fun _ _ _ stack mem => ⟨stack, mem⟩)
  exact result.2 _ rfl

private theorem swapPrice_guard {nd mid : Frame.Run.Node} {ctx : CallContext} {ret : U256}
    {rest : List U256} {M : Memory} {key : V4.PoolKey} {W : World}
    (hs : SFunc.RunSpine cert nd t_3576_c136 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = liftBase key :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) (recipient : ctx.recipient = V4.manager) :
    mid.start.state.stack = rest ∧ mid.start.state.memory.ByteEq M ∧ V4.sqrtPrice W key ≠ 0 := by
  have result : SpineSegAt (fun _ => True) (fun x => x.start.state.stack = rest ∧
      x.start.state.memory.ByteEq M ∧ V4.sqrtPrice W key ≠ 0) nd (some mid) := by
    dsimp only [t_3576_c136] at hs
    step_spine_all
    refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide)).elim)
    intro nx nonzero hs hc hst hm hw
    refine cps_ret hs hst hm (fun _ _ _ stack mem => ⟨stack, mem, ?_⟩)
    have nz := U256.eqCheck_eq_zero_iff.mp nonzero
    rw [recipient] at nz
    rw [sqrtPrice_eq]
    apply U256.toNat_ne_zero
    rw [U256.and_comm]
    exact nz
  exact result.2 _ rfl

/-- The unlocked manager reaches the pool hash with its ABI words and the bounded hook length. -/
theorem swapEntry_toPoolHash {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {len off : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_05d0_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = len :: off :: Nat.toU256 0xa0 :: Nat.toU256 0x180 :: Nat.toU256 0x160 :: Nat.toU256 0x140 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine cert nx t_0609_c236 none → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 0x180 :: Nat.toU256 0xa0 :: len :: off :: Nat.toU256 0x140 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  dsimp only [t_05d0_c236] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_05fb_c236] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_350f_c135) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => swapAddress_guard run cx st mem) ?_
  intro mid hs hc result hw
  obtain ⟨hst, hm⟩ := result
  dsimp only [t_0602_c236] at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ run cx st mem world
  exact k nx run cx st mem world

theorem SwapInputWords.of_agreeAbove {M N : Memory} {cd : Bytes} (words : SwapInputWords cd M)
    (bytes : ∀ i, 64 ≤ i → N.byteAt i = M.byteAt i) : SwapInputWords cd N := by
  have word (i : Nat) (lo : 64 ≤ i) : N.wordAt i = M.wordAt i :=
    Memory.wordAt_eq_of_agreeOn (fun j hj _ => bytes j (Nat.le_trans lo hj))
  exact ⟨words.toSwapInputKey.of_agreeOn (fun j hj _ => bytes j (by omega)), (word 64 (by decide)).trans words.free,
    (congrArg U256.toNat (word _ (by decide))).trans words.direction,
    (congrArg U256.toNat (word _ (by decide))).trans words.amount,
    (congrArg U256.toNat (word _ (by decide))).trans words.limit⟩

/-- The caller hashes the ABI key and the pool mapping slot, then returns from the guard
only if its selected pool's stored square-root price is nonzero. -/
theorem swapEntry_initialized {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {off len : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_0609_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Nat.toU256 0x180 :: Nat.toU256 0xa0 :: len :: off :: Nat.toU256 0x140 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (recipient : ctx.recipient = V4.manager)
    (words : SwapInputWords ctx.calldata M)
    (k : let key := V4.calldataKey ctx.calldata 0
      ∀ nx, SFunc.RunSpine cert nx t_0623_c236 none → nx.start.context = ctx →
      nx.start.state.stack = len :: liftBase key :: Nat.toU256 0x180 :: Nat.toU256 0xa0 ::
        keccakBytes key.idPre :: off :: Nat.toU256 0x140 :: rest →
      SwapInputWords ctx.calldata nx.start.state.memory → nx.start.state.world = W →
      V4.sqrtPrice W key ≠ 0 → SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  let key := V4.calldataKey ctx.calldata 0
  let pid := keccakBytes key.idPre
  dsimp only [t_0609_c236] at hs
  iterate 3 step_spine
  change _ = keccakBytes (M.read 0xa0 160).1 :: _ at hst
  rw [words.encoded] at hst
  step_spine_all
  try norm_stack hst
  let scratch := (M.write 0 pid.toBytes).write 32 (Bytes.toU256 [6]).toBytes
  have digest : keccakBytes (scratch.read 0 64).1 = liftBase key :=
    keccak_scratch (m1 := M) (a := pid) (b := Bytes.toU256 [6]) (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)
  change _ = _ :: keccakBytes (scratch.read 0 64).1 :: _ :: len :: keccakBytes (scratch.read 0 64).1 :: _ at hst
  rw [digest] at hst
  refine WithQuietPrefix.readCall (g := t_3576_c136) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem world => swapPrice_guard run cx st mem world recipient) ?_
  intro fin run cx result world
  obtain ⟨st, mem, price⟩ := result
  refine k fin run cx st (words.of_agreeAbove ?_) world ?_
  · intro i hi
    exact (mem i).trans (scratch_agree (a := pid) (b := Bytes.toU256 [6]) (Memory.ByteEq.refl M) (Memory.ByteEq.refl _) (Memory.ByteEq.refl _) i hi)
  · exact price

/-- At the initialized continuation the ABI memory represents the statement key's hook,
fee, and signed tick spacing. -/
theorem SwapInputWords.modelFields {cd : Bytes} {M : Memory} (words : SwapInputWords cd M) :
    mask160.and (M.wordAt 0x120) = (V4.calldataKey cd 0).hooks.toU256 ∧
    (M.wordAt 0xe0).toNat % 2^24 = (V4.calldataKey cd 0).fee.val ∧
    Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt 0x100)).toNat = (V4.calldataKey cd 0).tickSpacing := by
  obtain ⟨hook, fee, spacing⟩ : (calldataWord cd 132).toNat = Blanc.Chain.calldataWord cd 4 ∧
      (calldataWord cd 68).toNat = Blanc.Chain.calldataWord cd 2 ∧
      (calldataWord cd 100).toNat = Blanc.Chain.calldataWord cd 3 :=
    ⟨calldataWord_eq cd 4, calldataWord_eq cd 2, calldataWord_eq cd 3⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [words.hooks]
    refine (U256.and_comm mask160 _).trans ((mask160_and_toAddress_toU256 _).trans ?_)
    change _ = (wordAddr (Blanc.Chain.calldataWord cd 4)).toU256
    rw [← hook, wordAddr_eq_toAddress]
  · rw [words.fee, fee]
    change _ = bits (Blanc.Chain.calldataWord cd 2) 0 24
    rw [bits, Nat.pow_zero, Nat.div_one]
  · have read (z : Int) : (V4.TickIndex.ofInt z).val = Blanc.CL.wrapI 24 z := rfl
    simp only [V4.calldataKey, Nat.zero_add, read, words.spacing, words.cleanSpacing, spacing]
    rw [bits, Nat.pow_zero, Nat.div_one, Int.natCast_emod, Int.natCast_pow]
    exact (wrapI_eq_bmod (by decide : 0 < 24) _).trans (wrapI24_emod _).symm

/-- The deployed public swap reaches the initialized-pool continuation before any external
call. Its key, ABI arguments, storage base, and pre-hook world all come from this frame. -/
theorem manager_swap_input {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true)
    (sized : V4.Proof.FrameSized F) (sel : calldataSelector F.start.context.calldata = V4.selSwap)
    (ahead : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    let key := V4.Proof.frameKey F
    ∃ nd len off, SFunc.RunSpine cert nd t_0623_c236 none ∧ nd.start.context = F.start.context ∧
      nd.start.state.stack = [len, liftBase key, Nat.toU256 0x180, Nat.toU256 0xa0,
        keccakBytes key.idPre, off, Nat.toU256 0x140, Nat.toU256 0xf3cd914c] ∧
      SwapInputWords F.start.context.calldata nd.start.state.memory ∧ len.toNat < 2^64 ∧
      nd.start.state.world = F.start.state.world ∧ V4.sqrtPrice F.start.state.world key ≠ 0 ∧ QuietPrefix F nd := by
  intro key
  refine manager_swap_decodeKey frame finish sized sel ahead bound ?_
  intro atKey run cx st decoded free world
  refine swapEntry_decodeParams run cx st (Memory.ByteEq.refl _) world free ?_
  intro params len off run cx st mem small world
  refine swapEntry_toPoolHash run cx st mem world ?_
  intro hashes run cx st mem world
  refine swapEntry_initialized run cx st mem world (eq_of_beq frame.runsAs) (swapInputMemory_words decoded) ?_
  dsimp only
  intro guard run cx st words world price pre _ _ _
  exact ⟨guard, len, off, run, cx, st, words, small, world, price, pre⟩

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
      SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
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
  intro nx _ hs hc hst hm hw
  exact liquidity_body_ticks hs hc hst hm hw (fun n r c s m w => k n r c s m w castOK)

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

/-- The deployed tick lookup chosen by the signed liquidity delta. -/
abbrev liquidityTickStart (zero : Bool) := bif zero then t_165a_c17 else t_1b25_c16

/-- Both position branches hash the lower tick. A zero change also hashes the upper
tick immediately, before reading the current pool price. -/
private theorem liquidity_tick_hash {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory} {zero : Bool}
    {u params pid buf off len upper amount lower key record sel : U256} {rest : List U256} {pool : V4.PoolKey} {p : Bytes}
    (hs : SFunc.RunSpine cert nd (liquidityTickStart zero) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = u :: params :: pid :: buf :: off :: len :: upper :: amount :: lower :: key :: record :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (base : M.wordAt 128 = liftBase pool)
    (lo : -(2 : Int)^23 ≤ lower.toInt) (order : lower.toInt < upper.toInt) (hi : upper.toInt < 2^23)
    (which : p = V4.tickPre pool lower.toInt ∨ (zero = true ∧ p = V4.tickPre pool upper.toInt)) :
    SpineHist (NodeOb.hashedBefore p) [] nd := by
  have pair (word : U256) (lo : -(2 : Int)^23 ≤ word.toInt) (hi : word.toInt < 2^23) :
      V4.tickPre pool word.toInt = ((Bytes.toU256 [2]).signextend word).toBytes ++ (M.wordAt 128 + 4).toBytes := by
    have signed : (Bytes.toU256 [2]).signextend word = wordOfInt word.toInt := by
      conv_lhs => rw [eq_wordOfInt (x := word) rfl]
      exact signextend_two_wordOfInt lo hi
    rw [← tickPreAt_liftBase, tickPreAt, mapPre, wordOf_toNat, signed, base]
  apply SpineSegH.spineHist (Q := fun _ _ => False)
  cases zero <;> dsimp only [liquidityTickStart, cond, t_165a_c17, t_1b25_c16] at hs <;> step_h_nom_all
  all_goals
    refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
    step_h_nom_all
    apply cpsH_keccak256 hs hc hst hm
    intro nx hs hc hst hm
    rcases which with rfl | ⟨flag, rfl⟩
    · apply SpineSegH.hashedBefore_of_mem
      rw [scratch_pair_bytes hm1 hm2]
      exact List.mem_singleton.mpr (pair lower lo (by omega))
    try exact (Bool.false_ne_true flag).elim
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm hm4 => ?_
  step_h_nom_all
  apply cpsH_keccak256 hs hc hst hm
  intro nx hs hc hst hm
  apply SpineSegH.hashedBefore_of_mem
  rw [scratch_pair_bytes hm3 hm4]
  apply List.mem_append_right
  exact List.mem_singleton.mpr (pair upper (by omega) hi)

private theorem liquidity_tick_lookup {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {pool : V4.PoolKey} {off len pid upper amount lower sel : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_1630_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Nat.toU256 0x140 :: pid :: 0 :: off :: len :: upper :: amount :: lower ::
      Nat.toU256 0xa0 :: Nat.toU256 0x1c0 :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = Nat.toU256 0x280) (base : M.wordAt 128 = liftBase pool)
    (low : -(2 : Int)^23 ≤ lower.toInt) (order : lower.toInt < upper.toInt) (high : upper.toInt < 2^23)
    (k : ∀ nx zero N, SFunc.RunSpine cert nx (liquidityTickStart zero) none → nx.start.context = ctx →
      nx.start.state.stack = 0 :: Nat.toU256 0x140 :: pid :: Nat.toU256 0x280 :: off :: len :: upper :: amount :: lower ::
        Nat.toU256 0xa0 :: Nat.toU256 0x1c0 :: sel :: rest → nx.start.state.memory.ByteEq N → nx.start.state.world = W →
      (zero = true ↔ U256.signextend 15 amount = 0) → N.wordAt 128 = liftBase pool → N.AgreeOn 0x80 0x280 M → V4.tickPre pool lower.toInt ∈ V4.Proof.segPreN F m →
      (zero = true → V4.tickPre pool upper.toInt ∈ V4.Proof.segPreN F m) →
      SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  dsimp only [t_1630_c16] at hs
  step_spine_all
  try norm_stack hst
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide, free] at hst
  refine WithQuietPrefix.readCall (g := t_2dda_c143) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c143_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc result hw
  obtain ⟨hst, hm, _, _⟩ := result
  dsimp only [t_163c_c16] at hs
  step_spine_all
  let N := ((((M.write 64 (Nat.toU256 0x300).toBytes).write 0x280 (0 : U256).toBytes).write 0x2a0
    (0 : U256).toBytes).write 0x2c0 (0 : U256).toBytes).write 0x2e0 (0 : U256).toBytes
  change nx.start.state.memory.ByteEq N at hm
  have slot : N.wordAt 128 = liftBase pool := by
    unfold N
    iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide)), base]
  have keep : N.AgreeOn 0x80 0x280 M := by
    unfold N
    iterate 4 refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans ?_
    exact Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)
  have next {n : Frame.Run.Node} (zero : Bool) (sign : zero = true ↔ U256.signextend 15 amount = 0)
      (run : SFunc.RunSpine cert n (liquidityTickStart zero) none) (cx : n.start.context = ctx)
      (st : n.start.state.stack = 0 :: Nat.toU256 0x140 :: pid :: Nat.toU256 0x280 :: off :: len ::
        upper :: amount :: lower :: Nat.toU256 0xa0 :: Nat.toU256 0x1c0 :: sel :: rest)
      (mem : n.start.state.memory.ByteEq N) (w : n.start.state.world = W) : SwapInputWalk F m G n none := by
    intro pre loc ahead boundary
    have observed (p : Bytes) (which : p = V4.tickPre pool lower.toInt ∨ (zero = true ∧ p = V4.tickPre pool upper.toInt)) :
        p ∈ V4.Proof.segPreN F m :=
      observedHash_mem_segment (liquidity_tick_hash (zero := zero) run cx st mem slot low order high which)
        (pre.suffix.subset (spine_self_mem n)) ahead boundary
    exact k n zero N run cx st mem w sign slot keep (observed _ (.inl rfl))
      (fun hz => observed _ (.inr ⟨hz, rfl⟩)) pre loc ahead boundary
  exact cpsStep_branch hs hc hst hm hw
    (fun _ sign => next true (iff_of_true rfl sign))
    (fun _ sign => next false (iff_of_false (by decide) sign))

/-- The lower tick hash belongs to the actual segment on both paths. A zero change
also observes the upper tick hash. Allocation preserves the six position fields. -/
theorem manager_modifyLiquidity_tick_lookup {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0) :
    let ctx := F.start.context
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams ctx.calldata
    key.idPre ∈ V4.Proof.segPreN F m ∧ V4.poolPre key ∈ V4.Proof.segPreN F m ∧
      V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧
      (p.liquidityDelta = 0 → V4.tickPre key p.tickUpper.toInt ∈ V4.Proof.segPreN F m) ∧
      ∃ nx zero len off keyMem, (zero = true ↔ p.liquidityDelta = 0) ∧
        QuietPrefix F nx ∧ SFunc.RunSpine cert nx (liquidityTickStart zero) none ∧ nx.start.context = ctx ∧
        nx.start.state.world = F.start.state.world ∧ len.toNat < 2^64 ∧
        nx.start.state.stack = [0, Nat.toU256 0x140, keccakBytes key.idPre, Nat.toU256 0x280, off, len,
          p.tickUpper, p.liquidityDelta, p.tickLower, Nat.toU256 0xa0, Nat.toU256 0x1c0, Nat.toU256 0x5a6bcfda] ∧
        SwapInputKey ctx.calldata keyMem ∧ nx.start.state.memory.AgreeOn 0x80 0x280
          (positionInputMemory (liquidityPoolMemory keyMem ctx.calldata) (Nat.toU256 0x1c0) ctx.caller
            p.tickLower p.tickUpper p.liquidityDelta (calldataWord ctx.calldata 100) p.salt) := by
  intro ctx key p
  obtain ⟨hash, mapping, _, cast, low, order, high, nd, len, off, keyMem, pre, run, cx, world, small, stack, decoded, mem⟩ :=
    manager_modifyLiquidity_position_withoutBefore frame finish sized entry member bound skip
  let M := positionInputMemory (liquidityPoolMemory keyMem ctx.calldata) (Nat.toU256 0x1c0) ctx.caller
    p.tickLower p.tickUpper p.liquidityDelta (calldataWord ctx.calldata 100) p.salt
  have free : M.wordAt 64 = Nat.toU256 0x280 := by
    unfold M positionInputMemory
    iterate 6 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    exact Memory.wordAt_write_self _ _ _
  have base : M.wordAt 128 = liftBase key := by
    unfold M positionInputMemory
    iterate 6 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    exact Memory.wordAt_write_self _ _ _
  have valid := (Blanc.CL.toInt128_some cast).2
  have sign : U256.signextend 15 p.liquidityDelta = p.liquidityDelta := by
    apply U256.toInt_inj
    change ((Bytes.toU256 [15]).signextend p.liquidityDelta).toInt = _
    rw [toInt_sx15, bmod_eq_self (k := 128) (by decide) valid.1 valid.2]
  refine ⟨hash, mapping, ?_⟩
  refine liquidity_tick_lookup (F := F) (m := m) run cx stack mem world free base (by omega) order (by omega)
    ?_ pre pre.suffix (pre.boundary member bound) bound
  intro nx zero N run cx stack mem world choice _ keep observed upperSeen pre _ _ _
  rw [sign] at choice
  exact ⟨observed, fun h => upperSeen (choice.mpr h), nx, zero, len, off, keyMem, choice, pre, run, cx, world, small, stack, decoded,
    Memory.agreeOn_of_byteEq_left mem keep⟩

private def liquidityTickKey (pool : V4.PoolKey) (tick : U256) : U256 :=
  keccakBytes (V4.tickPre pool tick.toInt)

private theorem liquidityTick_gross (W : World) (pool : V4.PoolKey) (tick : U256) :
    (sget W V4.manager (liquidityTickKey pool tick)).toNat % 2^128 =
      (V4.tickInfo W pool tick.toInt).liquidityGross := by
  unfold V4.tickInfo bits sload hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _), toU256_toNat]
  simp only [Nat.pow_zero, Nat.div_one]
  rfl

private theorem liquidityTick_net (W : World) (pool : V4.PoolKey) (tick : U256) :
    ((sget W V4.manager (liquidityTickKey pool tick)).arithmeticShiftRight 128).toInt =
      (V4.tickInfo W pool tick.toInt).liquidityNet := by
  dsimp only [V4.tickInfo, sload, hashSlot, keccakN]
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _), toU256_toNat]
  unfold liquidityTickKey keccakBytes sget
  exact (wrapI128_high _).symm

private theorem liquidity_lower_add {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {u params pid buf off len upper amount lower key record sel : U256} {rest : List U256} {pool : V4.PoolKey}
    (hs : SFunc.RunSpine cert nd t_1b25_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = u :: params :: pid :: buf :: off :: len :: upper :: amount :: lower :: key :: record :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (base : M.wordAt 128 = liftBase pool)
    (manager : ctx.recipient = V4.manager) (ltLo : -(2 : Int)^23 ≤ lower.toInt) (ltHi : lower.toInt < 2^23)
    (fits : Blanc.CL.InI 128 amount.toInt)
    (k : ∀ nx (gross : U256), SFunc.RunSpine cert nx t_1b61_c16 none → nx.start.context = ctx →
      let slot := liquidityTickKey pool lower
      let packed := sget W ctx.recipient slot
      nx.start.state.stack = gross :: mask128W :: packed :: Bytes.toU256 [0x1b,0x7e] :: slot ::
        packed.and mask128W :: lower :: (liftBase pool + 4) :: u :: params :: pid :: buf :: off :: len ::
        upper :: amount :: lower :: key :: record :: sel :: rest →
      nx.start.state.memory.ByteEq ((M.write 0 (U256.signextend 2 lower).toBytes).write 32 (liftBase pool + 4).toBytes) →
      nx.start.state.world = W →
      Blanc.CL.LiquidityMath.addDelta (V4.tickInfo W pool lower.toInt).liquidityGross amount.toInt = some gross.toNat →
      SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  let slot := liquidityTickKey pool lower
  let packed := sget W ctx.recipient slot
  let word := U256.signextend 2 lower
  let N := (M.write 0 word.toBytes).write 32 (liftBase pool + 4).toBytes
  have signed : word = wordOfInt lower.toInt := by
    unfold word
    conv_lhs => rw [eq_wordOfInt (x := lower) rfl]
    exact signextend_two_wordOfInt ltLo ltHi
  have digest : keccakBytes (N.read 0 64).1 = slot := by
    rw [show (N.read 0 64).1 = word.toBytes ++ (liftBase pool + 4).toBytes from
      scratch_pair_bytes (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)]
    unfold slot liquidityTickKey
    rw [← tickPreAt_liftBase, tickPreAt, mapPre, wordOf_toNat, signed]
  dsimp only [t_1b25_c16] at hs
  step_spine_all
  try norm_stack hst
  rw [show (Bytes.toU256 [128]).toNat = 128 by decide, base] at hst hm
  change Memory.ByteEq _ N at hm
  change _ = _ :: (sget W ctx.recipient (keccakBytes (N.read 0 64).1)).and mask128W ::
    (Bytes.toU256 [15]).signextend amount :: _ :: mask128W :: sget W ctx.recipient (keccakBytes (N.read 0 64).1) ::
    _ :: keccakBytes (N.read 0 64).1 :: (sget W ctx.recipient (keccakBytes (N.read 0 64).1)).and mask128W :: _ at hst
  rw [digest] at hst
  refine WithQuietPrefix.readCall (g := t_456e_c161) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c161_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx run cx data world
  obtain ⟨gross, add, stack, mem⟩ := data
  refine k _ gross run cx stack mem world ?_
  rw [toNat_and_mask128, Nat.mod_mod, toInt_sx15, bmod_eq_self (k := 128) (by decide) fits.1 fits.2,
    bmod_eq_self (k := 128) (by decide) fits.1 fits.2] at add
  change Blanc.CL.LiquidityMath.addDelta (packed.toNat % 2^128) amount.toInt = some gross.toNat at add
  unfold packed at add
  rw [manager, liquidityTick_gross] at add
  exact add

/-- The lower tick's packed word and checked gross-liquidity result, at the
instruction that decides whether its outside fee-growth fields need initialization. -/
structure LowerTickGrossAt (F nd : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams)
    (gross off len : U256) : Prop where
  path : QuietPrefix F nd
  run : SFunc.RunSpine cert nd t_1b61_c16 none
  context : nd.start.context = F.start.context
  world : nd.start.state.world = F.start.state.world
  add : Blanc.CL.LiquidityMath.addDelta (V4.tickInfo F.start.state.world pool p.tickLower.toInt).liquidityGross
    p.liquidityDelta.toInt = some gross.toNat
  amountFits : Blanc.CL.InI 128 p.liquidityDelta.toInt
  length : len.toNat < 2^64
  stack : let slot := keccakBytes (V4.tickPre pool p.tickLower.toInt)
          let packed := sget F.start.state.world V4.manager slot
          nd.start.state.stack = [gross, mask128W, packed, Bytes.toU256 [0x1b,0x7e], slot,
            packed.and mask128W, p.tickLower, liftBase pool + 4, 0, Nat.toU256 0x140, keccakBytes pool.idPre,
            Nat.toU256 0x280, off, len, p.tickUpper, p.liquidityDelta, p.tickLower, Nat.toU256 0xa0,
            Nat.toU256 0x1c0, Nat.toU256 0x5a6bcfda]
  positionMemory : ∃ keyMem, SwapInputKey F.start.context.calldata keyMem ∧ nd.start.state.memory.AgreeOn 0x80 0x280
    (positionInputMemory (liquidityPoolMemory keyMem F.start.context.calldata) (Nat.toU256 0x1c0) F.start.context.caller
      p.tickLower p.tickUpper p.liquidityDelta (calldataWord F.start.context.calldata 100) p.salt)

/-- On a nonzero change that skips the before hook, the deployed code reads the
lower tick's original packed word and computes exactly the model's checked gross liquidity. -/
theorem manager_modifyLiquidity_lower_gross {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (change : (liquidityInputParams F.start.context.calldata).liquidityDelta ≠ 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧ ∃ nd gross off len, LowerTickGrossAt F nd key p gross off len := by
  intro key p
  obtain ⟨_, _, observed, _, nd, zero, len, off, keyMem, choice, pre, run, cx, world, small, stack, decoded, kept⟩ :=
    manager_modifyLiquidity_tick_lookup frame finish sized entry member bound skip
  obtain rfl : zero = false := Bool.eq_false_iff.mpr (fun eq => change (choice.mp eq))
  obtain ⟨_, _, _, cast, low, order, high, _⟩ :=
    manager_modifyLiquidity_position_withoutBefore frame finish sized entry member bound skip
  have base : nd.start.state.memory.wordAt 128 = liftBase key := by
    rw [Memory.wordAt_eq_of_agreeOn_off kept (by decide) (by decide)]
    unfold positionInputMemory
    iterate 6 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    exact Memory.wordAt_write_self _ _ _
  have manager := eq_of_beq frame.runsAs
  refine ⟨observed, ?_⟩
  refine liquidity_lower_add (F := F) (m := m) run cx stack (Memory.ByteEq.refl _) world base manager (by omega) (by omega)
    (Blanc.CL.toInt128_some cast).2 ?_ pre pre.suffix (pre.boundary member bound) bound
  intro nx gross run cx slot packed stack mem world add atGross _ _ _
  dsimp only [packed, slot] at stack
  rw [manager] at stack
  refine ⟨nx, gross, off, len, atGross, run, cx, world, add, (Blanc.CL.toInt128_some cast).2, small, stack, keyMem, decoded, ?_⟩
  refine Memory.agreeOn_of_byteEq_left mem (Memory.AgreeOn.trans (Memory.agreeOn_write_of_lt _ _ _ 32 _
    (by rw [U256.length_toBytes]; decide)) ?_)
  exact (Memory.agreeOn_write_of_lt _ _ _ 0 _ (by rw [U256.length_toBytes]; decide)).trans kept

/-- The position update's signed int128 addition on two already sign-extended
operands. A successful return establishes the range of the mathematical sum. -/
private theorem liquidity_net_add {nd mid : Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {a b ret : U256} {rest : List U256} (run : SFunc.RunSpine cert nd t_3d3a_c169 (some mid))
    (cx : nd.start.context = ctx) (stack : nd.start.state.stack = a :: b :: ret :: rest)
    (mem : nd.start.state.memory.ByteEq M) (ha : Blanc.CL.InI 128 a.toInt) (hb : Blanc.CL.InI 128 b.toInt) :
    ∃ net : U256, mid.start.state.stack = net :: rest ∧ mid.start.state.memory.ByteEq M ∧
      net.toInt = a.toInt + b.toInt ∧ Blanc.CL.InI 128 net.toInt := by
  let sum := (Bytes.toU256 [15]).signextend a + (Bytes.toU256 [15]).signextend b
  have total : sum.toInt = a.toInt + b.toInt := by
    unfold sum
    rw [U256.toInt_add, toInt_sx15, toInt_sx15, bmod_eq_self (k := 128) (by decide) ha.1 ha.2,
      bmod_eq_self (k := 128) (by decide) hb.1 hb.2]
    exact bmod_eq_self (k := 256) (by decide) (by obtain ⟨al, ah⟩ := ha; obtain ⟨bl, bh⟩ := hb; omega)
      (by obtain ⟨al, ah⟩ := ha; obtain ⟨bl, bh⟩ := hb; omega)
  have reach : SpineSeg (fun _ => True) (fun n => ∃ net : U256, n.start.state.stack = net :: rest ∧
      n.start.state.memory.ByteEq M ∧ net.toInt = a.toInt + b.toInt ∧ Blanc.CL.InI 128 net.toInt) nd (some mid) := by
    have hs := run
    have hc := cx
    have hst := stack
    have hm := mem
    dsimp only [t_3d3a_c169] at hs
    step_cps_all
    try norm_stack hst
    refine cps_branch hs hc hst hm ?_ (fun _ _ run _ _ _ => (run.false_of_alwaysHalts (by decide)).elim)
    intro nx guard hs hc hst hm
    obtain ⟨above, below⟩ := u256_or_eq_zero_iff.mp guard
    have hmax := U256.sgtCheck_eq_zero_iff.mp above
    have hmin := U256.sltCheck_eq_zero_iff.mp below
    change ¬ (2^127 - 1 : Int) < sum.toInt at hmax
    change ¬ sum.toInt < -(2 : Int)^127 at hmin
    exact cps_ret hs hst hm (fun _ _ _ st mem => ⟨sum, st, mem, total, (by constructor <;> omega)⟩)
  exact reach.2 _ rfl

private theorem liquidity_store {F m n : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {f : SFunc} {slot value : U256} {rest : List U256} {ks : List U256}
    (hs : SFunc.RunSpine cert n (.next (.plain .sstore) f) none) (hc : n.start.context = ctx)
    (hst : n.start.state.stack = slot :: value :: rest) (hm : n.start.state.memory.ByteEq M) (hw : n.start.state.world = W)
    (allowed : slot ∈ ks)
    (k : ∀ nx, SFunc.RunSpine cert nx f none → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq M → sget nx.start.state.world ctx.recipient slot = value →
      WorldKeeps ctx.recipient ks W nx.start.state.world → SwapInputWalk F m G nx none) : SwapInputWalk F m G n none := by
  cases hs with
  | next hop run next _ tail =>
    obtain ⟨stack, mem, tr, wrote, other, accounts, _⟩ := step_sstore_world hst run
    rw [hc] at wrote accounts other
    rw [hw] at accounts other tr
    have step := QuietPrefix.step next (show OpQuiet n.start.getOp = true from
      (show n.start.getOp = some (.next (.plain .sstore)) from hop) ▸ rfl)
    intro pre loc ahead bound
    exact k _ tail ((Blanc.Lift.parentNext_context next).1.trans hc) stack (mem ▸ hm) wrote
      ⟨tr, accounts, fun j hj => other j (fun eq => hj (eq ▸ allowed))⟩
      (pre.trans step) (step.suffix.trans loc) (step.boundary ahead bound) bound

private theorem liquidityKeeps_trans {a : Address} {ks : List U256} {W X Y : World}
    (first : WorldKeeps a ks W X) (second : WorldKeeps a ks X Y) : WorldKeeps a ks W Y :=
  ⟨second.transient.trans first.transient, fun j h => (second.others j h).trans (first.others j h),
    fun j h => (second.storage j h).trans (first.storage j h)⟩

/-- The first lower-tick store records the checked gross and signed net values.
The tick's two outside-growth words are the only additional locations that may
have been initialized before this store. -/
structure LowerTickWriteAt (F n : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams)
    (gross net : U256) : Prop where
  path : QuietPrefix F n
  context : n.start.context = F.start.context
  grossAdd : Blanc.CL.LiquidityMath.addDelta (V4.tickInfo F.start.state.world pool p.tickLower.toInt).liquidityGross
    p.liquidityDelta.toInt = some gross.toNat
  netAdd : net.toInt = (V4.tickInfo F.start.state.world pool p.tickLower.toInt).liquidityNet + p.liquidityDelta.toInt
  netFits : Blanc.CL.InI 128 net.toInt
  stored : sget n.start.state.world V4.manager (keccakBytes (V4.tickPre pool p.tickLower.toInt)) =
    ((gross.and mask128W).or (net <<< 128))
  keeps : let slot := keccakBytes (V4.tickPre pool p.tickLower.toInt)
          WorldKeeps V4.manager [slot, slot + 1, slot + 2] F.start.state.world n.start.state.world

/-- Decoding the written word gives the pool-model change in each liquidity field. -/
theorem LowerTickWriteAt.values {F n : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {gross net : U256} (h : LowerTickWriteAt F n pool p gross net) :
    let before := V4.tickInfo F.start.state.world pool p.tickLower.toInt
    let afterTick := V4.tickInfo n.start.state.world pool p.tickLower.toInt
    (afterTick.liquidityGross : Int) = before.liquidityGross + p.liquidityDelta.toInt ∧
      afterTick.liquidityNet = before.liquidityNet + p.liquidityDelta.toInt := by
  obtain ⟨sum, small⟩ := Blanc.CL.LiquidityMath.addDelta_eq h.grossAdd
  let w := (gross.and mask128W).or (net <<< 128)
  have shift : (net <<< 128).toNat = (net.toNat % 2^128) <<< 128 := by
    rw [U256.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have packed : w.toNat = net.toNat % 2^128 * 2^128 + gross.toNat := by
    unfold w
    rw [U256.toNat_or, toNat_and_mask128, Nat.mod_eq_of_lt small, shift, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]
  have low : w.toNat % 2^128 = gross.toNat := by rw [packed]; omega
  have hi : bits w.toNat 128 128 = net.toNat % 2^128 := by unfold bits; rw [packed]; omega
  have signed : (w.arithmeticShiftRight 128).toInt = net.toInt := by
    rw [← wrapI128_high, hi, wrapI_eq_bmod (by decide), Int.natCast_mod]
    rw [Int.emod_bmod, bmod_toNat_eq net (by decide)]
    exact bmod_eq_self (k := 128) (by decide) h.netFits.1 h.netFits.2
  have word : sget n.start.state.world V4.manager (liquidityTickKey pool p.tickLower) = w := h.stored
  dsimp only
  rw [← liquidityTick_gross n.start.state.world, ← liquidityTick_net n.start.state.world, word, low, signed]
  exact ⟨sum, h.netAdd⟩

private theorem lowerTick_net_store {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {slot packed gross delta : U256} {rest : List U256} {ks : List U256} {pool : V4.PoolKey}
    {x flip u params pid buf off len upper : U256}
    (hs : SFunc.RunSpine cert nd t_1b70_c26 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: packed :: Bytes.toU256 [0x1b,0x7e] :: slot :: gross.and mask128W :: flip ::
      (liftBase pool + 4) :: u :: params :: pid :: buf :: off :: len :: upper :: delta :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (upperLo : -(2 : Int)^23 ≤ upper.toInt) (upperHi : upper.toInt < 2^23) (valid : Blanc.CL.InI 128 delta.toInt) (allowed : slot ∈ ks)
    (k : ∀ nx (net : U256), nx.start.context = ctx → nx.start.state.memory.ByteEq M →
      net.toInt = (packed.arithmeticShiftRight 128).toInt + delta.toInt → Blanc.CL.InI 128 net.toInt →
      sget nx.start.state.world ctx.recipient slot = ((gross.and mask128W).or (net <<< 128)) →
      WorldKeeps ctx.recipient ks W nx.start.state.world → V4.tickPre pool upper.toInt ∈ V4.Proof.segPreN F m → SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  dsimp only [t_1b70_c26] at hs
  step_spine_all
  try norm_stack hst
  let old := packed.arithmeticShiftRight 128
  have oldRange : Blanc.CL.InI 128 old.toInt := toInt_sar128_bounds packed
  have sign : (Bytes.toU256 [15]).signextend delta = delta := by
    apply U256.toInt_inj
    rw [toInt_sx15, bmod_eq_self (k := 128) (by decide) valid.1 valid.2]
  rw [sign] at hst
  refine WithQuietPrefix.readCall (g := t_3d3a_c169) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ body cx st mem _ => liquidity_net_add body cx st mem oldRange valid) ?_
  intro nx hs hc result hw
  obtain ⟨net, hst, hm, addition, fits⟩ := result
  dsimp only [t_1b7e_c26] at hs
  step_spine_all
  try norm_stack hst
  refine liquidity_store (F := F) (m := m) (G := G) hs hc hst hm hw allowed ?_
  intro nx run cx stack mem stored keeps pre loc ahead boundary
  have hash : SpineHist (NodeOb.hashedBefore (V4.tickPre pool upper.toInt)) [] nx := by
    have hs := run
    have hc := cx
    have hst := stack
    have hm := mem
    apply SpineSegH.spineHist (Q := fun _ _ => False)
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm _ => ?_
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm _ => ?_
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm first => ?_
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm second => ?_
    step_h_nom_all
    apply cpsH_keccak256 hs hc hst hm
    intro nx hs hc hst hm
    apply SpineSegH.hashedBefore_of_mem
    rw [scratch_pair_bytes first second]
    apply List.mem_singleton.mpr
    have signed : (Bytes.toU256 [2]).signextend upper = wordOfInt upper.toInt := by
      conv_lhs => rw [eq_wordOfInt (x := upper) rfl]
      exact signextend_two_wordOfInt upperLo upperHi
    rw [← tickPreAt_liftBase, tickPreAt, mapPre, wordOf_toNat, signed]
  exact k _ net cx mem addition fits stored keeps
    (observedHash_mem_segment hash (pre.suffix.subset (spine_self_mem nx)) ahead boundary) pre loc ahead boundary

/-- The nonzero path writes the checked lower tick and observes the upper tick's preimage before the boundary. -/
theorem manager_modifyLiquidity_nonzero_ticks {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (change : (liquidityInputParams F.start.context.calldata).liquidityDelta ≠ 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧ V4.tickPre key p.tickUpper.toInt ∈ V4.Proof.segPreN F m ∧
      ∃ nx gross net, LowerTickWriteAt F nx key p gross net := by
  intro key p
  obtain ⟨observed, nd, gross, off, len, atGross⟩ := manager_modifyLiquidity_lower_gross frame finish sized entry member bound skip change
  refine ⟨observed, ?_⟩
  obtain ⟨_, _, _, _, low, order, high, _⟩ := manager_modifyLiquidity_position_withoutBefore frame finish sized entry member bound skip
  change -(887272 : Int) ≤ p.tickLower.toInt at low
  change p.tickLower.toInt < p.tickUpper.toInt at order
  change p.tickUpper.toInt ≤ 887272 at high
  let G := V4.tickPre key p.tickUpper.toInt ∈ V4.Proof.segPreN F m ∧ ∃ nx gross net, LowerTickWriteAt F nx key p gross net
  have hs := atGross.run
  have hc := atGross.context
  have hst := atGross.stack
  have hw := atGross.world
  have hm := Memory.ByteEq.refl nd.start.state.memory
  let slot := liquidityTickKey key p.tickLower
  let packed := sget F.start.state.world V4.manager slot
  let input := [0, Nat.toU256 0x140, keccakBytes key.idPre, Nat.toU256 0x280, off, len, p.tickUpper,
    p.liquidityDelta, p.tickLower, Nat.toU256 0xa0, Nat.toU256 0x1c0, Nat.toU256 0x5a6bcfda]
  change _ = gross :: mask128W :: packed :: _ :: slot :: packed.and mask128W :: p.tickLower :: (liftBase key + 4) :: input at hst
  let ks := [slot, slot + 1, slot + 2]
  let flip := (((gross.and mask128W).eqCheck 0).eqCheck ((packed.and mask128W).eqCheck 0)).eqCheck 0
  let args := packed :: Bytes.toU256 [0x1b,0x7e] :: slot :: gross.and mask128W :: flip :: (liftBase key + 4) :: input
  have manager := eq_of_beq frame.runsAs
  have oldNet : (packed.arithmeticShiftRight 128).toInt = (V4.tickInfo F.start.state.world key p.tickLower.toInt).liquidityNet :=
    liquidityTick_net F.start.state.world key p.tickLower
  have writeAt {n : Frame.Run.Node} {x : U256} {W : World}
      (hs : SFunc.RunSpine cert n t_1b70_c26 none) (hc : n.start.context = F.start.context)
      (hst : n.start.state.stack = x :: args) (hm : n.start.state.memory.ByteEq nd.start.state.memory)
      (hw : n.start.state.world = W) (prior : WorldKeeps V4.manager ks F.start.state.world W) :
      SwapInputWalk F m G n none := by
    refine lowerTick_net_store (pool := key) hs hc hst hm hw (by omega) (by omega) atGross.amountFits
      (ks := ks) (List.mem_cons_self ..) ?_
    intro nx net cx mem netSum netFits word footprint upperHash pre _ _ _
    rw [manager] at word footprint
    rw [oldNet] at netSum
    exact ⟨upperHash, nx, gross, net, pre, cx, atGross.add, netSum, netFits, word, liquidityKeeps_trans prior footprint⟩
  have joinAt {n : Frame.Run.Node} {W : World}
      (hs : SFunc.RunSpine cert n t_1dff_c30 none) (hc : n.start.context = F.start.context)
      (hst : n.start.state.stack = args) (hm : n.start.state.memory.ByteEq nd.start.state.memory)
      (hw : n.start.state.world = W) (prior : WorldKeeps V4.manager ks F.start.state.world W) :
      SwapInputWalk F m G n none := by
    dsimp only [t_1dff_c30] at hs
    step_spine_all
    exact cpsStep_jump (f := t_1b70_c26) rfl hs hc hst hm hw (fun _ r c s mem w => writeAt r c s mem w prior)
  have go : SwapInputWalk F m G nd none := by
    dsimp only [t_1b61_c16] at hs
    step_spine_all
    try norm_stack hst
    apply cpsStep_branch hs hc hst hm hw
    · intro nx noInit hs hc hst hm hw
      exact writeAt hs hc hst hm hw (.refl ..)
    · intro nx init hs hc hst hm hw
      dsimp only [t_1dee_c16] at hs
      step_spine_all
      apply cpsStep_branch hs hc hst hm hw
      · intro nx above hs hc hst hm hw
        exact joinAt hs hc hst hm hw (.refl ..)
      · intro nx below hs hc hst hm hw
        dsimp only [t_1e05_c16] at hs
        step_spine_all
        refine liquidity_store (ks := ks) hs hc hst hm hw (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_
        intro nx hs hc hst hm _ first
        have hw := rfl (a := nx.start.state.world)
        step_spine_all
        refine liquidity_store (ks := ks) hs hc hst hm hw (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_
        intro nx hs hc hst hm _ second
        have hw := rfl (a := nx.start.state.world)
        step_spine_all
        rw [manager] at first second
        exact cpsStep_jump (f := t_1dff_c30) rfl hs hc hst hm hw
          (fun _ r c s mem w => joinAt r c s mem w (liquidityKeeps_trans first second))
  exact go atGross.path atGross.path.suffix (atGross.path.boundary member bound) bound

/-- A public nonzero update writes the packed lower tick with the checked gross and net liquidity. -/
theorem manager_modifyLiquidity_lower_write {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (change : (liquidityInputParams F.start.context.calldata).liquidityDelta ≠ 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧ ∃ nx gross net, LowerTickWriteAt F nx key p gross net := by
  obtain ⟨lower, _, written⟩ := manager_modifyLiquidity_nonzero_ticks frame finish sized entry member bound skip change
  exact ⟨lower, written⟩

/-- The public position body observes both tick preimages for every liquidity delta. -/
theorem manager_modifyLiquidity_tick_preimages {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧
      V4.tickPre key p.tickUpper.toInt ∈ V4.Proof.segPreN F m := by
  by_cases zero : (liquidityInputParams F.start.context.calldata).liquidityDelta = 0
  · obtain ⟨_, _, lower, upper, _⟩ := manager_modifyLiquidity_tick_lookup frame finish sized entry member bound skip
    exact ⟨lower, upper zero⟩
  · obtain ⟨lower, upper, _⟩ := manager_modifyLiquidity_nonzero_ticks frame finish sized entry member bound skip zero
    exact ⟨lower, upper⟩

end Blanc.Lift.UniswapV4.PoolManager
