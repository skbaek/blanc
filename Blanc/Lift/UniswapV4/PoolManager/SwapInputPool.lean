import Blanc.Lift.UniswapV4.PoolManager.SwapInputParams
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

end Blanc.Lift.UniswapV4.PoolManager
