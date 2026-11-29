import Blanc.Chain.SegmentBridgeEnd
import Blanc.Lift.UniswapV4.PoolManager.DispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage

/-! # Public swap and liquidity entries and their ABI-decoded pool keys -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

abbrev SwapInputWalk (F m : Frame.Run.Node) (G : Prop) :=
  WithQuietPrefix F (BeforeBoundary F m G)

def swapDecoderEntries : List Nat := [133, 134, 135, 136, 151, 153]

def swapDecoderEntry (i : Nat) : Bool := swapDecoderEntries.contains i

def swapDecoderMask := maskOfList cert.prog.length swapDecoderEntries

theorem swapDecoder_closed : ∀ j t, swapDecoderEntry j = true → cert.prog[j]? = some t →
    t.internalOnly swapDecoderEntry = true :=
  SFunc.returnTree_closed (messages := false) (by decide +kernel)

theorem swapDecoder_world : entriesNoWorldWrite cert.prog swapDecoderMask = true := by decide +kernel

/-- A rejecting ABI branch cannot contain the chosen external call or frame finish. -/
theorem swapInput_reject {F m n : Frame.Run.Node} {f : SFunc} {G : Prop}
    (hs : SFunc.RunSpine cert n f none) (quiet : f.internalOnly swapDecoderEntry = true) :
    SwapInputWalk F m G n none := by
  intro _ _ ahead bound
  obtain ⟨_, impossible, _⟩ := hs.return_before_boundary swapDecoder_closed quiet ahead bound
  cases impossible

/-- Words and canonical encoding produced by the deployment's pool key decoder. -/
structure SwapInputKey (cd : Bytes) (M : Memory) : Prop where
  encoded : (M.read 0xa0 160).1 = (V4.calldataKey cd 0).idPre
  currency0 : M.wordAt 0xa0 = calldataWord cd 4
  currency1 : M.wordAt 0xc0 = calldataWord cd 36
  fee : M.wordAt 0xe0 = calldataWord cd 68
  spacing : M.wordAt 0x100 = calldataWord cd 100
  hooks : M.wordAt 0x120 = calldataWord cd 132
  cleanSpacing : U256.signextend 2 (calldataWord cd 100) = calldataWord cd 100

/-- Decode the five pool-key words before the swap's public parameter record is allocated. -/
theorem swapEntry_decodeKey {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {sel : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_04ff_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sel :: rest) (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = Nat.toU256 0xa0)
    (k : ∀ nx, SFunc.RunSpine cert nx t_0538_c236 none → nx.start.context = ctx →
      nx.start.state.stack = Nat.toU256 0xa0 :: sel :: rest →
      SwapInputKey ctx.calldata nx.start.state.memory → nx.start.state.memory.wordAt 64 = Nat.toU256 0x140 →
      nx.start.state.world = W → SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  dsimp only [t_04ff_c236] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_0505_c236] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_0530_c236] at hs
  repeat step_spine_input
  refine WithQuietPrefix.readCall (g := t_2e81_c133) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c133_spec (P := fun _ => True) run cx st mem (by rw [free]; decide)).2 _ rfl) ?_
  intro mid run cx result world
  obtain ⟨st, mem, _, _, w0, w1, w2, w3, w4⟩ := result
  rw [free] at st mem
  obtain ⟨k0, k1, k2, k3, k4, fmp⟩ := c133_words mem
  refine k mid run cx st ⟨?_, k0, k1, k2, k3, k4, w3⟩ fmp world
  rw [Memory.read_five_words_eq _ 0xa0 k0 k1 k2 k3 k4]
  exact idPre_of_words w0 w1 w2 w3 w4

/-- A finished public swap reaches the key decoder with the frame-entry world and a
prefix containing no intervening call or finish. -/
theorem manager_swap_decodeKey {F m : Frame.Run.Node} {G : Prop}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true)
    (sized : V4.Proof.FrameSized F) (sel : calldataSelector F.start.context.calldata = V4.selSwap)
    (ahead : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (k : ∀ nx, SFunc.RunSpine cert nx t_0538_c236 none → nx.start.context = F.start.context →
      nx.start.state.stack = [Nat.toU256 0xa0, Nat.toU256 0xf3cd914c] →
      SwapInputKey F.start.context.calldata nx.start.state.memory → nx.start.state.memory.wordAt 64 = Nat.toU256 0x140 →
      nx.start.state.world = F.start.state.world → SwapInputWalk F m G nx none) : G := by
  have word := calldataWord_shr_of_selector (sel.trans selSwap_eq) (by decide)
  refine manager_frame_selectSpine (R := SwapInputWalk F m G) (sel := Nat.toU256 0xf3cd914c) (fuel := 31)
    (idx := 236) frame finish sized word (by decide) (by decide +kernel) rfl ?_ (.refl _) List.suffix_rfl ahead bound
  intro nx hs hc hst hm hw
  exact swapEntry_decodeKey hs hc hst hm hw (by rw [c0InitMem, Memory.wordAt_write_self]; decide) k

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

end Blanc.Lift.UniswapV4.PoolManager
