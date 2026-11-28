import Blanc.Lift.UniswapV4.PoolManager.DispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage

/-! # The deployed swap entry and its ABI-decoded pool key -/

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
  have length := (manager_frame_dispatch frame finish sized).1
  have word := calldataWord_shr_of_selector (sel.trans selSwap_eq) (by decide)
  rcases F with ⟨r, out, t⟩
  rcases out with fault | ⟨bytes, state⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finish
  obtain ⟨tree, found, run⟩ := lift_sound_spine cert_check (cert_law _) (frame.code.trans code_eq_managerCode.symm)
    frame.entered.pc (show Stops (.finished bytes state) from trivial) t
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at found
  cases Option.some.inj found
  have mem : r.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
  refine manager_dispatch_spineWorld (R := SwapInputWalk _ m G) (sel := Nat.toU256 0xf3cd914c) (fuel := 31)
    (idx := 236) ⟨length, sized.1⟩ word (by decide) (by decide +kernel) rfl run rfl frame.entered.stack mem rfl ?_
    (.refl _) List.suffix_rfl ahead bound
  intro nx hs hc hst hm hw
  exact swapEntry_decodeKey hs hc hst hm hw (by rw [c0InitMem, Memory.wordAt_write_self]; decide) k

end Blanc.Lift.UniswapV4.PoolManager
