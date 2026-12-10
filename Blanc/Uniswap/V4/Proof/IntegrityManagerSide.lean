import Blanc.Chain.DidCallSites
import Blanc.Lift.UniswapV4.PoolManager.CallbackSite
import Blanc.Uniswap.V4.Proof.IntegrityInterface
import Blanc.Uniswap.V4.Proof.FeeAccrualCallBooks
import Blanc.Uniswap.V4.Proof.SegmentDispatch
import Blanc.Uniswap.V4.Proof.F2Integrity

/-!
# The manager's side of the integrity carry (goal `blanc-uniswap-line-v1`, D14 unit C3)

C3a: the manager calls `unlockCallback` only on the sender of the `unlock` it serves, in every
block after the manager is fresh (`managerCallbackStatement`). Per call frame it is
`frame_callsBackToUnlocker`: the walk's per-spawn fact (`managerFrame_callback_spawn`) lifted to
every call a frame's code did by the CALL-caller lemma (`did_call_site`).

C3b: F2 (`positionStoresOwned`) read at the position a token names (`positionStore_byPosm`): a
store of a finished, sized manager frame to a word of the record of `Lp.position read t` is made
by a `modifyLiquidity` frame whose caller is the position manager and whose salt (call-data word
8, at byte 260) is `t`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
  Blanc.Lift.UniswapV4.PoolManager

private theorem entryFacts_memPotential {F : Frame.Run.Node} (facts : FrameEntryFacts F) :
    ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63 := by
  intro z hz
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp hz
  have inOffsets : i < (spinePos F.run).length := by
    rw [spinePos_length]; exact (List.getElem?_eq_some_iff.mp atIndex).1
  have atEvent := (spine_events F.run [] true true [] 0 i z _ atIndex
    (List.getElem?_eq_getElem inOffsets)).1
  have visit : spineVisit z [] true true [] i ∈ Frame.Run.visits F.run :=
    List.mem_filterMap.mpr ⟨.visit (spineVisit z [] true true [] i), List.mem_of_getElem? atEvent, rfl⟩
  exact (Frame.Run.visits_memoryPotential_le F.run facts.noStateGas visit).trans_lt
    (Blanc.Chain.entered_memoryPotential_lt facts.entered)

/-- `unlock(bytes)`'s selector word, as a number, is the selector `unlock` is sent with. -/
theorem unlockSelectorW_toNat : unlockSelectorW.toNat = selUnlockSent := by
  decide +kernel

/-- **C3a in a frame.** In what a frame with the entry facts did, a call the manager's code makes
with `unlockCallback`'s selector is made by a manager frame entered with `unlock`, to that frame's
sender. -/
theorem frame_callsBackToUnlocker {F : Frame.Run.Node} (facts : FrameEntryFacts F) :
    ManagerCallsBackToUnlocker (did F.run) := by
  intro made inside after hm ctx hc hrec _ hsel
  obtain ⟨G, w, sp, hG, hw, hsp, hcaller, hmsg⟩ :=
    did_call_site (P := FrameEntryFacts)
      (fun run hP hw hs hen => hP.childAt hw run hs hen) F facts made inside after hm
  rw [hcaller, Option.some.injEq] at hc
  subst hc
  have wctx : w.start.context = G.start.context := spine_context G.run w hw
  have grec : G.start.context.recipient = manager := by rw [← wctx]; exact hrec
  rw [hmsg] at hsel ⊢
  obtain ⟨hword, hto⟩ := managerFrame_callback_spawn (hG.executes grec) hG.entered.pc
    hG.entered.stack hG.noStateGas (entryFacts_memPotential hG) hw hsp hsel
  rw [wctx]
  refine ⟨?_, hto⟩
  rw [← managerSelectorWord_toNat, hword, unlockSelectorW_toNat]

/-- **C3a, proved.** -/
theorem managerCallbackStatement : ManagerCallbackStatement := by
  intro hist freshAt _ _ forks inPlace blk hblk
  have fresh : FreshAtBlockEnd hist freshAt := inPlace.1.1
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hblk
  rw [List.length_drop] at hi
  rw [List.getElem_drop] at hget
  subst hget
  have hn : freshAt + 1 + i < hist.runs.length := by omega
  intro made inside after hm
  obtain ⟨root, hroot, hin⟩ := mem_everywhere_blockDid.mp hm
  simp only [executionDid, everywhere, List.append_nil] at hin
  rcases List.mem_cons.mp hin with h | hin
  · cases h
    intro ctx hc
    cases hc
  · by_cases hsucc : succeeded root.settled = true
    · rw [ite_eq_left hsucc] at hin
      have hcode := (managerCodeFromFresh forks fresh _ hn (by omega)).2 (by omega) root hroot
      have hfacts := FrameEntryFacts.ofRoot (List.getElem_mem hn) hroot hcode
      exact frame_callsBackToUnlocker hfacts made inside after hin
    · rw [ite_eq_right hsucc, everywhere] at hin
      cases hin

open Blanc.Lift (IsSStoreNode SStoreKey) in
/-- **C3b at a frame.** A store of a finished, sized manager frame's own steps to word `j < 3` of
the record of the position token `t` names at `read` is made by a `modifyLiquidity` frame called
by the position manager, whose salt (call-data word 8) is `t`; given that the words the frame
hashed, the position it names and the token's position are apart. -/
theorem positionStore_byPosm {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F) {read : World} {t : U256}
    {j : Nat} {w : Frame.Run.Node} (hw : w ∈ Frame.Run.spine F.run) (hs : IsSStoreNode w)
    (hj : j < 3) (hk : (SStoreKey w).toNat = hashSlot (positionPre (Lp.position read t)) j)
    (apart : PreApart (frameHashes F ++ namedPre F ++ (Lp.position read t).readPre)) :
    F.start.context.caller = Posm.addr ∧
      calldataSelector F.start.context.calldata = selModifyLiquidity ∧
      (liquidityInputParams F.start.context.calldata).salt = t := by
  obtain ⟨sel, pos⟩ := positionStoresOwned F frame finished sized _ j w hw hs hj hk apart
  exact ⟨congrArg Pos.owner pos, sel, congrArg Pos.salt pos⟩

end Blanc.V4.Proof
