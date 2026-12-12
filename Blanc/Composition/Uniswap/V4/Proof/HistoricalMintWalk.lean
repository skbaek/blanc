import Blanc.Composition.Uniswap.V4.Proof.HistoricalMintState
import Blanc.Composition.Uniswap.V4.Proof.IntegrityHandlerRules

/-! # W-M: the watched position's mint facts in any position-manager action loop -/

namespace Blanc.V4.Proof.HistoricalMint

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager
  (cert t_478a_c268 t_4917_c319 t_4543_c270)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurn (GuardAt)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry
  (ActionSpecs HandlerSpec spine_length_lt_of_parentNext)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SAhead StaticPrefix SendsSafe)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintStoreNodes mintFrontAtOfStores)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas (mintDeltasWalkWithMint)
open Blanc.Lift.UniswapV4.PositionManager.ShellLoop (allSpecs)
open Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec (increaseSpec decreaseSpec deltasSpec)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntryBurn (burnSpec)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall (mintCallP)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (FmpOk)
open Blanc.Lift.UniswapV4.PositionManager.TailKit
open Blanc.V4.Proof.MintPostWrites (ReadMintWrites)

/-- A watched liquidity call is either guarded for its salt or comes from an actual mint of it. -/
private def MintC (F : Frame.Run.Node) (P : Pos) (x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata = selModifyLiquidity → NamesPosition s P →
    CheckedBefore F x (LockerPasses F P.salt) ∨ AtCall F x P

private theorem mintC_of_head {F x : Frame.Run.Node} {P : Pos} {s : Spawn}
    (head : s.child.message.context.calldata.headD 0 ≠ 0x5a) : MintC F P x s :=
  fun sel _ => (LiquidityCallRequest.noMod_of_head (x := x) head sel).elim

private theorem mintC_safe {F : Frame.Run.Node} {P : Pos} : SendsSafe (MintC F P) :=
  fun _ _ _ h _ _ => mintC_of_head h

/-- Interpret the mint call for any obligation that follows from its written record. -/
theorem mintRecordSpec {F : Frame.Run.Node} {C : Frame.Run.Node → Spawn → Prop}
    (frame : PosmFrame F)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (apart : PosmPreApart (ownHashes F)) (finished : Frame.rawFinished F.exit = true)
    (onCall : ∀ x s, x ∈ Frame.Run.spine F.run → nodeSpawn x = some s →
      (∀ P : Pos, P.owner = Posm.addr → NamesPosition s P → MintCallFacts F x P) → C x s) :
    HandlerSpec F (fun _ => True) C t_478a_c268 9 := by
  intro nd ek M args ret rest len bound fmp hs hc hst hm k
  match args, len, bound, hst with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _, bound, hst =>
    refine mintFrontAtOfStores (fun _ _ => trivial) hs hc hst hm rfl fmp ?_
    intro z g T L I M' V check seen2 hs hc hst hm hw fmp low _ _ _ _
      ⟨y, y', slot, _, yWorld⟩ nonzero writes key clean stores
    refine SAhead.rebaseFrom fun locG preGZ => ?_
    let AfterStore (w : Frame.Run.Node) := ∃ mid, ek = some mid ∧ w ∈ Frame.Run.spine mid.run
    have noStore : Ahead F AfterStore (fun _ _ => True) z ek := by
      apply SAhead.fix
      refine mintCallP frame.noStateGas (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
        bound low fmp hs hc hst hm hw ?_
      intro mid _ same _ _ _ _ _ w mem
      exact ⟨fun _ => ⟨mid, same, mem⟩, fun _ _ => trivial⟩
    refine mintCallP frame.noStateGas ?_ bound low fmp hs hc hst hm hw k
    intro x s locZ preZX spawn sel lo hi _ salt _ _ data _ tail
    refine onCall x s (locZ.subset preZX.mem) spawn ?_
    intro P posm names
    have watched : T = P.salt := U256.toNat_inj _ _ (salt.symm.trans names.2.2.2.2)
    subst watched
    have later : ∀ mid, ek = some mid → x ∉ Frame.Run.spine mid.run := by
      intro mid same mem
      have locX := preZX.suffix.trans locZ
      cases step : x.parentNext with
      | none =>
        obtain ⟨op, hop⟩ := nodeSpawn_getOp spawn
        exact Ends.last (e := none) (Q := False) step
          (not_finish_of_op hop (fun _ h => by cases h)) locX finished
      | some nx =>
        have finNx : Frame.rawFinished nx.exit = true := by
          rw [(parentNext_context step).2, CallView.spine_exit_eq (locX.subset (spine_self_mem x))]
          exact finished
        have walk := tail (fun _ _ => True) (Ends nx (mid ∈ Frame.Run.spine nx.run))
          (fun _ _ _ _ => trivial)
          (fun mid' _ same' _ _ _ _ loc _ => by
            cases Option.some.inj (same.symm.trans same')
            exact loc.subset (spine_self_mem _)) nx step
        have inNx := walk List.suffix_rfl finNx
        have le := (spine_suffix_of_mem (spine_mem_spine_trans inNx mem)).length_le
        exact (Nat.not_le_of_gt (spine_length_lt_of_parentNext step)) le
    have same : ∀ k, Posm.word (nodeWorldN x) k = Posm.word (nodeWorldN z) k := by
      obtain ⟨front, eq, static⟩ := preZX
      have ns : ∀ w ∈ front, ¬ IsSStoreNode w := by
        intro w hw store
        obtain ⟨mid, ret, beyond⟩ := (noStore locZ w (eq ▸ List.mem_append_left _ hw)).1 store
        obtain ⟨j, lt, atJ⟩ := List.getElem_of_mem hw
        have index : (Frame.Run.spine z.run)[j]? = some w := by
          rw [← eq, List.getElem?_append_left lt, List.getElem?_eq_getElem lt, atJ]
        have tailMem : x ∈ Frame.Run.spine w.run := by
          rw [spine_drop z.run j w index, ← eq, List.drop_append_of_le_length (Nat.le_of_lt lt)]
          exact List.mem_append_right _ (spine_self_mem _)
        exact later mid ret (spine_mem_spine_trans beyond tailMem)
      exact storage_of_static_stretch front z x eq ns static
        (spine_coded coded z (locZ.subset (spine_self_mem _)))
    have reads : ReadMintWrites F a0 a6 P.salt I (nodeWorldN y) (nodeWorldN x) := by
      apply Blanc.V4.Proof.ReadMintWrites.at_call (V := nodeWorldN z) _ same
      apply MintPostWrites.readMintWrites frame apart seen2
      simpa only [nodeWorldN, yWorld, hw] using writes
    have ordered : MintStoreNodes g x P.salt a6 I := by
      obtain ⟨o, o', r, r', preO, oStore, oKey, oVal, oNext, preR, rStore, rKey, rVal, rNext, preZ⟩ :=
        stores
      exact ⟨o, o', r, r', preO, oStore, oKey, oVal, oNext, preR, rStore, rKey, rVal, rNext, preZ.trans preZX⟩
    exact mintCallFacts frame posm names check slot locG (preGZ.trans preZX)
      ordered nonzero reads key clean lo hi data

theorem mintDeltasRecordSpec {F : Frame.Run.Node} {C : Frame.Run.Node → Spawn → Prop}
    (rules : F.start.context.block.rules.stateGas = none)
    (safe : SendsSafe C) (body : HandlerSpec F (fun _ => True) C t_478a_c268 9) :
    HandlerSpec F (fun _ => True) C t_4543_c270 8 := by
  intro nd ek M args ret rest len bound fmp hs hc hst hm k
  match args, len, bound, hst with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _, bound, hst =>
    exact mintDeltasWalkWithMint rules safe body fmp bound hs hc hst hm rfl k

private theorem specs {F : Frame.Run.Node} {P : Pos} (frame : PosmFrame F)
    (posm : P.owner = Posm.addr)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (apart : PosmPreApart (ownHashes F)) (finished : Frame.rawFinished F.exit = true)
    (filed : FiledKeyAtMint F P) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F) :
    ActionSpecs F (fun _ => True) (MintC F P) (fun _ => True) := by
  have rules := frame.noStateGas
  have guarded : ∀ (t : U256) g x s, GuardAt F g t → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = t.toNat → MintC F P x s := by
    intro t g x s guard loc pre _ _ salt _ names
    have eq : t = P.salt := U256.toNat_inj _ _ (salt.symm.trans names.2.2.2.2)
    subst t
    exact Or.inl (burn_checked frame lockerIsAtHandlerReads entry static sized guard loc pre)
  have d8 : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      MintC F P x s := fun _ _ _ head => mintC_of_head (by rw [head]; decide)
  have b1 : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      MintC F P x s := fun _ _ _ head => mintC_of_head (by rw [head]; decide)
  have mint := mintRecordSpec (C := MintC F P) frame coded apart finished
    (fun _ _ _ _ facts _ names => Or.inr ((facts P posm names).exactAt (.inl filed)))
  exact allSpecs
    (increaseSpec rules guarded d8)
    (decreaseSpec rules guarded d8) mint
    (burnSpec rules (fun _ _ => trivial) (fun _ _ => trivial) mintC_safe guarded b1)
    (deltasSpec rules mintC_safe guarded d8) (mintDeltasRecordSpec rules mintC_safe mint)
    ⟨body0b rules mintC_safe, body0d rules mintC_safe,
      body0e rules mintC_safe, body11 rules mintC_safe,
      body12 rules mintC_safe, body13 rules mintC_safe,
      body14 rules mintC_safe, body15 rules mintC_safe,
      body16 rules mintC_safe⟩

/-- In either deployed action loop, any manager liquidity call naming the watched position has
the locker's guard or the mint's ordered nonzero-owner and position-record stores. The mint's
record at the call names the watched position under the watched filing condition. -/
theorem request_historicalMint {F : Frame.Run.Node} {P : Pos}
    (entry : entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (sized : FrameSized F) (static : AllStaticProtectedKept F)
    (posm : P.owner = Posm.addr) (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (apart : PosmPreApart (ownHashes F)) (finished : Frame.rawFinished F.exit = true)
    (filed : FiledKeyAtMint F P) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity → NamesPosition s P →
      CheckedBefore F x (LockerPasses F P.salt) ∨ AtCall F x P := by
  have handler : entrySelector F ∈ rowB2ef := by
    rcases entry with eq | eq <;> rw [eq] <;> simp only [rowB2ef, List.mem_cons, true_or, or_true]
  have walk := requestWalk (specs frame posm coded apart finished filed handler static sized) entry frame sized
  exact fun x mem s spawn => (walk x mem).2 s spawn

end Blanc.V4.Proof.HistoricalMint
