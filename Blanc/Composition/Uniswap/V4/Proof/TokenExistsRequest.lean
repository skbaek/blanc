import Blanc.Composition.Uniswap.V4.Proof.LiquidityCallData
import Blanc.Composition.Uniswap.V4.Proof.AddsAsAsked

/-! # The token exists at an increase's or a decrease's liquidity call

Goal `blanc-uniswap-line-v1`, an internal lemma of the addition and removal headlines. The
deployed `onlyIfApproved` check reverts (`NOT_MINTED`) when the token's owner word is zero, and the
increase and the decrease call `modifyLiquidity` only after it passes. In a frame of the position
manager entered with a request `pay.before ++ a :: pay.after` whose payment only settles and whose
action `a` is an increase or a decrease of the token `a.word 0`, every `modifyLiquidity` spawn of
the frame lies on the spine of a node `g` of the frame where the token's loaded owner is not zero
(`request_tokenExists`); with the position manager holding code where the frame starts, the owner
is not zero in the world at the call itself (`request_tokenExistsAt`: from `g` to the call the
frame stores nothing, `request_noStore`, and makes only static calls).

The loop is walked with one obligation for every round (`TokC`), met by the settling rounds'
static bodies and by the increase's and the decrease's walks (`increaseWalkLZ`, `decreaseWalkLZ`),
whose call obligation receives the owner read at the check (`HandlerKit.guardWalkZ`).
-/

namespace Blanc.V4.Proof.TokenExistsRequest

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0 t_4a0e_c265 t_4b63_c262)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (BodySpec2 ActionSpecsAtH2 actionCode
  paramOff IncDecArgsH hookLen_lt)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)
open Blanc.Lift.UniswapV4.PositionManager.CallbackActions (callbackData callbackCount callbackParams)
open Blanc.Lift.UniswapV4.PositionManager.ShellLoop (wuActions wuCount wuParams)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SendsSafe StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk (loadedOwner)
open Blanc.V4.Proof.SlippageRequest (code_toNat word_of_prefix)
open Blanc.V4.Proof.LiquidityCallRequest (NoMod noMod_of_head noMod_d8 round_low)
open Blanc.V4.Proof.LiquidityCallData (RoundP request_noStore)

/-! ### The obligation -/

/-- **The obligation at a spawn**: a `modifyLiquidity` call lies after a node `g` of `F`, with
only static calls between, where the token `t`'s loaded owner is not zero. -/
def TokC (F : Frame.Run.Node) (t : U256) (x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    ∃ g ∈ Frame.Run.spine F.run, StaticPrefix g x ∧ loadedOwner F.start.context (nodeWorldN g) t ≠ 0

theorem tokC_of_noMod {F x : Frame.Run.Node} {t : U256} {s : Spawn} (h : NoMod x s) :
    TokC F t x s := fun sel => (h sel).elim

theorem tokC_sendsSafe {F : Frame.Run.Node} {t : U256} : SendsSafe (TokC F t) :=
  fun _ _ _ h5a _ _ => tokC_of_noMod (noMod_of_head h5a)

/-- An address whose word is not zero is not zero. -/
theorem ne_zero_of_toU256 {A : Address} (h : A.toU256 ≠ 0) : A ≠ 0 :=
  fun e => h (by rw [e]; rfl)

/-! ### The liquidity handlers at the obligation -/

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {a : PosmAction} {p : U256}

/-- The token word the handlers are handed is the action's word `0`. -/
theorem token_word (pre : a.params <+: F.start.context.calldata.drop p.toNat)
    (long : 32 ≤ a.params.length) :
    Bytes.toU256 (F.start.context.calldata.sliceD p.toNat 32 0) = a.word 0 :=
  word_of_prefix (i := 0) pre (by omega) (by omega)

/-- **The increase at the obligation**, its parameters those of `a`. -/
theorem increaseSpecT (rules : F.start.context.block.rules.stateGas = none)
    (pre : a.params <+: F.start.context.calldata.drop p.toNat) (long : 32 ≤ a.params.length) :
    BodySpec2 F S (TokC F (a.word 0)) (TokC F (a.word 0)) t_4b63_c262 6
      (IncDecArgsH F.start.context.calldata p) := by
  intro nd ek M args ret rest _ hargs fmp hs hc hst hm k
  rw [hargs] at hst
  refine Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.increaseWalkLZ rules ?_
    (fun x s sp h => tokC_of_noMod (noMod_d8 x s sp h)) fmp (hookLen_lt _ _ _) hs hc hst hm rfl k
  intro g x s _ owner loc pre' _ _ _ _ _ _ _
  refine ⟨g, loc.subset (spine_self_mem g), pre', ne_zero_of_toU256 ?_⟩
  rw [← token_word pre long]
  exact owner

/-- **The decrease at the obligation**, its parameters those of `a`. -/
theorem decreaseSpecT (rules : F.start.context.block.rules.stateGas = none)
    (pre : a.params <+: F.start.context.calldata.drop p.toNat) (long : 32 ≤ a.params.length) :
    BodySpec2 F S (TokC F (a.word 0)) (TokC F (a.word 0)) t_4a0e_c265 6
      (IncDecArgsH F.start.context.calldata p) := by
  intro nd ek M args ret rest _ hargs fmp hs hc hst hm k
  rw [hargs] at hst
  refine Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.decreaseWalkLZ rules ?_
    (fun x s sp h => tokC_of_noMod (noMod_d8 x s sp h)) fmp (hookLen_lt _ _ _) hs hc hst hm rfl k
  intro g x s _ owner loc pre' _ _ _ _ _ _ _
  refine ⟨g, loc.subset (spine_self_mem g), pre', ne_zero_of_toU256 ?_⟩
  rw [← token_word pre long]
  exact owner

end

/-! ### The rounds -/

/-- **Every round's walk at the obligation**: the settling rounds by their static bodies, the
liquidity action's round (`round_low`) by the increase's or the decrease's walk. -/
theorem tokSpecs {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} (frame : PosmFrame F)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (incdec : a.code = 0x00 ∨ a.code = 0x01) (long : 32 ≤ a.params.length) (r : Nat) :
    ActionSpecsAtH2 F S (TokC F (a.word 0)) (TokC F (a.word 0))
      (RoundP F.start.context.calldata (pay.before ++ a :: pay.after) r) :=
  have rules := frame.noStateGas
  have low : a.code.toNat ≤ 0x01 := by
    rcases incdec with c | c <;> rw [c] <;> decide
  have liq : ∀ {k : Nat} {p : U256}, k ≤ 0x05 → k < 256 →
      RoundP F.start.context.calldata (pay.before ++ a :: pay.after) r (Nat.toU256 k) p →
      a.code.toNat = k ∧ a.params <+: F.start.context.calldata.drop p.toNat :=
    fun {k p} hk k256 ⟨act, get, code, pre⟩ => by
      have c := code_toNat k256 code
      obtain ⟨-, rfl⟩ := round_low settles get (by omega)
      exact ⟨c, pre⟩
  have safe : ∀ {body : Blanc.Lift.SFunc} {n : Nat} {P : List U256 → Prop},
      Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.BodySpec F S (TokC F (a.word 0))
        body n P → BodySpec2 F S (TokC F (a.word 0)) (TokC F (a.word 0)) body n P :=
    fun h => h
  { increase := fun _ h => increaseSpecT rules (liq (k := 0x00) (by decide) (by decide) h).2 long
    decrease := fun _ h => decreaseSpecT rules (liq (k := 0x01) (by decide) (by decide) h).2 long
    mint := fun _ h => absurd (liq (k := 0x02) (by decide) (by decide) h).1 (by omega)
    burn := fun _ h => absurd (liq (k := 0x03) (by decide) (by decide) h).1 (by omega)
    increaseDeltas := fun _ h => absurd (liq (k := 0x04) (by decide) (by decide) h).1 (by omega)
    mintDeltas := fun _ h => absurd (liq (k := 0x05) (by decide) (by decide) h).1 (by omega)
    settle := fun _ _ _ => safe ((body0b rules tokC_sendsSafe).mono fun _ _ => trivial)
    settlePair := fun _ _ _ => safe ((body0d rules tokC_sendsSafe).mono fun _ _ => trivial)
    take := fun _ _ _ => safe ((body0e rules tokC_sendsSafe).mono fun _ _ => trivial)
    takePair := fun _ _ _ => safe ((body11 rules tokC_sendsSafe).mono fun _ _ => trivial)
    closeCurrency := fun _ _ _ => safe ((body12 rules tokC_sendsSafe).mono fun _ _ => trivial)
    clearOrTake := fun _ _ _ => safe ((body13 rules tokC_sendsSafe).mono fun _ _ => trivial)
    sweep := fun _ _ _ => safe ((body14 rules tokC_sendsSafe).mono fun _ _ => trivial)
    wrap := fun _ _ _ => safe ((body15 rules tokC_sendsSafe).mono fun _ _ => trivial)
    unwrap := fun _ _ _ => safe ((body16 rules tokC_sendsSafe).mono fun _ _ => trivial) }

/-! ### The frames -/

theorem withoutUnlock_tok {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (incdec : a.code = 0x00 ∨ a.code = 0x01) (long : 32 ≤ a.params.length)
    (e : F.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → TokC F (a.word 0) x s := by
  have sel : entrySelector F = 0x4afe393c := by
    unfold entrySelector
    rw [e, actionsRequest,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x4afe393c : Nat).toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .withoutUnlock by
      decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      RoundP F.start.context.calldata (pay.before ++ a :: pay.after) j.toNat
        (actionCode F.start.context.calldata (wuActions F.start.context.calldata) j)
        (paramOff F.start.context.calldata (wuParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, pre⟩ := withoutUnlock_slices _ (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem?_eq_getElem hj, code, pre⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact fun x hx => (Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrameAtI
    (S := fun _ => True) (Cs := fun _ => TokC F (a.word 0)) (tokSpecs frame settles incdec long)
    ok word four sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl x hx).2

theorem callback_tok {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (incdec : a.code = 0x00 ∨ a.code = 0x01) (long : 32 ≤ a.params.length)
    (e : F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → TokC F (a.word 0) x s := by
  have sel : entrySelector F = 0x91dd7346 := by
    unfold entrySelector
    rw [e, callbackRequest, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x91dd7346 : Nat).toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by
    decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      RoundP F.start.context.calldata (pay.before ++ a :: pay.after) j.toNat
        (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (callbackParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, pre⟩ := callback_slices _ (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem?_eq_getElem hj, code, pre⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact fun x hx => (Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrameOkAtI
    (S := fun _ => True) (Cs := fun _ => TokC F (a.word 0)) (tokSpecs frame settles incdec long)
    ok word four sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl x hx).2

/-! ### The request -/

/-- **The obligation at every spawn of a request's frame**, both shells. -/
theorem request_tokC {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (incdec : a.code = 0x00 ∨ a.code = 0x01) (long : 32 ≤ a.params.length)
    (data : F.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → TokC F (a.word 0) x s := by
  rcases data with e | e
  · cases entry with
    | unlocking deadline =>
      have selE : entrySelector F = selModifyLiquidities := by
        unfold entrySelector
        rw [e, actionsRequest, List.append_assoc, List.append_assoc,
          calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
        decide +kernel
      intro x hx s sp
      exact tokC_of_noMod (noMod_of_head (by rw [modify_spawn_head selE frame sized x hx s sp]; decide))
    | withoutUnlock => exact withoutUnlock_tok frame sized settles incdec long e short
  · exact callback_tok frame sized settles incdec long e short

/-- **The token exists at an increase's or a decrease's liquidity call.** In a frame of the
position manager entered with a request `pay.before ++ a :: pay.after` (`modifyLiquidities`,
`modifyLiquiditiesWithoutUnlock` or `unlockCallback`) whose payment only settles and whose action
`a` is an increase or a decrease (code `0x00` or `0x01`) with at least one parameter word, every
`modifyLiquidity` spawn at node `x` of the frame lies on the spine of a node `g` of the frame where
the loaded owner of the token `a.word 0` is not zero (the `onlyIfApproved` check's `NOT_MINTED`
test). `short` bounds the frame's own call data. -/
theorem request_tokenExists {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (incdec : a.code = 0x00 ∨ a.code = 0x01) (long : 32 ≤ a.params.length)
    (data : F.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      ∃ g ∈ Frame.Run.spine F.run, x ∈ Frame.Run.spine g.run ∧
        loadedOwner F.start.context (nodeWorldN g) (a.word 0) ≠ 0 := by
  intro x hx s sp sel
  obtain ⟨g, hg, pre, owner⟩ := request_tokC frame sized entry settles incdec long data short x hx s sp sel
  exact ⟨g, hg, pre.mem, owner⟩

/-- **The token exists in the world at an increase's or a decrease's liquidity call**: as
`request_tokenExists`, with the position manager holding code where the frame starts, the loaded
owner of `a.word 0` in the world at the call's node `x` is not zero (from the check to the call
the frame stores nothing, `request_noStore`, and makes only static calls). -/
theorem request_tokenExistsAt {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (incdec : a.code = 0x00 ∨ a.code = 0x01) (long : 32 ≤ a.params.length)
    (data : F.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      loadedOwner F.start.context (nodeWorldN x) (a.word 0) ≠ 0 := by
  intro x hx s sp sel
  obtain ⟨g, hg, ⟨P, eq, static⟩, owner⟩ :=
    request_tokC frame sized entry settles incdec long data short x hx s sp sel
  have low : a.code.toNat ≤ 0x01 := by
    rcases incdec with c | c <;> rw [c] <;> decide
  have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have noStore : ∀ z ∈ Frame.Run.spine F.run, ¬ IsSStoreNode z := by
    rcases data with e | e
    · cases entry with
      | unlocking deadline =>
        have selE : entrySelector F = selModifyLiquidities := by
          unfold entrySelector
          rw [e, actionsRequest, List.append_assoc, List.append_assoc,
            calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
          decide +kernel
        exact absurd sel (noMod_of_head (x := x) (by rw [modify_spawn_head selE frame sized x hx s sp]; decide))
      | withoutUnlock => exact request_noStore frame sized settles low (Or.inl e) short
    · exact request_noStore frame sized settles low (Or.inr e) short
  have inF : ∀ z ∈ P, z ∈ Frame.Run.spine F.run := fun z hz =>
    (spine_suffix_of_mem hg).subset (eq ▸ List.mem_append_left _ hz)
  have same := storage_of_static_stretch P g x eq (fun z hz => noStore z (inF z hz)) static
    (spine_coded coded g hg) (keccakTwoWords (a.word 0) 2)
  unfold loadedOwner nodeWorldN at owner ⊢
  rw [recip] at owner ⊢
  rw [same]
  exact owner

/-- An increase's first parameter word is its token. -/
theorem increase_word0 (c : UInt8) (t : U256) (ask : AddAsk) :
    PosmAction.word ⟨c, increaseParams t ask⟩ 0 = t :=
  U256.toNat_inj _ _ (action_word_of (pre := [])
    (rest := wordOf ask.liquidity.val ++ wordOf ask.max0.val ++ wordOf ask.max1.val ++ wordOf 160 ++
      Lp.abiBytes ask.hookData)
    (by simp only [increaseParams, List.append_assoc, List.nil_append, wordOf, toU256_toNat]) rfl (U256.toNat_lt t))

/-- A decrease's first parameter word is its token. -/
theorem decrease_word0 (c : UInt8) (t : U256) (ask : RemoveAsk) :
    PosmAction.word ⟨c, decreaseParamsFor t ask⟩ 0 = t :=
  U256.toNat_inj _ _ (action_word_of (pre := [])
    (rest := wordOf ask.liquidity.val ++ wordOf ask.min0.val ++ wordOf ask.min1.val ++ wordOf 160 ++
      Lp.abiBytes ask.hookData)
    (by simp only [decreaseParamsFor, List.append_assoc, List.nil_append, wordOf, toU256_toNat]) rfl (U256.toNat_lt t))

/-- **`TokenExistsAtGuard`, from the liquidity round's walk**: a finished frame of such a request
makes its `modifyLiquidity` call (`LiquidityRoundCalls`), and that call lies after a node of the
frame where the token's owner is not zero (`request_tokenExists`; the frame runs as the position
manager, so its loaded owner is `Lp.owner`). -/
theorem tokenExistsAtGuard (rounds : LiquidityRoundCalls) : TokenExistsAtGuard := by
  intro F pay t a shape frame sized _ settles data short fin
  have facts : (a.code = 0x00 ∨ a.code = 0x01) ∧ 32 ≤ a.params.length ∧ a.word 0 = t := by
    rcases shape with ⟨ask, rfl⟩ | ⟨ask, rfl⟩
    · refine ⟨Or.inl rfl, ?_, increase_word0 _ t ask⟩
      simp only [increaseParams, List.length_append, wordOf, U256.length_toBytes]
      omega
    · refine ⟨Or.inr rfl, ?_, decrease_word0 _ t ask⟩
      simp only [decreaseParamsFor, List.length_append, wordOf, U256.length_toBytes]
      omega
  obtain ⟨incdec, long, word0⟩ := facts
  have low : a.code.toNat ≤ 0x02 := by
    rcases incdec with c | c <;> rw [c] <;> decide
  obtain ⟨x, hx, s, sp, -, sel, -⟩ := rounds F pay a frame sized settles low data short fin
  obtain ⟨g, hg, -, owner⟩ :=
    request_tokenExists frame sized .withoutUnlock settles incdec long data short x hx s sp sel
  have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  refine ⟨g, hg, ?_⟩
  rw [Lp.owner_eq, Posm.word, ← recip, ← word0]
  exact owner

end Blanc.V4.Proof.TokenExistsRequest
