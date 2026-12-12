import Blanc.Composition.Uniswap.V4.Proof.ConductInterface
import Blanc.Composition.Uniswap.V4.Proof.RequestSlices
import Blanc.Composition.Uniswap.V4.Proof.IntegrityModifyCalls
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerSpecsAt

/-! # W2: a request none of whose actions is about `t` leaves `t` alone

Goal `blanc-uniswap-line-v1`, section 8. Proves `PosmRequestsName` (`Proof/ConductInterface.lean`).

* Entered with `modifyLiquidities`, the frame stores nothing (`ModifyStoreFree.modify_noSStore`) and
  sends the manager no `modifyLiquidity` (`modifyCallsApart`).
* Entered with `modifyLiquiditiesWithoutUnlock` or `unlockCallback` on the plain encoding of
  `acts`, the action loop hands the `j`-th round the code and the parameters of `acts[j]`
  (`withoutUnlock_slices`, `callback_slices`). An action that is not about `t` and runs one of
  the four handlers that act on a named position (increase, decrease, burn, increase from deltas)
  has a first parameter word other than `t` (`word_ne_of_not_about`). So the walks run at the
  obligations `TokStore` (a store to a token word of `t` follows a check that `t` has no owner)
  and `TokCall` (so does a `modifyLiquidity` with salt `t`), with the handlers' token premises
  (`HandlerSpecsAt`) discharged by that word: a burn of another token stores none of `t`'s words
  (`tokenStore_align`), a handler's liquidity call for another token has another salt, and the
  mintings check that the token they make has no owner (`mintStore_clauses`, `mint_checked`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (ActionSpecsAt actionCode paramOff IncDecArgs
  BurnArgs MintArgs MintDeltasArgs)
open Blanc.Lift.UniswapV4.PositionManager.CallbackActions (callbackData callbackCount callbackParams)
open Blanc.Lift.UniswapV4.PositionManager.ShellLoop (wuActions wuCount wuParams)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SendsSafe StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (hashed)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurn (BurnStoreOf)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify (BurnSubStoreOf)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt (LiqAt)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)

/-! ### The obligations for `t` -/

/-- **A store meets the obligation for `t`**: if it is to a token word of `t`, a check that `t` has
no owner comes before it. -/
def TokStore (F : Frame.Run.Node) (t : U256) (x : Frame.Run.Node) : Prop :=
  StoresTokenWord F x t → CheckedBefore F x (Unminted t)

/-- **A spawn meets the obligation for `t`**: if it carries `modifyLiquidity` with salt `t`, a check
that `t` has no owner comes before it. -/
def TokCall (F : Frame.Run.Node) (t : U256) (x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    calldataWord s.child.message.context.calldata 8 = t.toNat → CheckedBefore F x (Unminted t)

/-- **What the loop must know of an action for `t`**: an action that runs one of the handlers
acting on a named position (increase `0x00`, decrease `0x01`, burn `0x03`, increase from deltas
`0x04`) has a first parameter word other than `t`. -/
def TokOk (cd : Bytes) (t : U256) (c p : U256) : Prop :=
  (c = 0x00 ∨ c = 0x01 ∨ c = 0x03 ∨ c = 0x04) → Bytes.toU256 (cd.sliceD p.toNat 32 0) ≠ t

/-- Data whose first byte is not `0x5a` does not carry `modifyLiquidity`. -/
theorem tokCall_of_head {F x : Frame.Run.Node} {t : U256} {s : Spawn}
    (h : s.child.message.context.calldata.headD 0 ≠ 0x5a) : TokCall F t x s := by
  intro sel
  have modify : selModifyLiquidity = (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda]).toNat := by decide +kernel
  rw [modify] at sel
  exact (calldataSelector_ne_of_head rfl h sel).elim

/-- The walks' static reads meet the obligation. -/
theorem tokCall_sendsSafe {F : Frame.Run.Node} {t : U256} : SendsSafe (TokCall F t) :=
  fun _ _ _ h5a _ _ => tokCall_of_head h5a

/-- The liquidity obligation at a token other than `t` is met. -/
theorem liqAt_of_ne {F : Frame.Run.Node} {t x0 : U256} (ne : x0 ≠ t) : LiqAt F (TokCall F t) x0 :=
  fun _ _ _ _ _ _ _ _ word _ word' => (ne (U256.toNat_inj _ _ (word.symm.trans word'))).elim

/-- **A store keyed by a pair the frame hashed, to a token word of `t`**: the pair's word is `t`
and its base one of the four token bases. -/
theorem storesTokenWord_align {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {tok b : U256}
    (seen : tok.toBytes ++ b.toBytes ∈ hashed F) (key : SStoreKey w = keccakTwoWords tok b)
    (store : StoresTokenWord F w t) :
    tok = t ∧ (b = (2 : Nat).toU256 ∨ b = (4 : Nat).toU256 ∨ b = (7 : Nat).toU256 ∨
      b = (9 : Nat).toU256) := by
  obtain ⟨wOwner, wApproved, wSub, wInfo, -⟩ := (mem_watched : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    Posm.poolKeyPre ref t ∈ watchedPre ref t a)
  rcases store with s | s | s | s
  · obtain ⟨e, hb⟩ := tokenStore_align apart seen key wOwner s
    exact ⟨e, Or.inl hb⟩
  · obtain ⟨e, hb⟩ := tokenStore_align apart seen key wApproved s
    exact ⟨e, Or.inr (Or.inl hb)⟩
  · obtain ⟨e, hb⟩ := tokenStore_align apart seen key wSub s
    exact ⟨e, Or.inr (Or.inr (Or.inl hb))⟩
  · obtain ⟨e, hb⟩ := tokenStore_align apart seen key wInfo s
    exact ⟨e, Or.inr (Or.inr (Or.inr hb))⟩

/-- **A burn of another token stores none of `t`'s token words.** -/
theorem tokStore_of_burn {F x : Frame.Run.Node} {ref : World} {t x0 : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) (ne : x0 ≠ t)
    (st : BurnStoreOf F x0 x) : TokStore F t x := by
  intro store
  rcases st with ⟨k, seen, key⟩ | ⟨g, guard, loc, pre, ⟨seen, key, val⟩ | ⟨b, hb, seen, key, val⟩⟩
  · obtain ⟨-, hb⟩ := storesTokenWord_align apart seen key store
    exact absurd hb (by decide)
  · exact absurd (storesTokenWord_align apart seen key store).1 ne
  · exact absurd (storesTokenWord_align apart seen key store).1 ne

/-- **A burn's subscriber store for another token** is to none of `t`'s token words. -/
theorem tokStore_of_burnSub {F x : Frame.Run.Node} {ref : World} {t x0 : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) (ne : x0 ≠ t)
    (st : BurnSubStoreOf F x0 x) : TokStore F t x := by
  intro store
  obtain ⟨g, guard, loc, inG, seen, key, -⟩ := st
  exact absurd (storesTokenWord_align apart seen key store).1 ne

/-- **A minting's store meets the obligation**: a store of the minting to a token word of `t` is
its owner or record word, after the check that `t` has no owner (`mintStore_clauses`). -/
theorem tokStore_of_mint {F x : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (frame : PosmFrame F) (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (st : MintStore F x) : TokStore F t x := by
  have cl := mintStore_clauses frame apart st
  intro store
  rcases store with s | s | s | s
  · exact cl.owner s
  · exact (cl.approved s).elim
  · exact (cl.subscriber s).elim
  · exact (cl.info s).1

/-- **A minting's liquidity call meets the obligation.** -/
theorem tokCall_of_mint {F : Frame.Run.Node} {t : U256} (frame : PosmFrame F) :
    ∀ g (T : U256) x s, Blanc.Lift.UniswapV4.PositionManager.HandlerMint.MintAt F g T →
      T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = T.toNat → TokCall F t x s := by
  intro g T x s mint _ loc pre _ _ salt _ salt'
  have same : t = T := U256.toNat_inj _ _ (salt'.symm.trans salt)
  subst same
  exact mint_checked frame mint loc pre

/-! ### Every action's walk at the obligations for `t` -/

/-- **Every action's walk at the obligations for `t`**, for the actions `TokOk` admits. -/
theorem tokSpecs {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address} (frame : PosmFrame F)
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) :
    ActionSpecsAt F (TokStore F t) (TokCall F t) (TokOk F.start.context.calldata t) :=
  have rules := frame.noStateGas
  have d8 : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      TokCall F t x s := fun _ _ _ h => tokCall_of_head (by rw [h]; decide)
  have b1 : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      TokCall F t x s := fun _ _ _ h => tokCall_of_head (by rw [h]; decide)
  { increase := fun p ok =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.increaseSpecAt rules d8).mono fun _ h =>
        ⟨by rw [Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.incDecArgs_head h]
            exact liqAt_of_ne (ok (Or.inl rfl)),
          Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.incDecArgs_last h⟩
    decrease := fun p ok =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.decreaseSpecAt rules d8).mono fun _ h =>
        ⟨by rw [Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.incDecArgs_head h]
            exact liqAt_of_ne (ok (Or.inr (Or.inl rfl))),
          Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.incDecArgs_last h⟩
    mint := fun _ _ =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintSpec rules
        (fun _ st => tokStore_of_mint frame apart st) (tokCall_of_mint frame)).mono
        fun _ ⟨_, _, _, b, e⟩ => by subst e; exact b
    burn := fun p ok =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.burnSpecAt rules tokCall_sendsSafe b1).mono
        fun _ h => by
          rw [Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.burnArgs_head h]
          have ne := ok (Or.inr (Or.inr (Or.inl rfl)))
          exact ⟨liqAt_of_ne ne, fun _ st => tokStore_of_burn apart ne st,
            fun _ st => tokStore_of_burnSub apart ne st,
            Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.burnArgs_last h⟩
    increaseDeltas := fun p ok =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.deltasSpecAt rules tokCall_sendsSafe d8).mono
        fun _ h =>
        ⟨by rw [Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.burnArgs_head h]
            exact liqAt_of_ne (ok (Or.inr (Or.inr (Or.inr rfl)))),
          Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.burnArgs_last h⟩
    mintDeltas := fun _ _ =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas.mintDeltasSpec rules
        (fun _ st => tokStore_of_mint frame apart st) tokCall_sendsSafe (tokCall_of_mint frame)).mono
        fun _ ⟨_, _, _, b, e⟩ => by subst e; exact b
    settle := fun _ _ _ => (body0b rules tokCall_sendsSafe).mono fun _ _ => trivial
    settlePair := fun _ _ _ => (body0d rules tokCall_sendsSafe).mono fun _ _ => trivial
    take := fun _ _ _ => (body0e rules tokCall_sendsSafe).mono fun _ _ => trivial
    takePair := fun _ _ _ => (body11 rules tokCall_sendsSafe).mono fun _ _ => trivial
    closeCurrency := fun _ _ _ => (body12 rules tokCall_sendsSafe).mono fun _ _ => trivial
    clearOrTake := fun _ _ _ => (body13 rules tokCall_sendsSafe).mono fun _ _ => trivial
    sweep := fun _ _ _ => (body14 rules tokCall_sendsSafe).mono fun _ _ => trivial
    wrap := fun _ _ _ => (body15 rules tokCall_sendsSafe).mono fun _ _ => trivial
    unwrap := fun _ _ _ => (body16 rules tokCall_sendsSafe).mono fun _ _ => trivial }

/-! ### The actions of a request none of which is about `t` -/

/-- **An action not about `t` that acts on a named position names another**: its parameters, lying
at `p` in the call data, begin with a word other than `t`. -/
theorem word_ne_of_not_about {act : PosmAction} {t : U256} (about : ¬ act.About t)
    (code : act.code = 0x00 ∨ act.code = 0x01 ∨ act.code = 0x03 ∨ act.code = 0x04)
    {cd : Bytes} {p : U256} (pre : act.params <+: cd.drop p.toNat) :
    Bytes.toU256 (cd.sliceD p.toNat 32 0) ≠ t := by
  have settles : ¬ act.Settles := by
    unfold PosmAction.Settles
    rcases code with e | e | e | e <;> rw [e] <;> decide
  have n2 : act.code ≠ 0x02 := by rcases code with e | e | e | e <;> rw [e] <;> decide
  have n5 : act.code ≠ 0x05 := by rcases code with e | e | e | e <;> rw [e] <;> decide
  have named : ¬ (act.params.length < 32 ∨ act.params.take 32 = t.toBytes) :=
    fun h => about ⟨settles, n2, n5, h⟩
  have long : 32 ≤ act.params.length := by
    by_contra lt
    exact named (Or.inl (by omega))
  obtain ⟨rest, eq⟩ := pre
  rw [sliceD_of_drop eq.symm long]
  intro e
  apply named
  refine Or.inr ?_
  rw [← e, Bytes.toBytes_toU256 _ (by rw [List.length_take]; omega)]

/-- **The loop's knowledge of a round, from the request**: a round reading the code of an action
of `acts`, none of which is about `t`, at the offset of its parameters, meets `TokOk`. -/
theorem tokOk_of_slice {acts : List PosmAction} {t : U256} (quiet : ∀ act ∈ acts, ¬ act.About t)
    {cd : Bytes} {c p : U256} {j : Nat} (hj : j < acts.length)
    (code : c = Nat.toU256 acts[j].code.toNat) (pre : acts[j].params <+: cd.drop p.toNat) :
    TokOk cd t c p := by
  intro which
  refine word_ne_of_not_about (quiet _ (List.getElem_mem hj)) ?_ pre
  have lt : acts[j].code.toNat < 2 ^ 256 := by have := acts[j].code.toNat_lt; omega
  have toNat : ∀ k : Nat, k < 256 → c = Nat.toU256 k → acts[j].code = k.toUInt8 := by
    intro k hk e
    have := congrArg U256.toNat (e.symm.trans code)
    rw [U256.toNat_toU256_of_lt (by omega), U256.toNat_toU256_of_lt lt] at this
    apply UInt8.toNat_inj.mp
    rw [← this]
    exact (UInt8.toNat_ofNat_of_lt hk).symm
  rcases which with e | e | e | e
  · exact Or.inl (toNat 0 (by decide) e)
  · exact Or.inr (Or.inl (toNat 1 (by decide) e))
  · exact Or.inr (Or.inr (Or.inl (toNat 3 (by decide) e)))
  · exact Or.inr (Or.inr (Or.inr (toNat 4 (by decide) e)))

/-! ### The frames -/

/-- A store to a token word is a store of the frame's own spine. -/
theorem storesTokenWord_spine {F w : Frame.Run.Node} {t : U256} (store : StoresTokenWord F w t) :
    w ∈ Frame.Run.spine F.run ∧ IsSStoreNode w := by
  rcases store with h | h | h | h <;> exact ⟨h.1, h.2.1⟩

/-- **The two conclusions, from the obligations for `t` met at every node of the frame's spine.** -/
theorem tok_conclusion {F : Frame.Run.Node} {t : U256}
    (ahead : ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TokStore F t x) ∧ ∀ s, nodeSpawn x = some s → TokCall F t x s) :
    (∀ w, StoresTokenWord F w t → CheckedBefore F w (Unminted t)) ∧
      ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
        s.child.message.context.recipient = manager →
        calldataSelector s.child.message.context.calldata = selModifyLiquidity →
        calldataWord s.child.message.context.calldata 8 = t.toNat →
        CheckedBefore F c (Unminted t) :=
  ⟨fun w store =>
      have mem := storesTokenWord_spine store
      (ahead w mem.1).1 mem.2 store,
    fun c s hc spawn _ sel salt => (ahead c hc).2 s spawn sel salt⟩

/-- **`modifyLiquiditiesWithoutUnlock` on a request none of whose actions is about `t`**: every
node of the frame meets the obligations for `t`. -/
theorem withoutUnlock_tok {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (frame : PosmFrame F) (sized : FrameSized F) {acts : List PosmAction}
    (e : F.start.context.calldata = actionsRequest .withoutUnlock acts)
    (short : F.start.context.calldata.length < 2 ^ 32) (quiet : ∀ act ∈ acts, ¬ act.About t)
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) :
    ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TokStore F t x) ∧ ∀ s, nodeSpawn x = some s → TokCall F t x s := by
  have sel : entrySelector F = 0x4afe393c := by
    unfold entrySelector
    rw [e, actionsRequest,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x4afe393c : Nat).toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .withoutUnlock by
      decide +kernel] at word
  have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      TokOk F.start.context.calldata t (actionCode F.start.context.calldata
        (wuActions F.start.context.calldata) j) (paramOff F.start.context.calldata
          (wuParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, pre⟩ := withoutUnlock_slices acts (by rw [← e]; exact short) j lt
    exact tokOk_of_slice quiet hj code pre
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrameAt (tokSpecs frame apart) ok
    word long sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl

/-- **`unlockCallback` on a request none of whose actions is about `t`**: every node of the frame
meets the obligations for `t`. -/
theorem callback_tok {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (frame : PosmFrame F) (sized : FrameSized F) {acts : List PosmAction}
    (e : F.start.context.calldata = callbackRequest acts)
    (short : F.start.context.calldata.length < 2 ^ 32) (quiet : ∀ act ∈ acts, ¬ act.About t)
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) :
    ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TokStore F t x) ∧ ∀ s, nodeSpawn x = some s → TokCall F t x s := by
  have sel : entrySelector F = 0x91dd7346 := by
    unfold entrySelector
    rw [e, callbackRequest, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x91dd7346 : Nat).toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by
    decide +kernel] at word
  have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      TokOk F.start.context.calldata t (actionCode F.start.context.calldata
        (callbackData F.start.context.calldata + Bytes.toU256 [96]) j) (paramOff F.start.context.calldata
          (callbackParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, pre⟩ := callback_slices acts (by rw [← e]; exact short) j lt
    exact tokOk_of_slice quiet hj code pre
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrameOkAt (tokSpecs frame apart) ok
    word long sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl

/-- **W2** (`PosmRequestsName`): in a frame of the position manager entered with the plain encoding
of a list of actions none of which is about `t`, a store to a token word of `t`, and a call of the
manager's `modifyLiquidity` with salt `t`, come after a check that `t` has no owner. -/
theorem posm_requests_name : PosmRequestsName := by
  intro F frame static sized entry acts t data short quiet ref a apart
  rcases data with e | e
  · cases entry with
    | unlocking deadline =>
      have sel : entrySelector F = selModifyLiquidities := by
        unfold entrySelector
        rw [e, actionsRequest, List.append_assoc, List.append_assoc,
          calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
        decide +kernel
      have sel' : entrySelector F = 0xdd46508f := sel.trans (by decide +kernel)
      have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel' (by decide)
      rw [show (0xdd46508f : Nat).toU256 =
        Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel by decide +kernel] at word
      have noStore := Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore frame.code
        frame.entered.pc frame.entered.stack word
      exact ⟨fun w store => (noStore w (storesTokenWord_spine store).1 (storesTokenWord_spine store).2).elim,
        fun c s hc spawn toManager selC _ =>
          (modifyCallsApart F sel frame static sized c s hc spawn toManager selC).elim⟩
    | withoutUnlock => exact tok_conclusion (withoutUnlock_tok frame sized e short quiet apart)
  · exact tok_conclusion (callback_tok frame sized e short quiet apart)

end Blanc.V4.Proof
