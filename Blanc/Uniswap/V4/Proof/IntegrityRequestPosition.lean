import Blanc.Chain.SpawnCaller
import Blanc.Uniswap.V4.Proof.IntegrityHandlerRules
import Blanc.Uniswap.V4.Proof.LiquidityCallBytes
import Blanc.Uniswap.V4.Proof.PositionCallWords
import Blanc.Uniswap.V4.Proof.LiquidityCallRequest
import Blanc.Lift.UniswapV4.PositionManager.HandlerSlippageWalks

/-! The manager position named at an action handler's own approval check, across arbitrary
request action lists. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (HandlerSpec)
open Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk (loadedOwner)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurn (GuardAt)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SendsSafe StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall (posmCall)
open Blanc.Lift.UniswapV4.PositionManager.HandlerSlippageWalks (increaseWalkAtGuard decreaseWalkAtGuard)
open Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas (deltasWalkAtGuard)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (word hashed)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)

/-- A manager call encoded from the position manager's record names that record's position,
independently of the liquidity word and hook data. -/
theorem positionNamed_posmCall {made : Call} {W : World} {t liq : U256} {hook : Bytes}
    (cd : made.message.context.calldata = posmCall (Posm.word W) t liq hook)
    (caller : made.message.context.caller = Posm.addr) :
    positionNamed made = Lp.position W t := by
  have owner : made.message.context.caller = (Lp.position W t).owner := caller
  generalize p_eq : Lp.position W t = p at owner ⊢
  have bytes := cd.trans (posmCall_eq W t liq hook)
  have bytes' : made.message.context.calldata =
      (wordOf selModifyLiquidity).drop 28 ++
        (p.key.currency0.toU256.toBytes ++ (p.key.currency1.toU256.toBytes ++
        ((Nat.toU256 p.key.fee.val).toBytes ++
        ((Nat.toU256 (Blanc.CL.wrapU 256 p.key.tickSpacing.val)).toBytes ++
        (p.key.hooks.toU256.toBytes ++ ((Nat.toU256 (Blanc.CL.wrapU 256 p.lo.val)).toBytes ++
        ((Nat.toU256 (Blanc.CL.wrapU 256 p.hi.val)).toBytes ++ (liq.toBytes ++
        ((Nat.toU256 p.salt.toNat).toBytes ++ (wordOf 0x140 ++ Lp.abiBytes hook)))))))))) := by
    rw [bytes, ← (show (Lp.position W t).key = Lp.poolKey W t from rfl), p_eq]
    simp only [PoolKey.idPre, addrWord, intWord, wordOf, List.append_assoc]
  have l := U256.length_toBytes
  have hs := sel_drop_length
  unfold positionNamed calldataKey
  simp only [bytes', owner, calldataWord_succ_of hs (l _), calldataWord_zero_of hs]
  have hfee : p.key.fee.val < 2 ^ 256 := lt_trans p.key.fee.isLt (by norm_num only)
  rcases p with ⟨⟨c0, c1, fee, ts, hk⟩, owner, lo, hi, salt⟩
  simp only [wordAddr_addrWord_toNat, Pos.mk.injEq, PoolKey.mk.injEq, true_and, and_true,
    ofInt_bits_intWord]
  refine ⟨Fin.ext ?_, ?_⟩
  · simp only [U256.toNat_toU256_of_lt hfee, bits, pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt fee.isLt
  · rw [U256.toNat_toU256_of_lt salt.toNat_lt]
    exact Jaune.toU256_toNat salt

/-- The call recorded from this spawn names the given position. -/
def SpawnNamesPosition (s : Spawn) (p : Pos) : Prop :=
  ∀ made : Call, made.message = s.child.message → positionNamed made = p

/-- Every manager liquidity call in an action frame has its own check. An approved call names the
position filed at that check with a nonzero owner, while a mint has the `ALREADY_MINTED` check. -/
def RequestPositionCall (F x : Frame.Run.Node) (s : Spawn) : Prop :=
  ∀ t : U256, s.child.message.context.recipient = manager →
    calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    calldataWord s.child.message.context.calldata 8 = t.toNat →
    CheckedBefore F x (fun w => LockerPasses F t w ∧ Lp.owner w t ≠ 0 ∧
      SpawnNamesPosition s (Lp.position w t)) ∨
      CheckedBefore F x (Unminted t)

/-- **An approved liquidity call of an action frame, with the filed key's preimage hashed** (route
(ii), master decision 2026-12-12): `RequestPositionCall` whose approved case also has the frame hash,
somewhere on its own spine, the preimage of the pool-key slot the record files at the check
(`Posm.poolKeyPre w t`). Every approved handler reads the record's pool key
(`getPoolAndPositionInfo`), which hashes that preimage. The consumer is the in-request carry: after
an increase takes the position's liquidity from zero, the invariant's first case needs that
preimage among what the position manager hashed in the history. -/
def RequestPositionHashedCall (F x : Frame.Run.Node) (s : Spawn) : Prop :=
  ∀ t : U256, s.child.message.context.recipient = manager →
    calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    calldataWord s.child.message.context.calldata 8 = t.toNat →
    CheckedBefore F x (fun w => LockerPasses F t w ∧ Lp.owner w t ≠ 0 ∧
      SpawnNamesPosition s (Lp.position w t) ∧ Posm.poolKeyPre w t ∈ ownHashes F) ∨
      CheckedBefore F x (Unminted t)

/-- The hashed form gives `RequestPositionCall`. -/
theorem RequestPositionHashedCall.call {F x : Frame.Run.Node} {s : Spawn}
    (h : RequestPositionHashedCall F x s) : RequestPositionCall F x s := by
  intro t recipient sel salt
  rcases h t recipient sel salt with ⟨g, upto, quiet, passes, owned, names, -⟩ | unminted
  · exact .inl ⟨g, upto, quiet, passes, owned, names⟩
  · exact .inr unminted

private theorem action_spawn_caller {F x : Frame.Run.Node} {s : Spawn}
    (frame : PosmFrame F) (hx : x ∈ Frame.Run.spine F.run) (spawn : nodeSpawn x = some s)
    (target : s.child.message.context.recipient = manager) :
    s.child.message.context.caller = Posm.addr := by
  have ctx := spine_context F.run x hx
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  obtain ⟨_, _, step⟩ := nodeSpawn_step spawn
  obtain ⟨_, _, route⟩ := step_spawn_callerRoute step (by rw [ctx]; exact frame.noStateGas)
  rcases route with caller | ⟨_, _, delegate⟩
  · exact caller.trans ((congrArg CallContext.recipient ctx).trans recipient)
  · exact ((by decide +kernel : manager ≠ Posm.addr) (target.symm.trans
      (delegate.trans ((congrArg CallContext.recipient ctx).trans recipient)))).elim

/-- The two recorded scratch words are the headline preimage of the filed key. -/
theorem poolKeyPre_hashed {F : Frame.Run.Node} {W : World} {t : U256}
    (recipient : F.start.context.recipient = Posm.addr) (seen : HandlerFmp.KeyHashed F W t) :
    Posm.poolKeyPre W t ∈ ownHashes F := by
  unfold Posm.poolKeyPre
  rw [Posm.info_eq, poolIdWord_eq]
  unfold HandlerFmp.KeyHashed HandlerFmp.keyPre word at seen
  rw [recipient] at seen
  exact seen

/-- An existing position is encoded from the record at its own approval check. -/
theorem requestPositionCall_atGuard {F g x : Frame.Run.Node} {s : Spawn} {t liq : U256}
    {hook : Bytes} (frame : PosmFrame F) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (guard : GuardAt F g t) (owner : (loadedOwner F.start.context g.start.state.world t).toU256 ≠ 0)
    (loc : Frame.Run.spine g.run <:+ Frame.Run.spine F.run)
    (pre : StaticPrefix g x) (spawn : nodeSpawn x = some s)
    (salt : calldataWord s.child.message.context.calldata 8 = t.toNat)
    (seen : HandlerFmp.KeyHashed F g.start.state.world t)
    (bytes : s.child.message.context.calldata =
      posmCall (word F.start.context g.start.state.world) t liq hook) :
    RequestPositionHashedCall F x s := by
  intro targetToken target _ selSalt
  have same : targetToken = t := U256.toNat_inj _ _ (selSalt.symm.trans salt)
  subst targetToken
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have owned : Lp.owner (nodeWorldN g) t ≠ 0 := by
    rw [Lp.owner_eq, Posm.word, ← recipient]
    exact fun h => owner (by change loadedOwner F.start.context g.start.state.world t = 0 at h
                             rw [h]; rfl)
  refine Or.inl ⟨g, ⟨loc.subset (spine_self_mem g), pre.mem⟩, quietUpto_of_staticPrefix pre,
    guard_lockerPasses frame lockerIsAtHandlerReads entry static sized guard, owned, ?_, poolKeyPre_hashed recipient seen⟩
  intro made message
  have caller := action_spawn_caller frame (loc.subset pre.mem) spawn target
  unfold word at bytes
  rw [recipient] at bytes
  exact positionNamed_posmCall ((congrArg (fun m : Message => m.context.calldata) message).trans bytes)
    ((congrArg (fun m : Message => m.context.caller) message).trans caller)

private theorem RequestPositionHashedCall.of_safe {F x : Frame.Run.Node} {s : Spawn}
    (noModify : calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity) :
    RequestPositionHashedCall F x s :=
  fun _ _ sel _ => (noModify sel).elim

private theorem requestPosition_safe {F : Frame.Run.Node} : SendsSafe (RequestPositionHashedCall F) :=
  fun _ _ _ h5a h48 _ => RequestPositionHashedCall.of_safe (selectors_ne_of_head h5a h48).1

private theorem requestPosition_notify {F x : Frame.Run.Node} {s : Spawn}
    (head : s.child.message.context.calldata.headD 0 = 0xd8) : RequestPositionHashedCall F x s :=
  RequestPositionHashedCall.of_safe (LiquidityCallRequest.noMod_of_head (x := x) (by rw [head]; decide))

private theorem requestPosition_mint {F : Frame.Run.Node} (frame : PosmFrame F) :
    ∀ g (T : U256) x s, HandlerMint.MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = T.toNat → RequestPositionHashedCall F x s := by
  intro g T x s mint _ loc pre _ _ salt t _ _ salt'
  have same : t = T := U256.toNat_inj _ _ (salt'.symm.trans salt)
  subst same
  exact Or.inr (mint_checked frame mint loc pre)

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
theorem requestPosition_increaseSpec (frame : PosmFrame F) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F) :
    HandlerSpec F S (RequestPositionHashedCall F) t_4b63_c262 6 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact increaseWalkAtGuard frame.noStateGas
      (fun _ _ _ gd owner loc path sp _ _ salt _ _ bytes _ _ =>
        requestPositionCall_atGuard frame entry static sized gd owner loc path sp salt bytes.hashedKey bytes.atGuard)
      (fun _ _ _ => requestPosition_notify) fmp pre hs hc hst hm rfl
      (fun mid M' same hc hst hm fmp _ => k mid M' same hc hst hm fmp)

theorem requestPosition_decreaseSpec (frame : PosmFrame F) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F) :
    HandlerSpec F S (RequestPositionHashedCall F) t_4a0e_c265 6 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact decreaseWalkAtGuard frame.noStateGas
      (fun _ _ _ gd owner loc path sp _ _ salt _ _ bytes _ _ =>
        requestPositionCall_atGuard frame entry static sized gd owner loc path sp salt bytes.hashedKey bytes.atGuard)
      (fun _ _ _ => requestPosition_notify) fmp pre hs hc hst hm rfl
      (fun mid M' same hc hst hm fmp _ => k mid M' same hc hst hm fmp)

theorem requestPosition_deltasSpec (frame : PosmFrame F) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F) :
    HandlerSpec F S (RequestPositionHashedCall F) t_4a79_c264 5 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4], _, pre, hst =>
    refine deltasWalkAtGuard frame.noStateGas requestPosition_safe ?_
      (fun _ _ _ => requestPosition_notify) fmp pre hs hc hst hm rfl k
    intro _ _ _ gd owner loc path sp _ salt _ _ bytes
    obtain ⟨_, data⟩ := bytes
    exact requestPositionCall_atGuard frame entry static sized gd owner loc path sp salt data.hashedKey data.atGuard

end

/-- The burn's manager call names the record from before it was cleared. This is the burn
handler's obligation at `RequestPositionHashedCall`. -/
def BurnRequestPositionSpec (F : Frame.Run.Node) : Prop :=
  HandlerSpec F (fun _ => True) (RequestPositionHashedCall F) t_41c1_c272 5

/-- The burn carries the earlier record across the liquidity read and its own clearing stores. -/
theorem requestPosition_burnSpec {F : Frame.Run.Node} (frame : PosmFrame F)
    (entry : entrySelector F ∈ rowB2ef) (static : AllStaticProtectedKept F) (sized : FrameSized F) :
    BurnRequestPositionSpec F := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4], _, pre, hst =>
    refine HandlerBurnNotify.burnWalkAt frame.noStateGas (fun _ _ => trivial)
      (fun _ _ => trivial) requestPosition_safe ?_ ?_ fmp pre hs hc hst hm rfl k
    · intro _ _ _ guard owner loc path sp _ salt encoded
      obtain ⟨_, _, bytes, seen⟩ := encoded
      exact requestPositionCall_atGuard frame entry static sized guard owner loc path sp salt seen bytes
    · intro x _ _ head
      exact RequestPositionHashedCall.of_safe (LiquidityCallRequest.noMod_of_head (x := x) (by rw [head]; decide))

/-- Every manager liquidity call of either action entry has the matching same-round check.
The action list is arbitrary, including burns. -/
theorem requestPositionHashed {F : Frame.Run.Node}
    (e : entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (static : AllStaticProtectedKept F) (sized : FrameSized F) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → RequestPositionHashedCall F x s := by
  have entry : entrySelector F ∈ rowB2ef := by
    rcases e with e | e <;> rw [e] <;> simp only [rowB2ef, List.mem_cons, true_or, or_true]
  have specs := ShellLoop.allSpecs
    (requestPosition_increaseSpec frame entry static sized)
    (requestPosition_decreaseSpec frame entry static sized)
    (HandlerMintCall.mintSpec frame.noStateGas (fun _ _ => True.intro) (requestPosition_mint frame))
    (requestPosition_burnSpec frame entry static sized)
    (requestPosition_deltasSpec frame entry static sized)
    (HandlerMintDeltas.mintDeltasSpec frame.noStateGas (fun _ _ => True.intro) requestPosition_safe
      (requestPosition_mint frame))
    ⟨body0b frame.noStateGas requestPosition_safe, body0d frame.noStateGas requestPosition_safe,
      body0e frame.noStateGas requestPosition_safe, body11 frame.noStateGas requestPosition_safe,
      body12 frame.noStateGas requestPosition_safe, body13 frame.noStateGas requestPosition_safe,
      body14 frame.noStateGas requestPosition_safe, body15 frame.noStateGas requestPosition_safe,
      body16 frame.noStateGas requestPosition_safe⟩
  intro x hx s spawn
  exact (requestWalk specs e frame sized x hx).2 s spawn

/-- Forget the recorded preimage when only the position at the guard is needed. -/
theorem requestPositionWalk {F : Frame.Run.Node}
    (e : entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (static : AllStaticProtectedKept F) (sized : FrameSized F) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → RequestPositionCall F x s := by
  intro x hx s hs
  exact (requestPositionHashed e frame static sized x hx s hs).call

end Blanc.V4.Proof
