import Blanc.Uniswap.V4.Proof.MintSparesRequest
import Blanc.Uniswap.V4.Proof.LiquidityCallData

/-! # A mint at its liquidity call

Goal `blanc-uniswap-line-v1`, an internal lemma of the addition headline. In a frame of the position
manager entered with a mint request `pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ ::
pay.after` (as `modifyLiquiditiesWithoutUnlock`, or as `unlockCallback` called back with it), whose
payment only settles, every spawn of the frame that selects the manager's `modifyLiquidity` is
described against the node `y` of the mint's first store (`nextTokenId`, slot `8`), before which the
frame stores nothing, `T` the next number in `y`'s world (`mintAtCallBase`):

* the call's bytes are the addition call for the position the mint asks for, salt `T`;
* at some node of the frame the token `T` has no owner (solmate's `ALREADY_MINTED` check).
-/

namespace Blanc.V4.Proof.MintAtCallRequest

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintAt MintSlotOf)
open Blanc.V4.Proof.MintSparesRequest (request_mintSpares)
open Blanc.V4.Proof.LiquidityCallData (request_mintCall)
open Blanc.Lift.UniswapV4.PositionManager (t_478a_c268)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (BodySpec BodySpecR LoopWalk)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SendsSafe)
open Blanc.V4.Proof.MintSparesRequest (mintRoundSpecs withoutUnlock_rel callback_rel)
open Blanc.V4.Proof.LiquidityCallRequest (noMod_of_head)

/-- The next number in a world is slot `8` of the position manager, as the frame's account reads it. -/
theorem nextPositionNumber_eq {F : Frame.Run.Node} (frame : PosmFrame F) (W : World) :
    nextPositionNumber W =
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) := by
  have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  rw [recip, nextPositionNumber, sload, toU256_toNat]
  rfl

/-- **A mint at its liquidity call: the call's bytes and the unminted token.** For a frame of the
position manager holding code where it starts, entered with a mint request's actions (as
`modifyLiquiditiesWithoutUnlock`, or as `unlockCallback` called back with them), whose payment only
settles, with call data shorter than `2^32` bytes, that finished: at every spawn `x` of its spine
that selects `modifyLiquidity` there is a node `y` of the frame (the mint's store of `nextTokenId`),
with no store on the spine before it, such that, `T` the next number in `y`'s world, the call
carries `addCalldata ⟨key, Posm.addr, lo, hi, T⟩ ask` and at some node of the frame `T` has no
owner. -/
theorem mintAtCallBase : ∀ (F : Frame.Run.Node) (pay : Payment) (key : PoolKey) (lo hi : TickIndex)
    (owner : Address) (ask : AddAsk),
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∨
      F.start.context.calldata =
        callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      ∃ (pre : List Frame.Run.Node) (y : Frame.Run.Node),
        pre ++ Frame.Run.spine y.run = Frame.Run.spine F.run ∧ (∀ w ∈ pre, ¬ IsSStoreNode w) ∧
        s.child.message.context.calldata =
          addCalldata ⟨key, Posm.addr, lo, hi, nextPositionNumber (nodeWorldN y)⟩ ask ∧
        ∃ g ∈ Frame.Run.spine F.run, Lp.owner (nodeWorldN g) (nextPositionNumber (nodeWorldN y)) = 0 := by
  intro F pay key lo hi owner ask frame sized _ settles data short _ x hx s sp sel
  obtain ⟨g, T, y, y', mintAt, -, gsuf, -, w8, slotOf, pre, eq, noStore⟩ :=
    request_mintSpares frame sized .withoutUnlock settles rfl data short x hx s sp sel
  have hT : nextPositionNumber (nodeWorldN y) = T := by
    rw [nextPositionNumber_eq frame]
    exact slotOf.2.2.2.1
  have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  refine ⟨pre, y, eq, noStore, ?_, g, gsuf.subset (spine_self_mem _), ?_⟩
  · exact request_mintCall frame sized .withoutUnlock settles data short hx sp sel
      (W0 := nodeWorldN y) (by rw [hT]; exact w8)
  · rw [hT, Lp.owner_eq, Posm.word, ← recip]
    exact mintAt.2

/-! ### Nothing stores from the mint's call on -/

/-- **The obligation at a spawn**: a `modifyLiquidity` call's node has no `SSTORE` on its spine. -/
def QuietC (x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    ∀ w ∈ Frame.Run.spine x.run, ¬ IsSStoreNode w

theorem quietC_sendsSafe : SendsSafe QuietC :=
  fun x _ _ h5a _ _ sel => (noMod_of_head (x := x) h5a sel).elim

/-- **Round `r`'s walk relation, the mint being round `n`**: every spawn ahead meets `QuietC`, and
after the mint's round nothing ahead stores. -/
def QuietRel (F : Frame.Run.Node) (n r : Nat) (nd : Frame.Run.Node) (e : Option Frame.Run.Node) : Prop :=
  Ahead F (fun _ => True) QuietC nd e ∧ (n < r → Ahead F (fun _ => False) (fun _ _ => True) nd e)

instance {F : Frame.Run.Node} {n r : Nat} : LoopWalk (QuietRel F n r) where
  step hop quiet noStore next k :=
    ⟨SpineStep.step (R := Ahead F (fun _ => True) QuietC) hop quiet noStore next k.1, fun lt =>
      SpineStep.step (R := Ahead F (fun _ => False) (fun _ _ => True)) hop quiet noStore next (k.2 lt)⟩
  cut hop quiet noStore last :=
    ⟨SpineCut.cut (R := Ahead F (fun _ => True) QuietC) hop quiet noStore last, fun _ =>
      SpineCut.cut (R := Ahead F (fun _ => False) (fun _ _ => True)) hop quiet noStore last⟩
  irr h := h
  closed hq hent hs hf := ⟨hs.ahead_of_closed hq hent hf, fun _ => hs.ahead_of_closed hq hent hf⟩
  quiet hent hs hf hend := ⟨hs.ahead_of_quiet hent hf fun mid same => (hend mid same).1,
    fun lt => hs.ahead_of_quiet hent hf fun mid same => (hend mid same).2 lt⟩

/-- **A settling round keeps `QuietRel`**, by its walk for every obligation. -/
theorem quietBody {F : Frame.Run.Node} {n r : Nat} {body : SFunc} {m : Nat} {P : List U256 → Prop}
    (spec : ∀ (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop), SendsSafe C →
      BodySpec F S C body m P) :
    BodySpecR F (QuietRel F n r) (QuietRel F n (r + 1)) body m P := by
  intro nd ek M args ret rest len hp fmp hs hc hst hm k
  refine ⟨spec _ _ quietC_sendsSafe nd ek M args ret rest len hp fmp hs hc hst hm
    fun mid M' same hc' hst' hm' f => (k mid M' same hc' hst' hm' f).1, fun lt => ?_⟩
  exact spec _ _ (fun _ _ _ _ _ _ => trivial) nd ek M args ret rest len hp fmp hs hc hst hm
    fun mid M' same hc' hst' hm' f => (k mid M' same hc' hst' hm' f).2 (by omega)

/-- **A spawn's node with nothing storing after it stores nothing on its spine.** -/
theorem quiet_of_next {F x : Frame.Run.Node} {s : Spawn} (sp : nodeSpawn x = some s)
    (loc : Frame.Run.spine x.run <:+ Frame.Run.spine F.run)
    (after : ∀ nx, x.parentNext = some nx → Ahead F (fun _ => False) (fun _ _ => True) nx none) :
    ∀ w ∈ Frame.Run.spine x.run, ¬ IsSStoreNode w := by
  have here : ¬ IsSStoreNode x := fun st => by
    obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
    rw [st.1] at hm
    cases hm
  cases hpn : x.parentNext with
  | none =>
    rw [spine_of_parentNext_none hpn]
    intro w hw
    rw [List.mem_singleton.mp hw]
    exact here
  | some nx =>
    rw [spine_of_parentNext_some hpn] at loc ⊢
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact here
    · exact (after nx hpn ((List.suffix_cons x _).trans loc) w hw).1

/-- **The mint's round**: the front (`mintFrontAtOfY`) stores but spawns nothing; at the call
(`mintCallG`) nothing stores after the call's node, since nothing stores after the round. -/
theorem mintQuiet {F : Frame.Run.Node} (rules : F.start.context.block.rules.stateGas = none) {n : Nat}
    {p : U256} :
    BodySpecR F (QuietRel F n n) (QuietRel F n (n + 1)) t_478a_c268 9
      (Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.MintArgsH F.start.context.calldata p) := by
  intro nd ek M args ret rest hlen hpre fmp hs hc hst hm k
  refine ⟨?_, fun lt => absurd lt (Nat.lt_irrefl n)⟩
  have lt : (args.getLastD 0).toNat < 2 ^ 64 := by
    obtain ⟨_, _, _, lt, rfl⟩ := hpre.weak
    exact lt
  match args, hlen, lt, hst with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _, lt, hst =>
    exact Blanc.Lift.UniswapV4.PositionManager.HandlerMint.mintFrontAtOfY (fun _ _ => trivial) hs hc hst hm
      rfl fmp fun _ _ _ _ _ _ _ _ _ hs hc hst hm hw f low _ _ _ _ _ =>
        Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintCallG rules
          (fun _ _ loc pre sp _ _ _ _ _ _ _ _ TG _ => quiet_of_next sp (pre.suffix.trans loc)
            (TG (fun _ _ => True) (Ahead F (fun _ => False) (fun _ _ => True)) (fun _ _ _ _ => trivial)
              fun mid M' same hc hst hm f => (k mid M' same hc hst hm f).2 (Nat.lt_succ_self n)))
          lt low f hs hc hst hm hw fun mid M' same hc hst hm f => (k mid M' same hc hst hm f).1

/-- **Every round's walk** in `QuietRel`, for a request `pay.before ++ a :: pay.after` whose payment
only settles and whose action `a` is a mint (round `pay.before.length`). -/
theorem quietSpecs {F : Frame.Run.Node} (frame : PosmFrame F) {pay : Payment} (settles : pay.Settles)
    {a : PosmAction} (mint : a.code = 0x02) (r : Nat) :
    Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.ActionSpecsR F (QuietRel F pay.before.length r)
      (QuietRel F pay.before.length (r + 1))
      (Blanc.V4.Proof.LiquidityCallRequest.RoundOk (pay.before ++ a :: pay.after) r) :=
  mintRoundSpecs frame.noStateGas settles mint (fun _ => mintQuiet frame.noStateGas)
    (fun _ _ _ _ spec => quietBody spec) r

/-- **Nothing stores from a mint's liquidity call on.** In a frame of the position manager entered
with a request `pay.before ++ a :: pay.after` (`modifyLiquidities`, `modifyLiquiditiesWithoutUnlock`
or `unlockCallback`) whose payment only settles and whose action `a` is a mint (code `0x02`), no node
of the frame's spine from a `modifyLiquidity` spawn's node on is an `SSTORE`. `short` bounds the
frame's own call data. -/
theorem request_quietFromCall {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {a : PosmAction} (mint : a.code = 0x02)
    (data : F.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      ∀ w ∈ Frame.Run.spine x.run, ¬ IsSStoreNode w := by
  intro x hx s sp
  rcases data with e | e
  · cases entry with
    | unlocking deadline =>
      have selE : entrySelector F = selModifyLiquidities := by
        unfold entrySelector
        rw [e, actionsRequest, List.append_assoc, List.append_assoc,
          calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
        decide +kernel
      exact fun sel => (noMod_of_head (x := x) (by rw [modify_spawn_head selE frame sized x hx s sp]; decide) sel).elim
    | withoutUnlock =>
      exact ((withoutUnlock_rel frame sized (quietSpecs frame settles mint) e short).1
        List.suffix_rfl x hx).2 s sp
  · exact ((callback_rel frame sized (quietSpecs frame settles mint) e short).1 List.suffix_rfl x hx).2 s sp

/-- **A mint request's frame stores nothing from its liquidity call on.** For a frame of the
position manager holding code where it starts, entered with a mint request's actions (as
`modifyLiquiditiesWithoutUnlock`, or as `unlockCallback` called back with them), whose payment only
settles, with call data shorter than `2^32` bytes, that finished: at every spawn `x` of its spine
that selects `modifyLiquidity`, no node of `x`'s spine (`x` and every later node of the frame) is an
`SSTORE`. -/
theorem mint_noStoreFromCall : ∀ (F : Frame.Run.Node) (pay : Payment) (key : PoolKey) (lo hi : TickIndex)
    (owner : Address) (ask : AddAsk),
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∨
      F.start.context.calldata =
        callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      ∀ w ∈ Frame.Run.spine x.run, ¬ IsSStoreNode w :=
  fun _ _ _ _ _ _ _ frame sized _ settles data short _ =>
    request_quietFromCall frame sized .withoutUnlock settles rfl data short

end Blanc.V4.Proof.MintAtCallRequest
