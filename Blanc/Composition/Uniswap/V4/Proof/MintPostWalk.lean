import Blanc.Lift.StaticStepTransient
import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellReadsWalk
import Blanc.Composition.Uniswap.V4.Proof.MintAtCallRequest

/-! # The mint's values carried to the manager's call -/

namespace Blanc.V4.Proof.MintPostWalk

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager (cert t_478a_c268)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (ActionSpecsR BodySpec BodySpecR LoopWalk
  MintBodySpecR MintArgsV mintList mintRecipientWord mintRecipientInput hookLen_lt)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (StaticPrefix SAhead SendsSafe)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintSlotOf MintWrites StoreFree cdWord keyCdBytes)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (FmpOk)
open Blanc.Lift.UniswapV4.PositionManager.ShellMasks (loopMask)
open Blanc.Lift.UniswapV4.PositionManager.ShellReadsWalk (loop_noTStore)
open Blanc.V4.Proof.MintSparesRequest (endMem storeFree_of_stores storeFree_suffix storeFree_trans
  mintRoundSpecsFor withoutUnlock_relFor callback_relFor)
open Blanc.V4.Proof.LiquidityCallRequest (RoundOk NoMod noMod_of_head noMod_sendsSafe round_low)
open Blanc.V4.Proof.LiquidityCallData (RoundP)

private theorem noTStore_before_call {F nd y x : Frame.Run.Node} {ek : Option Frame.Run.Node} {s : Spawn}
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek)
    (after : ∀ mid, ek = some mid → Ahead F (fun _ => False) NoMod mid none)
    (ln : StoreFree F nd) (ly : StoreFree nd y)
    (spawn : nodeSpawn x = some s) (sel : calldataSelector s.child.message.context.calldata = selModifyLiquidity)
    (stretch : StaticPrefix y x) :
    x.start.state.world.transientStorage = y.start.state.world.transientStorage := by
  let flag : Frame.Run.Node → Prop := fun w =>
    w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .tstore)) ∨
      ∃ mid, ek = some mid ∧ w ∈ Frame.Run.spine mid.run
  have flags : SpineAll flag nd :=
    hs.spineAll_of_tree (inv := fun _ => True) loop_noTStore
      (fun _ _ ok => Or.inl (ne_tstore_of_notTStore ok))
      (fun _ _ _ _ _ => trivial) (by decide +kernel) trivial
      (fun mid eq _ w mem => Or.inr ⟨mid, eq, mem⟩)
  obtain ⟨pre, eq, static⟩ := stretch
  refine transient_of_static_stretch pre y x eq (fun w hw => ?_) static
  have wy : w ∈ Frame.Run.spine y.run := eq ▸ List.mem_append_left _ hw
  rcases flags w ((storeFree_suffix ly).subset wy) with noT | ⟨mid, same, wm⟩
  · exact noT
  · obtain ⟨j, lt, atJ⟩ := List.getElem_of_mem hw
    have index : (Frame.Run.spine y.run)[j]? = some w := by
      rw [← eq, List.getElem?_append_left lt, List.getElem?_eq_getElem lt, atJ]
    have xw : x ∈ Frame.Run.spine w.run := by
      rw [spine_drop y.run j w index, ← eq, List.drop_append_of_le_length (Nat.le_of_lt lt)]
      exact List.mem_append_right _ (spine_self_mem _)
    have xm : x ∈ Frame.Run.spine mid.run := spine_mem_spine_trans wm xw
    have md : Frame.Run.spine mid.run <:+ Frame.Run.spine F.run :=
      (spine_suffix_of_mem (endMem hs same)).trans (storeFree_suffix ln)
    exact ((after mid same md x xm).2 s spawn sel).elim

/-- At the call, the mint's first store supplies the token and entry world, and the frame's
storage has the value after the complete mint store sequence. -/
structure CallValues (F x y z : Frame.Run.Node) (p a6 T I : U256) : Prop where
  first : StoreFree F y
  token : (y.start.state.world.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T
  seen2 : T.toBytes ++ (2 : U256).toBytes ∈ ownHashes F
  key : I.toNat / 2 ^ 56 = (keccakBytes (keyCdBytes F.start.context.calldata p)).toNat / 2 ^ 56
  recipient : a6 = mintRecipientWord F.start.context y.start.state.world
    (mintRecipientInput F.start.context.calldata p)
  ticks : (I >>> (Bytes.toU256 [8]).toNat).toNat % 2 ^ 24 = (cdWord F.start.context.calldata (p + Bytes.toU256 [160])).toNat % 2 ^ 24 ∧
    (I >>> (Bytes.toU256 [32]).toNat).toNat % 2 ^ 24 = (cdWord F.start.context.calldata (p + Bytes.toU256 [192])).toNat % 2 ^ 24
  writes : MintWrites F p a6 T I y.start.state.world z.start.state.world
  storage : ∀ k, (x.start.state.world.state.get F.start.context.recipient).storage.get k =
    (z.start.state.world.state.get F.start.context.recipient).storage.get k
  transient : x.start.state.world.transientStorage = y.start.state.world.transientStorage

/-- The only manager liquidity call in the request has the mint's stored values and uses the
parameter slice for that mint round. -/
def MintValueC (F : Frame.Run.Node) (a : PosmAction) (x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    ∃ y z p a6 T I, a.params <+: F.start.context.calldata.drop p.toNat ∧ CallValues F x y z p a6 T I

private theorem valueC_safe {F : Frame.Run.Node} {a : PosmAction} : SendsSafe (MintValueC F a) :=
  fun x _ _ head _ _ sel => (noMod_of_head (x := x) head sel).elim

private def ValueRel (F : Frame.Run.Node) (a : PosmAction) (n r : Nat)
    (nd : Frame.Run.Node) (e : Option Frame.Run.Node) : Prop :=
  ((r ≤ n → StoreFree F nd) → Ahead F (fun _ => True) (MintValueC F a) nd e) ∧
    (n < r → Ahead F (fun _ => False) NoMod nd e)

private instance {F : Frame.Run.Node} {a : PosmAction} {n r : Nat} : LoopWalk (ValueRel F a n r) where
  step hop quiet noStore next k :=
    ⟨fun pre => SpineStep.step (R := Ahead F (fun _ => True) (MintValueC F a)) hop quiet noStore next
        (k.1 fun le => (pre le).step next fun st => noStore (Option.some.inj (hop.symm.trans st.1))),
      fun lt => SpineStep.step (R := Ahead F (fun _ => False) NoMod) hop quiet noStore next (k.2 lt)⟩
  cut hop quiet noStore last :=
    ⟨fun _ => SpineCut.cut (R := Ahead F (fun _ => True) (MintValueC F a)) hop quiet noStore last,
      fun _ => SpineCut.cut (R := Ahead F (fun _ => False) NoMod) hop quiet noStore last⟩
  irr h := h
  closed hq hent hs hf :=
    ⟨fun _ => hs.ahead_of_closed hq hent hf, fun _ => hs.ahead_of_closed hq hent hf⟩
  quiet hent hs hf hend :=
    ⟨fun pre => hs.ahead_of_quiet hent hf fun mid same => (hend mid same).1 fun le =>
      MintSparesRequest.storeFree_of_ahead (pre le) (endMem hs same)
        (hs.ahead_of_quiet hent hf fun mid' same' => by
          cases Option.some.inj (same.symm.trans same')
          exact fun _ x hx => ⟨fun _ => hx, fun _ _ => trivial⟩),
      fun lt => hs.ahead_of_quiet hent hf fun mid same => (hend mid same).2 lt⟩

private theorem valueBody {F : Frame.Run.Node} {a : PosmAction} {n r : Nat}
    {body : SFunc} {m : Nat} {P : List U256 → Prop}
    (spec : ∀ (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop), SendsSafe C →
      BodySpec F S C body m P) :
    BodySpecR F (ValueRel F a n r) (ValueRel F a n (r + 1)) body m P := by
  intro nd ek M args ret rest len hp fmp hs hc hst hm k
  refine ⟨fun pre => ?_, fun lt => ?_⟩
  · refine spec _ _ valueC_safe nd ek M args ret rest len hp fmp hs hc hst hm
      fun mid M' same hc' hst' hm' f => (k mid M' same hc' hst' hm' f).1 fun le => ?_
    have A := spec (fun w => ∀ mid', ek = some mid' → w ∈ Frame.Run.spine mid'.run) (fun _ _ => True)
      (fun _ _ _ _ _ _ => trivial) nd ek M args ret rest len hp fmp hs hc hst hm
      fun mid'' _ same'' _ _ _ _ _ y hy => ⟨fun _ mid' same' => by
        cases Option.some.inj (same''.symm.trans same')
        exact hy, fun _ _ => trivial⟩
    exact storeFree_of_stores (pre (by omega)) (endMem hs same)
      fun x hx st => (A (storeFree_suffix (pre (by omega))) x hx).1 st mid same
  · exact spec _ _ noMod_sendsSafe nd ek M args ret rest len hp fmp hs hc hst hm
      fun mid M' same hc hst hm f => (k mid M' same hc hst hm f).2 (by omega)

private theorem mintValueBody {F : Frame.Run.Node} (frame : PosmFrame F)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (finished : Frame.rawFinished F.exit = true) {a : PosmAction} {n : Nat} {p : U256} (params : a.params <+: F.start.context.calldata.drop p.toNat) :
    MintBodySpecR F (ValueRel F a n n) (ValueRel F a n (n + 1)) p := by
  intro nd ek M args ret rest len hargs fmp body hc hst hm k
  refine ⟨fun pre => ?_, fun lt => absurd lt (Nat.lt_irrefl n)⟩
  have sfN := pre (Nat.le_refl n)
  have after : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F (fun _ => False) NoMod mid none :=
    fun mid M' same hc hst hm f => (k mid M' same hc hst hm f).2 (Nat.lt_succ_self n)
  have afterValue : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F (fun _ => True) (MintValueC F a) mid none :=
    fun mid M' same hc hst hm f => (k mid M' same hc hst hm f).1 fun le => absurd le (by omega)
  unfold MintArgsV at hargs
  rw [hargs] at hst
  simp only [mintList, List.cons_append, List.nil_append] at hst
  refine Blanc.Lift.UniswapV4.PositionManager.HandlerMint.mintFrontAtOfV (fun _ _ => trivial)
    body hc hst hm rfl fmp ?_
  intro z g T L I M' V _ seen2 hs hc hst hm hw f low lo hi _ _ slot _ writes key
  obtain ⟨y, y', slot, sfY, yWorld⟩ := slot
  refine SAhead.rebaseFrom fun locG preGZ => ?_
  have locZ := preGZ.suffix.trans locG
  have noStore : Ahead F (fun _ => False) (fun _ _ => True) z ek :=
    SAhead.fix (Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintCallE frame.noStateGas
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (hookLen_lt _ _ _) low f hs hc hst hm hw
      fun mid M' same hc hst hm f => Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.Ahead.mono_spawn (fun _ _ _ => trivial)
        (after mid M' same hc hst hm f))
  refine Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintCallG frame.noStateGas ?_
    (hookLen_lt _ _ _) low f hs hc hst hm hw afterValue
  intro x s _ preZX sp sel _ _ _ _ _ _ _ TG _
  have preYX : StaticPrefix y x := slot.2.2.1.trans (preGZ.trans preZX)
  have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  refine ⟨y, z, p, mintRecipientWord F.start.context nd.start.state.world
    (mintRecipientInput F.start.context.calldata p), T, I, params, ?_⟩
  constructor
  · exact storeFree_trans sfN sfY
  · exact slot.2.2.2.1
  · exact seen2
  · exact key
  · rw [yWorld]
  · exact ⟨lo, hi⟩
  · rwa [yWorld, hw]
  · obtain ⟨P, eq, static⟩ := preZX
    have ns : ∀ w ∈ P, ¬ IsSStoreNode w := fun w mem st =>
      (noStore locZ w (eq ▸ List.mem_append_left _ mem)).1 st
    intro k
    rw [recip]
    exact storage_of_static_stretch P z x eq ns static (spine_coded coded z (locZ.subset (spine_self_mem z))) k
  · have locX := preZX.suffix.trans locZ
    have afterReturn : ∀ mid, ek = some mid → Ahead F (fun _ => False) NoMod mid none := by
      cases next : x.parentNext with
      | none =>
        obtain ⟨op, hop⟩ := nodeSpawn_getOp sp
        exact Ends.last (e := none) (Q := ∀ mid, ek = some mid → Ahead F (fun _ => False) NoMod mid none)
          next (not_finish_of_op hop (fun _ h => by cases h)) locX finished
      | some nx =>
        have locNX : Frame.Run.spine nx.run <:+ Frame.Run.spine F.run := by
          rw [spine_of_parentNext_some next] at locX
          exact (List.suffix_cons x _).trans locX
        have walked := TG (fun _ _ => True)
          (Ends F (∀ mid, ek = some mid → Ahead F (fun _ => False) NoMod mid none))
          (fun _ _ _ _ => trivial)
          (fun mid M' same hc hst hm f => Ends.of_true fun mid' same' => by
            cases Option.some.inj (same.symm.trans same')
            exact after mid M' same hc hst hm f) nx next
        exact walked locNX finished
    exact noTStore_before_call body afterReturn sfN sfY sp sel preYX

private theorem valueSpecs {F : Frame.Run.Node} (frame : PosmFrame F)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (finished : Frame.rawFinished F.exit = true) {pay : Payment} (settles : pay.Settles)
    {a : PosmAction} (mint : a.code = 0x02) (r : Nat) :
    ActionSpecsR F (ValueRel F a pay.before.length r) (ValueRel F a pay.before.length (r + 1))
      (RoundP F.start.context.calldata (pay.before ++ a :: pay.after) r) := by
  refine mintRoundSpecsFor frame.noStateGas settles mint r (fun _ _ ⟨a, get, code, _⟩ => ⟨a, get, code⟩)
    (fun p ⟨act, get, code, pre⟩ => ?_) (fun _ _ _ _ spec => valueBody spec)
  have c := SlippageRequest.code_toNat (by decide : 2 < 256) code
  obtain ⟨_, rfl⟩ := round_low settles get (by omega)
  exact mintValueBody frame coded finished pre

/-- Every manager liquidity call on the frame's spine sees the mint's writes and the lock word at
the mint's first store. -/
theorem request_mintValues {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction} (mint : a.code = 0x02)
    (data : F.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) (finished : Frame.rawFinished F.exit = true) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → MintValueC F a x s := by
  have specs := valueSpecs frame coded finished settles mint
  have walk : ValueRel F a pay.before.length 0 F none := by
    rcases data with e | e
    · exact withoutUnlock_relFor frame sized (fun _ _ _ h => h) specs e short
    · exact callback_relFor frame sized (fun _ _ _ h => h) specs e short
  exact fun x hx => (walk.1 (fun _ => StoreFree.refl F) List.suffix_rfl x hx).2

end Blanc.V4.Proof.MintPostWalk
