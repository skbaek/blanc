import Blanc.Composition.Uniswap.V4.Proof.MintCarryAction
import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnDelta

/-! # The approval check and the record at an increase or decrease

The action handler has no stores before its manager call. A later action in the same frame
can store, so give each such store the obligation that all later calls are already covered
by the continuation. For a call still to prove this excludes any intervening store.
-/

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


/-- The manager call names a record at the send node, or debits the entire position. -/
def RecordCall (F x : Frame.Run.Node) (s : Spawn) : Prop :=
  ∀ t : U256, s.child.message.context.recipient = manager →
    calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    calldataWord s.child.message.context.calldata 8 = t.toNat →
    ∀ made : Call, made.message = s.child.message →
      (Lp.owner (nodeWorldN x) t ≠ 0 ∧ Posm.poolKeyPre (nodeWorldN x) t ∈ ownHashes F ∧
        (Lp.position (nodeWorldN x) t = positionNamed made ∨
          FiledOther (positionNamed made) (nodeWorldN x))) ∨
      Blanc.CL.wrapI 256 (calldataWord s.child.message.context.calldata 7) =
        -(positionLiquidity (nodeWorldN x) (positionNamed made) : Int)

variable {F nd g x : Frame.Run.Node} {s : Spawn} {ek : Option Frame.Run.Node}

theorem RecordCall.of_head (h : s.child.message.context.calldata.headD 0 ≠ 0x5a) :
    RecordCall F x s :=
  fun _ _ sel => (LiquidityCallRequest.noMod_of_head (x := x) h sel).elim

theorem RecordCall.safe : SendsSafe (RecordCall F) := fun _ _ _ h _ _ => RecordCall.of_head h

namespace CallGuard

private def Covered (F n : Frame.Run.Node) : Prop :=
  ∀ y ∈ Frame.Run.spine n.run, ∀ t, nodeSpawn y = some t → RecordCall F y t

private def Pending (F nd x : Frame.Run.Node) (s : Spawn) : Prop :=
  (∀ g, Frame.Run.spine g.run <:+ Frame.Run.spine nd.run → StaticPrefix g x →
    Posm.word (nodeWorldN x) = Posm.word (nodeWorldN g)) → RecordCall F x s

private theorem discharge (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (loc : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run)
    (walk : Ahead nd (Covered F) (Pending F nd) nd ek) :
    ∀ y ∈ Frame.Run.spine nd.run, (IsSStoreNode y → True) ∧ ∀ t, nodeSpawn y = some t → RecordCall F y t := by
  have h := walk List.suffix_rfl
  intro y hy
  refine ⟨fun _ => trivial, fun t spawn => ?_⟩
  by_contra no
  apply no
  apply (h y hy).2 t spawn
  rintro guard place ⟨pre, eq, static⟩
  have free : ∀ n ∈ pre, ¬ IsSStoreNode n := by
    intro n hn store
    have mem := place.subset (eq ▸ List.mem_append_left _ hn : n ∈ Frame.Run.spine guard.run)
    obtain ⟨j, lt, atJ⟩ := List.getElem_of_mem hn
    have index : (Frame.Run.spine guard.run)[j]? = some n := by
      rw [← eq, List.getElem?_append_left lt, List.getElem?_eq_getElem lt, atJ]
    have later : y ∈ Frame.Run.spine n.run := by
      rw [spine_drop guard.run j n index, ← eq, List.drop_append_of_le_length (Nat.le_of_lt lt)]
      exact List.mem_append_right _ (spine_self_mem _)
    exact no ((h n mem).1 store y later t spawn)
  exact funext (storage_of_static_stretch pre guard y eq free static
    (spine_coded coded guard (loc.subset (place.subset (spine_self_mem guard)))))

private theorem resume {mid : Frame.Run.Node} (loc : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run)
    (next : Ahead F (fun _ => True) (RecordCall F) mid none) :
    Ahead nd (Covered F) (Pending F nd) mid none := by
  intro place y hy
  have h := next (place.trans loc)
  exact ⟨fun _ z hz => (h z (spine_mem_spine_trans hy hz)).2,
    fun t sp _ => (h y hy).2 t sp⟩

private theorem guarded {t liq : U256} {hook : Bytes} (frame : PosmFrame F)
    (place : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run)
    (hc : nd.start.context = F.start.context)
    (owner : (loadedOwner nd.start.context g.start.state.world t).toU256 ≠ 0)
    (loc : Frame.Run.spine g.run <:+ Frame.Run.spine nd.run)
    (pre : StaticPrefix g x) (spawn : nodeSpawn x = some s)
    (salt : calldataWord s.child.message.context.calldata 8 = t.toNat)
    (seen : HandlerFmp.KeyHashed nd g.start.state.world t)
    (bytes : s.child.message.context.calldata =
      posmCall (word nd.start.context g.start.state.world) t liq hook) :
    Pending F nd x s := by
  intro stable other target _ named made message
  have same : other = t := U256.toNat_inj _ _ (named.symm.trans salt)
  subst other
  have recipient : nd.start.context.recipient = Posm.addr :=
    (congrArg CallContext.recipient hc).trans (beq_iff_eq.mp frame.runsAs)
  have eq := stable g loc pre
  refine Or.inl ⟨?_, ?_, Or.inl ?_⟩
  · rw [Lp.owner_eq, eq, Posm.word, ← recipient]
    intro h
    apply owner
    change loadedOwner nd.start.context g.start.state.world t = 0 at h
    rw [h]
    rfl
  · have hash := poolKeyPre_hashed recipient seen
    have info : Posm.info (nodeWorldN x) t = Posm.info (nodeWorldN g) t := by
      rw [Posm.info_eq, Posm.info_eq, eq]
    unfold Posm.poolKeyPre
    rw [info]
    obtain ⟨n, hn, atN⟩ := List.mem_filterMap.mp hash
    exact List.mem_filterMap.mpr ⟨n, place.subset hn, atN⟩
  · have caller := posm_spawn_caller frame (place.subset (loc.subset pre.mem)) spawn target
    rw [← positionNamed_posmCall (made := made) (W := nodeWorldN x) (t := t) (liq := liq) (hook := hook)
      (by rw [message, bytes, eq]; unfold word Posm.word; rw [recipient]; rfl)
      ((congrArg (fun m : Message => m.context.caller) message).trans caller)]

theorem increaseSpec (frame : PosmFrame F) (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0) :
    HandlerSpec F (fun _ => True) (RecordCall F) t_4b63_c262 6 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k place
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    apply discharge (ek := ek) coded place
    have rules : nd.start.context.block.rules.stateGas = none := by rw [hc]; exact frame.noStateGas
    exact increaseWalkAtGuard rules
      (fun _ _ _ _ owner loc path sp _ _ salt _ _ bytes _ _ =>
        guarded frame place hc owner loc path sp salt bytes.hashedKey bytes.atGuard)
      (fun _ _ _ head _ => RecordCall.of_head (by rw [head]; decide)) fmp pre hs rfl hst hm rfl
      (fun mid M' same mc st mem ok _ => resume place (k mid M' same (mc.trans hc) st mem ok))

theorem decreaseSpec (frame : PosmFrame F) (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0) :
    HandlerSpec F (fun _ => True) (RecordCall F) t_4a0e_c265 6 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k place
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    apply discharge (ek := ek) coded place
    have rules : nd.start.context.block.rules.stateGas = none := by rw [hc]; exact frame.noStateGas
    exact decreaseWalkAtGuard rules
      (fun _ _ _ _ owner loc path sp _ _ salt _ _ bytes _ _ =>
        guarded frame place hc owner loc path sp salt bytes.hashedKey bytes.atGuard)
      (fun _ _ _ head _ => RecordCall.of_head (by rw [head]; decide)) fmp pre hs rfl hst hm rfl
      (fun mid M' same mc st mem ok _ => resume place (k mid M' same (mc.trans hc) st mem ok))

theorem deltasSpec (frame : PosmFrame F) (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0) :
    HandlerSpec F (fun _ => True) (RecordCall F) t_4a79_c264 5 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k place
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4], _, pre, hst =>
    apply discharge (ek := ek) coded place
    have rules : nd.start.context.block.rules.stateGas = none := by rw [hc]; exact frame.noStateGas
    refine deltasWalkAtGuard (F := nd) (C := Pending F nd) (S := Covered F) rules
       (fun _ _ _ h _ _ _ => RecordCall.of_head h) ?_
      (fun _ _ _ head _ => RecordCall.of_head (by rw [head]; decide)) fmp pre hs rfl hst hm rfl
      (fun mid M' same mc st mem ok => resume place (k mid M' same (mc.trans hc) st mem ok))
    intro _ _ _ _ owner loc path sp _ salt _ _ bytes
    obtain ⟨_, data⟩ := bytes
    exact guarded frame place hc owner loc path sp salt data.hashedKey data.atGuard

end CallGuard
end Blanc.V4.Proof
