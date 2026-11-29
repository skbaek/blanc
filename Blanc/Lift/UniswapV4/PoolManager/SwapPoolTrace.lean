import Blanc.Lift.UniswapV4.PoolManager.SwapCore
import Blanc.Uniswap.V4.Proof.SolvencySegmentCore

/-! # The pool selected by the outer swap frame -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain

/-- The outer swap computes the pool mapping key from its decoded calldata key before any hook. -/
private theorem swapPool_trace {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hfin : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (t : Frame.Run r (.exit (.ok ex))) :
    SpineHist (NodeOb.hashedBefore (V4.poolPre (V4.calldataKey r.context.calldata 0))) []
      ⟨r, .ok ex, t⟩ := by
  obtain ⟨f, hf, run⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hfin t
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  apply SpineSegH.spineHist (Q := fun _ _ => False)
  refine c0_swap_dispatchH run rfl hst0 (Memory.byteEq_refl _) hsel ?_
  intro nd sel rest mem hs hc hst hm hfmp
  refine c236_to_swapTail hs hc hst hm hfmp ?_
  intro nx H' w1 w2 w3 w4 w5 w6 tail hs hc hst seen
  have hm := Memory.byteEq_refl nx.start.state.memory
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx M1 hs hc hst hm hm1 => ?_
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx M2 hs hc hst hm hm2 => ?_
  step_h_nom_all
  apply cpsH_keccak256 hs hc hst hm
  intro nx hs hc hst hm
  apply SpineSegH.hashedBefore_of_mem
  rw [scratch_pair_bytes hm1 hm2]
  apply List.mem_append_right
  apply List.mem_singleton.mpr
  unfold V4.poolPre V4.PoolKey.id mapPre
  change wordOf (keccakBytes _).toNat ++ wordOf 6 = _
  rw [wordOf_toNat]
  rfl

/-- The concrete swap frame provides the pool-base preimage in the exact finite list used
in the headline swap refinement. -/
theorem managerFrame_swapPool_hashed {F m : Frame.Run.Node} (hF : V4.Proof.ManagerFrame F)
    (hfin : Frame.rawFinished F.exit = true)
    (hsel : calldataSelector F.start.context.calldata = V4.selSwap)
    (hm : m ∈ Frame.Run.spine F.run) (hcf : (IsCallNode m || IsFinishNode m) = true) :
    V4.poolPre (V4.Proof.frameKey F) ∈ V4.Proof.segPreN F m := by
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at hfin
  have hh := swapPool_trace (hF.code.trans code_eq_managerCode.symm) hF.entered.pc
    (show Stops (.finished o s) from trivial) hF.entered.stack
    (calldataWord_shr_of_selector (hsel.trans selSwap_eq) (by decide)) t
  exact observedHash_mem_segment hh (spine_self_mem _) hm hcf

theorem managerFrame_swapPoolHashes {F m : Frame.Run.Node} {S : List Bytes}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : calldataSelector F.start.context.calldata = V4.selSwap)
    (hm : m ∈ Frame.Run.spine F.run) (hcf : (IsCallNode m || IsFinishNode m) = true)
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    PoolHashes (S ++ V4.Proof.segPreN F m) (liftBase (V4.Proof.frameKey F)) := by
  refine ⟨V4.Proof.preApart_sub apart (fun _ h => List.mem_append_left _ h), _, rfl, ?_⟩
  rw [poolPreAt_ofV4]
  exact List.mem_append_right _ (managerFrame_swapPool_hashed hF hfin hsel hm hcf)

/-- The stored view at the return satisfies the interface's bounded tick agreement. -/
theorem SwapCoreReads.viewAgrees {S : List Bytes} {W : Jaune.World} {key : V4.PoolKey} {v : Blanc.CL.PoolView}
    (h : SwapCoreReads S W key v) : V4.Proof.ViewAgreesOn S key (V4.poolView W key) v := by
  simp only [V4.Proof.ViewAgreesOn, V4.poolView]
  exact ⟨h.price, h.tick, h.liquidity, h.growth0, h.growth1, fun t ht => h.ticks ⟨t, ht⟩⟩

/-- Result words and pool-state observations at an internal swap's return. -/
def SwapCallResult (allPre : List Bytes) (W : Jaune.World) (M : Memory) (key : V4.PoolKey)
    (params ptr : U256) (rest : List U256) (mid : Frame.Run.Node) : Prop :=
  let q := swapEntryParams M params
  ∃ (res : Blanc.CL.SwapResult) (fee protocol : U256),
      Blanc.CL.swap (V4.poolView W key) q = .ok res ∧
      mid.start.state.stack = ptr :: fee :: protocol :: swapDeltaWord res.delta :: rest ∧
      (fee.and (Bytes.toU256 [255,255,255])).toNat = res.swapFee ∧ protocol.toNat = res.amountToProtocol ∧
      V4.Proof.ViewAgreesOn allPre key (V4.poolView mid.start.state.world key) res.view ∧
      (∀ t, res.view.ticks t ≠ (V4.poolView W key).ticks t → V4.tickPre key t ∈ allPre) ∧
      SwapCoreFrame allPre key q W mid.start.state.world ∧ SwapCoreMemory M mid.start.state.memory W key params ptr ∧
      SwapCoreListed allPre key (V4.poolView W key) q

/-- The internal swap and its callees, including arithmetic, tick search, and price conversion. -/
private def swapInternalEntry (i : Nat) : Bool :=
  (63 ≤ i && i ≤ 121) || [124, 151, 154, 158, 160, 161, 164, 172, 173, 175, 176, 177,
    178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 201].contains i

private theorem swapInternalClosed (i : Nat) (g : SFunc) (active : swapInternalEntry i = true)
    (found : cert.prog[i]? = some g) : g.internalOnly swapInternalEntry = true := by
  exact SFunc.returnTree_closed (messages := false) (by decide +kernel) i g active found

/-- A later call or finish is necessarily after the internal swap's return. -/
theorem poolSwap_returns_before_boundary {nd m : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd t_4959_c154 endN)
    (hm : m ∈ Frame.Run.spine nd.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    ∃ mid, endN = some mid ∧ m ∈ Frame.Run.spine mid.run :=
  hs.return_before_boundary swapInternalClosed (swapInternalClosed 154 _ (by decide) rfl) hm bound

/-- A returning internal call in a finished manager swap, with the key and finite hash list
fixed by that frame. The model starts in the internal call's actual world and the post-view
is read from the actual caller return. -/
theorem manager_poolSwap_return {F nd m : Frame.Run.Node} {endN : Option Frame.Run.Node} {S : List Bytes}
    {params ptr ret : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : calldataSelector F.start.context.calldata = V4.selSwap)
    (start : nd ∈ Frame.Run.spine F.run) (before : m ∈ Frame.Run.spine nd.run)
    (hcf : (IsCallNode m || IsFinishNode m) = true)
    (hs : SFunc.RunSpine cert nd t_4959_c154 endN)
    (ha : nd.start.context.recipient = V4.manager)
    (stack : nd.start.state.stack = liftBase (V4.Proof.frameKey F) :: params :: ret :: rest)
    (free : nd.start.state.memory.wordAt 64 = ptr)
    (hlo : 96 ≤ params.toNat) (hap : params.toNat + 160 ≤ ptr.toNat)
    (spacing : Blanc.CL.wrapI 24 (nd.start.state.memory.wordAt (params.toNat + 32)).toNat =
      (V4.Proof.frameKey F).tickSpacing)
    (sane : V4.Proof.ViewSane (V4.poolView nd.start.state.world (V4.Proof.frameKey F)))
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    let key := V4.Proof.frameKey F
    let allPre := S ++ V4.Proof.segPreN F m
    let W := nd.start.state.world
    let M := nd.start.state.memory
    ∃ mid, endN = some mid ∧ SwapCallResult allPre W M key params ptr rest mid := by
  intro key allPre W M
  obtain ⟨mid, rfl, finish⟩ := poolSwap_returns_before_boundary hs before hcf
  refine ⟨mid, rfl, ?_⟩
  have hashes := managerFrame_swapPoolHashes hF hfin hsel (mem_spine_trans start before) hcf apart
  simp only [V4.Proof.ViewSane, V4.poolView] at sane
  obtain ⟨hs1, hs2, ht1, ht2, hp0, hp1, hlp⟩ := sane
  refine (poolSwap_segment_spec (P := fun _ => True) (Q := SwapCallResult allPre W M key params ptr rest)
    allPre hs rfl stack (Memory.byteEq_refl _) rfl ha free hlo hap spacing hs1 hs2 ht1 ht2 hp0 hp1 hlp
    hashes start finish hcf (fun _ h => List.mem_append_right _ h) (fun _ _ _ => trivial) ?_).2 _ rfl
  intro nx W' res fee protocol he hc hst hw mem feeEq prot model reads changed frame listed
  unfold SwapCallResult
  rw [hw]
  exact ⟨res, fee, protocol, model, hst, feeEq, prot, reads.viewAgrees, changed, frame, mem, listed⟩


/-- The public swap's call instruction resumes at 0x06db with the model result. The heap,
world and argument words are taken at the outer instruction itself. -/
theorem manager_poolSwap_call_located {F nd m : Frame.Run.Node} {endN : Option Frame.Run.Node} {S : List Bytes}
    {params ptr ret dest : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : calldataSelector F.start.context.calldata = V4.selSwap)
    (start : nd ∈ Frame.Run.spine F.run) (before : m ∈ Frame.Run.spine nd.run)
    (hcf : (IsCallNode m || IsFinishNode m) = true)
    (hs : SFunc.RunSpine cert nd (.callNext 154 t_06db_c236) endN)
    (ha : nd.start.context.recipient = V4.manager)
    (stack : nd.start.state.stack = dest :: liftBase (V4.Proof.frameKey F) :: params :: ret :: rest)
    (free : nd.start.state.memory.wordAt 64 = ptr)
    (hlo : 96 ≤ params.toNat) (hap : params.toNat + 160 ≤ ptr.toNat)
    (spacing : Blanc.CL.wrapI 24 (nd.start.state.memory.wordAt (params.toNat + 32)).toNat =
      (V4.Proof.frameKey F).tickSpacing)
    (sane : V4.Proof.ViewSane (V4.poolView nd.start.state.world (V4.Proof.frameKey F)))
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    ∃ mid, SFunc.RunSpine cert mid t_06db_c236 endN ∧ mid.start.context = nd.start.context ∧
      m ∈ Frame.Run.spine mid.run ∧ mid ∈ Frame.Run.spine nd.run ∧
      SwapCallResult (S ++ V4.Proof.segPreN F m) nd.start.state.world nd.start.state.memory
        (V4.Proof.frameKey F) params ptr rest mid := by
  obtain ⟨nx, mid, d, hn, pb, run, afterNx, afterMid, cont⟩ := hs.internalCall_before_boundary
    swapInternalClosed (g := t_4959_c154) rfl (swapInternalClosed 154 _ (by decide) rfl) before hcf
  have inF := mem_spine_trans start (show nx ∈ Frame.Run.spine nd.run by
    rw [spine_of_parentNext_some hn]
    exact List.mem_cons_of_mem _ (spine_self_mem nx))
  have hm := PopBurn.memory_eq pb
  have hw := PopBurn.world_eq pb
  have st := pb.stack_eq
  rw [stack, List.singleton_append] at st
  have ctx := parentNext_context hn
  obtain ⟨out, eq, result⟩ := manager_poolSwap_return hF hfin hsel inF afterNx hcf run
    (by simpa only [ctx] using ha) (List.cons.inj st).2.symm (by simpa only [hm] using free) hlo hap (by simpa only [hm] using spacing) (by simpa only [hw] using sane) apart
  cases Option.some.inj eq
  have origin : (⟨some nd⟩ : SpineOrigin).At nd := fun a h => by cases Option.some.inj h; exact List.suffix_rfl
  have whereMid := run.returnAt (origin.next hn) nd rfl
  exact ⟨_, cont, run.end_context.1.trans ctx, afterMid, whereMid.subset (spine_self_mem _), by simpa only [hw, hm] using result⟩

/-- Project the located return to its caller state and model result. -/
theorem manager_poolSwap_call {F nd m : Frame.Run.Node} {endN : Option Frame.Run.Node} {S : List Bytes}
    {params ptr ret dest : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : calldataSelector F.start.context.calldata = V4.selSwap)
    (start : nd ∈ Frame.Run.spine F.run) (before : m ∈ Frame.Run.spine nd.run)
    (hcf : (IsCallNode m || IsFinishNode m) = true)
    (hs : SFunc.RunSpine cert nd (.callNext 154 t_06db_c236) endN)
    (ha : nd.start.context.recipient = V4.manager)
    (stack : nd.start.state.stack = dest :: liftBase (V4.Proof.frameKey F) :: params :: ret :: rest)
    (free : nd.start.state.memory.wordAt 64 = ptr)
    (hlo : 96 ≤ params.toNat) (hap : params.toNat + 160 ≤ ptr.toNat)
    (spacing : Blanc.CL.wrapI 24 (nd.start.state.memory.wordAt (params.toNat + 32)).toNat =
      (V4.Proof.frameKey F).tickSpacing)
    (sane : V4.Proof.ViewSane (V4.poolView nd.start.state.world (V4.Proof.frameKey F)))
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    ∃ mid, SFunc.RunSpine cert mid t_06db_c236 endN ∧ mid.start.context = nd.start.context ∧
      m ∈ Frame.Run.spine mid.run ∧
      SwapCallResult (S ++ V4.Proof.segPreN F m) nd.start.state.world nd.start.state.memory
        (V4.Proof.frameKey F) params ptr rest mid := by
  obtain ⟨mid, cont, ctx, later, _, result⟩ := manager_poolSwap_call_located hF hfin hsel start
    before hcf hs ha stack free hlo hap spacing sane apart
  exact ⟨mid, cont, ctx, later, result⟩


end Blanc.Lift.UniswapV4.PoolManager
