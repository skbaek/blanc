import Blanc.Composition.Uniswap.V4.Usdc.UpgraderCarry
import Blanc.Composition.Uniswap.V4.Usdc.PlacePoints
import Blanc.Composition.Uniswap.V4.Usdc.ProxySuccess
import Blanc.Composition.Uniswap.V4.Usdc.ChangeAdminEffect
import Blanc.Chain.DeletionWord
import Blanc.Chain.RootDeletion
import Blanc.Chain.SpawnFinished
import Blanc.Uniswap.V4.Proof.F7BeforeHook

/-! # An upgrader's deletion implies the admin is home

A root can settle an upgrader's deletion only after the upgrader successfully calls
`changeAdmin(usdcAdmin)`. If every admin-slot store in the root writes `usdcAdmin`, the
hand-back survives the rest of the deleting frame and the root's settlement.
-/

namespace Blanc.V4.Usdc.UpgraderDeath

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4.Headline
  Blanc.V4.Usdc Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.ProxyWalk Blanc.V4.Usdc.PlacePoints
  Blanc.V4.Usdc.UpgraderCarry Blanc.Lift

/-- A hand-back to the deployed proxy cannot succeed at entry as a precompile. -/
private theorem handback_runs {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f p pc)) (hn : r.context.block.rules.stateGas = none)
    (hrec : f.message.context.recipient = usdc) (coded : (r.state.world.state.get usdc).code.size ≠ 0)
    (noCallcode : r.getOp ≠ some (.next (.message .callcode)))
    (noDelegate : r.getOp ≠ some (.next (.message .delegatecall))) :
    ∀ res, enter f ≠ .done (.ok res) := by
  obtain ⟨op, hop, spawn⟩ := spawn_opcode hs
  have hkind := (create_recipient_ne hs coded).resolve_right fun h => h hrec
  have route : f.message.disablePrecompiles = false →
      f.message.codeAddress = some f.message.context.recipient := by
    cases op with
    | call => exact Blanc.V4.Proof.call_spawn_codeAddress hn spawn
    | staticcall => exact Blanc.V4.Proof.staticcall_spawn_codeAddress hn spawn
    | callcode => exact (noCallcode hop).elim
    | delegatecall => exact (noDelegate hop).elim
    | create =>
      have h := message_create_kind r.context r.state
      rw [spawn] at h
      cases h.symm.trans hkind
    | create2 =>
      have h := message_create2_kind r.context r.state
      rw [spawn] at h
      cases h.symm.trans hkind
  intro res entry
  have small := Blanc.V4.Proof.enter_done_small route entry
  rw [hrec] at small
  exact (show ¬ usdc.toU256.toNat < 0x200 by decide +kernel) small

/-- An allowed implementation cannot make a non-admin hand-back finish. -/
def ImplAdminMiss (S : UsdcPlaceSetup) : Prop :=
  ∀ t ∈ S.impls, ∀ G : Frame.Run.Node, G.start.Entered → G.start.context.code = S.codeOf t →
    AdminSelector G.start.context → Frame.rawFinished G.exit = false

/-- The proxy holds its runtime at every spine node of a visited frame. -/
private theorem proxy_stored_on_spine {root : TopLevel.Execution} {S : UsdcPlaceSetup}
    (setup : UsdcSetupFacts S) (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    (hent : root.running.Entered) {F x : Frame.Run.Node} (hF : VisitIn (rootNode root) F)
    (hx : x ∈ Frame.Run.spine F.run) : x.start.state.world.state.getCode usdc = S.codeOf usdc := by
  have held := (Root.visit_facts setup hca hent hF).2.2
  exact (spine_keep_code F.run (setup.memberCodes.size_ne usdc List.mem_cons_self)
    (held usdc List.mem_cons_self)).1 x hx

private theorem visit_noStateGas {root : TopLevel.Execution} {S : UsdcPlaceSetup}
    (setup : UsdcSetupFacts S) (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    (hent : root.running.Entered) {F : Frame.Run.Node} (hF : VisitIn (rootNode root) F) :
    F.start.context.block.rules.stateGas = none := by
  rw [(Root.visit_facts setup hca hent hF).2.1]
  exact (hca usdc List.mem_cons_self).noStateGas

private theorem admin_stores_home {root : TopLevel.Execution} {S : UsdcPlaceSetup}
    (P : UsdcRootInputs S [usdcAdmin] root) (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    (hent : root.running.Entered) (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world))
    {F x : Frame.Run.Node} (hF : VisitIn (rootNode root) F) (hx : x ∈ Frame.Run.spine F.run)
    (hs : IsSStoreNode x) (hr : x.start.context.recipient = usdc) (hk : SStoreKey x = usdcAdminSlot.toU256) :
    SStoreVal x = usdcAdmin.toU256 := by
  obtain ⟨a, ha, heq⟩ := Root.admin_stores P hca hent hinv hF hx hs hr hk
  rwa [List.mem_singleton.mp ha] at heq

/-- An upgrader reaches SELFDESTRUCT only after a kept call that actually runs the proxy's
changeAdmin path. -/
private theorem handback_before_destruct {root : TopLevel.Execution} {S : UsdcPlaceSetup}
    {w : UsdcWindow} {codeU : ByteArray} (P : UsdcRootInputs S [usdcAdmin] root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world))
    (hup : RootCodeAt root w.upgrader codeU) (hsize : codeU.size ≠ 0) (hnd : ¬ isValidDelegation codeU)
    (keeps : UpgraderKeeps codeU) (dies : UpgraderDiesAfterHandback w codeU)
    (slots : SlotsInv w (wordsOf w.upgrader root.frame.checkpoint.world))
    (miss : ImplAdminMiss S) (notPre : ∀ t ∈ S.impls, ¬ root.running.context.block.rules.isPrecompile t)
    {F x : Frame.Run.Node} (hF : VisitIn (rootNode root) F) (hr : F.start.context.recipient = w.upgrader)
    (hx : x ∈ Frame.Run.spine F.run) (sd : x.start.getOp = some (.halt .selfdestruct)) :
    ∃ (i j : Nat) (rc : RanAt F i), (Frame.Run.spine F.run)[j]? = some x ∧ i < j ∧
      succeeded rc.made.result = true ∧ rc.childNode.start.context.recipient = usdc ∧
      rc.childNode.start.context.code = proxyCode ∧ selW rc.childNode.start.context = selChangeAdmin ∧
      argW rc.childNode.start.context = usdcAdmin.toU256 ∧
      rc.childNode.start.context.caller.toU256 =
        admW rc.childNode.start.context rc.childNode.start.state.world &&& mask160 := by
  have proxySize := P.memberCodes.size_ne usdc List.mem_cons_self
  obtain ⟨hentU, -, -⟩ := Root.visit_facts P.toUsdcSetupFacts hca hent hF
  have codeU' : F.start.context.code = codeU := by
    obtain ⟨u, hu, -, rfl⟩ := hF
    exact visit_runs_code keeps hsize hnd hup hent u hu hr
  have spineSlots : ∀ z ∈ Frame.Run.spine F.run, SlotsInv w (wordsOf w.upgrader z.start.state.world) := by
    obtain ⟨u, hu, hs, rfl⟩ := hF
    exact upgrader_root_spines (fun _ v h => slotsInv_update v h)
      keeps hsize hnd hup hent slots u hu hs
  obtain ⟨c, hc, hcSp, ⟨i, j, hi, hj, hij⟩, hrecv, hsel, harg, hok⟩ :=
    dies F hentU (visit_noStateGas P.toUsdcSetupFacts hca hent hF) codeU'
      (arrayBound_of_spine hr spineSlots) x hx sd
  have slotsC := spineSlots _ hcSp
  rw [hr] at hrecv harg
  change _ = wordsOf w.upgrader c.site.node.start.state.world (1 : Nat).toU256 &&& mask160 at hrecv
  change _ = wordsOf w.upgrader c.site.node.start.state.world (3 : Nat).toU256 &&& mask160 at harg
  rw [slotsC.1, mask_addr] at hrecv
  rw [slotsC.2.2.1, mask_addr] at harg
  have recv := Address.toU256_inj hrecv
  have ns := keeps F hentU codeU' c.site.node hcSp
  have hnC : c.site.node.start.context.block.rules.stateGas = none := by
    rw [spine_context F.run _ hcSp]
    exact visit_noStateGas P.toUsdcSetupFacts hca hent hF
  obtain ⟨pending, pc, stepC⟩ := Frame.Run.calls_step_spawn hc
  have codedC : (c.site.node.start.state.world.state.get usdc).code.size ≠ 0 := by
    change (c.site.node.start.state.world.state.getCode usdc).size ≠ 0
    rw [proxy_stored_on_spine P.toUsdcSetupFacts hca hent hF hcSp]
    exact proxySize
  obtain ⟨rc, hf, -, kept⟩ := call_ranAt hc hi hj hij hok
    (handback_runs stepC hnC recv codedC ns.2.2 ns.2.1)
  let G := rc.childNode
  have hG : VisitIn (rootNode root) G := visitIn_child hF rc.node_mem rfl
  obtain ⟨hentG, blockG, heldG⟩ := Root.visit_facts P.toUsdcSetupFacts hca hent hG
  have ctxG : G.start.context = c.child.message.context := by
    change rc.cr.context = _
    rw [Frame.enter_run_context rc.entered, hf]
  have recvG : G.start.context.recipient = usdc := by rw [ctxG]; exact recv
  have selG : selW G.start.context = selChangeAdmin := by rw [ctxG]; exact hsel
  have codeG : G.start.context.code = proxyCode := by
    rw [ctxG]
    exact spawn_code_at_recipient stepC hnC recv
      (P.proxyOf ▸ proxySize) ((proxy_stored_on_spine P.toUsdcSetupFacts hca hent hF hcSp).trans P.proxyOf)
      (P.proxyOf ▸ P.memberCodes.not_designator usdc List.mem_cons_self)
      (fun _ => ns.2.2) (fun _ => ns.2.1)
  have finG : Frame.rawFinished G.exit = true :=
    Frame.finished_of_settlementCommits ((succeeded_bind_settle rc.f rc.raw).symm.trans kept)
  have invG : UsdcInv S.impls S.admins (wordsOf usdc G.start.state.world) := by
    obtain ⟨visitG, hvisitG, -, hvG⟩ := hG
    exact hvG ▸ (Root.visits_at_root P hca hent hinv _ hvisitG).1
  obtain ⟨t, ht, htWord⟩ := invG.1
  have implG : implW G.start.context G.start.state.world = t.toU256 := by
    unfold implW
    rw [recvG]
    exact htWord
  have codeT := heldG t (List.mem_cons_of_mem _ (P.implsMembers t ht))
  have callerG := ProxySuccess.proxy_caller_admin_at codeG hentG (visit_noStateGas P.toUsdcSetupFacts hca hent hG) (.inl selG) finG
    implG (by rw [blockG]; exact notPre t ht)
    (codeT ▸ P.memberCodes.not_designator t (List.mem_cons_of_mem _ (P.implsMembers t ht)))
    (fun V ent code sel => miss t ht V ent (code.trans codeT) sel)
  exact ⟨i, j, rc, hj, hij, kept, recvG, codeG, selG, by rw [ctxG, harg], callerG⟩

/-- A committed deletion of the upgrader leaves the USDC admin word at its home address. -/
theorem death_home {root : TopLevel.Execution} {S : UsdcPlaceSetup} {w : UsdcWindow} {codeU : ByteArray}
    (P : UsdcRootInputs S [usdcAdmin] root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world))
    (hup : RootCodeAt root w.upgrader codeU) (hsize : codeU.size ≠ 0) (hnd : ¬ isValidDelegation codeU)
    (keeps : UpgraderKeeps codeU) (dies : UpgraderDiesAfterHandback w codeU)
    (slots : SlotsInv w (wordsOf w.upgrader root.frame.checkpoint.world))
    (miss : ImplAdminMiss S)
    (notPre : ∀ t ∈ S.impls, ¬ root.running.context.block.rules.isPrecompile t)
    (fresh : w.upgrader ∉ root.running.state.selfDestructs)
    (del : w.upgrader ∈ settledDeleting root) :
    wordsOf usdc (settledWorld root) usdcAdminSlot.toU256 = usdcAdmin.toU256 := by
  have codeRoot := hca usdc List.mem_cons_self
  have proxySize := P.memberCodes.size_ne usdc List.mem_cons_self
  have hn := codeRoot.noStateGas
  have hnVisit : ∀ F, VisitIn (rootNode root) F → F.start.context.block.rules.stateGas = none :=
    fun _ => visit_noStateGas P.toUsdcSetupFacts hca hent
  have stored : ∀ F, VisitIn (rootNode root) F → ∀ x ∈ Frame.Run.spine F.run,
      x.start.state.world.state.getCode usdc = S.codeOf usdc :=
    fun _ hF _ => proxy_stored_on_spine P.toUsdcSetupFacts hca hent hF
  have stores : ∀ F, VisitIn (rootNode root) F → ∀ x ∈ Frame.Run.spine F.run,
      IsSStoreNode x → x.start.context.recipient = usdc → SStoreKey x = usdcAdminSlot.toU256 →
      SStoreVal x = usdcAdmin.toU256 :=
    fun _ hF _ => admin_stores_home P hca hent hinv hF
  refine root_deletion_word hn fresh codeRoot.depositOther ?_ ?_ ?_ ?_ del
  · intro v hv
    obtain ⟨u, hu, hfs, -, hsp, -⟩ := root_visit_on_spine codeRoot.pcZero hv
    change (v.node.start.state.world.state.getCode usdc).size ≠ 0
    rw [stored u.node ⟨u, hu, hfs, rfl⟩ v.node hsp]
    exact proxySize
  · intro v hv st hr hk
    obtain ⟨u, hu, hfs, -, hsp, -⟩ := root_visit_on_spine codeRoot.pcZero hv
    exact stores u.node ⟨u, hu, hfs, rfl⟩ v.node hsp st hr hk
  · intro v hv hr sd
    obtain ⟨u, hu, hfs, -, hsp, hctx⟩ := root_visit_on_spine codeRoot.pcZero hv
    have hU : VisitIn (rootNode root) u.node := ⟨u, hu, hfs, rfl⟩
    have hrU : u.node.start.context.recipient = w.upgrader :=
      (congrArg CallContext.recipient hctx).symm.trans hr
    obtain ⟨i, j, rc, hj, hij, kept, recvG, codeG, selG, argG, callerG⟩ :=
      handback_before_destruct P hca hent hinv hup hsize hnd keeps dies slots miss notPre hU hrU hsp sd
    let G := rc.childNode
    have hG : VisitIn (rootNode root) G := visitIn_child hU rc.node_mem rfl
    have hentG := (Root.visit_facts P.toUsdcSetupFacts hca hent hG).1
    have finG : Frame.rawFinished G.exit = true :=
      Frame.finished_of_settlementCommits ((succeeded_bind_settle rc.f rc.raw).symm.trans kept)
    have codedG : ∀ n ∈ Frame.Run.spine G.run,
        (n.start.state.world.state.getCode G.start.context.recipient).size ≠ 0 := by
      intro n hn
      rw [recvG, stored G hG n hn]
      exact proxySize
    have rcCoded : (rc.r.state.world.state.get usdc).code.size ≠ 0 := by
      change (rc.node.start.state.world.state.getCode usdc).size ≠ 0
      exact (stored _ hU _ rc.node_mem) ▸ proxySize
    obtain ⟨e, raw, back⟩ := rc.returned_kept rcCoded kept
    have wordG := ChangeAdminEffect.changeAdmin_effect codeG hentG (hnVisit _ hG) selG callerG codedG e raw finG
    rw [recvG, argG] at wordG
    have nextWord : wordsOf usdc rc.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256 :=
      (congrFun (words_eq_of_storage back.storage) usdcAdminSlot.toU256).trans wordG
    have nextCode : (rc.state.world.state.getCode usdc).size ≠ 0 := by
      have next := List.mem_of_getElem? rc.next_onSpine
      exact (stored _ hU _ next) ▸ proxySize
    exact spine_suffix_word hnVisit stores hU rc.next_onSpine hj (by omega) nextCode nextWord
  · intro v hv hs hvWord
    have frame : VisitIn (rootNode root) v.node := ⟨v, hv, hs, rfl⟩
    have visit : OnVisit (rootNode root) v.node := ⟨_, frame, spine_self_mem _⟩
    have code := stored _ frame _ (spine_self_mem _)
    exact (place_carry_frameD (onVisit_word_rules hnVisit stores) proxySize v.node visit code hvWord).2.1

/-- If the admin word starts at home and every admin-slot write in the root targets home, every
frame's spine and the root's settled world keep it there. -/
theorem home_at_root {root : TopLevel.Execution} {S : UsdcPlaceSetup}
    (P : UsdcRootInputs S [usdcAdmin] root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world))
    (home : wordsOf usdc root.frame.checkpoint.world usdcAdminSlot.toU256 = usdcAdmin.toU256) :
    (wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256 ∧
      ∀ F, VisitIn (rootNode root) F → ∀ x ∈ Frame.Run.spine F.run,
        wordsOf usdc x.start.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256) ∧
    wordsOf usdc (settledWorld root) usdcAdminSlot.toU256 = usdcAdmin.toU256 := by
  let Inv : (U256 → U256) → Prop := fun wd => wd usdcAdminSlot.toU256 = usdcAdmin.toU256
  let top := rootNode root
  have code := hca usdc List.mem_cons_self
  have size := P.memberCodes.size_ne usdc List.mem_cons_self
  have own : OnVisit top top := ⟨top, visitIn_self top, spine_self_mem top⟩
  have rules : PlaceRulesD usdc Inv (OnVisit top) :=
    onVisit_word_rules (fun _ => visit_noStateGas P.toUsdcSetupFacts hca hent)
      (fun _ hF _ => admin_stores_home P hca hent hinv hF)
  have all : DescendAll usdc Inv (OnVisit top) := by
    intro F hF _ x hx G hG
    obtain ⟨T, hT, sp⟩ := hF
    exact ⟨G, visitIn_child hT (CallView.spine_mem_trans sp hx) hG, spine_self_mem G⟩
  have running : Inv (wordsOf usdc root.running.state.world) :=
    Root.running_inv P.toUsdcSetupFacts hca home
  have vis := visits_placeD rules all size top own code.entry running
  refine ⟨⟨running, ?_⟩, ?_⟩
  · intro F hF
    obtain ⟨u, hu, hs, rfl⟩ := hF
    have stored := proxy_stored_on_spine P.toUsdcSetupFacts hca hent ⟨u, hu, hs, rfl⟩ (spine_self_mem u.node)
    exact (place_carry_frameD rules size u.node ((vis u hu).2 hs) stored (vis u hu).1).1
  · unfold settledWorld
    split
    · rename_i o g m w sub tr success
      change root.outcome >>= settle root.frame = _ at success
      obtain ⟨e, raw, settled⟩ := Except.bind_eq_ok success
      have finished : Frame.rawFinished root.outcome = true :=
        Frame.finished_of_settlementCommits (Frame.settlementCommits_iff.mpr ⟨_, _, _, _, _, _, success⟩)
      rw [words_eq_of_storage ((settle_world settled).2 usdc code.depositOther).storage]
      exact (place_carry_frameD rules size top own code.entry running).2.1 e raw finished
    · exact home

/-- With admin control at home and no frame from the home admin, the upgrader cannot delete
itself. A successful hand-back would have to come from the admin at its child frame's entry. -/
theorem alive_not_deleting_at_home {root : TopLevel.Execution} {S : UsdcPlaceSetup} {w : UsdcWindow}
    {codeU : ByteArray} (P : UsdcRootInputs S [usdcAdmin] root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root) (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world))
    (hup : RootCodeAt root w.upgrader codeU) (hsize : codeU.size ≠ 0) (hnd : ¬ isValidDelegation codeU)
    (keeps : UpgraderKeeps codeU) (dies : UpgraderDiesAfterHandback w codeU)
    (slots : SlotsInv w (wordsOf w.upgrader root.frame.checkpoint.world))
    (miss : ImplAdminMiss S) (notPre : ∀ t ∈ S.impls, ¬ root.running.context.block.rules.isPrecompile t)
    (fresh : w.upgrader ∉ root.running.state.selfDestructs)
    (home : wordsOf usdc root.frame.checkpoint.world usdcAdminSlot.toU256 = usdcAdmin.toU256)
    (noAdmin : ∀ F, VisitIn (rootNode root) F → F.start.context.recipient = usdc →
      F.start.context.caller ≠ usdcAdmin) : w.upgrader ∉ settledDeleting root := by
  have hc := hca usdc List.mem_cons_self
  have homeSpine := (home_at_root P hca hent hinv home).1.2
  refine root_not_deleting hc.noStateGas fresh fun v hv hr sd => ?_
  obtain ⟨u, hu, hs, -, hsp, hctx⟩ := root_visit_on_spine hc.pcZero hv
  have hF : VisitIn (rootNode root) u.node := ⟨u, hu, hs, rfl⟩
  have hrF := (congrArg CallContext.recipient hctx).symm.trans hr
  obtain ⟨i, j, rc, -, -, -, recv, -, -, -, caller⟩ :=
    handback_before_destruct P hca hent hinv hup hsize hnd keeps dies slots miss notPre hF hrF hsp sd
  let G := rc.childNode
  have hG : VisitIn (rootNode root) G := visitIn_child hF rc.node_mem rfl
  have homeG := homeSpine G hG G (spine_self_mem G)
  unfold admW at caller
  rw [recv, show (G.start.state.world.state.get usdc).storage.get usdcAdminSlot.toU256 =
    usdcAdmin.toU256 from homeG, mask_addr] at caller
  exact noAdmin G hG recv (Address.toU256_inj caller)

/-- The admin's opening root executes the proxy's childless changeAdmin path, so it cannot delete
the upgrader. -/
theorem opening_root_not_deleting {root : TopLevel.Execution} {C : ByteArray} {w : UsdcWindow}
    (code : RootCodeAt root usdc C) (proxy : C = proxyCode) (hent : root.running.Entered)
    (call : CallsUsdc root.running.context selChangeAdmin w.upgrader)
    (sender : root.running.context.caller = usdcAdmin)
    (home : wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256)
    (separate : usdc ≠ w.upgrader) (fresh : w.upgrader ∉ root.running.state.selfDestructs) :
    w.upgrader ∉ settledDeleting root := by
  let F := rootNode root
  have onAdmin : F.start.context.caller.toU256 = admW F.start.context F.start.state.world &&& mask160 := by
    change root.running.context.caller.toU256 = admW root.running.context root.running.state.world &&& mask160
    unfold admW
    rw [sender, call.1]
    change usdcAdmin.toU256 = wordsOf usdc root.running.state.world usdcAdminSlot.toU256 &&& mask160
    rw [home, mask_addr]
  have hcode := (code.executes call.1).trans proxy
  have noSpawn : ∀ x ∈ Frame.Run.spine F.run, ∀ f p pc, step x.start ≠ .ok (.spawn f p pc) := by
    intro x hx f p pc hs
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    have guard := proxy_frame (F := F) hcode hent x hx
    rcases guard.2.1 op hop with rfl | rfl
    · exact sel_ne.2 (call.2.1.symm.trans (guard.2.2.2.1 hop).2.1)
    · exact (guard.2.2.2.2 hop).1 onAdmin
  refine root_not_deleting code.noStateGas fresh fun v hv hr _ => ?_
  have hsp := visit_mem_spine_of_noSpawn F.run noSpawn hv
  have ctx := spine_context F.run v.node hsp
  exact separate (call.1.symm.trans ((congrArg CallContext.recipient ctx).symm.trans hr))

/-- A retained upgrader has the same slot invariant in its root's settled world. -/
theorem upgrader_settled_slots {root : TopLevel.Execution} {w : UsdcWindow} {codeU : ByteArray}
    (keeps : UpgraderKeeps codeU) (hsz : codeU.size ≠ 0) (hnd : ¬ isValidDelegation codeU)
    (hup : RootCodeAt root w.upgrader codeU) (hent : root.running.Entered)
    (slots : SlotsInv w (wordsOf w.upgrader root.frame.checkpoint.world)) :
    SlotsInv w (wordsOf w.upgrader (settledWorld root)) := by
  unfold settledWorld
  split
  · rename_i o g m w' sub tr success
    change root.outcome >>= settle root.frame = _ at success
    obtain ⟨e, raw, settled⟩ := Except.bind_eq_ok success
    have finished : Frame.rawFinished root.outcome = true :=
      Frame.finished_of_settlementCommits (Frame.settlementCommits_iff.mpr ⟨_, _, _, _, _, _, success⟩)
    rw [words_eq_of_storage ((settle_world settled).2 w.upgrader hup.depositOther).storage]
    exact (upgrader_slots_carry keeps hsz hnd hup hent slots).2 e raw finished
  · exact slots

end Blanc.V4.Usdc.UpgraderDeath
