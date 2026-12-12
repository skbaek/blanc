import Blanc.Chain.PlaceVisitsD
import Blanc.Chain.DelegateRouted
import Blanc.Chain.DelegateSpine
import Blanc.Chain.PlaceRange
import Blanc.Chain.CodeHistoryFrame
import Blanc.Chain.WordsHistoryMessage
import Blanc.Uniswap.V4.Usdc.UpgraderKeepsV2
import Blanc.Uniswap.V4.Usdc.UpgraderKeepsV2_1

/-! # The upgrader's storage words and code through one root

Goal `blanc-uniswap-line-v1`, the USDC upgraders (part (iii), the root-level carry). An upgrader
self-destructs after handing USDC administration back, so its frames may end at a `SELFDESTRUCT`;
`Chain.PlaceVisitsD` carries a property of its words through such frames. Within one root in which
the upgrader holds its code `codeU` where the root is entered:

* every frame running as the upgrader runs `codeU` (`frame_visit_member_code_routed` with the
  upgrader as the only member: `UpgraderKeeps` says its code delegates nowhere);
* every `SSTORE` into the upgrader writes key 0 (`UpgraderKeeps`), so a property of its words that
  ignores key 0 holds at every visit of the root, rolled-back frames included, and where the root
  finishes (`upgrader_root_carry`).

The specialisation (`upgrader_slots_carry`): slots 1, 2 and 3 (USDC, the window's next
implementation, `usdcAdmin`) and the array length in slot 5 for V2.2. `liftedUpgraderCode` names the three lifted upgraders' runtimes by
window, and `liftedUpgraderCode_keeps` discharges `UpgraderKeeps` for each from the lifts.

The ordering argument (the upgrader's deletion comes after its hand-back) is not here.
-/

namespace Blanc.V4.Usdc.UpgraderCarry

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4.Headline
  Blanc.V4.Usdc.ProxyWindows

/-! ## 1. Frames running as the upgrader run its code -/

section

variable {upg : Address} {codeU : ByteArray} {root : TopLevel.Execution}

/-- The upgrader as a one-member set. -/
theorem memberCodes_one (hsz : codeU.size ≠ 0) (hnd : ¬ isValidDelegation codeU) :
    MemberCodes [upg] (fun _ => codeU) :=
  ⟨fun _ _ => hsz, fun _ _ => hnd⟩

/-- **Every visit of the root running as the upgrader executes its code**, where the upgrader holds
`codeU` as the root is entered. -/
theorem visit_runs_code (keeps : UpgraderKeeps codeU) (hsz : codeU.size ≠ 0)
    (hnd : ¬ isValidDelegation codeU) (code : RootCodeAt root upg codeU)
    (hent : root.running.Entered) :
    ∀ v ∈ root.run.visits, v.node.start.context.recipient = upg → v.node.start.context.code = codeU := by
  have hstore : CodesHeld [upg] (fun _ => codeU) root.running.state.world.state := fun b hb => by
    rw [List.mem_singleton.mp hb]
    exact code.entry
  have hctx : root.running.context.recipient ∈ [upg] →
      RunsMemberCode [upg] (fun _ => codeU) root.running.context := fun h =>
    ⟨upg, List.mem_singleton_self _, code.executes (List.mem_singleton.mp h)⟩
  have routed : MemberRouted [upg] (fun _ => codeU) root.run.visits := by
    intro v hv _ hcode child p pc _ hop
    obtain ⟨u, hu, hfs, -, hsp, hctxEq⟩ := root_visit_on_spine code.pcZero hv
    have hentU := Frame.Run.visits_entered root.run hent hu hfs
    obtain ⟨c, -, hcc⟩ := hcode
    have hk := keeps u.node hentU (hctxEq ▸ hcc) v.node hsp
    rcases hop with h | h
    · exact absurd h hk.2.1
    · exact absurd h hk.2.2
  intro v hv hrec
  obtain ⟨ev, hev, hx⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit => cases hx
  | visit w =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hx
    subst w
    obtain ⟨c, -, hcc⟩ := frame_visit_member_code_routed (memberCodes_one hsz hnd) root.run
      code.noStateGas hstore hctx [] true true [] 0 routed hev (by rw [hrec]; exact List.mem_singleton_self _)
    exact hcc

/-! ## 2. The place rules -/

/-- **The place rules for the upgrader's words at a root**: frames among the root's visits, a
property that ignores key 0. -/
theorem rules_at_root {Inv : (U256 → U256) → Prop} (hInv : ∀ wd v, Inv wd → Inv (Function.update wd 0 v))
    (keeps : UpgraderKeeps codeU) (hsz : codeU.size ≠ 0) (hnd : ¬ isValidDelegation codeU)
    (code : RootCodeAt root upg codeU) (hent : root.running.Entered) :
    PlaceRulesD upg Inv (VisitIn (rootNode root)) ∧ DescendAll upg Inv (VisitIn (rootNode root)) := by
  have runs := visit_runs_code keeps hsz hnd code hent
  refine ⟨⟨fun {F} {i} c frm upTo hrec st => ?_, fun {F} frm => ?_,
    fun {F} {i} c frm _ _ _ => visitIn_child frm c.node_mem rfl⟩,
    fun _ frm _ _ hn _ hG => visitIn_child frm hn hG⟩
  · obtain ⟨u, hu, hfs, rfl⟩ := frm
    have member : nextNode c ∈ Frame.Run.spine u.node.run := List.mem_of_getElem? c.onSpine
    have ctxEq : c.r.context = u.node.start.context := spine_context u.node.run (nextNode c) member
    have hcodeU := runs u hu (ctxEq ▸ hrec)
    have hentU := Frame.Run.visits_entered root.run hent hu hfs
    rw [(keeps u.node hentU hcodeU (nextNode c) member).1 st]
    exact hInv _ _ (upTo i (Nat.le_refl i) (nextNode c) c.onSpine)
  · obtain ⟨u, hu, -, rfl⟩ := frm
    rw [Frame.Run.visits_block root.run hu]
    exact code.noStateGas

/-- The upgrader's words where the root is entered are its words at the root's checkpoint. -/
theorem running_words (hsz : codeU.size ≠ 0) (code : RootCodeAt root upg codeU) :
    wordsOf upg root.running.state.world = wordsOf upg root.frame.checkpoint.world := by
  have hcp : (root.frame.checkpoint.world.state.get upg).code.size ≠ 0 := by
    change (root.frame.checkpoint.world.state.getCode upg).size ≠ 0
    rw [code.checkpoint]
    exact hsz
  have kent := (enterWith_keeps_account upg root.frame root.frame.checkpoint (Or.inr hcp)
    code.depositOther).1 root.running root.entered
  funext x
  unfold wordsOf
  rw [kent.storage]

/-! ## 3. The carry -/

/-- **The upgrader's root-level carry.** In a root entered fresh where the upgrader `upg` holds
`codeU` (nonempty, no delegation designator, `UpgraderKeeps`), a property `Inv` of its words that
ignores key 0 and holds at the root's checkpoint holds at every visit of the root, rolled-back
frames included, and where the root finishes; the upgrader holds `codeU` at every visit, and every
frame running as the upgrader runs `codeU`. -/
theorem upgrader_root_carry {Inv : (U256 → U256) → Prop}
    (hInv : ∀ wd v, Inv wd → Inv (Function.update wd 0 v))
    (keeps : UpgraderKeeps codeU) (hsz : codeU.size ≠ 0) (hnd : ¬ isValidDelegation codeU)
    (code : RootCodeAt root upg codeU) (hent : root.running.Entered)
    (start : Inv (wordsOf upg root.frame.checkpoint.world)) :
    (∀ v ∈ root.run.visits, Inv (wordsOf upg v.node.start.state.world) ∧
      v.node.start.state.world.state.getCode upg = codeU ∧
      (v.node.start.context.recipient = upg → v.node.start.context.code = codeU)) ∧
    ∀ e, root.outcome = .ok e → Frame.rawFinished root.outcome = true →
      Inv (wordsOf upg e.state.world) := by
  obtain ⟨rules, all⟩ := rules_at_root hInv keeps hsz hnd code hent
  have startR : Inv (wordsOf upg root.running.state.world) := by
    rw [running_words hsz code]
    exact start
  have vis := visits_placeD rules all hsz (rootNode root) (visitIn_self _) code.entry startR
  have runs := visit_runs_code keeps hsz hnd code hent
  refine ⟨fun v hv => ⟨(vis v hv).1, ?_, runs v hv⟩,
    (place_carry_frameD rules hsz (rootNode root) (visitIn_self _) code.entry startR).2.1⟩
  obtain ⟨ev, hev, hx⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit => cases hx
  | visit w =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hx
    subst w
    exact (frame_events_keep_code root.run hsz code.entry [] true true [] 0).2 (.visit v) hev 0 false []

/-- **`Inv` along the spine of every frame of the root**, for the call sites the window facts read:
every node of the spine of a frame among the root's visits sees `Inv` of the upgrader's words. -/
theorem upgrader_root_spines {Inv : (U256 → U256) → Prop}
    (hInv : ∀ wd v, Inv wd → Inv (Function.update wd 0 v))
    (keeps : UpgraderKeeps codeU) (hsz : codeU.size ≠ 0) (hnd : ¬ isValidDelegation codeU)
    (code : RootCodeAt root upg codeU) (hent : root.running.Entered)
    (start : Inv (wordsOf upg root.frame.checkpoint.world)) :
    ∀ u ∈ root.run.visits, u.frameStart = true →
      ∀ n ∈ Frame.Run.spine u.node.run, Inv (wordsOf upg n.start.state.world) := by
  intro u hu hfs
  obtain ⟨rules, -⟩ := rules_at_root hInv keeps hsz hnd code hent
  obtain ⟨vis, -⟩ := upgrader_root_carry hInv keeps hsz hnd code hent start
  obtain ⟨hI, hC, -⟩ := vis u hu
  exact (place_carry_frameD rules hsz u.node ⟨u, hu, hfs, rfl⟩ hC hI).1

end

/-! ## 4. The upgrader's slots -/

/-- **The upgrader's slots in window `w`**: slot 1 USDC, slot 2 the next implementation, slot 3
`usdcAdmin`, and for V2.2 the array length at slot 5. -/
def SlotsInv (w : UsdcWindow) (wd : U256 → U256) : Prop :=
  wd (1 : Nat).toU256 = usdc.toU256 ∧ wd (2 : Nat).toU256 = w.new.toU256 ∧
    wd (3 : Nat).toU256 = usdcAdmin.toU256 ∧
    (w.new = usdcImpl → wd (5 : Nat).toU256 = (206 : Nat).toU256)

theorem slotsInv_update {w : UsdcWindow} {wd : U256 → U256} (v : U256) (h : SlotsInv w wd) :
    SlotsInv w (Function.update wd 0 v) := by
  have h1 : (1 : Nat).toU256 ≠ (0 : U256) := by decide +kernel
  have h2 : (2 : Nat).toU256 ≠ (0 : U256) := by decide +kernel
  have h3 : (3 : Nat).toU256 ≠ (0 : U256) := by decide +kernel
  have h5 : (5 : Nat).toU256 ≠ (0 : U256) := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne h1]; exact h.1
  · rw [Function.update_of_ne h2]; exact h.2.1
  · rw [Function.update_of_ne h3]; exact h.2.2.1
  · rw [Function.update_of_ne h5]; exact h.2.2.2

/-- Read the upgrader's initial invariant from the block immediately before the window. -/
theorem slotsInv_before {hist : History} {n0 : Nat} {codeOf : Address → ByteArray}
    {uc : UsdcWindow → ByteArray} (P : UsdcWindowPremises hist n0 codeOf uc)
    {w : UsdcWindow} (hw : w ∈ usdcWindows) (i : w.opens - 1 - n0 < hist.runs.length) :
    WordsHold (SlotsInv w) (hist.runs[w.opens - 1 - n0].post.state.get w.upgrader).storage := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := P.upgraderSlots w hw
  refine ⟨h1, h2, h3, fun h => ?_⟩
  obtain ⟨_, h5⟩ := P.upgraderArrayLength w hw h
  exact h5

/-- The frame's own storage is the upgrader's, so the invariant supplies its array bound. -/
theorem arrayBound_of_spine {F : Frame.Run.Node} {w : UsdcWindow}
    (recipient : F.start.context.recipient = w.upgrader)
    (sp : ∀ z ∈ Frame.Run.spine F.run, SlotsInv w (wordsOf w.upgrader z.start.state.world)) :
    UpgraderArrayBound w F := by
  intro h z hz
  rw [recipient]
  change (wordsOf w.upgrader z.start.state.world (5 : Nat).toU256).toNat ≤ 2 ^ 32
  rw [(sp z hz).2.2.2 h]
  decide +kernel

/-- **The upgrader's slots through one root.** `upgrader_root_carry` for `SlotsInv w`. -/
theorem upgrader_slots_carry {w : UsdcWindow} {codeU : ByteArray} (keeps : UpgraderKeeps codeU)
    (hsz : codeU.size ≠ 0) (hnd : ¬ isValidDelegation codeU) {root : TopLevel.Execution}
    (code : RootCodeAt root w.upgrader codeU) (hent : root.running.Entered)
    (start : SlotsInv w (wordsOf w.upgrader root.frame.checkpoint.world)) :
    (∀ v ∈ root.run.visits, SlotsInv w (wordsOf w.upgrader v.node.start.state.world) ∧
      v.node.start.state.world.state.getCode w.upgrader = codeU ∧
      (v.node.start.context.recipient = w.upgrader → v.node.start.context.code = codeU)) ∧
    ∀ e, root.outcome = .ok e → Frame.rawFinished root.outcome = true →
      SlotsInv w (wordsOf w.upgrader e.state.world) :=
  upgrader_root_carry (fun _ v h => slotsInv_update v h) keeps hsz hnd code hent start

/-! ## 5. The lifted upgraders -/

/-- **The lifted upgraders' runtimes by window**: the V2 upgrader for the window into v2, the V2.1
upgrader for the window into v2.1, the V2.2 upgrader otherwise (the window into v2.2). -/
def liftedUpgraderCode (w : UsdcWindow) : ByteArray :=
  if w.new = usdcImplV2 then Blanc.Lift.Usdc.UpgraderV2.code
  else if w.new = usdcImplV21 then Blanc.Lift.Usdc.UpgraderV2_1.code
  else Blanc.Lift.Usdc.UpgraderV2_2.code

/-- **`UpgraderKeeps` for every window's lifted upgrader**, from the three lifts. -/
theorem liftedUpgraderCode_keeps (w : UsdcWindow) : UpgraderKeeps (liftedUpgraderCode w) := by
  unfold liftedUpgraderCode
  split
  · exact UpgraderConduct.V2.upgraderV2_keeps
  · split
    · exact UpgraderConduct.V2_1.upgraderV2_1_keeps
    · exact UpgraderConduct.upgraderV2_2_keeps

theorem liftedUpgraderCode_size (w : UsdcWindow) : (liftedUpgraderCode w).size ≠ 0 := by
  unfold liftedUpgraderCode
  split
  · decide +kernel
  · split
    · decide +kernel
    · decide +kernel

theorem liftedUpgraderCode_not_designator (w : UsdcWindow) :
    ¬ isValidDelegation (liftedUpgraderCode w) := by
  unfold liftedUpgraderCode
  split
  · decide +kernel
  · split
    · decide +kernel
    · decide +kernel

/-- **The lifted upgrader's slots through one root**: `upgrader_slots_carry` with `UpgraderKeeps`,
size and designator discharged for the window's lifted runtime. -/
theorem lifted_slots_carry (w : UsdcWindow) {root : TopLevel.Execution}
    (code : RootCodeAt root w.upgrader (liftedUpgraderCode w)) (hent : root.running.Entered)
    (start : SlotsInv w (wordsOf w.upgrader root.frame.checkpoint.world)) :
    (∀ v ∈ root.run.visits, SlotsInv w (wordsOf w.upgrader v.node.start.state.world) ∧
      v.node.start.state.world.state.getCode w.upgrader = liftedUpgraderCode w ∧
      (v.node.start.context.recipient = w.upgrader → v.node.start.context.code = liftedUpgraderCode w)) ∧
    ∀ e, root.outcome = .ok e → Frame.rawFinished root.outcome = true →
      SlotsInv w (wordsOf w.upgrader e.state.world) :=
  upgrader_slots_carry (liftedUpgraderCode_keeps w) (liftedUpgraderCode_size w)
    (liftedUpgraderCode_not_designator w) code hent start

end Blanc.V4.Usdc.UpgraderCarry
