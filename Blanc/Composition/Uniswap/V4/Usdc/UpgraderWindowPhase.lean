import Blanc.Composition.Uniswap.V4.Usdc.UpgraderDeath
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderPhase
import Blanc.Chain.PlaceJoint
import Blanc.Chain.SettleKept

/-! # The upgrader's phase through a window

The USDC place carry and the upgrader's lifetime depend on each other. Carry both through
the actual sequence of roots. Before the opening root the upgrader is alive and the admin
is home. The opening call keeps the upgrader alive. Later, a deleting root itself proves the
admin is home, and only the home word needs to be carried from then on.
-/

namespace Blanc.V4.Usdc.UpgraderWindowPhase

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4.Headline Blanc.V4.Usdc
  Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.ProxyWalk Blanc.V4.Usdc.PlacePoints
  Blanc.V4.Usdc.WindowAssembly Blanc.V4.Usdc.UpgraderCarry Blanc.V4.Usdc.UpgraderDeath
  Blanc.V4.Usdc.UpgraderPhase

/-- Each deployed window lies inside the proxy range and has a distinct upgrader address. -/
theorem window_bounds :
    ∀ w ∈ usdcWindows, proxyFrom < w.opens ∧ w.opens ≤ w.closes ∧ w.closes ≤ proxyTo ∧ usdc ≠ w.upgrader := by
  decide +kernel

/-- There is no second window opener between a window's opening and closing blocks. -/
theorem unique_open {w v : UsdcWindow} (hw : w ∈ usdcWindows) (hv : v ∈ usdcWindows)
    (hlo : w.opens ≤ v.opens) (hhi : v.opens ≤ w.closes) : v = w := by
  rw [usdcWindows_eq] at hw hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hv
  rcases hw with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | rfl
    | exfalso
      first | exact (show ¬ _ by decide +kernel) hlo | exact (show ¬ _ by decide +kernel) hhi

/-- A root whose own message is from the home admin to USDC. In the window, the admin
premises identify it as the opening changeAdmin root. -/
def Opening (root : TopLevel.Execution) : Prop :=
  root.running.context.recipient = usdc ∧ root.running.context.caller = usdcAdmin

private theorem opening_frame {hist : History} {n0 j : Nat} {w : UsdcWindow}
    (hn0 : n0 ≤ proxyFrom) (sends : AdminSends hist n0) (top : AdminFrameAtRoot hist n0)
    (hw : w ∈ usdcWindows) {r : Block.Run hist.cfg} (hr : hist.runs[j]? = some r)
    (lo : w.opens - n0 ≤ j) (hi : j ≤ w.closes - n0) {root : TopLevel.Execution}
    (hroot : root ∈ r.body.executions) {u : Frame.Run.Visit}
    (hu : u ∈ root.run.visits) (hs : u.frameStart = true)
    (hrec : u.node.start.context.recipient = usdc) (hcaller : u.node.start.context.caller = usdcAdmin) :
    j = w.opens - n0 ∧ Opening root ∧ CallsUsdc root.running.context selChangeAdmin w.upgrader := by
  obtain ⟨afterSeed, ordered, bound, -⟩ := window_bounds w hw
  have send := sends (n0 + j) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at send
  obtain ⟨v, hv, block, sent⟩ := send r hr root hroot u hu hs hrec hcaller
  have same := unique_open hw hv (by omega) (by omega)
  subst v
  have hej : j = w.opens - n0 := by omega
  have ctx := top w hw r (hej ▸ hr) root hroot u hu hs hrec hcaller
  rw [ctx] at sent hcaller
  exact ⟨hej, ⟨sent.1, hcaller⟩, sent⟩

private theorem own_visit (root : TopLevel.Execution) :
    ∃ u ∈ root.run.visits, u.frameStart = true ∧ u.node.start = root.running := by
  obtain ⟨u, hu, hs, he⟩ := visitIn_self (rootNode root)
  exact ⟨u, hu, hs, congrArg Frame.Run.Node.start he⟩

private theorem opening_call {hist : History} {n0 j : Nat} {w : UsdcWindow}
    (hn0 : n0 ≤ proxyFrom) (sends : AdminSends hist n0) (top : AdminFrameAtRoot hist n0)
    (hw : w ∈ usdcWindows) {r : Block.Run hist.cfg} (hr : hist.runs[j]? = some r)
    (lo : w.opens - n0 ≤ j) (hi : j ≤ w.closes - n0) {root : TopLevel.Execution}
    (hroot : root ∈ r.body.executions) (opening : Opening root) :
    j = w.opens - n0 ∧ CallsUsdc root.running.context selChangeAdmin w.upgrader := by
  obtain ⟨u, hu, hs, he⟩ := own_visit root
  obtain ⟨hj, -, calls⟩ := opening_frame hn0 sends top hw hr lo hi hroot hu hs
    (by rw [he]; exact opening.1) (by rw [he]; exact opening.2)
  exact ⟨hj, calls⟩

/-- Facts about an admin's own opening root used during the joint induction. Recognizing a
nested visit may use code and the admin word, but only at the current opening root. -/
structure WindowAdmin (hist : History) (n0 : Nat) : Prop where
  call : ∀ {w}, w ∈ usdcWindows → ∀ {j : Nat} {r : Block.Run hist.cfg},
    hist.runs[j]? = some r → w.opens - n0 ≤ j → j ≤ w.closes - n0 →
    ∀ {root}, root ∈ r.body.executions → Opening root →
    j = w.opens - n0 ∧ CallsUsdc root.running.context selChangeAdmin w.upgrader
  unique : ∀ {w}, w ∈ usdcWindows → ∀ {r : Block.Run hist.cfg},
    hist.runs[w.opens - n0]? = some r → ∀ {i j : Nat} {root other : TopLevel.Execution},
    r.body.executions[i]? = some root → r.body.executions[j]? = some other →
    Opening root → Opening other → i = j
  frame : ∀ {w}, w ∈ usdcWindows → ∀ {j : Nat} {r : Block.Run hist.cfg},
    hist.runs[j]? = some r → w.opens - n0 ≤ j → j ≤ w.closes - n0 →
    ∀ {root}, root ∈ r.body.executions →
    (Opening root → root.running.context.code = proxyCode ∧
      wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256) →
    ∀ {u}, u ∈ root.run.visits → u.frameStart = true → u.node.start.context.recipient = usdc →
      u.node.start.context.caller = usdcAdmin → Opening root ∧ u.node.start = root.running

/-- The proxy code and home word at every own-message opening root of the window. -/
def WindowOpeningEntry (hist : History) (n0 : Nat) (w : UsdcWindow) : Prop :=
  ∀ r, hist.runs[w.opens - n0]? = some r → ∀ root ∈ r.body.executions, Opening root →
    root.running.context.code = proxyCode ∧
      wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256

private theorem admin_of_premises {hist : History} {n0 : Nat} {codeOf : Address → ByteArray}
    {uc : UsdcWindow → ByteArray} (W : UsdcWindowPremisesR hist n0 codeOf uc) : WindowAdmin hist n0 where
  call := by
    intro w hw j r hr lo hi root hroot opening
    exact opening_call W.covers.1 W.adminSends W.adminAtRoot hw hr lo hi hroot opening
  unique := by
    intro w hw r hr i j root other hi hj opening opened
    obtain ⟨u, hu, hs, he⟩ := own_visit root
    obtain ⟨v, hv, hvS, hvE⟩ := own_visit other
    exact (W.adminOnce w hw r hr i j root other hi hj u hu v hv hs hvS
      (by rw [he]; exact opening.1) (by rw [he]; exact opening.2)
      (by rw [hvE]; exact opened.1) (by rw [hvE]; exact opened.2)).1
  frame := by
    intro w hw j r hr lo hi root hroot _ u hu hs hrec hcaller
    obtain ⟨hj, opening, -⟩ :=
      opening_frame W.covers.1 W.adminSends W.adminAtRoot hw hr lo hi hroot hu hs hrec hcaller
    exact ⟨opening, W.adminAtRoot w hw r (hj ▸ hr) root hroot u hu hs hrec hcaller⟩

/-- The opening root has passed if this is a later block, or that root has an earlier index in
the opening block. -/
private def PassedOpening (hist : History) (k j i : Nat) : Prop :=
  k < j ∨ ∃ r, hist.runs[j]? = some r ∧ ∃ p < i, ∃ root, r.body.executions[p]? = some root ∧ Opening root

private theorem not_passed_at_opening {hist : History} {n0 i : Nat} {w : UsdcWindow}
    (admin : WindowAdmin hist n0) (hw : w ∈ usdcWindows) {r : Block.Run hist.cfg}
    (hr : hist.runs[w.opens - n0]? = some r) {root : TopLevel.Execution}
    (hroot : r.body.executions[i]? = some root) (opening : Opening root) :
    ¬ PassedOpening hist (w.opens - n0) (w.opens - n0) i := by
  rintro (h | ⟨r', hr', p, hpi, earlier, hp, opened⟩)
  · exact Nat.lt_irrefl _ h
  · cases Option.some.inj (hr'.symm.trans hr)
    exact (Nat.ne_of_lt hpi) (admin.unique hw hr hp hroot opened opening)

private theorem passed_succ {hist : History} {k j i : Nat} (passed : PassedOpening hist k j i) :
    PassedOpening hist k j (i + 1) := by
  rcases passed with h | ⟨r, hr, p, hi, root, hp, opening⟩
  · exact .inl h
  · exact .inr ⟨r, hr, p, by omega, root, hp, opening⟩

private def AliveState (w : UsdcWindow) (code : ByteArray) (s : State) : Prop :=
  s.getCode w.upgrader = code ∧ WordsHold (SlotsInv w) (s.get w.upgrader).storage

private def HomeState (s : State) : Prop :=
  (s.get usdc).storage.get usdcAdminSlot.toU256 = usdcAdmin.toU256

private def PhaseInv (hist : History) (n0 : Nat) (w : UsdcWindow) (code : ByteArray)
    (j i : Nat) (s : State) : Prop :=
  let passed := PassedOpening hist (w.opens - n0) j i
  (AliveState w code s ∨ (HomeState s ∧ passed)) ∧ (¬ passed → HomeState s)

private theorem alive_at_root {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} {root : TopLevel.Execution}
    {w : UsdcWindow} {code : ByteArray} (hsz : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none) (step : Body.stepRecorded block q op = .ok (rec, next))
    (record : rec.execution? = some root) (alive : AliveState w code q.state) : UpgraderAlive w code root := by
  refine ⟨stepRun_root_code hsz hnd hn alive.1 step record, ?_⟩
  change WordsHold (SlotsInv w) (root.frame.checkpoint.world.state.get w.upgrader).storage
  rw [stepRun_root_checkpoint_storage hsz hnd hn alive.1 step record]
  exact alive.2

private theorem home_at_checkpoint {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} {root : TopLevel.Execution} {C : ByteArray}
    (hsz : C.size ≠ 0) (hnd : ¬ isValidDelegation C) (hn : block.rules.stateGas = none)
    (hc : q.state.getCode usdc = C) (step : Body.stepRecorded block q op = .ok (rec, next))
    (record : rec.execution? = some root) (home : HomeState q.state) :
    wordsOf usdc root.frame.checkpoint.world usdcAdminSlot.toU256 = usdcAdmin.toU256 := by
  change HomeState root.frame.checkpoint.world.state
  unfold HomeState at *
  rw [stepRun_root_checkpoint_storage hsz hnd hn hc step record]
  exact home

section

variable {hist : History} {n0 : Nat} {codeOf : Address → ByteArray} {codes : UsdcCodes}
  {uc : UsdcWindow → ByteArray} {w : UsdcWindow} {members : List Address}

private abbrev windowSetup (codes : UsdcCodes) (codeOf : Address → ByteArray) (uc : UsdcWindow → ByteArray)
    (members : List Address) (w : UsdcWindow) (admins : List Address) : UsdcPlaceSetup :=
  setupOf codes codeOf uc members [w.old, w.new] admins

private theorem window_fork_and_apart (W : UsdcWindowReadings hist n0 codeOf uc)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (hw : w ∈ usdcWindows)
    {j : Nat} {r : Block.Run hist.cfg} (hr : hist.runs[j]? = some r)
    (lo : w.opens - n0 ≤ j) (hi : j ≤ w.closes - n0) {root : TopLevel.Execution}
    (hroot : root ∈ r.body.executions) :
    UsdcForkScope root.running.context.block.fork ∧
    (∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.context.recipient = usdc →
      ∀ v, u.node.start.context.code = codes.code v →
        UsdcFrameApart u.node [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)]) := by
  have hn0 := W.covers.1
  obtain ⟨afterSeed, -, bound, -⟩ := window_bounds w hw
  exact ⟨I.forks j r hr (by omega) (by omega) root hroot,
    I.hashedApart root ⟨j, r, hr, by omega, by omega, hroot⟩⟩

private theorem opening_entry (A : WindowAdmin hist n0)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (hcov : hist.ForksSatisfy HistoryFork) (hw : w ∈ usdcWindows)
    (hMem : ∀ m ∈ members, m ∈ usdcRunsAs) (hLib : usdcImpl ∈ members → usdcSignatureChecker ∈ members)
    (hImpl : ∀ v ∈ [w.old, w.new], v ∈ members)
    {j i : Nat} {r : Block.Run hist.cfg} (hr : hist.runs[j]? = some r)
    (lo : w.opens - n0 ≤ j) (hi : j ≤ w.closes - n0) {root : TopLevel.Execution}
    (hrt : r.body.executions[i]? = some root)
    (before : JBefore (usdc :: members) (codeMap codeOf) (blockCtx r) (PhaseInv hist n0 w (uc w) j) i root)
    (hca : CodesAtRoot (usdc :: members) (codeMap codeOf) root) (opening : Opening root) :
    root.running.context.code = proxyCode ∧
      wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256 := by
  let S := windowSetup codes codeOf uc members w [usdcAdmin, w.upgrader]
  have G : UsdcSetupFacts S := setup_facts I hMem hLib hImpl
  have proxy := hca usdc List.mem_cons_self
  have hj := (A.call hw hr lo hi (List.mem_of_getElem? hrt) opening).1
  subst j
  have notPassed := not_passed_at_opening A hw hr hrt opening
  obtain ⟨q, op, rec, next, step, record, codesQ, phase⟩ := before
  have hn : (blockCtx r).rules.stateGas = none := hcov r (List.mem_of_getElem? hr)
  have home := home_at_checkpoint (G.memberCodes.size_ne usdc List.mem_cons_self)
    (G.memberCodes.not_designator usdc List.mem_cons_self) hn (codesQ usdc List.mem_cons_self)
    step record (phase.2 notPassed)
  exact ⟨(proxy.executes opening.1).trans G.proxyOf,
    Root.running_inv G hca (Q := fun wd => wd usdcAdminSlot.toU256 = usdcAdmin.toU256) home⟩

private theorem phase_at_root (W : UsdcWindowReadings hist n0 codeOf uc) (A : WindowAdmin hist n0)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (hcov : hist.ForksSatisfy HistoryFork) (hw : w ∈ usdcWindows)
    (hMem : ∀ m ∈ members, m ∈ usdcRunsAs) (hLib : usdcImpl ∈ members → usdcSignatureChecker ∈ members)
    (hImpl : ∀ v ∈ [w.old, w.new], v ∈ members) (hsz : (uc w).size ≠ 0) (hnd : ¬ isValidDelegation (uc w))
    {j i : Nat} {r : Block.Run hist.cfg} (hr : hist.runs[j]? = some r)
    (lo : w.opens - n0 ≤ j) (hi : j ≤ w.closes - n0) {root : TopLevel.Execution}
    (hrt : r.body.executions[i]? = some root)
    (before : JBefore (usdc :: members) (codeMap codeOf) (blockCtx r) (PhaseInv hist n0 w (uc w) j) i root)
    (hca : CodesAtRoot (usdc :: members) (codeMap codeOf) root)
    (inv : UsdcInv [w.old, w.new] [usdcAdmin, w.upgrader] (wordsOf usdc root.frame.checkpoint.world)) :
    UpgraderAlive w (uc w) root ∨ AdminHome root := by
  obtain ⟨q, op, rec, next, step, record, hCodes, phase⟩ := before
  have hn : (blockCtx r).rules.stateGas = none := hcov r (List.mem_of_getElem? hr)
  rcases phase.1 with alive | ⟨home, passed⟩
  · exact .inl (alive_at_root hsz hnd hn step record alive)
  · let S := windowSetup codes codeOf uc members w [usdcAdmin]
    have G : UsdcSetupFacts S := setup_facts I hMem hLib hImpl
    have hrtMem := List.mem_of_getElem? hrt
    have hent := (r.executions_run_entered root hrtMem).2
    have noOpen : ¬ Opening root := by
      intro opening
      have hj := (A.call hw hr lo hi hrtMem opening).1
      subst j
      exact not_passed_at_opening A hw hr hrt opening passed
    have hp : UsdcRootInputs S [usdcAdmin] root := {
      toUsdcSetupFacts := G
      homeTarget := List.mem_singleton_self _
      targets := fun _ h => h
      adminKinds := fun a ha => .inl (List.mem_singleton.mp ha)
      adminSends := fun u hu hs hrec hcal =>
        (noOpen (A.frame hw hr lo hi hrtMem (fun h => (noOpen h).elim) hu hs hrec hcal).1).elim
      fork := (window_fork_and_apart W I hw hr lo hi hrtMem).1
      hashedApart := (window_fork_and_apart W I hw hr lo hi hrtMem).2
      upgraderHeld := fun _ _ _ v hv ha => (upgrader_ne_admin v hv (List.mem_singleton.mp ha)).elim
      upgraders := W.upgraders
      noUpgraderRoot := fun v hv ha => (upgrader_ne_admin v hv (List.mem_singleton.mp ha)).elim }
    have homeCheckpoint := home_at_checkpoint (G.memberCodes.size_ne usdc List.mem_cons_self)
      (G.memberCodes.not_designator usdc List.mem_cons_self) hn (hCodes usdc List.mem_cons_self) step record home
    have cp : UsdcInv S.impls S.admins (wordsOf usdc root.frame.checkpoint.world) :=
      ⟨inv.1, ⟨usdcAdmin, List.mem_singleton_self _, homeCheckpoint⟩, inv.2.2⟩
    have atRoot := (home_at_root hp hca hent (Root.running_inv G hca cp) homeCheckpoint).1
    exact .inr ⟨atRoot.1, fun u hu hs => atRoot.2 u.node ⟨u, hu, hs, rfl⟩⟩

private theorem root_inputs (W : UsdcWindowReadings hist n0 codeOf uc) (A : WindowAdmin hist n0)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (hcov : hist.ForksSatisfy HistoryFork) (hw : w ∈ usdcWindows)
    (hMem : ∀ m ∈ members, m ∈ usdcRunsAs) (hLib : usdcImpl ∈ members → usdcSignatureChecker ∈ members)
    (hImpl : ∀ v ∈ [w.old, w.new], v ∈ members) (long : 23 < (uc w).size)
    {j : Nat} {r : Block.Run hist.cfg} (hr : hist.runs[j]? = some r)
    (lo : w.opens - n0 ≤ j) (hi : j ≤ w.closes - n0) {root : TopLevel.Execution}
    (hrt : root ∈ r.body.executions) (phase : UpgraderAlive w (uc w) root ∨ AdminHome root)
    (entry : Opening root → root.running.context.code = proxyCode ∧
      wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256)
    {T : List Address} (homeT : usdcAdmin ∈ T) (subT : ∀ a ∈ T, a ∈ [usdcAdmin, w.upgrader])
    (upgradeT : Opening root → w.upgrader ∈ T) :
    UsdcRootInputs (windowSetup codes codeOf uc members w [usdcAdmin, w.upgrader]) T root := by
  have G := setup_facts (upgraderCode := uc) (admins := [usdcAdmin, w.upgrader]) I hMem hLib hImpl
  have hsize : (uc w).size ≠ 0 := by omega
  have hnd := not_designator_of_long long
  have hent := (r.executions_run_entered root hrt).2
  have facts := window_fork_and_apart W I hw hr lo hi hrt
  refine {
    toUsdcSetupFacts := G
    homeTarget := homeT
    targets := subT
    adminKinds := ?_
    adminSends := ?_
    fork := facts.1
    hashedApart := facts.2
    upgraderHeld := ?_
    upgraders := W.upgraders
    noUpgraderRoot := ?_ }
  · intro a ha
    change a ∈ [usdcAdmin, w.upgrader] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨w, hw, rfl, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
  · intro u hu hs hrec hcal
    obtain ⟨opening, out⟩ := A.frame hw hr lo hi hrt entry hu hs hrec hcal
    have call := (A.call hw hr lo hi hrt opening).2
    rw [out]
    refine ⟨fun _ => ⟨w.upgrader, upgradeT opening, call.2.2⟩, fun sel => ?_⟩
    rcases sel with sel | sel
    · exact (sel_ne.1 (call.2.1.symm.trans sel)).elim
    · exact (sel_ne.2 (call.2.1.symm.trans sel)).elim
  · intro u hu hs v hv ha hrec c _ hc _ admin
    have hvEq := upgrader_of_admins hw hv ha
    subst v
    rcases phase with ⟨code, slots⟩ | home
    · have runs := visit_runs_code (W.upgraderKeeps w hw) hsize hnd code hent u hu hrec
      have sp := upgrader_root_spines (fun _ v hv => slotsInv_update v hv)
        (W.upgraderKeeps w hw) hsize hnd code hent slots u hu hs
      have site := sp c.site.node hc
      exact ⟨runs, arrayBound_of_spine hrec sp, site.2.1, site.2.2.1⟩
    · exact (not_home hw (home.2 u hu hs c.site.node hc) admin).elim
  · intro v hv ha admin
    have hvEq := upgrader_of_admins hw hv ha
    subst v
    rcases phase with ⟨code, _⟩ | home
    · exact root_caller_ne_of_code r (hcov r (List.mem_of_getElem? hr)) hrt (system_ne_upgrader w hw)
        (by rw [code.entry]; exact long)
    · exact (not_home hw home.1 admin).elim

private theorem phase_step (W : UsdcWindowReadings hist n0 codeOf uc) (A : WindowAdmin hist n0)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (hcov : hist.ForksSatisfy HistoryFork) (hw : w ∈ usdcWindows)
    (hMem : ∀ m ∈ members, m ∈ usdcRunsAs) (hLib : usdcImpl ∈ members → usdcSignatureChecker ∈ members)
    (hImpl : ∀ v ∈ [w.old, w.new], v ∈ members) (long : 23 < (uc w).size)
    (miss : ImplAdminMiss (windowSetup codes codeOf uc members w [usdcAdmin, w.upgrader]))
    (notPre : ∀ f, UsdcForkScope f → ∀ t ∈ [w.old, w.new], ¬ f.ruleSet.isPrecompile t)
    {j : Nat} {r : Block.Run hist.cfg} (hr : hist.runs[j]? = some r)
    (lo : w.opens - n0 ≤ j) (hi : j ≤ w.closes - n0) :
    JStep (usdc :: members) (codeMap codeOf) usdc (WordsHold (UsdcInv [w.old, w.new] [usdcAdmin, w.upgrader]))
      (blockCtx r) r.body.executions (PhaseInv hist n0 w (uc w) j) := by
  let S := windowSetup codes codeOf uc members w [usdcAdmin, w.upgrader]
  have G : UsdcSetupFacts S := setup_facts I hMem hLib hImpl
  have proxySize := G.memberCodes.size_ne usdc List.mem_cons_self
  have proxyND := G.memberCodes.not_designator usdc List.mem_cons_self
  have hsize : (uc w).size ≠ 0 := by omega
  have hnd := not_designator_of_long long
  have keeps := W.upgraderKeeps w hw
  have dies := W.upgraderDies w hw
  have hn : (blockCtx r).rules.stateGas = none := hcov r (List.mem_of_getElem? hr)
  intro q op rec next i step codesQ invQ phaseQ
  have proxyQ := codesQ usdc List.mem_cons_self
  refine ⟨?_, ?_⟩
  · intro root record hrt seen guard _
    have hca := seen.1
    have cpInv : UsdcInv S.impls S.admins (wordsOf usdc root.frame.checkpoint.world) := seen.2
    have ent := (r.executions_run_entered root (List.mem_of_getElem? hrt)).2
    have runInv := Root.running_inv G hca cpInv
    have rootPhase := phase_at_root W A I hcov hw hMem hLib hImpl hsize hnd hr lo hi hrt
      ⟨q, op, rec, next, step, record, codesQ, phaseQ⟩ hca cpInv
    have fresh := op_root_fresh hn step record
    have notDeletingUsdc : usdc ∉ settledDeleting root :=
      root_not_deleting (hca usdc List.mem_cons_self).noStateGas (fresh usdc)
        (root_noSelfdestruct G.memberCodes hca guard List.mem_cons_self)
    have homeCp : HomeState q.state →
        wordsOf usdc root.frame.checkpoint.world usdcAdminSlot.toU256 = usdcAdmin.toU256 :=
      home_at_checkpoint proxySize proxyND hn proxyQ step record
    have homeNext :
        wordsOf usdc (settledWorld root) usdcAdminSlot.toU256 = usdcAdmin.toU256 → HomeState next.state := by
      intro home
      have state := (op_account_settled_eq proxySize proxyND hn proxyQ step
        (fun other h => by cases Option.some.inj (h.symm.trans record); exact notDeletingUsdc)).2.1 root record
      unfold HomeState
      rw [state]
      exact home
    have lifeNext (alive : AliveState w (uc w) q.state) (notDel : w.upgrader ∉ settledDeleting root) :
        AliveState w (uc w) next.state := by
      have rootAlive := alive_at_root hsize hnd hn step record alive
      exact op_account_settled (P := WordsHold (SlotsInv w)) hsize hnd hn alive.1 step
        (fun other h => by cases Option.some.inj (h.symm.trans record); exact notDel)
        (fun other h hSlots => by
          cases Option.some.inj (h.symm.trans record)
          exact upgrader_settled_slots keeps hsize hnd rootAlive.1 ent hSlots) alive.2
    by_cases opening : Opening root
    · obtain ⟨hj, call⟩ := A.call hw hr lo hi
        (List.mem_of_getElem? hrt) opening
      have beforeOpen : ¬ PassedOpening hist (w.opens - n0) j i := by
        subst j
        exact not_passed_at_opening A hw hr hrt opening
      have alive : AliveState w (uc w) q.state := phaseQ.1.resolve_right fun h => beforeOpen h.2
      have home := Root.running_inv G hca
        (Q := fun wd => wd usdcAdminSlot.toU256 = usdcAdmin.toU256) (homeCp (phaseQ.2 beforeOpen))
      have notDel := opening_root_not_deleting (hca usdc List.mem_cons_self) G.proxyOf ent call opening.2 home
        (window_bounds w hw).2.2.2 (fresh w.upgrader)
      have nowOpen : PassedOpening hist (w.opens - n0) j (i + 1) :=
        .inr ⟨r, hr, i, Nat.lt_succ_self i, root, hrt, opening⟩
      exact ⟨.inl (lifeNext alive notDel), fun h => (h nowOpen).elim⟩
    · have P : UsdcRootInputs S [usdcAdmin] root :=
        root_inputs W A I hcov hw hMem hLib hImpl long hr lo hi (List.mem_of_getElem? hrt) rootPhase
          (fun h => (opening h).elim) (List.mem_singleton_self _) (fun a ha => by rw [List.mem_singleton.mp ha]; exact List.mem_cons_self)
          (fun h => (opening h).elim)
      have stayHome : HomeState q.state → HomeState next.state := fun h =>
        homeNext (home_at_root P hca ent runInv (homeCp h)).2
      have beforeHome : ¬ PassedOpening hist (w.opens - n0) j (i + 1) → HomeState next.state :=
        fun h => stayHome (phaseQ.2 fun prev => h (passed_succ prev))
      refine ⟨?_, beforeHome⟩
      rcases phaseQ.1 with alive | ⟨home, passed⟩
      · by_cases del : w.upgrader ∈ settledDeleting root
        · have rootAlive := alive_at_root hsize hnd hn step record alive
          have noAdmin : ∀ F, VisitIn (rootNode root) F → F.start.context.recipient = usdc →
              F.start.context.caller ≠ usdcAdmin := by
            intro F hF hrec hcal
            obtain ⟨u, hu, hs, rfl⟩ := hF
            exact opening (A.frame hw hr lo hi (List.mem_of_getElem? hrt)
              (fun h => (opening h).elim) hu hs hrec hcal).1
          have notPre' : ∀ t ∈ S.impls, ¬ root.running.context.block.rules.isPrecompile t :=
            notPre _ P.fork
          have passed : PassedOpening hist (w.opens - n0) j i := by
            by_contra beforeOpen
            exact alive_not_deleting_at_home P hca ent runInv rootAlive.1 hsize hnd keeps dies rootAlive.2
              miss notPre' (fresh _) (homeCp (phaseQ.2 beforeOpen)) noAdmin del
          have after := death_home P hca ent runInv rootAlive.1 hsize hnd keeps dies rootAlive.2
            miss notPre' (fresh _) del
          exact .inr ⟨homeNext after, passed_succ passed⟩
        · exact .inl (lifeNext alive del)
      · exact .inr ⟨stayHome home, passed_succ passed⟩
  · intro none
    have stayHome : HomeState q.state → HomeState next.state := by
      intro home
      have same := (op_account_settled_eq proxySize proxyND hn proxyQ step
        (fun root h => by rw [none] at h; cases h)).2.2 none
      unfold HomeState
      rw [same]
      exact home
    refine ⟨?_, fun h => stayHome (phaseQ.2 h)⟩
    rcases phaseQ.1 with alive | ⟨home, passed⟩
    · obtain ⟨code, _, unchanged⟩ :=
        op_account_settled_eq hsize hnd hn alive.1 step (fun root h => by rw [none] at h; cases h)
      exact .inl ⟨code, by rw [unchanged none]; exact alive.2⟩
    · exact .inr ⟨stayHome home, passed⟩

private def implementations : List Address := [usdcImplV1, usdcImplV2, usdcImplV21, usdcImpl]

private theorem window_implementations :
    ∀ w ∈ usdcWindows, ∀ t ∈ [w.old, w.new], t ∈ implementations := by
  decide +kernel

private theorem no_impl_precompile :
    ∀ f ∈ usdcForks, ∀ t ∈ implementations, ¬ f.ruleSet.isPrecompile t := by
  decide +kernel

private theorem implementation_miss (I : UsdcAssemblyInputs hist n0 codeOf codes)
    (hw : w ∈ usdcWindows) (hMem : ∀ m ∈ members, m ∈ usdcRunsAs)
    (hImpl : ∀ v ∈ [w.old, w.new], v ∈ members)
    (miss : ∀ v, UsdcAdminSelectorsMiss codes v) {admins : List Address} :
    ImplAdminMiss (windowSetup codes codeOf uc members w admins) := by
  intro t ht F hent hcode hsel
  have known := window_implementations w hw t ht
  change F.start.context.code = codeMap codeOf t at hcode
  rw [codeMap_of (hMem t (hImpl t ht))] at hcode
  obtain ⟨c1, c2, c21, c22, -⟩ := I.codesOf
  simp only [implementations, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl
  · exact miss .v1 F hent (hcode.trans c1) hsel
  · exact miss .v2 F hent (hcode.trans c2) hsel
  · exact miss .v21 F hent (hcode.trans c21) hsel
  · exact miss .v22 F hent (hcode.trans c22) hsel

/-- A window seeded at the end of its preceding gap has the upgrader phase at each root and
carries the USDC invariant and allowed runtimes through its closing block. -/
theorem window_phase_and_stretch_local (W : UsdcWindowReadings hist n0 codeOf uc) (A : WindowAdmin hist n0)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (hcov : hist.ForksSatisfy HistoryFork) (hw : w ∈ usdcWindows)
    (hMem : ∀ m ∈ members, m ∈ usdcRunsAs) (hLib : usdcImpl ∈ members → usdcSignatureChecker ∈ members)
    (hImpl : ∀ v ∈ [w.old, w.new], v ∈ members) (long : 23 < (uc w).size)
    (miss : ∀ v, UsdcAdminSelectorsMiss codes v)
    (seed : ∀ r, hist.runs[w.opens - 1 - n0]? = some r →
      CodesHeld (usdc :: members) (codeMap codeOf) r.post.state ∧
      WordsHold (UsdcInv [w.old, w.new] [usdcAdmin, w.upgrader]) (r.post.state.get usdc).storage ∧
      (r.post.state.get usdc).storage.get usdcAdminSlot.toU256 = usdcAdmin.toU256) :
    WindowPhase hist (w.opens - n0) (w.closes - n0) w (uc w) ∧
    WindowOpeningEntry hist n0 w ∧
    ∀ n, w.opens ≤ n → n ≤ w.closes → ∀ r, hist.runs[n - n0]? = some r →
      StretchAt hist codeOf members [w.old, w.new] [usdcAdmin, w.upgrader] r := by
  let S := windowSetup codes codeOf uc members w [usdcAdmin, w.upgrader]
  have G : UsdcSetupFacts S := setup_facts I hMem hLib hImpl
  have hsize : (uc w).size ≠ 0 := by omega
  have hnd := not_designator_of_long long
  have start := (window_bounds w hw).1
  have hn0 := W.covers.1
  have mkInput {j i : Nat} {r : Block.Run hist.cfg} (hr : hist.runs[j]? = some r)
      (lo : w.opens - n0 ≤ j) (hi : j ≤ w.closes - n0) {root : TopLevel.Execution}
      (hrt : r.body.executions[i]? = some root)
      (before : JBefore (usdc :: members) (codeMap codeOf) (blockCtx r) (PhaseInv hist n0 w (uc w) j) i root)
      (hca : CodesAtRoot (usdc :: members) (codeMap codeOf) root)
      (inv : UsdcInv S.impls S.admins (wordsOf usdc root.frame.checkpoint.world)) :
      UsdcRootInputs S [usdcAdmin, w.upgrader] root := by
    have phase := phase_at_root W A I hcov hw hMem hLib hImpl hsize hnd hr lo hi hrt before hca inv
    exact root_inputs W A I hcov hw hMem hLib hImpl long hr lo hi (List.mem_of_getElem? hrt) phase
      (opening_entry A I hcov hw hMem hLib hImpl hr lo hi hrt before hca)
      List.mem_cons_self (fun _ h => h) (fun _ => List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have carried := history_place_carry_joint hist hcov G.memberCodes (List.mem_cons_self : usdc ∈ usdc :: members)
    (Inv := UsdcInv S.impls S.admins) (w.opens - n0) (w.closes - n0)
    (fun root => UsdcFrmT S [usdcAdmin, w.upgrader] root) (PhaseInv hist n0 w (uc w))
    (fun j r hr lo hi i root hrt before hca inv => by
      have P := mkInput hr lo hi hrt before hca inv
      have hent := (r.executions_run_entered root (List.mem_of_getElem? hrt)).2
      have runInv := Root.running_inv G hca inv
      exact ⟨Root.guard_at_root P hca hent runInv, (Root.rules_at_root P hca hent).1,
        Root.frm_root P hca runInv⟩)
    (fun j r hr lo hi => phase_step W A I hcov hw hMem hLib hImpl long
      (implementation_miss I hw hMem hImpl miss)
      (fun f hf t ht => no_impl_precompile f hf t (window_implementations w hw t ht)) hr lo hi)
    (fun j r hr lo hi phase => by
      have passed : PassedOpening hist (w.opens - n0) (j + 1) 0 := .inl (by omega)
      refine ⟨?_, fun h => (h passed).elim⟩
      exact phase.1.imp id (fun h => ⟨h.1, passed⟩))
    (fun h => by omega)
    (fun i r hr hi => by
      have eq : i = w.opens - 1 - n0 := by omega
      subst i
      obtain ⟨hc, hp, home⟩ := seed r hr
      have alive : AliveState w (uc w) r.post.state := by
        refine ⟨code_at (W.upgraderCodes w hw) r hr, ?_⟩
        obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hr
        exact slotsInv_before W hw lt
      exact ⟨hc, hp, .inl alive, fun _ => home⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro root hroot
    obtain ⟨j, r, hr, lo, hi, hrt⟩ := hroot
    obtain ⟨i, hi', he⟩ := List.getElem_of_mem hrt
    have rt : r.body.executions[i]? = some root := by rw [List.getElem?_eq_getElem hi', he]
    obtain ⟨hc, inv, before, -⟩ := (carried j r hr lo hi).2.2.2 i root rt
    exact phase_at_root W A I hcov hw hMem hLib hImpl hsize hnd hr lo hi rt before hc inv
  · intro r hr root hrt opening
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hrt
    have rt : r.body.executions[i]? = some root := by rw [List.getElem?_eq_getElem hi, he]
    have openingBound : w.opens - n0 ≤ w.closes - n0 :=
      Nat.sub_le_sub_right (window_bounds w hw).2.1 n0
    obtain ⟨hc, _, before, -⟩ := (carried _ r hr (Nat.le_refl _) openingBound).2.2.2 i root rt
    exact opening_entry A I hcov hw hMem hLib hImpl hr (Nat.le_refl _) openingBound rt before hc opening
  · intro n lo hi r hr
    have hLo : w.opens - n0 ≤ n - n0 := by omega
    have hHi : n - n0 ≤ w.closes - n0 := by omega
    obtain ⟨codesEnd, invEnd, -, roots⟩ := carried (n - n0) r hr hLo hHi
    refine ⟨codesEnd, invEnd, ?_⟩
    intro root hrt u hu hs hrec
    obtain ⟨i, hi', he⟩ := List.getElem_of_mem hrt
    have rt : r.body.executions[i]? = some root := by rw [List.getElem?_eq_getElem hi', he]
    obtain ⟨hc, inv, before, -⟩ := roots i root rt
    have P := mkInput hr hLo hHi rt before hc inv
    have hent := (r.executions_run_entered root hrt).2
    have vis := Root.visits_at_root P hc hent (Root.running_inv G hc inv)
    exact runs_conv hMem (((vis u hu).2 hs).2.1 hrec)

/-- A window's phase and its stretch when the global admin facts are already available. -/
theorem window_phase_and_stretch (W : UsdcWindowPremisesR hist n0 codeOf uc)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (hcov : hist.ForksSatisfy HistoryFork) (hw : w ∈ usdcWindows)
    (hMem : ∀ m ∈ members, m ∈ usdcRunsAs) (hLib : usdcImpl ∈ members → usdcSignatureChecker ∈ members)
    (hImpl : ∀ v ∈ [w.old, w.new], v ∈ members) (long : 23 < (uc w).size)
    (miss : ∀ v, UsdcAdminSelectorsMiss codes v)
    (seed : ∀ r, hist.runs[w.opens - 1 - n0]? = some r →
      CodesHeld (usdc :: members) (codeMap codeOf) r.post.state ∧
      WordsHold (UsdcInv [w.old, w.new] [usdcAdmin, w.upgrader]) (r.post.state.get usdc).storage ∧
      (r.post.state.get usdc).storage.get usdcAdminSlot.toU256 = usdcAdmin.toU256) :
    WindowPhase hist (w.opens - n0) (w.closes - n0) w (uc w) ∧
    ∀ n, w.opens ≤ n → n ≤ w.closes → ∀ r, hist.runs[n - n0]? = some r →
      StretchAt hist codeOf members [w.old, w.new] [usdcAdmin, w.upgrader] r := by
  have phase := window_phase_and_stretch_local W.toUsdcWindowPremises.readings (admin_of_premises W)
    I hcov hw hMem hLib hImpl long miss seed
  exact ⟨phase.1, phase.2.2⟩

end

end Blanc.V4.Usdc.UpgraderWindowPhase
