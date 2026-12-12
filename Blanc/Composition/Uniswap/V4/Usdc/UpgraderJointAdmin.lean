import Blanc.Composition.Uniswap.V4.Usdc.UpgraderWindowPhase
import Blanc.Composition.Uniswap.V4.Usdc.AdminFacts

/-! # The USDC window track from signed opening roots and account readings

Root sender counts identify the three signed opening roots without any proxy state invariant.
Before such a root the joint carry proves the home admin word and the proxy code at entry.
Codelessness and that local fact classify its raw visits. After the carry, the entry facts
derive the global admin premises for the other consumers of the window argument.
-/

namespace Blanc.V4.Usdc.UpgraderJointAdmin

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4.Headline Blanc.V4.Usdc
  Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.ProxyWalk Blanc.V4.Usdc.PlacePoints
  Blanc.V4.Usdc.WindowAssembly Blanc.V4.Usdc.UpgraderCarry Blanc.V4.Usdc.UpgraderPhase
  Blanc.V4.Usdc.UpgraderWindowPhase Blanc.V4.Usdc.AdminRoot Blanc.V4.Usdc.AdminHistory
  Blanc.V4.Usdc.AdminFacts Blanc.V4.Usdc.AdminForks

private theorem gap_admin_of_roots {hist : History} {n0 : Nat} (hn0 : n0 ≤ proxyFrom)
    (facts : AdminRootFacts hist n0) : GapNoAdminSends hist n0 := by
  intro a b hlo hhi noOpen j r hr lo hi root hroot u hu hs _ hcaller
  have index : n0 + j - n0 = j := Nat.add_sub_cancel_left n0 j
  have getRun : hist.runs[n0 + j - n0]? = some r := by rw [index]; exact hr
  obtain ⟨hn, empty⟩ := facts.codeless (n0 + j) (by omega) (by omega) r getRun root hroot
  have sent : root.running.context.caller = usdcAdmin := by
    rcases root_codeless_caller hn empty hu hs hcaller with he | ⟨_, hsent, _⟩
    · rw [he] at hcaller
      exact hcaller
    · exact hsent
  have count : 0 < blockSentCount hist usdcAdmin (n0 + j - n0) := by
    rw [blockSentCount, getRun]
    exact sentCount_pos_of_mem hroot sent
  obtain ⟨w, hw, block⟩ := facts.onlyOpening (n0 + j) (by omega) (by omega) count
  exact noOpen w hw (by omega) (by omega)

private theorem window_admin_of_roots {hist : History} {n0 : Nat} (hn0 : n0 ≤ proxyFrom)
    (facts : AdminRootFacts hist n0) : WindowAdmin hist n0 where
  call := by
    intro w hw j r hr lo hi root hroot opening
    obtain ⟨afterSeed, -, beforeEnd, -⟩ := window_bounds w hw
    have getRun : hist.runs[n0 + j - n0]? = some r := by rw [Nat.add_sub_cancel_left]; exact hr
    have count : 0 < blockSentCount hist usdcAdmin (n0 + j - n0) := by
      rw [blockSentCount, getRun]
      exact sentCount_pos_of_mem hroot opening.2
    obtain ⟨v, hv, block⟩ := facts.onlyOpening (n0 + j) (by omega) (by omega) count
    have same := unique_open hw hv (by omega) (by omega)
    subst v
    have hj : j = w.opens - n0 := by omega
    obtain ⟨r', hr', signed, hsigned, hsender, hcall⟩ := facts.opening w hw
    have er : r' = r := Option.some.inj (hr'.symm.trans (hj ▸ hr))
    subst r'
    have exactCount := facts.countOpening w hw
    rw [blockSentCount, ← hj, hr] at exactCount
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hroot
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hsigned
    obtain ⟨_, equal⟩ := sentCount_unique (Nat.le_of_eq exactCount) hi hp opening.2 hsender
    exact ⟨hj, equal ▸ hcall⟩
  unique := by
    intro w hw r hr i j root other hi hj opening opened
    have exactCount := facts.countOpening w hw
    rw [blockSentCount, hr] at exactCount
    exact (sentCount_unique (Nat.le_of_eq exactCount) hi hj opening.2 opened.2).1
  frame := by
    intro w hw j r hr lo hi root hroot entry u hu hs hrec hcaller
    obtain ⟨afterSeed, -, beforeEnd, -⟩ := window_bounds w hw
    have getRun : hist.runs[n0 + j - n0]? = some r := by rw [Nat.add_sub_cancel_left]; exact hr
    obtain ⟨hn, empty⟩ := facts.codeless (n0 + j) (by omega) (by omega) r getRun root hroot
    rcases root_codeless_caller hn empty hu hs hcaller with he | ⟨_, hsent, recip⟩
    · subst u
      exact ⟨⟨hrec, hcaller⟩, rfl⟩
    · have opening : Opening root := ⟨recip.trans hrec, hsent⟩
      obtain ⟨hcode, home⟩ := entry opening
      have atAdmin : root.running.context.caller.toU256 =
          admW root.running.context root.running.state.world &&& mask160 := by
        unfold admW
        rw [opening.1, opening.2]
        change usdcAdmin.toU256 = wordsOf usdc root.running.state.world usdcAdminSlot.toU256 &&& mask160
        rw [home, mask_addr]
      have he := adminFrame_root hn empty
        (fun _ => ⟨hcode, (r.executions_run_entered root hroot).2, atAdmin⟩) hu hs hrec hcaller
      exact ⟨opening, congrArg (fun v : Frame.Run.Visit => v.node.start) he⟩

private theorem global_entry {hist : History} {n0 : Nat} (facts : AdminRootFacts hist n0)
    (entry : ∀ w ∈ usdcWindows, WindowOpeningEntry hist n0 w) :
    ProxyCodeAtAdminRoots hist n0 ∧ AdminWordAtAdminRoots hist n0 := by
  have atEntry : ∀ n, proxyFrom < n → n ≤ proxyTo → ∀ r, hist.runs[n - n0]? = some r →
      ∀ root ∈ r.body.executions, Opening root → root.running.context.code = proxyCode ∧
        wordsOf usdc root.running.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256 := by
    intro n lo hi r hr root hroot opening
    have count : 0 < blockSentCount hist usdcAdmin (n - n0) := by
      rw [blockSentCount, hr]
      exact sentCount_pos_of_mem hroot opening.2
    obtain ⟨w, hw, rfl⟩ := facts.onlyOpening n lo hi count
    exact entry w hw r hr root hroot opening
  refine ⟨fun n lo hi r hr root hroot hcaller hrec =>
    (atEntry n lo hi r hr root hroot ⟨hrec, hcaller⟩).1, ?_⟩
  intro n lo hi r hr root hroot hcaller hrec
  have home := (atEntry n lo hi r hr root hroot ⟨hrec, hcaller⟩).2
  unfold admW
  rw [hrec]
  change wordsOf usdc root.running.state.world usdcAdminSlot.toU256 &&& mask160 = usdcAdmin.toU256
  rw [home, mask_addr]

/-- The track, phases and global admin premises follow from the rooted sender and opening facts.
The global premises are derived after the joint induction. -/
theorem usdcImplTrack_and_admin_of_roots (hist : History) (hcov : hist.ForksSatisfy HistoryFork) (n0 : Nat)
    (codeOf : Address → ByteArray) (codes : UsdcCodes)
    (R : UsdcWindowReadings hist n0 codeOf liftedUpgraderCode)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (facts : AdminRootFacts hist n0)
    (miss : ∀ v, UsdcAdminSelectorsMiss codes v) :
    UsdcImplTrack hist n0 codeOf ∧
      (∀ w ∈ usdcWindows, WindowPhase hist (w.opens - n0) (w.closes - n0) w (liftedUpgraderCode w)) ∧
      UsdcWindowPremisesR hist n0 codeOf liftedUpgraderCode := by
  have result := usdcImplTrack_of_local_carries hist hcov n0 codeOf liftedUpgraderCode codes R I
    (gap_admin_of_roots R.covers.1 facts)
    (P := fun w => WindowPhase hist (w.opens - n0) (w.closes - n0) w (liftedUpgraderCode w) ∧
      WindowOpeningEntry hist n0 w)
    (fun w hw members hMem hLib hImpl seed => by
      obtain ⟨phase, entry, stretch⟩ := window_phase_and_stretch_local R (window_admin_of_roots R.covers.1 facts)
        I hcov hw hMem hLib hImpl (liftedUpgraderCode_long w) miss seed
      exact ⟨⟨phase, entry⟩, stretch⟩)
  obtain ⟨code, word⟩ := global_entry facts (fun w hw => (result.2 w hw).2)
  exact ⟨result.1, fun w hw => (result.2 w hw).1,
    R.withAdmin (adminSends_of_codeless facts code word) (adminSendsOnce_of_codeless facts code word)
      (adminFrameAtRoot_of_codeless facts code word)⟩

/-- The opening sender facts are derived from the signed call records and the admin account
and fork readings, so the track takes no global admin-frame hypothesis. -/
theorem usdcImplTrack_and_admin_of_reads (hist : History) (hcov : hist.ForksSatisfy HistoryFork) (n0 : Nat)
    (codeOf : Address → ByteArray) (codes : UsdcCodes)
    (R : UsdcWindowReadings hist n0 codeOf liftedUpgraderCode)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (forks : UnderUsdcForks hist)
    (noCreate : NoCreationAtAdmin hist) (opening : OpeningCalls hist n0)
    (seed : CodeAtBlockEnd hist (proxyFrom - n0) usdcAdmin .empty)
    (miss : ∀ v, UsdcAdminSelectorsMiss codes v) :
    UsdcImplTrack hist n0 codeOf ∧
      (∀ w ∈ usdcWindows, WindowPhase hist (w.opens - n0) (w.closes - n0) w (liftedUpgraderCode w)) ∧
      UsdcWindowPremisesR hist n0 codeOf liftedUpgraderCode :=
  usdcImplTrack_and_admin_of_roots hist hcov n0 codeOf codes R I
    (adminRoots_of_reads R.numbered R.covers forks noCreate opening seed R.adminNonces.2.1) miss

end Blanc.V4.Usdc.UpgraderJointAdmin
