import Blanc.Composition.Uniswap.V4.Usdc.AdminHistory
import Blanc.Composition.Uniswap.V4.Usdc.AdminRoot

/-! # The USDC admin's unique opening frames -/

namespace Blanc.V4.Usdc.AdminFacts

open Jaune Blanc.Chain Blanc.V4.Headline Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.ProxyWalk
  Blanc.V4.Usdc.AdminHistory

/-- At each admin-sent root to USDC, the code at entry is the proxy runtime. -/
def ProxyCodeAtAdminRoots (hist : History) (n0 : Nat) : Prop :=
  ∀ n, proxyFrom < n → n ≤ proxyTo → ∀ r, hist.runs[n - n0]? = some r →
    ∀ root ∈ r.body.executions, root.running.context.caller = usdcAdmin →
      root.running.context.recipient = usdc → root.running.context.code = Blanc.Lift.Usdc.Proxy.code

/-- At each admin-sent root to USDC, the admin field still holds the USDC admin at entry. -/
def AdminWordAtAdminRoots (hist : History) (n0 : Nat) : Prop :=
  ∀ n, proxyFrom < n → n ≤ proxyTo → ∀ r, hist.runs[n - n0]? = some r →
    ∀ root ∈ r.body.executions, root.running.context.caller = usdcAdmin →
      root.running.context.recipient = usdc →
        admW root.running.context root.running.state.world &&& mask160 = usdcAdmin.toU256

private theorem adminVisit_eq_root {hist : History} {n0 n : Nat} (facts : AdminRootFacts hist n0)
    (code : ProxyCodeAtAdminRoots hist n0) (word : AdminWordAtAdminRoots hist n0)
    (hlo : proxyFrom < n) (hhi : n ≤ proxyTo) {r : Block.Run hist.cfg}
    (hr : hist.runs[n - n0]? = some r) {root : TopLevel.Execution} (hm : root ∈ r.body.executions)
    {u : Frame.Run.Visit} (hu : u ∈ root.run.visits) (hfs : u.frameStart = true)
    (hrec : u.node.start.context.recipient = usdc) (hc : u.node.start.context.caller = usdcAdmin) :
    u = rootVisit root := by
  obtain ⟨hn, hcode⟩ := facts.codeless n hlo hhi r hr root hm
  rcases root_codeless_caller hn hcode hu hfs hc with he | ⟨_, hcaller, _⟩
  · exact he
  · apply AdminRoot.adminFrame_root hn hcode ?_ hu hfs hrec hc
    intro hrootRec
    exact ⟨code n hlo hhi r hr root hm hcaller hrootRec, (r.executions_run_entered root hm).2,
      by rw [hcaller, word n hlo hhi r hr root hm hcaller hrootRec]⟩

/-- Every admin frame into the proxy in the span is the corresponding signed opening call. -/
theorem adminSends_of_codeless {hist : History} {n0 : Nat} (facts : AdminRootFacts hist n0)
    (code : ProxyCodeAtAdminRoots hist n0) (word : AdminWordAtAdminRoots hist n0) :
    AdminSends hist n0 := by
  intro n hlo hhi r hr root hm u hu hfs hrec hcaller
  have hroot := adminVisit_eq_root facts code word hlo hhi hr hm hu hfs hrec hcaller
  subst u
  change root.running.context.caller = usdcAdmin at hcaller
  have hpos : 0 < blockSentCount hist usdcAdmin (n - n0) := by
    rw [blockSentCount, hr]
    exact sentCount_pos_of_mem hm hcaller
  obtain ⟨w, hw, rfl⟩ := facts.onlyOpening n hlo hhi hpos
  obtain ⟨r', hr', signed, hsigned, hsender, hcall⟩ := facts.opening w hw
  have heq := Option.some.inj (hr.symm.trans hr')
  subst r'
  have hcount := facts.countOpening w hw
  rw [blockSentCount, hr] at hcount
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hsigned
  obtain ⟨_, rfl⟩ := sentCount_unique (Nat.le_of_eq hcount) hi hj hcaller hsender
  exact ⟨w, hw, rfl, hcall⟩

/-- In each opening block, two admin frames into the proxy occupy the same recorded root slot
and are the same visit. -/
theorem adminSendsOnce_of_codeless {hist : History} {n0 : Nat} (facts : AdminRootFacts hist n0)
    (code : ProxyCodeAtAdminRoots hist n0) (word : AdminWordAtAdminRoots hist n0) :
    AdminSendsOnce hist n0 := by
  intro w hw r hr i j ri rj hi hj u hu v hv hfu hfv hru hcu hrv hcv
  obtain ⟨hlo, hhi⟩ := opening_in_range hw
  have eu := adminVisit_eq_root facts code word hlo hhi hr (List.mem_of_getElem? hi) hu hfu hru hcu
  have ev := adminVisit_eq_root facts code word hlo hhi hr (List.mem_of_getElem? hj) hv hfv hrv hcv
  subst u v
  change ri.running.context.caller = usdcAdmin at hcu
  change rj.running.context.caller = usdcAdmin at hcv
  have hcount := facts.countOpening w hw
  rw [blockSentCount, hr] at hcount
  obtain ⟨hij, rfl⟩ := sentCount_unique (Nat.le_of_eq hcount) hi hj hcu hcv
  exact ⟨hij, rfl⟩

/-- At a window opening, the admin's frame into USDC is the root's own frame. -/
theorem adminFrameAtRoot_of_codeless {hist : History} {n0 : Nat} (facts : AdminRootFacts hist n0)
    (code : ProxyCodeAtAdminRoots hist n0) (word : AdminWordAtAdminRoots hist n0) :
    AdminFrameAtRoot hist n0 := by
  intro w hw r hr root hm u hu hfs hrec hc
  obtain ⟨hlo, hhi⟩ := opening_in_range hw
  exact congrArg (fun visit : Frame.Run.Visit => visit.node.start)
    (adminVisit_eq_root facts code word hlo hhi hr hm hu hfs hrec hc)

end Blanc.V4.Usdc.AdminFacts
