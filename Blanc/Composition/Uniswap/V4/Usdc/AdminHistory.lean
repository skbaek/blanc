import Blanc.Chain.CodelessCount
import Blanc.Chain.CodelessEntry
import Blanc.Composition.Uniswap.V4.Usdc.AdminForks

/-! # The three signed opening transactions exhaust the USDC admin's nonce growth -/

namespace Blanc.V4.Usdc.AdminHistory

open Jaune Blanc.Chain Blanc.V4.Headline Blanc.V4.Usdc.ProxyWindows
  Blanc.V4.Usdc.ProxyWalk Blanc.V4.Usdc.AdminForks

/-- In the inclusive proxy range, no executed root is a creation at the admin's address or
tries a creation at it. -/
def NoCreationAtAdmin (hist : History) : Prop :=
  ∀ r ∈ hist.runs, proxyFrom ≤ r.block.header.number → r.block.header.number ≤ proxyTo →
    ∀ root ∈ r.body.executions, RootNoCreateAt usdcAdmin root

/-- ABI-encoded `changeAdmin(address)` calldata. -/
def changeAdminCalldata (a : Address) : Bytes :=
  [0x8f, 0x28, 0x39, 0x70] ++ a.toU256.toBytes

/-- Each opening block contains the signed transaction from the USDC admin to the proxy with
`changeAdmin` calldata naming that window's upgrader. This reads the attached transaction
record (sender, destination, and calldata) from the recorded block body. -/
def OpeningCalls (hist : History) (n0 : Nat) : Prop :=
  ∀ w ∈ usdcWindows, ∃ r, hist.runs[w.opens - n0]? = some r ∧
    ∃ tx : Transaction.Result, Body.OperationResult.transaction tx ∈ r.body.operationResults ∧
      tx.sender = usdcAdmin ∧ tx.transaction.type.to? = some usdc ∧
      tx.transaction.data = changeAdminCalldata w.upgrader

theorem opening_in_range {w : UsdcWindow} (hw : w ∈ usdcWindows) :
    proxyFrom < w.opens ∧ w.opens ≤ proxyTo := by
  simp only [usdcWindows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> decide

private theorem opening_decodes {w : UsdcWindow} (hw : w ∈ usdcWindows) {ctx : CallContext}
    (hrec : ctx.recipient = usdc) (hdata : ctx.calldata = changeAdminCalldata w.upgrader) :
    CallsUsdc ctx selChangeAdmin w.upgrader := by
  refine ⟨hrec, ?_⟩
  unfold selW argW
  rw [hdata]
  simp only [usdcWindows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> decide

/-- The recorded root of each signed opening transaction, using the mainnet fork scope
and the actual non-precompile call entry. -/
theorem opening_roots {hist : History} {n0 : Nat}
    (numbered : Numbered hist n0) (hn0 : n0 ≤ proxyFrom)
    (hforks : UnderUsdcForks hist) (hopen : OpeningCalls hist n0) :
    ∀ w ∈ usdcWindows, ∃ r, hist.runs[w.opens - n0]? = some r ∧
      ∃ root ∈ r.body.executions, root.running.context.caller = usdcAdmin ∧
        CallsUsdc root.running.context selChangeAdmin w.upgrader := by
  intro w hw
  obtain ⟨r, hr, tx, htx, hs, ht, hd⟩ := hopen w hw
  obtain ⟨hm, he⟩ := List.getElem?_eq_some_iff.mp hr
  obtain ⟨hlo, hhi⟩ := opening_in_range hw
  have hnum : r.block.header.number = w.opens := by
    rw [← he, numbered _ hm]
    omega
  obtain ⟨hn, hdel, _, hp⟩ := usdcForkScope_admin_rules
    (hforks r (List.mem_of_getElem? hr) (by rw [hnum]; omega) (hnum ▸ hhi))
  obtain ⟨root, hmem, hcaller, hrec, hc⟩ := blockRun_call_execution r hn hdel hp htx ht
  exact ⟨r, hr, root, hmem, hcaller.trans hs, opening_decodes hw hrec (hc.trans hd)⟩

private def openingIndices (n0 : Nat) : Finset Nat :=
  (usdcWindows.map fun w => w.opens - n0).toFinset

private theorem mem_openingIndices_iff {n0 i : Nat} :
    i ∈ openingIndices n0 ↔ ∃ w ∈ usdcWindows, w.opens - n0 = i := by
  rw [openingIndices, List.mem_toFinset]
  exact List.mem_map

private theorem openingIndices_card {n0 : Nat} (hn0 : n0 ≤ proxyFrom) :
    (openingIndices n0).card = 3 := by
  unfold proxyFrom at hn0
  have hne12 : 10743406 - n0 ≠ 12317806 - n0 := by omega
  have hne13 : 10743406 - n0 ≠ 18963710 - n0 := by omega
  have hne23 : 12317806 - n0 ≠ 18963710 - n0 := by omega
  simp only [openingIndices, usdcWindows, List.map_cons, List.map_nil, List.toFinset_cons,
    List.toFinset_nil, Finset.insert_empty]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact hne23 ∘ Finset.mem_singleton.mp
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hne12 h
    · exact hne13 (Finset.mem_singleton.mp h)

private theorem openingCounts {hist : History} {n0 : Nat} (hn0 : n0 ≤ proxyFrom)
    (hcap : sentCountBetween hist usdcAdmin (proxyFrom - n0) (proxyTo - n0) ≤ 3)
    (hlo : ∀ w ∈ usdcWindows, 0 < blockSentCount hist usdcAdmin (w.opens - n0)) :
    ∀ i ∈ Finset.Ioc (proxyFrom - n0) (proxyTo - n0),
      blockSentCount hist usdcAdmin i = if i ∈ openingIndices n0 then 1 else 0 := by
  let s := Finset.Ioc (proxyFrom - n0) (proxyTo - n0)
  let indicator (i : Nat) : Nat := if i ∈ openingIndices n0 then 1 else 0
  have hsub : openingIndices n0 ⊆ s := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := mem_openingIndices_iff.mp hi
    obtain ⟨ha, hb⟩ := opening_in_range hw
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hsum : ∑ i ∈ s, indicator i = 3 := by
    have hfilter : s.filter (· ∈ openingIndices n0) = openingIndices n0 := by
      ext i
      exact Finset.mem_filter.trans
        ⟨And.right, fun hi => ⟨hsub hi, hi⟩⟩
    unfold indicator
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, Nat.mul_one, openingIndices_card hn0]
    rfl
  have hind : ∀ i ∈ s, indicator i ≤ blockSentCount hist usdcAdmin i := by
    intro i _
    unfold indicator
    split
    · rename_i hi
      obtain ⟨w, hw, rfl⟩ := mem_openingIndices_iff.mp hi
      exact hlo w hw
    · exact Nat.zero_le _
  have hupper : ∑ i ∈ s, blockSentCount hist usdcAdmin i ≤ 3 := hcap
  have hlower := Finset.sum_le_sum hind
  have heq : ∑ i ∈ s, indicator i = ∑ i ∈ s, blockSentCount hist usdcAdmin i := by omega
  intro i hi
  exact ((Finset.sum_eq_sum_iff_of_le hind).mp heq i hi).symm

/-- The opening roots, the exact counts of admin-sent roots, and codelessness at visits in
their history span. These feed the proxy window argument. -/
structure AdminRootFacts (hist : History) (n0 : Nat) : Prop where
  opening : ∀ w ∈ usdcWindows, ∃ r, hist.runs[w.opens - n0]? = some r ∧
    ∃ root ∈ r.body.executions, root.running.context.caller = usdcAdmin ∧
      CallsUsdc root.running.context selChangeAdmin w.upgrader
  onlyOpening : ∀ n, proxyFrom < n → n ≤ proxyTo →
    0 < blockSentCount hist usdcAdmin (n - n0) → ∃ w ∈ usdcWindows, n = w.opens
  countOpening : ∀ w ∈ usdcWindows, blockSentCount hist usdcAdmin (w.opens - n0) = 1
  codeless : ∀ n, proxyFrom < n → n ≤ proxyTo →
    ∀ r, hist.runs[n - n0]? = some r → ∀ root ∈ r.body.executions,
      root.running.context.block.rules.stateGas = none ∧
        ∀ v ∈ root.run.visits, v.node.start.context.recipient = usdcAdmin →
          v.node.start.context.code.size = 0

/-- The four chain readings used here are the initial empty code, final nonce, final
pre-Prague header (through `UnderUsdcForks`), and the three signed opening transactions.
The initial nonce-zero lower bound holds for every state. -/
theorem adminRoots_of_reads {hist : History} {n0 : Nat}
    (numbered : Numbered hist n0) (covers : n0 ≤ proxyFrom ∧ proxyTo - n0 < hist.runs.length)
    (forks : UnderUsdcForks hist) (noCreate : NoCreationAtAdmin hist) (opening : OpeningCalls hist n0)
    (seed : CodeAtBlockEnd hist (proxyFrom - n0) usdcAdmin .empty)
    (finish : NonceAtBlockEnd hist (proxyTo - n0) usdcAdmin 3) :
    AdminRootFacts hist n0 := by
  have horder : proxyFrom ≤ proxyTo := by decide
  have hidx_order : proxyFrom - n0 ≤ proxyTo - n0 := by omega
  obtain ⟨hin, hcode⟩ := seed
  have hseed : Bare usdcAdmin 0 hist.runs[proxyFrom - n0].post.state :=
    ⟨by change (hist.runs[proxyFrom - n0].post.state.getCode usdcAdmin).size = 0; rw [hcode]; rfl,
      Nat.zero_le _⟩
  have hnum (i : Nat) (hi : i < hist.runs.length) (hb : proxyFrom - n0 < i)
      (he : i ≤ proxyTo - n0) : proxyFrom ≤ hist.runs[i].block.header.number ∧
        hist.runs[i].block.header.number ≤ proxyTo := by
    rw [numbered i hi]
    have hbase := covers.1
    omega
  have hrules (i : Nat) (hi : i < hist.runs.length) (hb : proxyFrom - n0 < i)
      (he : i ≤ proxyTo - n0) :=
    usdcForkScope_admin_rules (forks _ (List.getElem_mem hi) (hnum i hi hb he).1 (hnum i hi hb he).2)
  have hspan := history_bare hidx_order covers.2 (show systemAddress ≠ usdcAdmin by decide)
    (fun i hi hb he => let hr := hrules i hi hb he; ⟨hr.1, hr.2.1, hr.2.2.1⟩)
    (fun i hi hb he => noCreate _ (List.getElem_mem hi) (hnum i hi hb he).1 (hnum i hi hb he).2) hseed
  have hcap : sentCountBetween hist usdcAdmin (proxyFrom - n0) (proxyTo - n0) ≤ 3 := by
    obtain ⟨hf, hnonce⟩ := finish
    have hb := (hspan _ hf hidx_order (Nat.le_refl _)).1.2
    rw [Nat.zero_add, hnonce] at hb
    exact hb
  have hroots := opening_roots numbered covers.1 forks opening
  have hcounts := openingCounts covers.1 hcap (fun w hw => by
    obtain ⟨r, hr, root, hm, hs, _⟩ := hroots w hw
    rw [blockSentCount, hr]
    exact sentCount_pos_of_mem hm hs)
  refine ⟨hroots, ?_, ?_, ?_⟩
  · intro n hlo hhi hpos
    have hidx : n - n0 ∈ Finset.Ioc (proxyFrom - n0) (proxyTo - n0) :=
      Finset.mem_Ioc.mpr ⟨by have := covers.1; omega, by omega⟩
    rw [hcounts _ hidx] at hpos
    split at hpos
    · rename_i hm
      obtain ⟨w, hw, he⟩ := mem_openingIndices_iff.mp hm
      have hw' := (opening_in_range hw).1
      exact ⟨w, hw, by have := covers.1; omega⟩
    · cases hpos
  · intro w hw
    obtain ⟨hlo, hhi⟩ := opening_in_range hw
    have hidx : w.opens - n0 ∈ Finset.Ioc (proxyFrom - n0) (proxyTo - n0) :=
      Finset.mem_Ioc.mpr ⟨by have := covers.1; omega, by omega⟩
    exact (hcounts _ hidx).trans (ite_eq_left (mem_openingIndices_iff.mpr ⟨w, hw, rfl⟩))
  · intro n hlo hhi r hr root hm
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hr
    have hlt : proxyFrom - n0 < n - n0 := by have := covers.1; omega
    have hle : n - n0 ≤ proxyTo - n0 := by omega
    obtain ⟨hblock, hvisits⟩ := (hspan _ hi (Nat.le_of_lt hlt) hle).2 hlt root hm
    exact ⟨by rw [hblock]; exact (hrules _ hi hlt hle).1, hvisits⟩

end Blanc.V4.Usdc.AdminHistory
