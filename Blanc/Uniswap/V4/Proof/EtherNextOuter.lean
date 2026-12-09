import Blanc.Chain.EtherHistoryScans
import Blanc.Uniswap.V4.Proof.EtherNextRoot
import Blanc.Uniswap.V4.Proof.NextWorldsOuter
import Blanc.Uniswap.V4.Proof.OwedFrames
import Blanc.Lift.UniswapV4.PoolManager.WalkCore

/-! Ether accounting at the outer successors of an accepted history. -/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain

private theorem transaction_etherTrace {block : BlockContext} {s : State} {tx : Jaune.Transaction}
    {bout bo : BlockOutput} {index : Nat} {run : Transaction.Result} (a : Address) (code : ByteArray)
    (cut b : Nat) (hsize : 23 < code.size) (hn : block.rules.stateGas = none)
    (h : Transaction.run block s bout tx index = .ok (run, bo))
    (hB : cut ≤ b → totalEther s < 2 ^ 256) :
    EtherOuterTrace a code cut s run.state (txPoints b run) := by
  have hex := h
  unfold Transaction.run at hex
  obtain ⟨admitted, had, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨prepared, hp, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨msg, hm, hex⟩ := Except.bind_eq_ok hex
  unfold Transaction.settle at hex
  obtain ⟨_, _, hex⟩ := Except.bind_eq_ok hex
  have he : run.entry = prepared.input := by cases hex; rfl
  have htop : TopLevel.run run.entry = .ok run.messageResult := by
    cases hex
    exact Except.mapError_eq_ok_iff.mp hm
  obtain ⟨horig, hblock, _, _⟩ := transaction_prepare_start hp
  obtain ⟨hcaller, hpay, hcode, hbal⟩ := transaction_prepare_etherCuts hp
  have hpayer (hc : s.getCode a = code) : admitted.sender ≠ a := by
    intro heq
    have heligible := transaction_admitted_sender_code had
    rw [heq, hc] at heligible
    rcases heligible with hempty | hdelegate
    · have hz : code.size = 0 := beq_iff_eq.mp hempty
      omega
    · have h23 : code.size = 23 := hdelegate.1
      omega
  have hentry (hc : run.entry.checkpoint.world.state.getCode a = code) :
      run.entry.message.context.caller ≠ a := by
    rw [he, hcaller]
    exact hpayer ((hcode a).symm ▸ (he ▸ hc))
  have htransfer : run.entry.message.transfersValue = false → run.entry.message.context.value = 0 := by
    rw [he, hpay]
    intro hf
    cases hf
  have hB' (hc : cut ≤ b) : totalEther run.entry.checkpoint.world.state < 2 ^ 256 := by
    obtain ⟨B1, hle, _, hsum⟩ := (transaction_bound hn (hB hc) h).frames
    have hB1 := (Nat.le_add_right B1 (refundOf run)).trans
      ((Nat.le_add_right _ (tipOf run)).trans hsum)
    exact Nat.lt_of_le_of_lt (hle.trans hB1) (hB hc)
  have hnr : run.entry.message.context.block.rules.stateGas = none := by rw [he, hblock]; exact hn
  have hinitial := EtherOuterTrace.marker (a := a) (code := code) (cut := cut)
    (p := {world := stateWorld s, block := b}) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ => le_refl _)
  have hcheckpoint := EtherOuterTrace.marker (a := a) (code := code) (cut := cut)
    (p := {world := run.entry.checkpoint.world, block := b}) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
    (fun hc _ => by rw [he, hbal a (hpayer hc)])
  have hmessage := top_etherTrace a code cut b hsize hnr hentry htransfer hB' htop
  have hsettled := txSettlement_etherTrace a code cut b (show code.size ≠ 0 by omega) hn h hB
  rw [txPoints_eq_settlement, he, horig, ← he]
  exact hinitial.append (hcheckpoint.append (hmessage.append hsettled))

private theorem system_etherTrace {block : BlockContext} {s : State} {target : Address}
    {codeIn : ByteArray} {data : Bytes} {run : SystemCall.Result} (a : Address) (code : ByteArray)
    (cut b : Nat) (hsize : 23 < code.size) (hn : block.rules.stateGas = none)
    (hsys : systemAddress ≠ a)
    (h : SystemCall.run block s target codeIn data = .ok run)
    (hB : cut ≤ b → totalEther s < 2 ^ 256) :
    EtherOuterTrace a code cut s run.settlement.state (sysPoints b run) := by
  have hex := h
  unfold SystemCall.run at hex
  obtain ⟨msg, hm, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨_, _, hex⟩ := Except.bind_eq_ok hex
  have he : run.input = TopLevel.systemInput block s target codeIn data := by cases hex; rfl
  have htop : TopLevel.run run.input = .ok run.messageResult := by cases hex; exact hm
  have hby : run.input.checkpoint.world.state = s := by rw [he]; rfl
  have hnr : run.input.message.context.block.rules.stateGas = none := by rw [he]; exact hn
  have hcaller (_ : run.input.checkpoint.world.state.getCode a = code) :
      run.input.message.context.caller ≠ a := by rw [he]; exact hsys
  have hvalue (_ : run.input.message.transfersValue = false) : run.input.message.context.value = 0 := by
    rw [he]; rfl
  have hcheckpoint := EtherOuterTrace.marker (a := a) (code := code) (cut := cut)
    (p := {world := run.input.checkpoint.world, block := b}) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
    (fun _ _ => by rw [hby])
  have hmsg := top_etherTrace a code cut b hsize hnr hcaller hvalue (fun hc => hby.symm ▸ hB hc) htop
  exact hcheckpoint.append hmsg

private theorem record_etherTrace {block : BlockContext} {s : State} {rec : Body.OperationResult}
    (a : Address) (code : ByteArray) (cut b : Nat) (hsize : 23 < code.size) (hsys : systemAddress ≠ a)
    (hn : block.rules.stateGas = none) (hrec : RecValid block s rec)
    (hB : cut ≤ b → totalEther s + recW rec < 2 ^ 256) :
    EtherOuterTrace a code cut s (opAfter s rec) (opPoints b s rec) := by
  have hpre (hc : cut ≤ b) := Nat.lt_of_le_of_lt (Nat.le_add_right (totalEther s) (recW rec)) (hB hc)
  cases rec with
  | transaction run =>
    obtain ⟨bout, tx, i, out, hrun⟩ := hrec
    exact transaction_etherTrace a code cut b hsize hn hrun hpre
  | systemCall i target run =>
    obtain ⟨codeIn, data, hrun⟩ := hrec
    exact system_etherTrace a code cut b hsize hn hsys hrun hpre
  | requestCall i ty target run =>
    exact system_etherTrace a code cut b hsize hn hsys (checkedSystemRun_ok hrec) hpre
  | withdrawals i ws => exact withdrawals_etherTrace a code cut b s ws hB
  | rewards => exact hrec.elim
  | depositRequests | buildAccessList | checkAccessListLimit => exact EtherOuterTrace.nil _ _ _ _

private theorem records_etherTrace {block : BlockContext} (a : Address) (code : ByteArray)
    (cut b : Nat) (hsize : 23 < code.size) (hsys : systemAddress ≠ a) (hn : block.rules.stateGas = none)
    (records : List Body.OperationResult) (s t : State) (h : Threaded block s records t)
    (hB : cut ≤ b → totalEther s + (records.map recW).sum < 2 ^ 256) :
    EtherOuterTrace a code cut s t (opsPoints b s records) := by
  induction records generalizing s with
  | nil =>
    have he : t = s := h
    rw [he]
    exact EtherOuterTrace.nil _ _ _ _
  | cons rec tail ih =>
    obtain ⟨hrec, htail⟩ := h
    have hbudget (hc : cut ≤ b) :
        (totalEther s + recW rec) + (tail.map recW).sum < 2 ^ 256 := by
      rw [Nat.add_assoc]
      exact hB hc
    have hrecB (hc : cut ≤ b) : totalEther s + recW rec < 2 ^ 256 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hbudget hc)
    have htailB (hc : cut ≤ b) : totalEther (opAfter s rec) + (tail.map recW).sum < 2 ^ 256 := by
      have hs := (recPoints_le (b := b) hrec hn (le_refl (totalEther s + recW rec)) (hrecB hc)).2
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hs _) (hbudget hc)
    exact (record_etherTrace a code cut b hsize hsys hn hrec hrecB).append (ih _ htail htailB)

private def blockEtherPoints {cfg : ChainConfig} (x : Block.Run cfg × Nat) : List Point :=
  opsPoints x.2 x.1.parent.state x.1.body.operationResults ++ [tipPoint (x.2 + 1) x.1.post.state]

private theorem block_etherTrace (a : Address) (code : ByteArray) (cut b : Nat)
    (hsize : 23 < code.size) (hsys : systemAddress ≠ a) {cfg : ChainConfig} (r : Block.Run cfg)
    (hf : r.fork ∈ managerForks)
    (hB : cut ≤ b → totalEther r.parent.state + withdrawalTotal r.block.withdrawals < 2 ^ 256) :
    EtherOuterTrace a code cut r.parent.state r.post.state (blockEtherPoints (r, b)) := by
  obtain ⟨hn, hpow⟩ := managerForks_rules hf
  have hex := r.run_eq
  unfold Block.runBodyRecorded at hex
  obtain ⟨decoded, _, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨⟨records, final⟩, hbody, hex⟩ := Except.bind_eq_ok hex
  have hr := (Except.ok.inj hex).symm
  have hstate := r.post_state
  rw [hr] at hstate
  obtain ⟨hops, hsum⟩ := operations_facts (block := initBlockContext r.fork r.parent r.block.header) hpow decoded r.block.ommers r.block.withdrawals
  obtain ⟨ht, hrs⟩ := bodyRun_threaded _ _ _ _ hops hbody
  have hrecordB (hc : cut ≤ b) :
      totalEther r.parent.state + (records.map recW).sum < 2 ^ 256 := by
    rw [hrs]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hsum _) (hB hc)
  have htrace := records_etherTrace (block := initBlockContext r.fork r.parent r.block.header)
    a code cut b hsize hsys hn records _ _ ht hrecordB
  change EtherOuterTrace a code cut r.parent.state final.state
    (opsPoints b r.parent.state records) at htrace
  rw [hstate] at htrace
  unfold blockEtherPoints
  rw [hr]
  exact htrace.append (EtherOuterTrace.marker (p := tipPoint (b + 1) r.post.state)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ => le_refl _))

private theorem runs_etherTrace {cfg : ChainConfig} {start final : BlockChain}
    {runs : List (Block.Run cfg)}
    (a : Address) (code : ByteArray) (cut : Nat) (hsize : 23 < code.size) (hsys : systemAddress ≠ a)
    (h : IsHistory cfg start runs final) (covered : ∀ r ∈ runs, r.fork ∈ managerForks)
    (hB : ∀ (i : Nat) (hi : i < runs.length), cut ≤ i →
      totalEther runs[i].parent.state + withdrawalTotal runs[i].block.withdrawals < 2 ^ 256) :
    EtherOuterTrace a code cut start.state final.state (runs.zipIdx.flatMap blockEtherPoints) := by
  induction h with
  | refl => exact EtherOuterTrace.nil _ _ _ _
  | @step runs last _ ih =>
    have hp : ∀ r ∈ runs, r.fork ∈ managerForks :=
      fun r hmem => covered r (List.mem_append_left _ hmem)
    have hpB (i : Nat) (hi : i < runs.length) (hc : cut ≤ i) :
        totalEther runs[i].parent.state + withdrawalTotal runs[i].block.withdrawals < 2 ^ 256 := by
      have hlen : i < (runs ++ [last]).length := by rw [List.length_append]; omega
      have hh := hB i hlen hc
      rwa [List.getElem_append_left hi] at hh
    have hlB (hc : cut ≤ runs.length) :
        totalEther last.parent.state + withdrawalTotal last.block.withdrawals < 2 ^ 256 := by
      have hlen : runs.length < (runs ++ [last]).length := by rw [List.length_append]; simp only [List.length_singleton, Nat.lt_add_one]
      have hh := hB runs.length hlen hc
      simpa only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] using hh
    have hl := block_etherTrace a code cut runs.length hsize hsys last
      (covered last (List.mem_append_right _ (List.mem_singleton_self _))) hlB
    rw [List.zipIdx_append, List.flatMap_append]
    simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (ih hp hpB).append hl

/-- The accepted block budgets give exactly the local headroom needed by the outer successors. -/
theorem history_etherOuterPairs (hist : History) (hcov : UnderManagerForks hist) (p : hist.Place)
    (a : Address) (code : ByteArray)
    (hsize : 23 < code.size) (hsys : systemAddress ≠ a) (hB : hist.EtherBelowFrom p) :
    EtherOuterPairs a code (hist.pt p).block hist.points := by
  have hi := EtherOuterTrace.marker (a := a) (code := code) (cut := (hist.pt p).block)
    (p := tipPoint 0 hist.start.state) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ => le_refl _)
  exact (hi.append (runs_etherTrace a code (hist.pt p).block hsize hsys hist.isHistory hcov hB)).pairs

end Blanc.V4.Proof.Owed

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

private theorem managerCode_size_gt_designator : 23 < managerCode.size := by
  rw [managerCode_eq_returned]
  show 23 < returnedRuntime.length
  unfold returnedRuntime
  rw [List.length_append, List.length_append, show (addrWord manager).length = 32 from U256.length_toBytes _]
  omega

/-- A destination of a non-segment step cannot have a paying call in flight from the manager. -/
theorem OtherConfig.no_manager_spawn {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b)
    {v : Frame.Run.Visit} (hv : (hist.pt b).visit = some v)
    (hm : RunsAs manager v.node.start.context = true) : spawnOf v = none := by
  have hpb : p ≤ b := by
    show p.val ≤ b.val
    have : p.val ≤ a.val := h.pa
    have := h.next
    omega
  cases hfs : v.frameStart
  · rw [h.not_manager_cont hv hfs] at hm
    cases hm
  · have hf := Owed.manager_frames Owed.manager_code_statement hist h.covered p b v h.rooted hpb hv hfs hm
    have hquiet := Blanc.Lift.UniswapV4.PoolManager.managerFrame_entry_not_call hf
    cases hsp : spawnOf v with
    | none => rfl
    | some sp =>
      rw [isCallNode_of_spawn hsp] at hquiet
      cases hquiet

/-- The actual outside-frame successor cases of the ether step. -/
theorem OtherConfig.ether_outer {hist : History} {p a b : hist.Place}
    (h : OtherConfig hist p a b) (hB : hist.EtherBelowFrom p) (hcode : ManagerCoded hist a)
    (hedge : OuterEdge (hist.pt a) (hist.pt b)) :
    EtherMove manager (hist.pt a) (hist.pt b) := by
  have hpb : p ≤ b := by
    show p.val ≤ b.val
    have : p.val ≤ a.val := h.pa
    have := h.next
    omega
  have hcode' := Owed.manager_stored_code_statement hist h.covered p b h.rooted hpb
  have hsafe : SafeTerminal manager (hist.pt a) :=
    fun v hv ha => ((Owed.manager_code_at_or_after_root hist h.covered p a h.rooted h.pa).2 v hv (beq_iff_eq.mpr ha)).2.1
  have hb : hist.points[a.val + 1]? = some (hist.pt b) := by rw [← h.next]; exact getElem?_pt hist b
  exact Owed.history_etherOuterPairs hist h.covered p manager managerCode managerCode_size_gt_designator
    (by decide +kernel) hB a.val _ _ (getElem?_pt hist a) hb h.kept h.notRestored hcode hcode' hsafe
    (fun ht => hist.totalEther_lt_of_le h.covered.rules hB h.pa (.inl ht))
    (fun _ hv hm => h.no_manager_spawn hv hm) hedge (hist.block_mono hpb)

end Blanc.V4.Proof
