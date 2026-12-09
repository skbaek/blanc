import Blanc.Chain.WordsHistoryScans
import Blanc.Uniswap.V4.Proof.NextWorldsOuterRoot
import Blanc.Uniswap.V4.Proof.OwedCodeHistory
import Blanc.Uniswap.V4.Proof.SolvencyStepAssembly

/-! Actual outer edges of the history's accepted operation and block traces. -/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain

private theorem transaction_outerTrace {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {bo : BlockOutput}
    (a : Address) (code : ByteArray) (b : Nat) (hs : code.size ≠ 0)
    (hd : ¬ isValidDelegation code) (hn : block.rules.stateGas = none)
    (h : Transaction.run block q bout tx index = .ok (run, bo)) :
    OuterTrace a code q run.state (txPoints b run) := by
  obtain ⟨_, prep, hp, he, htop⟩ := transaction_run_input h
  obtain ⟨horig, hb, _, _⟩ := transaction_prepare_start hp
  have hτ := transaction_prepare_transient_empty hp
  rw [← he] at horig hb hτ
  have hnr : run.entry.message.context.block.rules.stateGas = none := by rw [hb]; exact hn
  have hpre (hc : q.getCode a = code) : StorageUnchanged a q run.entry.checkpoint.world.state := by
    rw [he]
    exact transaction_prepare_storageUnchanged (by rwa [hc]) hp
  have first := OuterTrace.marker (code := code) (pt := {world := stateWorld q, block := b})
    (⟨rfl, rfl, rfl, rfl, rfl⟩) rfl rfl (fun _ => StorageUnchanged.refl a q)
  have cp := OuterTrace.marker (code := code) (pt := {world := run.entry.checkpoint.world, block := b})
    (⟨rfl, rfl, rfl, rfl, rfl⟩) rfl hτ hpre
  have hmessage := top_outerTrace a code b hs hd hnr hτ htop
  have hsettle := txSettlement_outerTrace a code b hs hnr h
  rw [txPoints_eq_settlement, horig]
  exact first.append (cp.append (hmessage.append hsettle))

private theorem system_outerTrace {block : BlockContext} {q : State} {target : Address}
    {data : Bytes} {sr : SystemCall.Result} (a : Address) (code : ByteArray) (b : Nat) (hs : code.size ≠ 0)
    (hd : ¬ isValidDelegation code) (hn : block.rules.stateGas = none)
    (h : SystemCall.run block q target (q.getCode target) data = .ok sr) :
    OuterTrace a code q sr.settlement.state (sysPoints b sr) := by
  obtain ⟨hworld, hb, _, _, hrun⟩ := systemRun_input h
  have ht := systemRun_transient_empty h
  have hnr : sr.input.message.context.block.rules.stateGas = none := by rw [hb]; exact hn
  have mark := OuterTrace.marker (code := code) (pt := {world := sr.input.checkpoint.world, block := b})
    (⟨rfl, rfl, rfl, rfl, rfl⟩) (rfl : sr.input.checkpoint.world.state = sr.input.checkpoint.world.state)
    ht (fun _ => StorageUnchanged.refl a _)
  have htrace := mark.append (top_outerTrace a code b hs hd hnr ht hrun)
  rw [hworld] at htrace
  exact htrace

private theorem credits_storage {a : Address} {code : ByteArray} (hsize : code.size ≠ 0)
    (credits : List (Address × Nat)) (s : State) (hc : s.getCode a = code) :
    StorageUnchanged a s (creditAll credits s) := by
  induction credits generalizing s with
  | nil => rfl
  | cons credit credits ih =>
    change StorageUnchanged a s (creditAll credits (s.addBalance credit.1 credit.2.toU256))
    have hw := addBalance_storageUnchanged a (Or.inr (by change (s.getCode a).size ≠ 0; rwa [hc]))
      credit.1 credit.2.toU256
    exact hw.trans (ih _ (code_addBalance hsize hc _ _))

private theorem rewards_outerTrace (a : Address) (code : ByteArray) (b : Nat) (hs : code.size ≠ 0)
    (q : State) (cb : Address) (r : Nat) (credits : List (Address × Nat)) :
    OuterTrace a code q (opAfter q (.rewards cb r credits)) (opPoints b q (.rewards cb r credits)) := by
  let s := opAfter q (.rewards cb r credits)
  apply OuterTrace.marker (pt := settlementPoint b s) (plain_settlementPoint ..) rfl rfl
  intro hc
  have hcredit := addBalance_storageUnchanged a (Or.inr (by change (q.getCode a).size ≠ 0; rwa [hc])) cb r.toU256
  exact hcredit.trans (credits_storage hs credits _ (code_addBalance hs hc _ _))

/-- Every accepted body operation links its actual points to its before and after state, including
operations with no recorded point. -/
theorem stepRun_outerTrace {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} (a : Address) (code : ByteArray) (b : Nat)
    (hs : code.size ≠ 0) (hd : ¬ isValidDelegation code) (hn : block.rules.stateGas = none)
    (h : Body.stepRecorded block q op = .ok (rec, next)) :
    next.state = opAfter q.state rec ∧ OuterTrace a code q.state next.state (opPoints b q.state rec) := by
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, transaction_outerTrace a code b hs hd hn hrun⟩
  | systemCall addr d i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨data, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, system_outerTrace a code b hs hd hn (Except.mapError_eq_ok_iff.mp hr)⟩
  | requestCall type addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, system_outerTrace a code b hs hd hn (requestCall_native hr)⟩
  | withdrawals ws i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    refine ⟨rfl, ?_⟩
    have hw := outerTrace_scan a code b q.state withdrawalStep ws (fun w wd hc =>
      addBalance_storageUnchanged a (Or.inr (by change (w.getCode a).size ≠ 0; rwa [hc])) _ _)
    rw [scanl_getLast] at hw
    exact hw
  | rewards cb r credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨rfl, rewards_outerTrace a code b hs q.state cb r credits⟩
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, OuterTrace.nil _ _ _⟩
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨rfl, OuterTrace.nil _ _ _⟩
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, OuterTrace.nil _ _ _⟩

theorem body_outerTrace {block : BlockContext} {q final : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {records : List Body.OperationResult}
    (a : Address) (code : ByteArray) (b : Nat) (hs : code.size ≠ 0) (hd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none) (h : Body.runRecorded block q ops = .ok (records, final)) :
    OuterTrace a code q.state final.state (opsPoints b q.state records) := by
  induction ops generalizing q records with
  | nil =>
    cases h
    exact OuterTrace.nil _ _ _
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, fin⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hnxt, hp⟩ := stepRun_outerTrace a code b hs hd hn hstep
    have ht := ih hbody
    rw [hnxt] at hp ht
    exact hp.append ht

private def blockTracePoints {cfg : ChainConfig} (x : Block.Run cfg × Nat) : List Point :=
  opsPoints x.2 x.1.parent.state x.1.body.operationResults ++ [tipPoint (x.2 + 1) x.1.post.state]

private theorem blockRun_outerTrace (a : Address) (code : ByteArray) (b : Nat)
    (hs : code.size ≠ 0) (hd : ¬ isValidDelegation code) {cfg : ChainConfig} (r : Block.Run cfg)
    (hf : r.fork ∈ managerForks) :
    OuterTrace a code r.parent.state r.post.state (blockTracePoints (r, b)) := by
  have hb := r.run_eq
  unfold Block.runBodyRecorded at hb
  obtain ⟨_, _, hb⟩ := Except.bind_eq_ok hb
  obtain ⟨⟨records, final⟩, hbody, hb⟩ := Except.bind_eq_ok hb
  have hr := (Except.ok.inj hb).symm
  have hstate := r.post_state
  rw [hr] at hstate
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := by
    simp only [managerForks, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | hf | hf | hf | hf <;> rw [hf] <;> rfl
  have htrace := body_outerTrace a code b hs hd hn hbody
  change OuterTrace a code r.parent.state final.state (opsPoints b r.parent.state records) at htrace
  rw [hstate] at htrace
  unfold blockTracePoints
  rw [hr]
  exact htrace.append (OuterTrace.marker (pt := tipPoint (b + 1) r.post.state)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ => StorageUnchanged.refl a _))

private theorem runs_outerTrace {cfg : ChainConfig} {start final : BlockChain} {runs : List (Block.Run cfg)}
    (a : Address) (code : ByteArray) (hs : code.size ≠ 0) (hd : ¬ isValidDelegation code)
    (h : IsHistory cfg start runs final) (covered : ∀ r ∈ runs, r.fork ∈ managerForks) :
    OuterTrace a code start.state final.state (runs.zipIdx.flatMap blockTracePoints) := by
  induction h with
  | refl => exact OuterTrace.nil _ _ _
  | @step runs last _ ih =>
    have hp : ∀ r ∈ runs, r.fork ∈ managerForks :=
      fun r hm => covered r (List.mem_append_left _ hm)
    have hlast := blockRun_outerTrace a code runs.length hs hd last
      (covered last (List.mem_append_right _ (List.mem_singleton_self _)))
    rw [List.zipIdx_append, List.flatMap_append]
    simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (ih hp).append hlast

/-- The history links all outer adjacency cases across transaction and block boundaries. -/
theorem history_outerPairs (hist : History) (hcov : UnderManagerForks hist) (a : Address) (code : ByteArray)
    (hs : code.size ≠ 0) (hd : ¬ isValidDelegation code) :
    OuterPairs a code hist.points := by
  have initial := OuterTrace.marker (code := code) (pt := tipPoint 0 hist.start.state)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ => StorageUnchanged.refl a _)
  exact (initial.append (runs_outerTrace a code hs hd hist.isHistory hcov)).pairs

end Blanc.V4.Proof.Owed

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- The actual outer successor cases of `NextWorldsStatement`: the step either ends at a
non-closing marker or starts at a plain point. The message entry and raw/settled exit
preserve transient storage for the manager, while the first fee, next operation, and
block tip can reset it at two outside points. -/
theorem OtherConfig.worlds_outer {hist : History} {p a b : hist.Place}
    (h : OtherConfig hist p a b) (hcode : ManagerCoded hist a)
    (hedge : OuterEdge (hist.pt a) (hist.pt b)) : NextWorlds hist a b := by
  have hle : p ≤ b := by
    show p.val ≤ b.val
    have hpa : p.val ≤ a.val := h.pa
    have hn := h.next
    omega
  have hcode' := Owed.manager_stored_code_statement hist h.covered p b h.rooted hle
  have hsafe : SafeTerminal manager (hist.pt a) :=
    fun v hv ha => ((Owed.manager_code_at_or_after_root hist h.covered p a h.rooted h.pa).2 v hv (beq_iff_eq.mpr ha)).2.1
  have hb : hist.points[a.val + 1]? = some (hist.pt b) := by
    rw [← h.next]
    exact getElem?_pt hist b
  obtain ⟨hs, ht⟩ := Owed.history_outerPairs hist h.covered manager managerCode managerCode_size_ne
    Owed.managerCode_not_designator a.val _ _ (getElem?_pt hist a) hb
      h.kept h.notRestored hcode hcode' hsafe hedge
  have hstore (k : Nat) : sload manager (hist.world b) k = sload manager (hist.world a) k := by
    unfold sload History.world
    rw [hs]
  rcases ht with ht | ⟨ha, hb, hτ⟩
  · exact .inl ⟨⟨hstore, fun k => by unfold tload History.world; rw [ht]⟩, hcode'⟩
  · refine .inr ⟨⟨ha.2.1, ha.1, ha.2.2.2.2⟩, ⟨hb.2.1, hb.1, hb.2.2.2.2⟩,
      hstore, fun k => ?_, hcode'⟩
    unfold tload History.world
    rw [hτ]
    change (((∅ : TransientStorage).getD manager Storage.empty).get k.toU256).toNat = 0
    rw [Std.TreeMap.getD_emptyc]
    change ((∅ : Std.TreeMap U256 U256 compare).getD k.toU256 0).toNat = 0
    rw [Std.TreeMap.getD_emptyc]
    rfl

/-- The successor of any kept boundary, at a non-closing marker. -/
theorem OtherConfig.worlds_marker {hist : History} {p a b : hist.Place}
    (h : OtherConfig hist p a b) (hcode : ManagerCoded hist a)
    (hv : (hist.pt b).visit = none) (hc : (hist.pt b).closes = false) :
    NextWorlds hist a b :=
  h.worlds_outer hcode (.inl ⟨hv, hc⟩)

/-- The first visit of a message entered from a point outside every frame. -/
theorem OtherConfig.worlds_topEntry {hist : History} {p a b : hist.Place}
    (h : OtherConfig hist p a b) (hcode : ManagerCoded hist a)
    (hout : Outside hist a) {v : Frame.Run.Visit}
    (hv : (hist.pt b).visit = some v) (hstart : v.frameStart = true) :
    NextWorlds hist a b := by
  obtain ⟨hkept, hvisit, hopen⟩ := hout
  have hcloses : (hist.pt a).closes = false := by
    cases hc : (hist.pt a).closes with
    | false => rfl
    | true =>
      obtain ⟨v', hv', hf⟩ := h.pair.closes hc hkept
      rw [hv, Option.some.injEq] at hv'
      subst v'
      rw [hstart] at hf
      cases hf
  have hframe : (hist.pt a).frame = none := by
    cases hf : (hist.pt a).frame with
    | none => rfl
    | some ctx =>
      obtain ⟨v', hv'⟩ := (point_shape hist a).frameVisit ctx hf hcloses
      rw [hvisit] at hv'
      cases hv'
  exact h.worlds_outer hcode (.inr ⟨hvisit, hkept, hframe, hcloses, hopen⟩)

end Blanc.V4.Proof
