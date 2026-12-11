import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Chain.SiteFacts
import Blanc.Uniswap.V4.Proof.F7BeforeHook
import Blanc.Uniswap.V4.Proof.RuleBookExecution

/-!
# The manager never answers `isValidSignature` with the magic value (unit J)

Goal `blanc-uniswap-line-v1`, unit J (USDC statements design, §5): the code fact
`RuleBook.ManagerFacts.noValidation` that the general-holder formulation of F6
(`RuleBook.Applies.poolRules`) takes besides the call facts. Nobody can sign as the manager through
ERC-1271: a direct call to the manager with `isValidSignature(bytes32,bytes)`'s selector
(`0x1626ba7e`) never returns successfully, so it never returns the magic value.

* `managerFrame_rejects_isValidSignature` (frame level): a manager frame whose calldata selector is
  `0x1626ba7e` does not finish. The deployed dispatch accepts only `managerSelectors`
  (`manager_frame_dispatch`), and `0x1626ba7e` is not among them.
* `manager_rejects_validation` (history level): from the manager's root on, no actual spawn
  satisfies `RuleBook.Validates _ _ manager`. A `CALL` or `STATICCALL` runs its recipient's code
  unless precompiles are disabled, so a child that finished at entry would have a recipient below
  `0x200` (`enter_done_small`); a child that ran is a frame of the history whose code is the
  manager's runtime (the manager's stored code at the site, `spawn_code_at_recipient`), so it is a
  `ManagerFrame` with its sizes (`History.root_frame_inputs`) and did not finish; an unfinished raw
  outcome settles to no reply bytes.
* `RuleBook.managerFacts_of_callFacts`, `v4_manager_facts_of`: the call facts and this give
  `RuleBook.ManagerFacts` on every span from the manager's root.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## Frame level -/

/-- ERC-1271's `isValidSignature(bytes32,bytes)` selector. -/
theorem isValidSignature_selector_eq : selector "isValidSignature(bytes32,bytes)" = 0x1626ba7e := by
  decide +kernel

/-- The deployed manager's dispatch does not accept `isValidSignature`'s selector. -/
theorem isValidSignature_not_dispatched : Nat.toU256 0x1626ba7e ∉ managerSelectors := by
  decide +kernel

/-- **A manager frame called with `isValidSignature`'s selector does not finish**: it reverts,
halts or faults, whatever the rest of its calldata. -/
theorem managerFrame_rejects_isValidSignature {F : Frame.Run.Node} (hF : ManagerFrame F)
    (sized : FrameSized F)
    (hsel : calldataSelector F.start.context.calldata = selector "isValidSignature(bytes32,bytes)") :
    Frame.rawFinished F.exit = false := by
  cases fin : Frame.rawFinished F.exit with
  | false => rfl
  | true =>
    obtain ⟨-, mem⟩ := manager_frame_dispatch hF fin sized
    have hword : managerSelectorWord F.start.context = Nat.toU256 0x1626ba7e :=
      calldataWord_shr_of_selector (hsel.trans isValidSignature_selector_eq) (by decide)
    rw [hword] at mem
    exact absurd mem isValidSignature_not_dispatched

/-- A raw outcome that did not finish settles to no reply bytes. -/
theorem replyBytes_settle_of_unfinished {f : Frame} {raw : Except Fault Frame.Exit}
    (h : Frame.rawFinished raw = false) : replyBytes? (raw >>= settle f) = none := by
  cases raw with
  | error => rfl
  | ok ex =>
    cases ex with
    | finished => cases h
    | reverted => rfl
    | halted => rfl

/-! ## The call site -/

private theorem getOp_of_byte {code : ByteArray} {pc : Nat} {b : UInt8}
    (hb : code[pc]?.getD 0 = b) (hne : b ≠ 0) : pc < code.size ∧ code[pc]? = some b := by
  by_cases hpc : pc < code.size
  · refine ⟨hpc, ?_⟩
    rw [getElem?_pos code pc hpc] at hb ⊢
    exact congrArg some hb
  · rw [getElem?_neg code pc hpc] at hb
    exact absurd hb.symm hne

private theorem getOp_call {code : ByteArray} {pc : Nat} (hb : code[pc]?.getD 0 = 0xf1) :
    code.getOp pc = some (.next (.message .call)) := by
  obtain ⟨hpc, hsome⟩ := getOp_of_byte hb (by decide)
  have hval : code[pc] = 0xf1 := by
    rw [getElem?_pos code pc hpc] at hsome
    exact Option.some.inj hsome
  unfold ByteArray.getOp
  simp only [hpc, ↓reduceDIte]
  split <;> rename_i hc <;> rw [hval] at hc <;> first | (rw [hval]; rfl) | exact absurd hc (by decide)

private theorem getOp_staticcall {code : ByteArray} {pc : Nat} (hb : code[pc]?.getD 0 = 0xfa) :
    code.getOp pc = some (.next (.message .staticcall)) := by
  obtain ⟨hpc, hsome⟩ := getOp_of_byte hb (by decide)
  have hval : code[pc] = 0xfa := by
    rw [getElem?_pos code pc hpc] at hsome
    exact Option.some.inj hsome
  unfold ByteArray.getOp
  simp only [hpc, ↓reduceDIte]
  split <;> rename_i hc <;> rw [hval] at hc <;> first | (rw [hval]; rfl) | exact absurd hc (by decide)

/-- At a direct call site (`CALL` or `STATICCALL`) on a fork without state gas, the child runs its
recipient's code unless precompiles are disabled, and the site is neither `CALLCODE` nor
`DELEGATECALL`. -/
theorem directCallSite_route {v : Frame.Run.Visit} {sp : Spawn} (hsp : spawnOf v = some sp)
    (direct : DirectCallSite v) (hn : v.node.start.context.block.rules.stateGas = none) :
    (sp.child.message.disablePrecompiles = false →
      sp.child.message.codeAddress = some sp.child.message.context.recipient) ∧
    v.node.start.getOp ≠ some (.next (.message .callcode)) ∧
    v.node.start.getOp ≠ some (.next (.message .delegatecall)) := by
  have hsp' : nodeSpawn v.node = some sp := hsp
  rcases direct with hb | hb
  · have hop := getOp_call hb
    obtain ⟨_, step⟩ := message_spawn_of_nodeSpawn hop hsp'
    refine ⟨call_spawn_codeAddress hn step, ?_, ?_⟩ <;>
      (change v.node.start.context.code.getOp v.node.start.pc ≠ _; rw [hop]; intro h; cases h)
  · have hop := getOp_staticcall hb
    obtain ⟨_, step⟩ := message_spawn_of_nodeSpawn hop hsp'
    refine ⟨staticcall_spawn_codeAddress hn step, ?_, ?_⟩ <;>
      (change v.node.start.context.code.getOp v.node.start.pc ≠ _; rw [hop]; intro h; cases h)

/-- What a spawn's caller resumed with: a result handed back at entry, or the settlement of a run
entered from the child. -/
theorem spawn_result_cases {v : Frame.Run.Visit} {sp : Spawn} (hsp : spawnOf v = some sp) :
    enter sp.child = .done sp.result ∨
      ∃ N : Frame.Run.Node, enter sp.child = .run N.start ∧ sp.result = N.exit >>= settle sp.child := by
  rcases v with ⟨⟨r, out, run⟩, path, kept, start, enc⟩
  cases run with
  | halt | next =>
    simp only [spawnOf, Frame.Run.Node.head, reduceCtorEq] at hsp
  | callDone hs he hr rest =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    exact .inl he
  | callDoneEnd hs he hr =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    exact .inl he
  | callRan hs he child hr rest =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    exact .inr ⟨⟨_, _, child⟩, he, rfl⟩
  | callRanEnd hs he child hr =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    exact .inr ⟨⟨_, _, child⟩, he, rfl⟩

/-- The manager's address is not below `0x200`. -/
private theorem manager_not_small : ¬ manager.toU256.toNat < 0x200 := by
  decide +kernel

/-! ## History level -/

/-- **The manager never validates a signature through ERC-1271** (unit J). From the manager's root
on, no actual spawn is a direct `isValidSignature` query to the manager whose reply is the magic
value: the manager's frame with that selector does not finish. -/
theorem manager_rejects_validation {hist : History} (hcov : UnderManagerForks hist) {p : hist.Place}
    (rooted : ManagerRooted hist p) (B : RuleBook) {k : Nat} {v : Frame.Run.Visit} {sp : Spawn}
    (hp : p.val ≤ k) (call : RuleBook.CallAt hist.points k v sp) : ¬ B.Validates v sp manager := by
  intro hval
  obtain ⟨-, direct, -, -, -, hrec, hsel, out, hout, -, -⟩ := hval
  obtain ⟨pt, hpt, hv, hsp⟩ := call
  have hk := (List.getElem?_eq_some_iff.mp hpt).1
  have hvK : (hist.pt ⟨k, hk⟩).visit = some v := by
    rw [pt_of_getElem? hpt hk]
    exact hv
  have hn : v.node.start.context.block.rules.stateGas = none :=
    hist.visit_noStateGas hcov.noStateGas hvK
  obtain ⟨route, noCallcode, noDelegate⟩ := directCallSite_route hsp direct hn
  have hstore : v.node.start.state.world.state.getCode manager = managerCode := by
    rw [← visit_world hist k pt v hpt hv]
    have h := (Owed.manager_code_at_or_after_root hist hcov p ⟨k, hk⟩ rooted hp).1
    rwa [pt_of_getElem? hpt hk] at h
  obtain ⟨pending, pc, hstep⟩ := nodeSpawn_step (show nodeSpawn v.node = some sp from hsp)
  have childCode : sp.child.message.context.code = managerCode :=
    spawn_code_at_recipient hstep hn hrec SteadyCode.size_ne hstore SteadyCode.not_designator
      (fun _ => noCallcode) (fun _ => noDelegate)
  rcases spawn_result_cases hsp with done | ⟨N, ran, result⟩
  · -- A child that finished at entry and succeeded ran a precompile below `0x200`.
    cases hres : sp.result with
    | error => rw [hres] at hout; cases hout
    | ok res =>
      rw [hres] at done
      exact manager_not_small (hrec ▸ enter_done_small route done)
  · -- A child that ran is a manager frame of the history, and it did not finish.
    obtain ⟨r0, hr0, root, hroot, hvis⟩ := hist.visit_mem_roots hvK
    obtain ⟨c, hc, -, hchild⟩ := Frame.Run.calls_of_visit_spawn hvis hstep
    cases hran : c.ran with
    | none =>
      have hd := (Frame.Run.calls_ran_eq_none_iff hc).mp hran
      rw [hchild, ran] at hd
      cases hd
    | some n =>
      obtain ⟨hen, -⟩ := Frame.Run.calls_ran_eq_some hc hran
      rw [hchild, ran] at hen
      have hstart : N.start = n.start := by injection hen
      have hexit : N.exit = n.exit := by
        have hN : Frame.run N.start = N.exit := (Jaune.Frame.run_iff ..).mp ⟨N.run⟩
        have hn' : Frame.run n.start = n.exit := (Jaune.Frame.run_iff ..).mp ⟨n.run⟩
        rw [← hN, ← hn', hstart]
      have hmem : n ∈ Frame.Run.frames root.run := by
        rw [Frame.Run.frames_eq_calls]
        exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨c, hc, hran⟩)
      obtain ⟨entered, noGas, hcd, replies⟩ := hist.root_frame_inputs hcov.noStateGas hr0 hroot hmem
      have hctx : n.start.context = sp.child.message.context := by
        rw [← hstart]
        exact Frame.enter_run_context ran
      have frame : ManagerFrame n :=
        ⟨by rw [hctx]; exact beq_iff_eq.mpr hrec, by rw [hctx]; exact childCode, entered, noGas⟩
      have sized : FrameSized n := ⟨lt_trans hcd (by decide), replies⟩
      have unfinished := managerFrame_rejects_isValidSignature frame sized (by rw [hctx]; exact hsel)
      rw [result, hexit, replyBytes_settle_of_unfinished unfinished] at hout
      cases hout

/-! ## The manager's code facts -/

/-- **The manager's code facts** on a span from its root: its call facts together with unit J. -/
theorem RuleBook.managerFacts_of_callFacts {hist : History} (hcov : UnderManagerForks hist)
    {p q : hist.Place} (rooted : ManagerRooted hist p) (B : RuleBook)
    (calls : B.CallFacts hist.points p.val q.val) : B.ManagerFacts hist.points p.val q.val :=
  { calls with
    noValidation := fun _ _ _ hp _ call => manager_rejects_validation hcov rooted B hp call }

/-- The code obligations of the general-holder formulation of F6 on every span from the manager's
root, from the call facts. -/
theorem v4_manager_facts_of (calls : v4_manager_calls) :
    ∀ (hist : History), UnderManagerForks hist → ∀ (B : RuleBook) (p q : hist.Place),
      ManagerRooted hist p → p ≤ q → B.ManagerFacts hist.points p.val q.val :=
  fun hist hcov B p q rooted ordered =>
    RuleBook.managerFacts_of_callFacts hcov rooted B (calls hist hcov B p q rooted ordered)

end Blanc.V4.Proof
