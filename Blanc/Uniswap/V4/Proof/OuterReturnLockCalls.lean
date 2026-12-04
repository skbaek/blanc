import Blanc.Uniswap.V4.Proof.OuterReturnLockCallSites
import Blanc.Chain.DoneCallFacts
import Blanc.Chain.MessageTransient
import Blanc.Chain.ReturnStorage
import Blanc.Chain.SpineStep

/-! Lock preservation for calls at actual kept entries in a rooted history. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem proper_child_of_spine {F w child : Frame.Run.Node}
    (hw : w ∈ Frame.Run.spine F.run) (hsub : Frame.Run.Node.Sub child w) : Frame.Run.Node.lt child F := by
  by_cases h : w = F
  · exact .single (h ▸ hsub)
  · have stays := (Frame.Run.Node.prefix_iff_mem_spine F w).mpr hw
    exact Relation.TransGen.trans (.single hsub) (stays.lt h)

private theorem locked_spine_of_edges {F : Frame.Run.Node} (hentry : Locked F.start.state.world)
    (keeps : ∀ w ∈ Frame.Run.spine F.run, Locked (nodeWorldN w) → ∀ n,
      w.parentNext = some n → Locked (nodeWorldN n)) :
    ∀ w ∈ Frame.Run.spine F.run, Locked (nodeWorldN w) := by
  have atIndex : ∀ (i : Nat) (w : Frame.Run.Node),
      (Frame.Run.spine F.run)[i]? = some w → Locked (nodeWorldN w) := by
    intro i
    induction i with
    | zero =>
      intro w hw
      rcases F with ⟨r, out, run⟩
      rw [spine_zero run, Option.some.injEq] at hw
      cases hw
      exact hentry
    | succ i ih =>
      intro w hw
      have hi : i < (Frame.Run.spine F.run).length :=
        Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp hw).1
      let prev := (Frame.Run.spine F.run)[i]
      have hprev : (Frame.Run.spine F.run)[i]? = some prev := List.getElem?_eq_getElem hi
      exact keeps prev (List.mem_of_getElem? hprev) (ih prev hprev) w (spine_next F.run i prev w hprev hw)
  intro w hw
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
  exact atIndex i w hi

/-- The proof at a kept entry supplies both its call obligations and its locked raw exit. -/
private theorem kept_frame_lock_induction (rule : ManagerFinishesLockedOfCalls)
    {hist : History} (hcov : UnderManagerForks hist) {p : hist.Place} (rooted : ManagerRooted hist p) (F : Frame.Run.Node) :
    ∀ (entry : hist.Place) (v : Frame.Run.Visit), p ≤ entry → (hist.pt entry).visit = some v →
      v.frameStart = true → (hist.pt entry).kept = true → v.node = F →
      ManagerCallsKeepLocked F ∧
      (Locked F.start.state.world → ∀ e, F.exit = .ok e → Locked e.state.world) := by
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro entry v hp hv hstart hkept hnode
    subst F
    have edge : ∀ w ∈ Frame.Run.spine v.node.run,
        (v.node.start.context.recipient ≠ manager ∨
          ∃ op, w.start.context.code.getOp w.start.pc = some (.next (.message op))) →
        Locked (nodeWorldN w) → ∀ n, w.parentNext = some n → Locked (nodeWorldN n) := by
      intro w hw eligible locked n hn
      rcases parentNext_head hn with ⟨pc, s, head, hs⟩ | ⟨f, res, pc, s, head, _⟩ |
        ⟨f, cr, raw, pc, s, head, hs⟩
      · rcases eligible with other | ⟨op, hop⟩
        · obtain ⟨site, current, hsite, hcurrent, hwNode, _⟩ := kept_spine_visit hv hstart hkept hw
          have code := rooted_visit_code_size hcov rooted (le_trans hp hsite) hcurrent
          rw [hwNode] at code
          have otherAt : w.start.context.recipient ≠ manager := by
            rw [spine_context v.node.run w hw]
            exact other
          have kept := head_keeps manager w otherAt (protected_of_code code)
          unfold HeadKeeps at kept
          rw [head] at kept
          unfold nodeWorldN Locked
          rw [hs, kept.tload_eq]
          exact locked
        · exact locked_of_transient_eq (parentNext_message_next_transient hop head hn) locked
      · exact locked_of_transient_eq (parentNext_callDone_transient head hn) locked
      · cases commits : Frame.settlementCommits f raw with
        | false =>
          have undo := (undo_world_all w f cr raw pc s head commits).1
          rw [← hs] at undo
          exact locked_of_transient_eq undo locked
        | true =>
          obtain ⟨site, current, hsite, hcurrent, hwNode, hk⟩ := kept_spine_visit hv hstart hkept hw
          have headAt : current.node.head = .callRan f cr raw pc s := by rwa [hwNode]
          have nextAt : current.node.parentNext = some n := by rwa [hwNode]
          obtain ⟨childEntry, child, hce, hc, hcs, hck, hcr, hraw, hsub⟩ :=
            kept_call_child hcurrent hk headAt commits
          have hchild : Frame.Run.Node.lt child.node v.node :=
            proper_child_of_spine hw (hwNode ▸ hsub)
          have hpSite := le_trans hp hsite
          have code := rooted_visit_code_size hcov rooted hpSite hcurrent
          have childLock : Locked child.node.start.state.world := by
            rw [hcr]
            have words := (callRan_entry_words headAt code).2.1 unlockedSlot
            rw [hwNode] at words
            exact words.trans locked
          obtain ⟨ex, rawEq⟩ := rawFinished_ok (Frame.raw_commits_of_settlementCommits commits)
          have endLock := (ih child.node hchild childEntry child (le_trans hpSite hce) hc hcs hck rfl).2
            childLock ex (hraw.trans rawEq)
          obtain ⟨ret, hret, _, _, _, _, _, hworld, _⟩ := history_ran_return_paths hcurrent headAt hk
          have returnCode := (Owed.manager_stored_code_statement hist hcov p ret rooted
            (le_trans hpSite (le_of_lt hret))).size_ne
          have returnWorld : hist.world ret = n.start.state.world := hworld n nextAt
          rw [returnWorld, hs] at returnCode
          rw [rawEq] at head commits
          have storage := (callRan_return_storage head commits returnCode).2
          rw [← hs] at storage
          exact locked_of_transient_eq storage endLock
    have calls : ManagerCallsKeepLocked v.node :=
      fun w hw message => edge w hw (Or.inr message)
    refine ⟨calls, ?_⟩
    intro locked e exitEq
    have raw := history_kept_visit_finishes hv hkept
    obtain ⟨last, hlast, hfin⟩ := spine_last_finish v.node.run raw
    have lastMem := List.mem_of_getLast? hlast
    have lastLock : Locked (nodeWorldN last) := by
      by_cases own : v.node.start.context.recipient = manager
      · have managerFrame := Owed.manager_frames Owed.manager_code_statement hist hcov p entry v rooted hp hv hstart
          (beq_iff_eq.mpr own)
        exact rule v.node managerFrame raw locked calls last lastMem hfin
      · exact locked_spine_of_edges locked (fun w hw => edge w hw (Or.inl own)) last lastMem
    obtain ⟨site, finish, hs, hf, hfinish, _⟩ := kept_spine_visit hv hstart hkept lastMem
    obtain ⟨_, exitSame, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine v.node last).mpr lastMem
    exact finishing_exit_locked hcov rooted (le_trans hp hs) hf (by rwa [hfinish])
      (by rwa [hfinish]) ((congrArg Frame.Run.Node.exit hfinish).trans (exitSame.trans exitEq))

/-- Every message operation on the spine of a frame from an actual kept entry resumes locked
whenever its start was locked. -/
theorem manager_calls_keep_locked_in_history (rule : ManagerFinishesLockedOfCalls)
    {hist : History} (hcov : UnderManagerForks hist) {p entry : hist.Place} {F : Frame.Run.Visit}
    (rooted : ManagerRooted hist p) (hp : p ≤ entry) (hv : (hist.pt entry).visit = some F)
    (hs : F.frameStart = true) (hk : (hist.pt entry).kept = true) : ManagerCallsKeepLocked F.node :=
  (kept_frame_lock_induction rule hcov rooted F.node entry F hp hv hs hk rfl).1

/-- An actual kept manager frame entered locked reaches each finishing node locked. -/
theorem finishing_manager_locked_in_history (rule : ManagerFinishesLockedOfCalls)
    {hist : History} (hcov : UnderManagerForks hist) {p entry : hist.Place} {F : Frame.Run.Visit}
    (rooted : ManagerRooted hist p) (hp : p ≤ entry) (hv : (hist.pt entry).visit = some F)
    (hs : F.frameStart = true) (hk : (hist.pt entry).kept = true)
    (hm : RunsAs manager F.node.start.context = true) (hl : Locked F.node.start.state.world) :
    ∀ m ∈ Frame.Run.spine F.node.run, IsFinishNode m = true → Locked (nodeWorldN m) :=
  rule F.node (Owed.manager_frames Owed.manager_code_statement hist hcov p entry F rooted hp hv hs hm)
    (history_kept_visit_finishes hv hk) hl (manager_calls_keep_locked_in_history rule hcov rooted hp hv hs hk)

end Blanc.V4.Proof
