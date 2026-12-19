import Blanc.Uniswap.V4.RuleBook
import Blanc.Chain.ScanAllow

/-! The static rule-book argument and the reduction of F6 to frozen F4. -/

namespace Blanc.V4

open Jaune Blanc.Chain

private theorem RuleBook.noSignedFor {B : RuleBook} {pts : List Point} {p q j : Nat}
    {before : Point} {actor : Address} (applies : B.Applies pts p q) (facts : B.ManagerFacts pts p q)
    (throughEnd : j ≤ q) : ¬ B.SignedFor pts p j before actor manager := by
  rintro ⟨k, r, v, sp, _, hp, hkr, hrj, call, signed, -⟩
  have hk : k < q := by omega
  exact signed.elim (applies.noRecovery k v sp hp hk call) (facts.noValidation k v sp hp hk call)

/-- The general-holder rules imply the conditions on the pool’s account. -/
theorem RuleBook.Applies.poolRules {B : RuleBook} {pts : List Point} {p q : Nat}
    (applies : B.Applies pts p q) (facts : B.ManagerFacts pts p q) : B.PoolRules pts p q where
  initial := applies.noApproval
  debitBy t restored fall := by
    obtain ⟨actor, caller, permission⟩ := applies.obeys.debitBy t manager restored fall
    exact ⟨actor, caller, permission.elim Or.inl (fun other =>
      other.elim Or.inr (fun sig => (B.noSignedFor applies facts t.throughEnd sig).elim))⟩
  approveBy t spender restored growth := by
    obtain ⟨actor, caller, permission⟩ := applies.obeys.approveOwner t manager spender restored growth
    rcases permission with rfl | sig
    · exact caller
    · exact (B.noSignedFor applies facts t.throughEnd sig).elim
  transferMost t := applies.obeys.transferMost t manager
  othersSafe := applies.obeys.othersSafe
  noAllowRaise := applies.obeys.noAllowRaise
  balanceTrue j pt := applies.obeys.balanceTrue j pt manager

private theorem RuleBook.managerCallOfActor {B : RuleBook} {pts : List Point} {p q : Nat}
    (facts : B.CallFacts pts p q) (scanFacts : B.ScanFacts pts p q)
    (t : RuleBook.Arrival pts p q) (restored : t.after.restored = false)
    (actor : B.Actor pts (B.scan pts p t.index manager) t.before manager) :
    (∃ role, B.ManagerCall pts (B.scan pts p t.index manager) role) ∨
      (B.token.balance t.before.world manager ≤ B.token.balance t.after.world manager ∧
        ∀ spender, B.allowance t.after.world manager spender ≤ B.allowance t.before.world manager spender) := by
  rcases actor with ⟨e, enters, inner, caller⟩ | ⟨_, root, rootAt, _, caller⟩
  · have mem : e ∈ (B.scan pts p t.index manager).stack := by
      obtain ⟨inner, outer, eq, _⟩ := inner
      rw [eq]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨hp, hlt, v, call, ctx⟩ := scanFacts.managerSite t e mem caller.symm
    have hq := t.throughEnd
    have recipient : v.node.start.context.recipient = manager := ctx ▸ caller.symm
    rcases facts.classifies e.site v e.sp hp (by omega) call recipient with ⟨role, classified⟩ | static
    · exact .inl ⟨role, e, v, enters, inner, call, ctx, classified⟩
    · exact .inr (scanFacts.staticQuiet t e restored enters inner static)
  · have hp := t.afterStart
    have hq := t.throughEnd
    exact False.elim (facts.noRootCaller (t.index - 1) t.before root (by omega) (by omega)
      t.priorPoint rootAt caller.symm)

private theorem RuleBook.noApprovalAt {B : RuleBook} {pts : List Point} {p q : Nat}
    (rules : B.PoolRules pts p q) (facts : B.CallFacts pts p q) (scanFacts : B.ScanFacts pts p q)
    (spender : Address) (j : Nat) (pt : Point) (hp : p ≤ j) (hq : j ≤ q)
    (point : pts[j]? = some pt) : B.allowance pt.world manager spender = 0 := by
  induction j using Nat.strong_induction_on generalizing pt with
  | ind j ih =>
    by_cases atStart : j = p
    · subst j
      have initial := rules.initial spender
      simpa only [worldAt, point] using initial
    · have beforeBound : j - 1 < pts.length := by
        have := (List.getElem?_eq_some_iff.mp point).1
        omega
      let before := pts[j - 1]
      let t : RuleBook.Arrival pts p q :=
        ⟨j, before, pt, by omega, hq, List.getElem?_eq_getElem beforeBound, point⟩
      cases restored : pt.restored
      · have previous := ih (j - 1) (by omega) before (by omega) (by omega) t.priorPoint
        by_contra nonzero
        have growth : B.allowance before.world manager spender < B.allowance pt.world manager spender := by
          omega
        have actorAt := rules.approveBy t spender restored growth
        rcases B.managerCallOfActor facts scanFacts t restored actorAt with ⟨role, roleAt⟩ | ⟨-, quiet⟩
        · exact (Nat.not_le_of_lt growth) (rules.noAllowRaise t role spender restored roleAt)
        · exact (Nat.not_le_of_lt growth) (quiet spender)
      · obtain ⟨k, earlier, hk, hkj, earlierAt, eq⟩ := scanFacts.rollback t restored
        rw [eq spender]
        exact ih k hkj earlier hk (Nat.le_trans (Nat.le_of_lt hkj) t.throughEnd) earlierAt

/-- Rules 1, 2, 3, 5 and 6 exclude an unauthorized fall: by rule 2 a fall is made by the manager
or by a spender it approved; rules 1, 3 and 6 keep every allowance from the manager at zero; and
under the manager's own invocation a classified call other than a transfer cannot lower its balance
(rule 5). Rule 4 then bounds the fall, and rule 7 supplies each decoded answer. This argument works on any span with the execution facts above. -/
theorem RuleBook.PoolRules.givesHonest {B : RuleBook} {pts : List Point} {p q : Nat}
    (rules : B.PoolRules pts p q) (facts : B.CallFacts pts p q) (scanFacts : B.ScanFacts pts p q) :
    B.HonestSpan pts p q := by
  intro j pt hp hq point
  have beforeBound : j - 1 < pts.length := by
    have := (List.getElem?_eq_some_iff.mp point).1
    omega
  let before := pts[j - 1]
  let t : RuleBook.Arrival pts p q :=
    ⟨j, before, pt, hp, hq, List.getElem?_eq_getElem beforeBound, point⟩
  have prev : (B.scan pts p j manager).prev = some before.world := by
    have succ : j - 1 + 1 = j := by omega
    unfold RuleBook.scan
    rw [← succ]
    exact scanBefore_prev manager B.token.addr (fun w => B.token.balance w manager) p pts
      (j - 1) before t.priorPoint
  refine ⟨?_, ?_⟩
  · intro w hw restored fall
    have same : w = before.world := Option.some.inj (hw.symm.trans prev)
    subst w
    obtain ⟨actor, actorAt, allowed⟩ := rules.debitBy t restored fall
    rcases allowed with rfl | approved
    · rcases B.managerCallOfActor facts scanFacts t restored actorAt with ⟨role, roleAt⟩ | ⟨quiet, -⟩
      · cases transfer : role.isTransfer
        · exact False.elim ((Nat.not_le_of_lt fall) (rules.othersSafe t role restored roleAt transfer))
        · rcases scanFacts.transfer t role restored roleAt transfer with ⟨remaining, left⟩ | safe
          · exact ⟨remaining, left, rules.transferMost t remaining restored left⟩
          · exact False.elim ((Nat.not_le_of_lt fall) safe)
      · exact False.elim ((Nat.not_le_of_lt fall) quiet)
    · have zero := B.noApprovalAt rules facts scanFacts actor (j - 1) before (by omega) (by omega)
        t.priorPoint
      exact False.elim ((Nat.ne_of_gt approved) zero)
  · intro e closed site query x decoded
    have step : B.scan pts p (j + 1) manager =
        arrive manager B.token.addr (fun w => B.token.balance w manager) p (B.scan pts p j manager) pt :=
      scanAt_succ manager B.token.addr (fun w => B.token.balance w manager) p pts j pt point
    rw [← step] at closed
    exact rules.balanceTrue j pt e hp hq point closed site query x decoded

/-- The original general-holder argument specializes to the pool-account argument. -/
theorem RuleBook.givesHonest {B : RuleBook} {pts : List Point} {p q : Nat}
    (applies : B.Applies pts p q) (facts : B.ManagerFacts pts p q) (scanFacts : B.ScanFacts pts p q) :
    B.HonestSpan pts p q :=
  (applies.poolRules facts).givesHonest facts.toCallFacts scanFacts

/-- An executed-span rule book gives exactly the frozen F4 token premise on a history. -/
theorem RuleBook.HonestSpan.onHistory {B : RuleBook} {hist : History} {p q : hist.Place}
    (honest : B.HonestSpan hist.points p.val q.val) : Token.HonestOn manager B.token hist p q :=
  fun j hp hq => honest j.val (hist.pt j) hp hq (List.getElem?_eq_getElem j.isLt)

/-- Pool solvency under account-specific token rules and classified manager execution. -/
theorem solvent_of_pool_rules (solvent : v4_solvent) {hist : History} (hcov : UnderManagerForks hist) {B : RuleBook}
    {p q : hist.Place} (rooted : ManagerRooted hist p) (ordered : p ≤ q)
    (observed : hist.Observed q) (locked : Locked (hist.world q))
    (rules : B.PoolRules hist.points p.val q.val) (calls : B.CallFacts hist.points p.val q.val)
    (scan : B.ScanFacts hist.points p.val q.val) (holders : Finset Address) (positions : Finset Pos)
    (apart : HashesApart hist p q (listedPre B.token.addr holders positions)) :
    obligations (hist.world q) B.token.addr holders positions ≤ B.token.balance (hist.world q) manager :=
  solvent hist hcov B.token p q rooted ordered observed locked
    (rules.givesHonest calls scan).onHistory holders positions apart

/-- The F6 reduction uses the F4 theorem and the obligations proved from the manager's code
and execution structure. Neither is a premise of the F6 headline. -/
theorem solvent_by_rules_of (solvent : v4_solvent) (execution : v4_rule_book_execution) :
    v4_solvent_by_rules := by
  intro hist hcov B p q rooted ordered observed locked rules holders positions apart
  obtain ⟨calls, scan⟩ := execution hist hcov B p q rooted ordered
  exact solvent_of_pool_rules solvent hcov rooted ordered observed locked rules calls scan holders positions apart

end Blanc.V4
