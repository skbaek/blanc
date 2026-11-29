import Blanc.Uniswap.V4.RuleBook
import Blanc.Chain.ScanRootedSites
import Blanc.Chain.ScanAllow
import Blanc.Chain.ScanRollback

/-!
# The scan clauses of the F6 execution facts

Goal `blanc-uniswap-line-v1`, unit F6. Two clauses of `RuleBook.ScanFacts`, from the history's
scan machinery alone:

* `managerSite`: a scan entry sited in a manager frame is an actual call at a position after the
  root and before the arrival (`scan_rooted_sites`, `scan_frames`);
* `rollback`: an undoing returns the storage of an earlier point at or after the root
  (`history_rollback`; the points it skips are unkept, and the root is kept);
* `transfer`, for a token other than the manager: a classified transfer by the manager to the
  token, open at an arrival, is one of the F4 scan's tracked transfers, so the innermost open
  allowance exists (`innermostAllow_of_mem`). The remaining case, a token at the manager's own
  address, is the manager calling itself with `transfer(address,uint256)`; it is a fact about the
  deployed code and is left as the premise `selfTransfer` of `RuleBook.scanFacts_of`.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- The place of the point before an arrival. -/
private def RuleBook.Arrival.prior {hist : History} {p q : Nat} (t : RuleBook.Arrival hist.points p q) :
    hist.Place :=
  ⟨t.index - 1, (List.getElem?_eq_some_iff.mp t.priorPoint).1⟩

private theorem RuleBook.Arrival.scan_eq {hist : History} {p q : Nat} (t : RuleBook.Arrival hist.points p q)
    (B : RuleBook) (holder : Address) :
    B.scan hist.points p t.index holder =
      scanAt holder B.token.addr (fun w => B.token.balance w holder) p hist.points t.prior.val := by
  have h : t.index = t.prior.val + 1 := by
    have := t.afterStart
    show t.index = t.index - 1 + 1
    omega
  unfold RuleBook.scan
  rw [h, scanBefore_succ]

/-- **Manager-site provenance** (`ScanFacts.managerSite`). -/
theorem RuleBook.managerSite_of_rooted {hist : History} {p : hist.Place} (rooted : ManagerRooted hist p)
    (B : RuleBook) (q : Nat) :
    ∀ (t : RuleBook.Arrival hist.points p.val q) e, e ∈ (B.scan hist.points p.val t.index manager).stack →
      e.siteCtx.recipient = manager → p.val ≤ e.site ∧ e.site < t.index ∧
        ∃ v, RuleBook.CallAt hist.points e.site v e.sp ∧ e.siteCtx = v.node.start.context := by
  intro t e he hrec
  rw [t.scan_eq] at he
  have hpj : p ≤ t.prior := by
    have := t.afterStart
    show p.val ≤ t.index - 1
    omega
  have hrun : RunsAs manager e.siteCtx = true := by
    unfold RunsAs
    rw [hrec]
    exact beq_self_eq_true _
  have hlt := scan_rooted_sites rooted hpj manager B.token.addr _ p.val e he hrun
  obtain ⟨-, -, prov, -⟩ := scan_frames manager B.token.addr (fun w => B.token.balance w manager) p.val hist t.prior
  obtain ⟨hle, pt, v, hpt, hv, hsp, hctx⟩ := prov e (List.mem_append_left _ he)
  have hidx : t.prior.val < t.index := by
    have := t.afterStart
    show t.index - 1 < t.index
    omega
  exact ⟨Nat.le_of_lt hlt, Nat.lt_of_le_of_lt hle hidx, v, ⟨pt, hpt, hv, hsp⟩, hctx⟩

/-- The selector of a transfer's calldata. -/
theorem calldataSelector_transfer (rest : Bytes) :
    calldataSelector ((wordOf selTransfer).drop 28 ++ rest) = selTransfer := by
  have hw : (wordOf selTransfer).drop 28 = [0xa9, 0x05, 0x9c, 0xbb] := by decide +kernel
  unfold calldataSelector
  rw [hw, List.append_assoc, List.take_append_of_le_length (by decide)]
  decide +kernel

/-- A classified manager transfer to the token, for a token other than the manager, is a transfer
the F4 scan tracks. -/
theorem RuleBook.transferAmount_of_matches {B : RuleBook} {v : Frame.Run.Visit} {sp : Spawn}
    {currency recipient : Address} {amount : U256} {ctx : CallContext}
    (hmatch : (Sent.transfer currency recipient amount).Matches v sp) (hctx : ctx = v.node.start.context)
    (htarget : sp.child.message.target = some B.token.addr) (hne : B.token.addr ≠ manager) :
    (transferAmount? manager B.token.addr ctx sp).isSome = true := by
  obtain ⟨hrec, -, hkind, -, ⟨htg, hrc⟩, -, hstatic, -, hcd⟩ := hmatch
  have hcur : currency = B.token.addr := Option.some.inj (htg.symm.trans htarget)
  subst hcur
  unfold transferAmount?
  dsimp only
  rw [hkind]
  have hruns : RunsAs manager ctx = true := by
    unfold RunsAs
    rw [hctx, hrec]
    exact beq_self_eq_true _
  have hsel : calldataSelector sp.child.message.context.calldata = selTransfer := by
    rw [hcd, List.append_assoc]
    exact calldataSelector_transfer _
  rw [ite_eq_left_iff.mpr (fun hnot => absurd ⟨hruns, hstatic, hrc, hne, hsel⟩ hnot)]
  rfl

/-- **The transfer clause** (`ScanFacts.transfer`) for a token other than the manager: the
innermost open allowance exists. -/
theorem RuleBook.transfer_tracked {hist : History} {p : hist.Place} (rooted : ManagerRooted hist p)
    (B : RuleBook) (q : Nat) (hne : B.token.addr ≠ manager) :
    ∀ (t : RuleBook.Arrival hist.points p.val q) role,
      B.ManagerCall hist.points (B.scan hist.points p.val t.index manager) role → role.isTransfer = true →
      ∃ remaining, innermostAllow (B.scan hist.points p.val t.index manager).stack = some remaining := by
  intro t role hcall htr
  obtain ⟨e, v, enters, ⟨inner, outer, hstack, -⟩, hat, hctx, hmatch⟩ := hcall
  have hmem : e ∈ (B.scan hist.points p.val t.index manager).stack := by
    rw [hstack]
    exact List.mem_append_right _ List.mem_cons_self
  cases role with
  | transfer currency recipient amount =>
    have hrec : e.siteCtx.recipient = manager := by rw [hctx]; exact hmatch.1
    obtain ⟨hsite, -⟩ := B.managerSite_of_rooted rooted q t e hmem hrec
    obtain ⟨-, -, -, -, -, htarget, -⟩ := enters
    have hamt := RuleBook.transferAmount_of_matches hmatch hctx htarget hne
    exact innermostAllow_of_mem (scanBefore_fit _ _ _ _ _ _) hmem hsite hamt
  | _ => cases htr

/-- **Rollback** (`ScanFacts.rollback`): an undoing returns the allowances of an earlier point at
or after the root. -/
theorem RuleBook.rollback_of_rooted {hist : History} {p : hist.Place} (rooted : ManagerRooted hist p)
    (B : RuleBook) (q : Nat) :
    ∀ t : RuleBook.Arrival hist.points p.val q, t.after.restored = true →
      ∃ k pt, p.val ≤ k ∧ k < t.index ∧ hist.points[k]? = some pt ∧
        ∀ spender, B.allowance t.after.world manager spender = B.allowance pt.world manager spender := by
  intro t hres
  obtain ⟨i, pi, hij, hi, hs, hk⟩ := history_rollback hist t.index t.after t.currentPoint hres
  have hpi : p.val ≤ i := by
    by_contra hlt
    have hkp := hk p.val (hist.pt p) (by omega) t.afterStart (getElem?_pt hist p)
    rw [rooted.2.1] at hkp
    cases hkp
  refine ⟨i, pi, hpi, hij, hi, fun spender => ?_⟩
  have heq := B.allowance_local t.after.world pi.world (fun a _ k => by rw [hs a])
  rw [heq]

/-- The manager's code obligation for a token at the manager's own address: while a classified
manager transfer to the manager itself is the innermost token invocation, a transition that is
not an undoing does not lower the manager's balance. -/
def v4_self_transfer_quiet : Prop :=
  ∀ (hist : History) (B : RuleBook) (p q : hist.Place), ManagerRooted hist p → p ≤ q →
    B.token.addr = manager →
    ∀ (t : RuleBook.Arrival hist.points p.val q.val) role, t.after.restored = false →
      B.ManagerCall hist.points (B.scan hist.points p.val t.index manager) role → role.isTransfer = true →
      B.token.balance t.before.world manager ≤ B.token.balance t.after.world manager

/-- **A static invocation keeps all storage** (contract-neutral; its proof belongs with
`Blanc/Chain/StaticSubtree.lean` and the scan machinery). While an entry whose child is static is
open on the scan stack, a transition that is not an undoing keeps every account's persistent
storage: the frames inside the invocation are static (`closed_of_static`), the only value move
into a static child is a self-transfer at a protected recipient (`static_value_self`,
`history_static_ok`), the spawning step keeps storage, and a successful static child's world keeps
its entered storage (`history_static_storage`); its failure is an undoing. -/
def ScanStaticKeepsStatement : Prop :=
  ∀ (m tok : Address) (bal : World → Nat) (start : Nat) (hist : History) (j : hist.Place)
    (pt : Point) (e : Open), hist.points[j.val + 1]? = some pt → pt.restored = false →
    e ∈ (scanAt m tok bal start hist.points j.val).stack → e.sp.child.message.context.isStatic = true →
    ∀ a, (pt.world.state.get a).storage = ((hist.pt j).world.state.get a).storage

/-- **The static clause** (`ScanFacts.staticQuiet`), from `ScanStaticKeepsStatement`: both readers
depend only on storage. -/
theorem RuleBook.staticQuiet_of {hist : History} (keeps : ScanStaticKeepsStatement) (B : RuleBook)
    (p q : Nat) :
    ∀ (t : RuleBook.Arrival hist.points p q) e, t.after.restored = false →
      B.EntersToken hist.points e → B.InnerCall hist.points (B.scan hist.points p t.index manager) e →
      e.sp.child.message.context.isStatic = true →
      B.token.balance t.before.world manager ≤ B.token.balance t.after.world manager ∧
        ∀ spender, B.allowance t.after.world manager spender ≤ B.allowance t.before.world manager spender := by
  intro t e restored _ inner static
  obtain ⟨above, below, hstack, -⟩ := inner
  have hmem : e ∈ (B.scan hist.points p t.index manager).stack := by
    rw [hstack]
    exact List.mem_append_right _ List.mem_cons_self
  rw [t.scan_eq] at hmem
  have hnext : hist.points[t.prior.val + 1]? = some t.after := by
    have h : t.prior.val + 1 = t.index := by
      have := t.afterStart
      show t.index - 1 + 1 = t.index
      omega
    rw [h]
    exact t.currentPoint
  have kept := keeps manager B.token.addr _ p hist t.prior t.after e hnext restored hmem static
  have hbefore : hist.pt t.prior = t.before :=
    Option.some.inj ((getElem?_pt hist t.prior).symm.trans t.priorPoint)
  have same : ∀ (L : List Address), ∀ a ∈ L, ∀ k,
      (t.after.world.state.get a).storage.get k = (t.before.world.state.get a).storage.get k :=
    fun _ a _ k => by rw [kept a, hbefore]
  rw [B.token.balance_local _ _ (same _), B.allowance_local _ _ (same _)]
  exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- **The scan facts**, from the root, the static-invocation fact and the self-transfer
obligation. -/
theorem RuleBook.scanFacts_of {hist : History} {p q : hist.Place} (rooted : ManagerRooted hist p)
    (ordered : p ≤ q) (staticKeeps : ScanStaticKeepsStatement) (selfTransfer : v4_self_transfer_quiet)
    (B : RuleBook) : B.ScanFacts hist.points p.val q.val where
  managerSite := B.managerSite_of_rooted rooted q.val
  rollback := B.rollback_of_rooted rooted q.val
  staticQuiet := B.staticQuiet_of staticKeeps p.val q.val
  transfer t role restored call isTransfer := by
    by_cases hne : B.token.addr = manager
    · exact .inr (selfTransfer hist B p q rooted ordered hne t role restored call isTransfer)
    · exact .inl (B.transfer_tracked rooted q.val hne t role call isTransfer)

end Blanc.V4
