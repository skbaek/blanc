import Blanc.Uniswap.V4.RuleBookCalls
import Blanc.Uniswap.V4.Solvency

/-!
# The draft F6 token rule book

The balance reader is the bundled token of F4. The rules range over executed transitions,
including discarded frames and changes outside frames. Allowance growth and balance debits
are attributed to an actual token invocation. A transfer's spending budget is read from the F4
scan: every fall is charged to the innermost holder transfer, with checkpoints restored on
rollback. The rule book's allowance is the token's spender allowance in storage.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- The token's balances, allowances and the worlds in which their readers apply. A coverage
claim for a proxy must cover both sides of a change of implementation. -/
structure RuleBook where
  token : Token
  covers : World → Prop
  allowanceReads : List Address
  allowance : World → Address → Address → Nat
  allowance_lt : ∀ w owner spender, allowance w owner spender < 2 ^ 256
  allowance_local : ∀ w w', (∀ a ∈ allowanceReads, ∀ k,
      (w.state.get a).storage.get k = (w'.state.get a).storage.get k) →
    allowance w = allowance w'

/-- An actual spawn at a particular position of a point list. -/
def RuleBook.CallAt (pts : List Point) (k : Nat) (v : Frame.Run.Visit) (sp : Spawn) : Prop :=
  ∃ pt, pts[k]? = some pt ∧ pt.visit = some v ∧ spawnOf v = some sp

/-- The token's execution calls the actual recovery precompile and it returns the holder.
The storage context admits execution of an implementation behind a proxy. -/
def RuleBook.Recovers (B : RuleBook) (v : Frame.Run.Visit) (sp : Spawn) (holder : Address) : Prop :=
  let msg := sp.child.message
  v.node.start.context.recipient = B.token.addr ∧
    sp.atEntry = true ∧ msg.kind = .call ∧ msg.codeAddress = some 1 ∧
    msg.disablePrecompiles = false ∧ msg.context.block.rules.isPrecompile 1 = true ∧
    replyBytes? sp.result = some (addrWord holder)

/-- An actual direct ERC-1271 query to the holder, with the ABI-encoded magic return value. -/
def RuleBook.Validates (B : RuleBook) (v : Frame.Run.Visit) (sp : Spawn) (holder : Address) : Prop :=
  let msg := sp.child.message
  let magic := selector "isValidSignature(bytes32,bytes)"
  spawnOf v = some sp ∧ DirectCallSite v ∧ v.node.start.context.recipient = B.token.addr ∧
    msg.kind = .call ∧ msg.target = some holder ∧ msg.context.recipient = holder ∧
    calldataSelector msg.context.calldata = magic ∧
    (∃ out, replyBytes? sp.result = some out ∧ out.length ≥ 32 ∧ replyWord out 0 = magic * 2 ^ 224)

/-- One of the two observed ways to validate the holder's signature. -/
def RuleBook.Signed (B : RuleBook) (v : Frame.Run.Visit) (sp : Spawn) (holder : Address) : Prop :=
  B.Recovers v sp holder ∨ B.Validates v sp holder

/-- A scan before the arrival at j, charging falls of holder since p. -/
def RuleBook.scan (B : RuleBook) (pts : List Point) (p j : Nat) (holder : Address) : Scan :=
  scanBefore holder B.token.addr (fun w => B.token.balance w holder) p pts j

/-- A direct invocation of the token at the open entry's historical site. Code selected there
may be delegated. CALLCODE and DELEGATECALL within the invocation retain its storage account. -/
def RuleBook.EntersToken (B : RuleBook) (pts : List Point) (e : Open) : Prop :=
  let msg := e.sp.child.message
  ∃ v, CallAt pts e.site v e.sp ∧ e.siteCtx = v.node.start.context ∧ DirectCallSite v ∧
    msg.kind = .call ∧ msg.target = some B.token.addr ∧ msg.context.recipient = B.token.addr ∧
      msg.context.caller = e.siteCtx.recipient

/-- The nearest token-entry call before the transition, with markers for children that finished
at entry still present. -/
def RuleBook.InnerCall (B : RuleBook) (pts : List Point) (s : Scan) (e : Open) : Prop :=
  ∃ inner outer, s.stack = inner ++ e :: outer ∧ ∀ x ∈ inner, ¬ B.EntersToken pts x

/-- The invocation under which a ledger change is authorized. The root arm is for a top-level
token execution. The child arm binds the actor to its actual invoking frame. -/
def RuleBook.Actor (B : RuleBook) (pts : List Point) (s : Scan) (before : Point) (actor : Address) : Prop :=
  (∃ e, B.EntersToken pts e ∧ B.InnerCall pts s e ∧ actor = e.siteCtx.recipient) ∨
    ((∀ e ∈ s.stack, ¬ B.EntersToken pts e) ∧
      ∃ root, before.openFrames.getLast? = some root ∧
        root.recipient = B.token.addr ∧ actor = root.caller)

/-- A signed authorization returned in the same invocation, before the ledger change it
authorizes. A child result counts on its actual return boundary, including an entry result. -/
def RuleBook.SignedFor (B : RuleBook) (pts : List Point) (p j : Nat) (before : Point)
    (actor holder : Address) : Prop :=
  let current := B.scan pts p j holder
  ∃ k r v sp receipt,
    p ≤ k ∧ k < r ∧ r < j ∧ CallAt pts k v sp ∧ B.Signed v sp holder ∧
    receipt ∈ (B.scan pts p (r + 1) holder).closed ∧ receipt.site = k ∧
    ((∃ e, B.EntersToken pts e ∧ B.InnerCall pts current e ∧ actor = e.siteCtx.recipient ∧
        e.site < k ∧ ∃ entered,
          B.EntersToken pts entered ∧ B.InnerCall pts (B.scan pts p k holder) entered ∧
          entered.site = e.site) ∨
      (∃ root first entry,
        (∀ e ∈ current.stack, ¬ B.EntersToken pts e) ∧
        before.openFrames.getLast? = some root ∧
        root.recipient = B.token.addr ∧ actor = root.caller ∧ first ≤ k ∧
        (∀ e ∈ (B.scan pts p k holder).stack, ¬ B.EntersToken pts e) ∧
        pts[first]? = some entry ∧ entry.openFrames.getLast? = some root ∧
        (∀ i pt, first ≤ i → i < j → pts[i]? = some pt → pt.openFrames.getLast? = some root)))

/-- A classified PoolManager invocation that is currently responsible for a change. -/
def RuleBook.ManagerCall (B : RuleBook) (pts : List Point) (s : Scan) (role : Sent) : Prop :=
  ∃ e v, B.EntersToken pts e ∧ B.InnerCall pts s e ∧
    CallAt pts e.site v e.sp ∧ e.siteCtx = v.node.start.context ∧ role.Matches v e.sp

/-- One arrival in a span, with both of its adjacent points. -/
structure RuleBook.Arrival (pts : List Point) (p q : Nat) where
  index : Nat
  before : Point
  after : Point
  afterStart : p < index
  throughEnd : index ≤ q
  priorPoint : pts[index - 1]? = some before
  currentPoint : pts[index]? = some after

/-- The six rules on a point span, with coverage of external state transitions. Each
ledger change in the rules is a non-undoing arrival in the span. -/
structure RuleBook.Obeys (B : RuleBook) (pts : List Point) (p q : Nat) : Prop where
  covered : ∀ j pt, p ≤ j → j ≤ q → pts[j]? = some pt → B.covers pt.world
  /-- Settlement and other operations outside frames preserve the reader accounts in the covered
  Cancun–BPO2 histories. The numerical rules below constrain balances and allowances. -/
  outsideNoErase : ∀ t : Arrival pts p q, t.after.restored = false →
    t.before.openFrames = [] → t.after.openFrames = [] →
    ∀ a ∈ B.token.reads ++ B.allowanceReads,
      t.before.world.state.contains a = true → t.after.world.state.contains a = true
  debitBy : ∀ (t : Arrival pts p q) holder, t.after.restored = false →
    B.token.balance t.after.world holder < B.token.balance t.before.world holder →
    ∃ actor, B.Actor pts (B.scan pts p t.index holder) t.before actor ∧
      (actor = holder ∨ 0 < B.allowance t.before.world holder actor ∨
        B.SignedFor pts p t.index t.before actor holder)
  transferMost : ∀ (t : Arrival pts p q) holder remaining, t.after.restored = false →
    innermostAllow (B.scan pts p t.index holder).stack = some remaining →
    B.token.balance t.before.world holder - B.token.balance t.after.world holder ≤ remaining
  othersSafe : ∀ (t : Arrival pts p q) role, t.after.restored = false →
    B.ManagerCall pts (B.scan pts p t.index manager) role → role.isTransfer = false →
    B.token.balance t.before.world manager ≤ B.token.balance t.after.world manager
  noAllowRaise : ∀ (t : Arrival pts p q) role spender, t.after.restored = false →
    B.ManagerCall pts (B.scan pts p t.index manager) role →
    B.allowance t.after.world manager spender ≤ B.allowance t.before.world manager spender
  approveOwner : ∀ (t : Arrival pts p q) holder spender, t.after.restored = false →
    B.allowance t.before.world holder spender < B.allowance t.after.world holder spender →
    ∃ actor, B.Actor pts (B.scan pts p t.index holder) t.before actor ∧
      (actor = holder ∨ B.SignedFor pts p t.index t.before actor holder)
  balanceTrue : ∀ j after holder e, p < j → j ≤ q → pts[j]? = some after →
    e ∈ (B.scan pts p (j + 1) holder).closed → p ≤ e.site →
    IsBalanceQuery holder B.token.addr e.siteCtx e.sp →
    ∀ x, decodedWord? e.sp.result = some x → x = B.token.balance e.sp.child.enteredWorld holder

/-- Conditions on this pool's account throughout the span. A token can implement additional
ways for its other holders to pay or grant allowances. -/
structure RuleBook.PoolRules (B : RuleBook) (pts : List Point) (p q : Nat) : Prop where
  covered : ∀ j pt, p ≤ j → j ≤ q → pts[j]? = some pt → B.covers pt.world
  outsideNoErase : ∀ t : Arrival pts p q, t.after.restored = false →
    t.before.openFrames = [] → t.after.openFrames = [] →
    ∀ a ∈ B.token.reads ++ B.allowanceReads,
      t.before.world.state.contains a = true → t.after.world.state.contains a = true
  initial : ∀ spender, B.allowance (worldAt pts p) manager spender = 0
  debitBy : ∀ t : Arrival pts p q, t.after.restored = false →
    B.token.balance t.after.world manager < B.token.balance t.before.world manager →
    ∃ actor, B.Actor pts (B.scan pts p t.index manager) t.before actor ∧
      (actor = manager ∨ 0 < B.allowance t.before.world manager actor)
  approveBy : ∀ (t : Arrival pts p q) spender, t.after.restored = false →
    B.allowance t.before.world manager spender < B.allowance t.after.world manager spender →
    B.Actor pts (B.scan pts p t.index manager) t.before manager
  transferMost : ∀ (t : Arrival pts p q) remaining, t.after.restored = false →
    innermostAllow (B.scan pts p t.index manager).stack = some remaining →
    B.token.balance t.before.world manager - B.token.balance t.after.world manager ≤ remaining
  othersSafe : ∀ (t : Arrival pts p q) role, t.after.restored = false →
    B.ManagerCall pts (B.scan pts p t.index manager) role → role.isTransfer = false →
    B.token.balance t.before.world manager ≤ B.token.balance t.after.world manager
  noAllowRaise : ∀ (t : Arrival pts p q) role spender, t.after.restored = false →
    B.ManagerCall pts (B.scan pts p t.index manager) role →
    B.allowance t.after.world manager spender ≤ B.allowance t.before.world manager spender
  balanceTrue : ∀ j after e, p < j → j ≤ q → pts[j]? = some after →
    e ∈ (B.scan pts p (j + 1) manager).closed → p ≤ e.site →
    IsBalanceQuery manager B.token.addr e.siteCtx e.sp →
    ∀ x, decodedWord? e.sp.result = some x → x = B.token.balance e.sp.child.enteredWorld manager

/-- The earlier general-holder formulation of F6: the rules for every holder (`Obeys`, with
signed authorisations), zero spender allowances from the manager at the start, and no recovery
of the manager's address in the token's execution. The F6 headline `v4_solvent_by_rules` does
not take this; it takes `PoolRules`, the rules for the manager's own account without signature
semantics (accepted by the user on 2026-11-29). `RuleBook.Applies.poolRules` derives `PoolRules`
from this together with the manager's code facts (`ManagerFacts`), so a token shown to obey the
general rules also meets the headline's premise. -/
structure RuleBook.Applies (B : RuleBook) (pts : List Point) (p q : Nat) : Prop where
  obeys : B.Obeys pts p q
  noApproval : ∀ spender, B.allowance (worldAt pts p) manager spender = 0
  noRecovery : ∀ k v sp, p ≤ k → k < q → CallAt pts k v sp → ¬ B.Recovers v sp manager

/-- The deployed manager’s outgoing calls and the absence of transactions sent from it. Every
message a manager frame spawns is classified or is static: a static invocation writes no storage
(`ScanFacts.staticQuiet`), so it needs no role. A static frame's calls are all static, and an
unlocked `take` of zero sends its token transfer from such a frame. -/
structure RuleBook.CallFacts (_B : RuleBook) (pts : List Point) (p q : Nat) : Prop where
  classifies : ∀ k v sp, p ≤ k → k < q → CallAt pts k v sp →
    v.node.start.context.recipient = manager →
      (∃ role : Sent, role.Matches v sp) ∨ sp.child.message.context.isStatic = true
  noRootCaller : ∀ k pt ctx, p ≤ k → k < q → pts[k]? = some pt →
    pt.openFrames.getLast? = some ctx → ctx.caller ≠ manager

/-- The code obligations needed by the earlier general-holder formulation. -/
structure RuleBook.ManagerFacts (B : RuleBook) (pts : List Point) (p q : Nat) : Prop
    extends B.CallFacts pts p q where
  noValidation : ∀ k v sp, p ≤ k → k < q → CallAt pts k v sp → ¬ B.Validates v sp manager

/-- The scan premise on a point span. The same statement applies to an actual transaction's
executed points, independently of whether its frames or its root are subsequently discarded. -/
def RuleBook.HonestSpan (B : RuleBook) (pts : List Point) (p q : Nat) : Prop :=
  ∀ j pt, p < j → j ≤ q → pts[j]? = some pt →
    HonestArrival manager B.token p (B.scan pts p j manager) pt

/-- Execution facts used by the bridge. Call provenance connects the scan to the
classified bytecode sites. A rollback returns the allowance reader to a previous world in
the span. A transfer is either tracked by the F4 scan or has no balance fall, an arm needed
when the currency address is the manager itself. A static invocation changes neither reader. -/
structure RuleBook.ScanFacts (B : RuleBook) (pts : List Point) (p q : Nat) : Prop where
  managerSite : ∀ (t : Arrival pts p q) e, e ∈ (B.scan pts p t.index manager).stack →
    e.siteCtx.recipient = manager → p ≤ e.site ∧ e.site < t.index ∧
      ∃ v, CallAt pts e.site v e.sp ∧ e.siteCtx = v.node.start.context
  rollback : ∀ t : Arrival pts p q, t.after.restored = true →
    ∃ k pt, p ≤ k ∧ k < t.index ∧ pts[k]? = some pt ∧
      ∀ spender, B.allowance t.after.world manager spender = B.allowance pt.world manager spender
  transfer : ∀ (t : Arrival pts p q) role, t.after.restored = false →
    B.ManagerCall pts (B.scan pts p t.index manager) role → role.isTransfer = true →
    (∃ remaining, innermostAllow (B.scan pts p t.index manager).stack = some remaining) ∨
      B.token.balance t.before.world manager ≤ B.token.balance t.after.world manager
  /-- While a static token invocation is the innermost open token entry, a transition that is
  not an undoing neither lowers the manager's balance nor raises an allowance it granted. -/
  staticQuiet : ∀ (t : Arrival pts p q) e, t.after.restored = false →
    B.EntersToken pts e → B.InnerCall pts (B.scan pts p t.index manager) e →
    e.sp.child.message.context.isStatic = true →
    B.token.balance t.before.world manager ≤ B.token.balance t.after.world manager ∧
      ∀ spender, B.allowance t.after.world manager spender ≤ B.allowance t.before.world manager spender

/-- The remaining obligations on the deployed code and its history projection, from the
manager's root and through the chosen stop. -/
def v4_rule_book_execution : Prop :=
  ∀ (hist : History) (B : RuleBook) (p q : hist.Place),
    ManagerRooted hist p → p ≤ q →
    B.CallFacts hist.points p.val q.val ∧ B.ScanFacts hist.points p.val q.val

/-- Pool solvency for a token whose debits and spending permissions obey the rules for the manager account. -/
def v4_solvent_by_rules : Prop :=
  ∀ (hist : History), hist.Covered → ∀ (B : RuleBook) (p q : hist.Place),
    ManagerRooted hist p → p ≤ q → hist.Observed q → Locked (hist.world q) →
    B.PoolRules hist.points p.val q.val →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      HashesApart hist p q (listedPre B.token.addr holders positions) →
      obligations (hist.world q) B.token.addr holders positions ≤ B.token.balance (hist.world q) manager

end Blanc.V4
