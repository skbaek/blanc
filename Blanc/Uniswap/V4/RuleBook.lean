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

/-- The token's balances and its spender allowances. The allowance of `owner` to `spender` is
read from the persistent storage of the accounts in `allowanceReads` and from nothing else. -/
structure RuleBook where
  /-- The token: its address, and its balances as read from storage. -/
  token : Token
  /-- **Where the token keeps its allowance table**: the accounts whose storage the allowances
  are read from. For an ordinary token this is the token's own address and nothing else, and the
  same goes for a token behind a proxy, whose storage is at the token's address. It is a list
  only because some tokens keep their tables in a separate storage contract; that contract is
  then what is listed. Holders and spenders are never listed here. -/
  allowanceReads : List Address
  /-- **The allowance `owner` has given `spender`** in a world: the token's ERC-20 allowance,
  read from the storage of the accounts in `allowanceReads`. The statement does not tie this to
  what the token's `allowance` function answers; it is whatever storage-recorded quantity the
  seven rules hold of. -/
  allowance : World → Address → Address → Nat
  /-- The allowances depend on the storage of the accounts in `allowanceReads` and on nothing
  else: two worlds that agree on that storage give the same allowances. -/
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

/-- The seven rules on the manager's account throughout the span, at every arrival that is not
an undoing. A token can implement additional ways for its other holders to pay or grant
allowances. -/
structure RuleBook.PoolRules (B : RuleBook) (pts : List Point) (p q : Nat) : Prop where
  /-- Rule 1: at the start the manager has granted no spender an allowance. -/
  initial : ∀ spender, B.allowance (worldAt pts p) manager spender = 0
  /-- Rule 2: a fall of the manager's balance is made by an actor that is the manager or holds a
  positive allowance from it. -/
  debitBy : ∀ t : Arrival pts p q, t.after.restored = false →
    B.token.balance t.after.world manager < B.token.balance t.before.world manager →
    ∃ actor, B.Actor pts (B.scan pts p t.index manager) t.before actor ∧
      (actor = manager ∨ 0 < B.allowance t.before.world manager actor)
  /-- Rule 3: an allowance from the manager grows only when the manager is the actor. -/
  approveBy : ∀ (t : Arrival pts p q) spender, t.after.restored = false →
    B.allowance t.before.world manager spender < B.allowance t.after.world manager spender →
    B.Actor pts (B.scan pts p t.index manager) t.before manager
  /-- Rule 4: a fall is at most what the innermost open manager transfer has left to take. -/
  transferMost : ∀ (t : Arrival pts p q) remaining, t.after.restored = false →
    innermostAllow (B.scan pts p t.index manager).stack = some remaining →
    B.token.balance t.before.world manager - B.token.balance t.after.world manager ≤ remaining
  /-- Rule 5: under a classified manager call other than a transfer, the manager's balance does
  not fall. -/
  othersSafe : ∀ (t : Arrival pts p q) role, t.after.restored = false →
    B.ManagerCall pts (B.scan pts p t.index manager) role → role.isTransfer = false →
    B.token.balance t.before.world manager ≤ B.token.balance t.after.world manager
  /-- Rule 6: under a classified manager call, no allowance from the manager grows. -/
  noAllowRaise : ∀ (t : Arrival pts p q) role spender, t.after.restored = false →
    B.ManagerCall pts (B.scan pts p t.index manager) role →
    B.allowance t.after.world manager spender ≤ B.allowance t.before.world manager spender
  /-- Rule 7: each decoded answer to a manager balance query is the manager's balance in the
  world the query is entered in. -/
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
  ∀ (hist : History), UnderManagerForks hist → ∀ (B : RuleBook) (p q : hist.Place),
    ManagerRooted hist p → p ≤ q →
    B.CallFacts hist.points p.val q.val ∧ B.ScanFacts hist.points p.val q.val

/-- **F6, v4 solvency under token rules** (`v4_solvent_by_rules`). For every history (Cancun
through BPO2), every token rule book `B` (a token, as in F4, with a spender allowance read from
storage), every place `p` at which the manager is rooted ("the manager has just been deployed and
nothing has used it yet", as in F4), and every observed place `q` at or after `p` at which the
manager is locked: if the token obeys the seven rules on the manager's account from `p` to `q`
(`RuleBook.PoolRules`: no allowance from the manager at `p`; a fall of the manager's balance only by
the manager or a spender it approved; allowances from the manager raised only by the manager; each
fall within the innermost open manager transfer; no fall and no allowance raise under any other
classified manager call; each decoded balance answer true), then for any set of holders and any set
of positions, in any pools, whose words are hash-separated from what the manager hashed from `p` to
`q`,

  their claim tokens of the token + the accrued protocol fees + their claims in the token
    ≤ the manager's balance of the token.

The rules range over every executed transition, kept or not; an undoing is exempt. No premise is
made about any hook, any caller, any other token, or the order of anything.

For a token with signed approvals or transfers (EIP-2612 `permit`, EIP-3009), whether it obeys
rules 2 and 3 on the manager's account also depends on nobody being able to sign as the manager:
the rules are stated without signature semantics, so that assumption is part of "the token obeys
the rules", not a separate premise. -/
def v4_solvent_by_rules : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (B : RuleBook) (p q : hist.Place),
    ManagerRooted hist p → p ≤ q → hist.Observed q → Locked (hist.world q) →
    B.PoolRules hist.points p.val q.val →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      HashesApart hist p q (listedPre B.token.addr holders positions) →
      obligations (hist.world q) B.token.addr holders positions ≤ B.token.balance (hist.world q) manager

end Blanc.V4
