import Blanc.Chain.History
import Blanc.Chain.Slots
import Blanc.Chain.Account

/-!
# The token premise for a holder

A **token** (`Token`) is an address and how its balances are laid out in storage: the balances
are read from the persistent storage of the accounts it names and from nothing else. The **token premise** for a holder `m` (a contract that holds
the token and pays it out by calling the token's `transfer`) says, along a history's points from a
starting place on, that `m`'s balance of the token goes down only while `m` is sending the token
a `transfer`, by at most what that transfer has left to take, each fall charged to the innermost
such transfer in progress and an undoing exempt; and that each balance query `m` makes and decodes
is answered truly.

**Transfers in progress** are read off the spawning visit, keyed by position, never off
`Visit.enclosing`: a scan over the history's points keeps a stack of the open call sites (`Open`,
`Scan`). A visit whose step spawns a child opens an entry; a child that ran code is closed at its
return boundary, one that finished at entry (a precompile) at the next point. An entry is a
**transfer by `m`** of `tok` when its site runs as `m` (storage account `m`) and the message is a
`call`, not static, to `tok ≠ m`, selecting `transfer(address,uint256)`; it is opened with an
allowance equal to the amount, at the site (`m`'s call step). Jaune's message kind is only `call` or
`create`: the recipient being `tok` excludes `DELEGATECALL` and `CALLCODE` (whose recipient is the
caller), and "not static" excludes `STATICCALL`. A proxy's `DELEGATECALL` child is sited in the
token's frame, not `m`'s, so it is no second transfer.

The rules, along the points from the starting place `start` on:
1. at a transfer's site, a new allowance equal to its amount;
2. at a transition at which the token's balance of `m` falls by `f`, `f` is charged to the
   **innermost** open transfer (the latest opened);
3. a rise changes nothing;
4. at the transfer's return boundary its allowance is dropped;
5. at an undoing (a failed child's return boundary, a failed root's rollback) every allowance is
   restored to its value at the failed child's site; an undoing is not a transition of the premise.

Moved from the Uniswap v4 ledger, goal `blanc-uniswap-line-v1`: the reader and the scan's data
unchanged (hoist); the scan step and the premise parametrised by the holder `m` (episode
`mac-uni-param-20261128`), where they named the PoolManager; the reader bundled into the token
(episode `mac-uni-token-bundle-20261128`).
-/

namespace Blanc.Chain

open Jaune

/-- **A token**: an address, and how its balances are laid out in storage. -/
structure Token where
  /-- The token contract's address, which is not `0` (native ether's, as in Uniswap v4's `Currency`). -/
  addr : Address
  addr_ne_zero : addr ≠ 0
  /-- The accounts whose storage holds the balances. -/
  reads : List Address
  /-- The balance of an account, read from that storage. -/
  balance : World → Address → Nat
  /-- Every balance is below `2^256`. -/
  balance_lt : ∀ w a, balance w a < 2 ^ 256
  /-- The balances depend on the storage of the accounts in `reads` and on nothing else. -/
  balance_local : ∀ w w', (∀ a ∈ reads, ∀ k, (w.state.get a).storage.get k = (w'.state.get a).storage.get k) →
    balance w = balance w'

/-- An open call site. -/
structure Open where
  /-- The site's position. -/
  site : Nat
  /-- The call context of the frame the site runs in. -/
  siteCtx : CallContext
  sp : Spawn
  /-- The remaining allowance, when the entry is a manager transfer opened at or after the start. -/
  allow : Option Nat
  /-- The allowances of the entries below, at the site (innermost first). -/
  snapshot : List (Option Nat)

/-- The scan's state before a point: its position, the world of the point before, the open
sites (innermost first), and the entries the arrival at the last point closed. -/
structure Scan where
  pos : Nat := 0
  prev : Option World := none
  stack : List Open := []
  closed : List Open := []

/-- The reply of a call the manager decodes as one `uint256`: the call succeeded and returned at
least 32 bytes; its first word. -/
def decodedWord? : Except Fault Frame.Result → Option Nat
  | .ok (.success out ..) => if 32 ≤ out.length then some (replyWord out 0) else none
  | _ => none

/-- The allowances of a stack. -/
def allows (st : List Open) : List (Option Nat) := st.map (·.allow)

/-- The innermost open allowance. -/
def innermostAllow : List Open → Option Nat
  | [] => none
  | e :: es => match e.allow with
    | some a => some a
    | none => innermostAllow es

/-- Charge a fall to the innermost open manager transfer (rule 2). -/
def charge (f : Nat) : List Open → List Open
  | [] => []
  | e :: es => match e.allow with
    | some a => { e with allow := some (a - f) } :: es
    | none => e :: charge f es

/-- Restore the allowances of a stack to a snapshot (rule 5). -/
def restoreAllows (snap : List (Option Nat)) (st : List Open) : List Open :=
  List.zipWith (fun e a => { e with allow := a }) st snap

/-! ### The ERC-20 calls the premise recognises -/

/-- `transfer(address,uint256)`. -/
def selTransfer : Nat := selector "transfer(address,uint256)"

/-- `balanceOf(address)`. -/
def selBalanceOf : Nat := selector "balanceOf(address)"

/-! ### The scan -/

/-- The amount of a transfer of `tok` by `m`, if the spawn is one. -/
def transferAmount? (m tok : Address) (ctx : CallContext) (sp : Spawn) : Option Nat :=
  let msg := sp.child.message
  match msg.kind with
  | .create => none
  | .call =>
    if RunsAs m ctx = true ∧ msg.context.isStatic = false ∧ msg.context.recipient = tok ∧
        tok ≠ m ∧ calldataSelector msg.context.calldata = selTransfer then
      some (calldataWord msg.context.calldata 1)
    else none

/-- The spawn is a **balance query of `tok` by `m`**: sited in a frame running as `m`, a `call` to
`tok` selecting `balanceOf(m)`. -/
def IsBalanceQuery (m tok : Address) (ctx : CallContext) (sp : Spawn) : Prop :=
  RunsAs m ctx = true ∧ sp.child.message.kind = .call ∧ sp.child.message.context.recipient = tok ∧
    calldataSelector sp.child.message.context.calldata = selBalanceOf ∧
    calldataWord sp.child.message.context.calldata 0 = m.toU256.toNat

/-- The arrival at a point: charge the transition from the point before (from `start` on, unless
it is an undoing), close what finished at entry, close the innermost site at a return boundary
(restoring on an undoing), then open the child the point's visit spawns. -/
def arrive (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point) : Scan :=
  let st1 := match s.prev with
    | some w =>
      if pt.restored = false ∧ start < s.pos ∧ bal pt.world < bal w then charge (bal w - bal pt.world) s.stack
      else s.stack
    | none => s.stack
  let markers := st1.takeWhile (·.sp.atEntry)
  let st2 := st1.dropWhile (·.sp.atEntry)
  let (ret, st3) : List Open × List Open :=
    if pt.closes then
      match st2 with
      | e :: es => ([e], if pt.restored then restoreAllows e.snapshot es else es)
      | [] => ([], [])
    else ([], st2)
  let st4 := match pt.visit with
    | some v =>
      match spawnOf v with
      | some sp =>
        { site := s.pos, siteCtx := v.node.start.context, sp,
          allow := if start ≤ s.pos then transferAmount? m tok v.node.start.context sp else none,
          snapshot := allows st3 } :: st3
      | none => st3
    | none => st3
  { pos := s.pos + 1, prev := some pt.world, stack := st4, closed := markers ++ ret }

/-- The scan state before the point at position `j` (after the points before it). -/
def scanBefore (m tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat) : Scan :=
  (pts.take j).foldl (arrive m tok bal start) {}

/-- The scan state at the point at position `j` (after arriving at it). -/
def scanAt (m tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat) : Scan :=
  (pts.take (j + 1)).foldl (arrive m tok bal start) {}

/-! ### The token premise -/

/-- The premise for holder `m` at the arrival at one point, from the scan state before it:
(1) **every fall is charged**: if the transition into the point is not an undoing and the
token's balance of `m` falls, a transfer by `m` is open and the fall is at most the remaining
allowance of the innermost one; (2) **each answer is true**: each balance query by `m` sited at or
after the start whose reply closes here and is decoded returns, as its first word, the token's
balance of `m` in the world the call is entered in. -/
def HonestArrival (m : Address) (c : Token) (start : Nat) (s : Scan) (pt : Point) :
    Prop :=
  let bal := fun w => c.balance w m
  (∀ w, s.prev = some w → pt.restored = false → bal pt.world < bal w →
      ∃ a, innermostAllow s.stack = some a ∧ bal w - bal pt.world ≤ a) ∧
  (∀ e ∈ (arrive m c.addr bal start s pt).closed, start ≤ e.site → IsBalanceQuery m c.addr e.siteCtx e.sp →
      ∀ x, decodedWord? e.sp.result = some x → x = bal e.sp.child.enteredWorld)

/-- **The token premise for holder `m`** over the places after `p` up to `q` (for the PoolManager,
the user's sentence: "the manager's balance goes down only while the manager itself is sending a
transfer; during a transfer of X the token takes at most X in total, each fall counted by itself"),
read as the paper exercises fixed it: at every transition after `p` up to `q` (every executed step
of every frame, kept or not, system and request calls included, and every transition around a root
and of a block), an undoing exempt. -/
def Token.HonestOn (m : Address) (c : Token) (hist : History) (p q : hist.Place) :
    Prop :=
  ∀ j : hist.Place, p < j → j ≤ q →
    HonestArrival m c p.val (scanBefore m c.addr (fun w => c.balance w m) p.val hist.points j.val) (hist.pt j)

end Blanc.Chain
