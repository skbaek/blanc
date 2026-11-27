import Blanc.Uniswap.V4.History
import Mathlib.Data.Rat.Defs

/-!
# The token reader, the token premise, the ether premise, the hash premise, and the ledger

**Transfers in progress** are read off the spawning visit, keyed by position, never off
`Visit.enclosing` (paper exercise, `accounting.md` 5.1): a scan over the history's points keeps a
stack of the open call sites. A visit whose step spawns a child opens an entry; a child that ran
code is closed at its return boundary, one that finished at entry (a precompile) at the next
point. An entry is a **manager transfer** of `tok` when its site runs in a manager frame (storage
account `manager`) and the message is a `call`, not static, to `tok ≠ manager`, selecting
`transfer(address,uint256)`; it is opened with an allowance equal to the amount, at the site (the
manager's call step). Jaune's message kind is only `call` or `create`: the recipient being `tok`
excludes `DELEGATECALL` and `CALLCODE` (whose recipient is the caller), and "not static" excludes
`STATICCALL`. A proxy's `DELEGATECALL` child is sited in the token's frame, not the manager's, so
it is no second transfer.

The rules, along the points from the starting place `start` on:
1. at a manager transfer's site, a new allowance equal to its amount;
2. at a transition at which the reader's balance of the manager falls by `f`, `f` is charged to
   the **innermost** open manager transfer (the latest opened);
3. a rise changes nothing;
4. at the transfer's return boundary its allowance is dropped;
5. at an undoing (a failed child's return boundary, a failed root's rollback) every allowance is
   restored to its value at the failed child's site; an undoing is not a transition of the premise.
-/

namespace Blanc.V4

open Jaune

/-! ### The token reader -/

/-- A reading of token `tok`'s storage as balances, each below `2^256`, that looks at the
persistent storage of the accounts it names and at nothing else of the world. -/
structure Token.Reader (tok : Address) where
  reads : List Address
  bal : World → Address → Nat
  lt : ∀ w a, bal w a < 2 ^ 256
  loc : ∀ w w', (∀ a ∈ reads, ∀ k, (w.state.get a).storage.get k = (w'.state.get a).storage.get k) →
    bal w = bal w'

/-! ### The scan -/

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

/-- The amount of a manager transfer of `tok`, if the spawn is one. -/
def transferAmount? (tok : Address) (ctx : CallContext) (sp : Spawn) : Option Nat :=
  let m := sp.child.message
  match m.kind with
  | .create => none
  | .call =>
    if InManager ctx = true ∧ m.context.isStatic = false ∧ m.context.recipient = tok ∧
        tok ≠ manager ∧ calldataSelector m.context.calldata = selTransfer then
      some (calldataWord m.context.calldata 1)
    else none

/-- The spawn is a **manager balance query** of `tok`: sited in a manager frame, a `call` to `tok`
selecting `balanceOf(manager)`. (The manager makes it as a `STATICCALL`, `balanceOfSelf`.) -/
def IsBalanceQuery (tok : Address) (ctx : CallContext) (sp : Spawn) : Prop :=
  InManager ctx = true ∧ sp.child.message.kind = .call ∧ sp.child.message.context.recipient = tok ∧
    calldataSelector sp.child.message.context.calldata = selBalanceOf ∧
    calldataWord sp.child.message.context.calldata 0 = manager.toU256.toNat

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

/-- The arrival at a point: charge the transition from the point before (from `start` on, unless
it is an undoing), close what finished at entry, close the innermost site at a return boundary
(restoring on an undoing), then open the child the point's visit spawns. -/
def arrive (tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point) : Scan :=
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
          allow := if start ≤ s.pos then transferAmount? tok v.node.start.context sp else none,
          snapshot := allows st3 } :: st3
      | none => st3
    | none => st3
  { pos := s.pos + 1, prev := some pt.world, stack := st4, closed := markers ++ ret }

/-- The scan state before the point at position `j` (after the points before it). -/
def scanBefore (tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat) : Scan :=
  (pts.take j).foldl (arrive tok bal start) {}

/-- The scan state at the point at position `j` (after arriving at it). -/
def scanAt (tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat) : Scan :=
  (pts.take (j + 1)).foldl (arrive tok bal start) {}

/-! ### The token premise -/

/-- The premise at the arrival at one point, from the scan state before it:
(1) **every fall is charged**: if the transition into the point is not an undoing and the
reader's balance of the manager falls, a manager transfer is open and the fall is at most the
remaining allowance of the innermost one; (2) **each answer is true**: each manager balance query
sited at or after the start whose reply closes here and is decoded returns, as its first word, the
reader's balance of the manager in the world the call is entered in. -/
def HonestArrival {tok : Address} (R : Token.Reader tok) (start : Nat) (s : Scan) (pt : Point) : Prop :=
  let bal := fun w => R.bal w manager
  (∀ w, s.prev = some w → pt.restored = false → bal pt.world < bal w →
      ∃ a, innermostAllow s.stack = some a ∧ bal w - bal pt.world ≤ a) ∧
  (∀ e ∈ (arrive tok bal start s pt).closed, start ≤ e.site → IsBalanceQuery tok e.siteCtx e.sp →
      ∀ x, decodedWord? e.sp.result = some x → x = bal e.sp.child.enteredWorld)

/-- **The token premise** over the places after `p` up to `q` (the user's sentence: "the manager's
balance goes down only while the manager itself is sending a transfer; during a transfer of X the
token takes at most X in total, each fall counted by itself"), read as the paper exercises fixed
it: at every transition after `p` up to `q` (every executed step of every frame, kept or not,
system and request calls included, and every transition around a root and of a block), an undoing
exempt. -/
def Token.HonestOn {tok : Address} (R : Token.Reader tok) (tr : History) (p q : tr.Place) : Prop :=
  ∀ j : tr.Place, p < j → j ≤ q →
    HonestArrival R p.val (scanBefore tok (fun w => R.bal w manager) p.val tr.points j.val) (tr.pt j)

/-! ### The ether premise -/

/-- The ether in existence in a state, as a natural number: the sum of every account's balance.
(Jaune has no total-ether notion.) -/
def totalEther (s : State) : Nat := s.foldl (fun acc _ a => acc + a.balance.toNat) 0

/-- The ether a list of validator withdrawals pays out, each amount times `10^9`, as naturals. -/
def withdrawalTotal (ws : List Withdrawal) : Nat := (ws.map fun wd => wd.amount.toNat * 10 ^ 9).sum

/-- **The ether premise, per block** (the user, 2026-11-28, item A): at every block from the one
`p` lies in on, the ether in existence at its start (its parent tip), together with the validator
withdrawals the block pays out, added as natural numbers, is below `2^256` wei. -/
def History.EtherBelowFrom (tr : History) (p : tr.Place) : Prop :=
  ∀ (i : Nat) (h : i < tr.blocks.length), (tr.pt p).block ≤ i →
    totalEther (tr.blocks[i].parent.state) + withdrawalTotal tr.blocks[i].block.withdrawals < 2 ^ 256

/-! ### The hash premise -/

/-- The byte string a `KECCAK256` step hashes, when the visit's step is one. -/
def hashedAt? (v : Frame.Run.Visit) : Option Bytes :=
  match v.node.start.getOp, v.node.start.state.machine.stack with
  | some (.next (.plain .keccak256)), off :: size :: _ =>
    some (v.node.start.state.machine.memory.read off.toNat size.toNat).1
  | _, _ => none

/-- The preimages the manager's frames hash at the places from `p` to `q` (every executed step,
kept or not). -/
def History.spanPre (tr : History) (p q : tr.Place) : List Bytes :=
  ((tr.points.zipIdx).filter fun (_, j) => p.val ≤ j ∧ j ≤ q.val).filterMap fun (pt, _) =>
    match pt.visit with
    | some v => if InManager v.node.start.context = true then hashedAt? v else none
    | none => none

/-- The offsets a record's words lie at from its hash (`0` to `7`), and `−1` (the transient
constants are `keccak(s) − 1`). -/
def slotOffsets : List Nat := List.range 8 ++ [2 ^ 256 - 1]

/-- **The hash premise** over logical keys (appendix K5): the preimages the manager hashes from `p`
to `q`, the listed preimages of the words a statement reads, and the four transient constants'
strings have pairwise distinct words at every record offset, and none is a small fixed slot
(`0` to `6`). Persistent and transient storage are separate spaces; the premise asks distinctness
across both, which is stronger than needed and is a collision assumption all the same. Two
different pool keys the span or the statement uses then have different ids, and two different
positions of one pool different keys. -/
def History.SlotsApart (tr : History) (p q : tr.Place) (listed : List Bytes) : Prop :=
  let P := tr.spanPre p q ++ listed ++ constantPres
  (∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets, hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ P, ∀ i ∈ slotOffsets, ∀ n < 7, hashSlot x i ≠ n

/-! ### Named points -/

/-- A visit's step halts its frame and the frame finished (`RETURN`, `STOP`). -/
def FinishedHalt (v : Frame.Run.Visit) : Prop :=
  match v.node.head with
  | .halt (.ok (.finished ..)) => True
  | _ => False

/-- **A named point** of the accounting: a point outside every frame run (tips, a transaction's
preparation and settlement, withdrawals); a point in a frame that is not the manager's (outside
code, the manager's callers and callees, hooks, tokens); and, in a manager frame, its entry (an
operation's start), a step that calls out (each call the manager makes), a return boundary (each
resumption after one), and a step that finishes the frame (an operation's end). Excluded: the
manager's steps between two writes of one operation, and the halting step of a manager frame that
fails. -/
def History.Named (tr : History) (q : tr.Place) : Prop :=
  match (tr.pt q).frame with
  | none => True
  | some ctx =>
    InManager ctx = false ∨ (tr.pt q).closes = true ∨
      ∃ v, (tr.pt q).visit = some v ∧ (v.frameStart = true ∨ (spawnOf v).isSome = true ∨ FinishedHalt v)

/-! ### The ledger at a place -/

/-- The accounts whose delta in `c` the manager's frames addressed from `p` to `q`: the targets of
the 64-byte preimages hashed there whose second word is `c` (`CurrencyDelta._computeSlot`). Every
nonzero delta at `q` is among them, since transient storage is empty at a rooted place and at
every transaction's start. -/
def History.deltaAccounts (tr : History) (p q : tr.Place) (c : Address) : List Address :=
  ((tr.spanPre p q).filterMap fun x =>
    if x.length = 64 ∧ x.drop 32 = addrWord c then some (wordAddr (Bytes.toU256 (x.take 32)).toNat) else none).dedup

/-- **The posted deltas** of `c` at `q`, summed over all accounts, signed (positive: the manager
owes). -/
def History.postedDeltas (tr : History) (p q : tr.Place) (c : Address) : Int :=
  ((tr.deltaAccounts p q c).map fun a => delta (tr.world q) a c).sum

/-- An open or just-closed site is a manager **after-hook** that receives an amount computed and
not yet posted (`afterSwap`, `afterAddLiquidity`, `afterRemoveLiquidity`; `donate` posts before its
after-hook): its amount in currency `c`, read from the call's `BalanceDelta` argument, as the
manager will post it in total (hook's share plus caller's). -/
def pendingAmount (c : Address) (e : Open) : Int :=
  let cd := e.sp.child.message.context.calldata
  let key := calldataKey cd 1
  if InManager e.siteCtx = false then 0
  else
    let part (k : Nat) : Int := match key.side c with
      | some i => balanceDeltaPart (calldataWord cd k) i
      | none => 0
    if calldataSelector cd = selAfterSwap then part 9
    else if calldataSelector cd = selAfterAdd ∨ calldataSelector cd = selAfterRemove then part 10
    else 0

/-- The scan at a place, for the reader `bal` and the start `p`. -/
def History.scan (tr : History) (tok : Address) (bal : World → Nat) (p q : tr.Place) : Scan :=
  scanAt tok bal p.val tr.points q.val

/-- **The unposted amounts** of `c` at `q`: summed over the after-hooks open at `q` and those
whose return boundary `q` is (the manager posts after it resumes). -/
def History.unposted (tr : History) (tok : Address) (bal : World → Nat) (p q : tr.Place) (c : Address) : Int :=
  let s := tr.scan tok bal p q
  ((s.stack ++ s.closed).map (pendingAmount c)).sum

/-- **What manager transfers in progress at `q` may still take**: the sum of the open
allowances. -/
def History.inProgress (tr : History) (tok : Address) (bal : World → Nat) (p q : tr.Place) : Nat :=
  ((tr.scan tok bal p q).stack.map fun e => e.allow.getD 0).sum

/-- **The ether term at a paying call**: the value of the call the manager's step at `q` makes,
when it carries value (it moves at the child's entry, after the debit is posted). An unfunded
value call is no call (the opcode pushes 0), so it is not here. -/
def History.etherInFlight (tr : History) (q : tr.Place) : Nat :=
  match (tr.pt q).visit with
  | some v =>
    if InManager v.node.start.context = true then
      match spawnOf v with
      | some sp => if sp.child.message.transfersValue then sp.child.message.context.value.toNat else 0
      | none => 0
    else 0
  | none => 0

/-- The obligations at a world, over listed distinct holders and positions: their claim tokens,
the accrued protocol fees as stored, and the positions' claims. -/
def obligations (w : World) (c : Address) (holders : List Address) (positions : List Pos) : Nat :=
  (holders.map (claimBalance w c)).sum + protocolFeesAccrued w c + (positions.map (claim w c)).sum

/-- The preimages of the words the obligations read. -/
def listedPre (c : Address) (holders : List Address) (positions : List Pos) : List Bytes :=
  feesPre c :: (holders.flatMap fun h => [claimInnerPre h, claimOuterPre h c]) ++
    positions.flatMap Pos.readPre

end Blanc.V4
