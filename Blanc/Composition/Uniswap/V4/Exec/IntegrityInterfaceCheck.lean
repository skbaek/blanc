import Blanc.Composition.Uniswap.V4.Exec.WitnessCountercase
import Blanc.Composition.Uniswap.V4.Exec.WitnessIntegrity
import Blanc.Composition.Uniswap.V4.Proof.IntegrityInterface

/-!
# The integrity interface's frame rules, checked by execution

Goal rule 4.1.14 for `PosmFrameRules`, `PosmDelegatesToSelf` and `PosmRequestSpares`
(`Proof/IntegrityInterface.lean`), the hypotheses the position manager's code
walks are to prove. Jaune runs the deployed position manager against the deployed manager, and
every frame of it, whatever its exit (the prefix form, revised 2026-12-11), is read against the
clauses: each `SSTORE` of the frame's own steps to a watched word, each call it makes to the
manager's `modifyLiquidity` or `unlock`, the lock, and each message instruction it executes. The
clauses `minted` and `recordChange` of the former candidate `PosmFramePast` (C4's, deleted on
2026-12-11 with C4 by the user's decision) are still read, on the frames that stop.

**The runs.** Three mintings (the first files the pool key, in four stores to its three words;
the others find it filed and store nothing to it), `setApprovalForAll`, `approve` by an operator,
`subscribe`, the transfer of `Exec/WitnessIntegrity.lean` (the receiver sends the token back from
inside `onERC721Received`), a burn of a subscribed position, an increase,
`multicall[permit, transferFrom]` by a stranger, the request of `Exec/WitnessCountercase.lean`'s
first countercase (an approved relay's `multicall[unsubscribe, modifyLiquidities]`, during which
the subscriber, an operator, withdraws the approval, and which reverts), and a stranger's
increase, which reverts before any call to the manager's `modifyLiquidity`. Added on 2026-12-11
for the I0 revision:

* **the countercase of `LockerIs`** (Neon finding 2): the frame of the position manager's
  `receive()` entered from the manager's address with no data, as the manager's `take` of ether
  enters it (here sent directly from that address, with no value: the frame's sender, data and
  lock are those of the `take`). The old `LockerIs` holds at every node of it, and with the token's
  approval clear the old `LockerPasses` licenses a handler store; the revised one fails at every
  node.
* **a permit that halts after its store** (Neon findings 4 and 6): `permit` sent through a
  contract that gives it too little gas, so that the frame stores the approval and halts at the
  event after it. The frame does not finish, so "the frame finishes" alone would be false of it;
  the revised clause (`FinishesOrQuietAfter`) holds, since no call follows the store.
* **a frame that makes a call and then halts** (Neon finding 6): `subscribe` sent through a
  contract with too little gas, so that the frame notifies the subscriber and then halts. The old
  rules (`FrameStops`) did not read it; the prefix form does, and every clause holds on it.
* **H-req on the requests** (Neon finding 7, `PosmRequestSpares`): on the increase, a request with
  no burn and no minting, its conclusion holds in both frames of the request; on the burn it fails,
  so the hypothesis's exclusion of burns is not idle.
* two **controls of the permit clause**: a stub store under `permit`'s selector to a token with no
  owner (the old disjunct admits it, the revised one does not), and a stub store under `permit`'s
  selector that then makes a call and reverts (likewise).

Not run: `permitForAll`, `modifyLiquiditiesWithoutUnlock`, a decrease that succeeds, the two
from-deltas actions, the manager's actual `take` of ether, an EIP-7702 delegation at the position
manager's address (C1a's, not the walks'), and a `CALLCODE` (the deployed code has none, so the
operand form's first part is checked only as no instance being false).

**What is decided.** The clauses are decided by a search written here (`storeVerdicts`,
`shapeVerdicts`), which is *not proved* equal to the definitions: it mirrors them by eye. A check
"before" a step is searched among the nodes of the frame's spine at or before it. One verdict is
of something stronger than its clause: `minted` asks that the tick spacing filed equal the one
the call sends (in a run that finishes neither is zero, so the clause's own last part would be
read vacuously). The clauses' conclusions are read whether or not the antecedents hold. Of the
antecedents, the hash one (`PosmPreApart`, decided by `preApartB`) and `LockKept` hold on every
frame read; `AllStaticProtectedKept` and `FrameSized` are not evaluated. `PosmDelegatesToSelf` is
read in its operand form: every `DELEGATECALL` a frame executes has the frame's own address as its
target operand, and no other message instruction than `CALL` and `STATICCALL` is executed (one
instance per `DELEGATECALL`, `CALLCODE` or creation).

**What the runs show besides.** In the burn, the store that removes the subscriber follows the
manager's liquidity call: read with `CheckedBefore` the `subscriber` clause is false there, and
with `CheckedEarlier`, as stated, it holds.

**The control.** A frame that stores Bob's address to position 3's approval word with no check,
entered by `approve`'s selector from Bob (a stub placed at the position manager's address, its
storage kept): the `approved` clause is false on it, and the store lets Bob in. The same stub
entered by the owner satisfies the clause: the verdict follows the check, not the code.

The module fails to build if any verdict differs from the one stated.
-/

namespace Blanc.V4.Witness.Interface

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline Blanc.V4.Proof
open Blanc.V4.Witness (testEOA)
open Blanc.V4.Witness.Additions (check frameOf)

/-- What a verdict is about: a clause of `PosmFrameStores`, `PosmFrameShape` or the former
`PosmFramePast`, the hash antecedent, `PosmDelegatesToSelf`, or (`subscriberQuiet`) the
`subscriber` clause read with `CheckedBefore` in place of `CheckedEarlier`, which is not asked. -/
inductive Clause where
  | owner | approved | operator | subscriber | info | filed
  | liquidityCalls | unlockCalls | lockRestored | delegates | preApart | subscriberQuiet
  | minted | recordChange
  deriving BEq

def Clause.name : Clause → String
  | .owner => "owner" | .approved => "approved" | .operator => "operator"
  | .subscriber => "subscriber" | .info => "info" | .filed => "filed"
  | .liquidityCalls => "liquidityCalls" | .unlockCalls => "unlockCalls"
  | .lockRestored => "lockRestored" | .delegates => "delegates" | .preApart => "preApart"
  | .subscriberQuiet => "subscriberQuiet" | .minted => "minted" | .recordChange => "recordChange"

abbrev Node := Frame.Run.Node

/-- `IsSStoreNode`, decided. -/
def isStore (n : Node) : Bool :=
  match n.start.context.code.getOp n.start.pc, n.head with
  | some (.next (.plain .sstore)), .next .. => true
  | _, _ => false

/-- The node's step makes no call, or a static one (`QuietUpto`'s condition on one node). -/
def quietStep (n : Node) : Bool :=
  match nodeSpawn n with
  | some s => s.child.message.context.isStatic
  | none => true

def scanBack (G : World → Bool) : List Node → Bool
  | [] => false
  | x :: rest => quietStep x && (G (nodeWorldN x) || scanBack G rest)

/-- `CheckedBefore`, searched. `upTo` is the frame's spine up to the step, the step first. -/
def checkedBefore (upTo : List Node) (G : World → Bool) : Bool :=
  match upTo with
  | [] => false
  | w :: rest => G (nodeWorldN w) || scanBack G rest

/-- `CheckedEarlier`, searched. -/
def checkedEarlier (upTo : List Node) (G : World → Bool) : Bool := upTo.any fun g => G (nodeWorldN g)

/-- The nodes `c` after a step with no outside call between (`QuietUpto` from the step to `c`),
given the spine after the step. -/
def quietAfter : List Node → List Node
  | [] => []
  | x :: more => x :: (if quietStep x then quietAfter more else [])

/-- `Passes`, decided. -/
def passesB (w : World) (a : Address) (t : U256) : Bool :=
  a == Lp.owner w t || a == Lp.approved w t || Integrity.isOperatorB w (Lp.owner w t) a

/-- `LockKept`, decided: the node after a call node of the spine is where the frame resumes. -/
def lockKeptB (sp : List Node) : Bool :=
  (sp.zip sp.tail).all fun (c, n) => !IsCallNode c || locker (nodeWorldN n) == locker (nodeWorldN c)

/-- `LockerIs`, decided: the revised form, gated on the entry. -/
def lockerIsB (F : Node) (w : World) : Bool :=
  (entrySelector F == selModifyLiquiditiesWithoutUnlock && locker w == senderOf F) ||
    (entrySelector F == selCallbackEntry && senderOf F == manager && locker w == locker (nodeWorldN F))

/-- `LockerIs` as first stated, with no entry: kept for the countercase. -/
def lockerIsOldB (F : Node) (w : World) : Bool :=
  locker w == senderOf F || (senderOf F == manager && locker w == locker (nodeWorldN F))

/-- `LockerPasses`, decided, given whether the frame's calls keep the lock, with `LockerIs` as
`isB` decides it. -/
def lockerPassesWithB (isB : Node → World → Bool) (F : Node) (kept : Bool) (t : U256) (w : World) : Bool :=
  passesB w (locker w) t && (!kept || isB F w)

/-- `LockerPasses`, decided (the revised `LockerIs`). -/
def lockerPassesB (F : Node) (kept : Bool) (t : U256) (w : World) : Bool :=
  lockerPassesWithB lockerIsB F kept t w

/-- The message instruction a node executes, if any. -/
def messageOp? (n : Node) : Option MessageOp :=
  match n.start.context.code.getOp n.start.pc with
  | some (.next (.message m)) => some m
  | _ => none

/-- `FinishesOrQuietAfter`, decided: `rest` is the frame's spine from the store on. -/
def finishesOrQuietB (F : Node) (rest : List Node) : Bool :=
  Frame.rawFinished F.exit || rest.all fun x => (nodeSpawn x).isNone

/-- `RecordOfHashedKey`, decided: some node at or before the store hashed 160 bytes whose hash
has the stored word's pool-id bits as its top 200 bits. -/
def recordOfHashedKeyB (upTo : List Node) (val : Nat) : Bool :=
  upTo.any fun g => match hashedAt? (bare g) with
    | some pre => pre.length == 160 && idBits val == keccakN pre / 2 ^ 56
    | none => false

/-- The frame stops: it finishes or reverts (`FrameStops`). -/
def stops (n : Node) : Bool :=
  match n.exit with
  | .ok (.halted ..) | .error _ => false
  | .ok _ => true

/-- The clauses of `PosmFrameStores F ref t a`, one verdict for each store to a watched word. -/
def storeVerdicts (F : Node) (ref : World) (t : U256) (a : Address) : List (Clause × Bool) :=
  let sp := Frame.Run.spine F.run
  let kept := lockKeptB sp
  let sel := entrySelector F
  let cd := F.start.context.calldata
  let sender : World → Bool := fun x => passesB x (senderOf F) t
  let lockerG := lockerPassesB F kept t
  let unminted : World → Bool := fun x => Lp.owner x t == 0
  let slots : List (Clause × Nat) :=
    [(.owner, tokenSlot t Posm.ownerOfBase), (.approved, tokenSlot t Posm.approvedBase),
      (.operator, operatorSlot (Lp.owner ref t) a), (.subscriber, tokenSlot t Posm.subscriberBase),
      (.info, tokenSlot t Posm.infoBase), (.filed, filedSlot ref t 0), (.filed, filedSlot ref t 1),
      (.filed, filedSlot ref t 2)]
  sp.zipIdx.flatMap fun (w, i) =>
    if !isStore w then [] else
      let key := (Blanc.Lift.SStoreKey w).toNat
      let val := storedWord w
      let upTo := (sp.take (i + 1)).reverse
      let after := quietAfter (sp.drop (i + 1))
      let finOrQuiet := finishesOrQuietB F (sp.drop i)
      (slots.filter (·.2 == key)).flatMap fun (clause, _) =>
        match clause with
        | .owner => (clause, (transferSelectors.contains sel && checkedBefore upTo sender) ||
            (wordAddr val == 0 && checkedBefore upTo lockerG) || checkedBefore upTo unminted) ::
          -- the former `PosmFramePast.minted`, with the two tick spacings equal (which gives its
          -- last part)
          (if !stops F || transferSelectors.contains sel || wordAddr val == 0 || !Frame.rawFinished F.exit then []
           else [(.minted, after.any fun c =>
              match nodeSpawn c with
              | none => false
              | some s =>
                let ccd := s.child.message.context.calldata
                s.child.message.context.recipient == manager &&
                  calldataSelector ccd == selModifyLiquidity && calldataWord ccd 8 == t.toNat &&
                  succeeded s.result &&
                  spacingBits (nodeWorldN c) (nodeWorldN c) t == bits (calldataWord ccd 3) 0 24)])
        | .approved => [(clause, (approvalSelectors.contains sel && checkedBefore upTo sender) ||
            (wordAddr val == 0 && checkedBefore upTo lockerG) ||
            (sel == selPermit && calldataWord cd 1 == t.toNat &&
              checkedBefore upTo (fun x => Lp.owner x t != 0 || (x.state.get 0).code.size != 0) &&
              finOrQuiet))]
        | .operator => [(clause, (sel == selSetApprovalForAll && senderOf F == Lp.owner ref t) ||
            (sel == selPermitForAll && wordAddr (calldataWord cd 0) == Lp.owner ref t &&
              (wordAddr (calldataWord cd 0) != 0 ||
                checkedBefore upTo (fun x => (x.state.get 0).code.size != 0)) &&
              (calldataWord cd 2 != 0 || bits val 0 8 == 0) && finOrQuiet))]
        | .subscriber =>
          let bySender := subscriptionSelectors.contains sel && checkedBefore upTo sender
          [(clause, bySender || checkedEarlier upTo lockerG),
            (.subscriberQuiet, bySender || checkedBefore upTo lockerG)]
        | .info =>
          let flagOnly := val / 2 ^ 8 == sload Posm.addr (nodeWorldN w) (tokenSlot t Posm.infoBase) / 2 ^ 8
          (clause, (subscriptionSelectors.contains sel && checkedBefore upTo sender && flagOnly) ||
            (val == 0 && checkedBefore upTo lockerG) ||
            (checkedBefore upTo unminted && recordOfHashedKeyB upTo val)) ::
          (if flagOnly || !stops F then [] else [(.recordChange, checkedBefore upTo unminted || after.any fun w' =>
            isStore w' && (Blanc.Lift.SStoreKey w').toNat == tokenSlot t Posm.ownerOfBase &&
              wordAddr (storedWord w') == 0)])
        | .filed => [(clause, checkedBefore upTo fun x => spacingBits x ref t == 0)]
        | _ => []

/-- The clauses of `PosmFrameShape F`, and `PosmDelegatesToSelf`'s conclusion for `F`. -/
def shapeVerdicts (F : Node) : List (Clause × Bool) :=
  let sp := Frame.Run.spine F.run
  let kept := lockKeptB sp
  let calls := sp.zipIdx.flatMap fun (c, i) =>
    match nodeSpawn c with
    | none => []
    | some s =>
      let ctx := s.child.message.context
      let upTo := (sp.take (i + 1)).reverse
      let toManager : List (Clause × Bool) :=
        if ctx.recipient != manager then []
        else if calldataSelector ctx.calldata == selModifyLiquidity then
          let t := (calldataWord ctx.calldata 8).toU256
          [(.liquidityCalls, checkedBefore upTo (lockerPassesB F kept t) ||
            checkedBefore upTo fun x => Lp.owner x t == 0)]
        else if calldataSelector ctx.calldata == selUnlockSent then
          [(.unlockCalls, locker (nodeWorldN c) == senderOf F)]
        else []
      toManager
  -- `PosmDelegatesToSelf`, operand form: one instance per message instruction other than `CALL`
  -- and `STATICCALL`; it holds of a `DELEGATECALL` whose target operand is the frame's address.
  let delegates := sp.filterMap fun x => (messageOp? x).bind fun m =>
    match m with
    | .call | .staticcall => none
    | .delegatecall => some (Clause.delegates, match x.start.state.stack with
        | _ :: target :: _ => target == F.start.context.recipient.toU256
        | _ => false)
    | _ => some (Clause.delegates, false)
  (.lockRestored, !kept || sp.all fun m => !IsFinishNode m || locker (nodeWorldN m) == locker (nodeWorldN F))
    :: calls ++ delegates

/-- `PosmPreApart`, decided: over the distinct preimages, the slots at the offsets are distinct
and none is a plain slot. -/
def preApartB (P : List Bytes) : Bool :=
  let hs := P.eraseDups.flatMap fun x => slotOffsets.map fun i => hashSlot x i
  hs.length == (Std.HashSet.ofList hs).size && hs.all fun h => Posm.plainSlots ≤ h

/-- The frames the rules are about: every frame of the run, the root's and the nested ones, kept
or not, that runs the position manager's code as the position manager, whatever its exit. -/
def posmFrames (ex : TopLevel.Execution) : List Node :=
  (Frame.Run.frames ex.run).filter fun n =>
    RunsAs Posm.addr n.start.context && decide (n.start.context.code = Posm.code)

/-- `PosmRequestSpares`'s conclusion for token `t`, decided: no store of the frame's own steps to
the owner, approval or subscriber word of `t`, and every store to its record word keeps the bits
from bit 8 up. -/
def sparesB (F : Node) (t : U256) : Bool :=
  (Frame.Run.spine F.run).all fun w =>
    !isStore w ||
      let key := (Blanc.Lift.SStoreKey w).toNat
      key != tokenSlot t Posm.ownerOfBase && key != tokenSlot t Posm.approvedBase &&
        key != tokenSlot t Posm.subscriberBase &&
        (key != tokenSlot t Posm.infoBase ||
          storedWord w / 2 ^ 8 == sload Posm.addr (nodeWorldN w) (tokenSlot t Posm.infoBase) / 2 ^ 8)

/-- `PosmAction.Spares`, decided. -/
def sparesActB (act : PosmAction) : Bool := act.code != 0x02 && act.code != 0x03 && act.code != 0x05

/-- The frames entered with the request whose actions are `acts` (`RunsRequest`, with the
harness's deadline). -/
def requestFrames (frames : List Node) (acts : List PosmAction) : List Node :=
  frames.filter fun F => F.start.context.calldata == actionsRequest (.unlocking Additions.deadline) acts ||
    F.start.context.calldata == callbackRequest acts

def verdictsOf (F : Node) (ref : World) (tokens : List Nat) (a : Address) : List (Clause × Bool) :=
  shapeVerdicts F ++ tokens.flatMap fun t =>
    (Clause.preApart, preApartB (ownHashes F ++ watchedPre ref t.toU256 a)) :: storeVerdicts F ref t.toU256 a

def count (c : Clause) (vs : List (Clause × Bool)) : Nat := (vs.filter (·.1 == c)).length

def clauses : List Clause := [.owner, .approved, .operator, .subscriber, .info, .filed,
  .liquidityCalls, .unlockCalls, .lockRestored, .delegates, .preApart, .subscriberQuiet, .minted,
  .recordChange]

def executionTo (w : World) (caller dst : Address) (data : Bytes) : IO TopLevel.Execution :=
  match (frameOf w caller dst 0 data).topLevelExecution? with
  | some ex => pure ex
  | none => throw (IO.userError "no code ran")

def executionOf (w : World) (caller : Address) (data : Bytes) : IO TopLevel.Execution :=
  executionTo w caller Posm.addr data

/-- One call to the position manager from `caller`: read every frame of the position manager in
it against the clauses, for the tokens named and account `a`, with the positions named as the
world before the call names them (after it, for a minting). `expect` is the number of instances
of each clause named; a clause not named must have none, but for the lock, the hash antecedent
and `subscriberQuiet`. `via` sends the call through a contract at that address (whose code
forwards it); `halted` is the number of frames of the position manager that do not stop; `request`
names a request's actions and token, and whether `PosmRequestSpares`'s conclusion is to hold in
both of the request's frames (or fail in one). Returns the world after, as the next transaction finds it. -/
def step (name : String) (w : World) (caller : Address) (data : Bytes) (tokens : List Nat) (a : Address)
    (expect : List (Clause × Nat)) (succeeds : Bool := true) (refAfter : Bool := false)
    (quiet : Bool := true) (via : Option Address := none) (halted : Nat := 0)
    (request : Option (List PosmAction × Nat × Bool) := none) : IO World := do
  let ex ← executionTo w caller (via.getD Posm.addr) data
  let after := nextTx (settledWorld ex)
  let frames := posmFrames ex
  check ((frames.filter fun F => !stops F).length == halted)
    s!"{halted} of the frames do not stop (read by the prefix form)"
  match request with
  | none => pure ()
  | some (acts, t, holds) =>
    let rf := requestFrames frames acts
    check (rf.length == 2) "the request's two frames (modifyLiquidities, unlockCallback) are found"
    check (acts.all sparesActB == holds && (rf.all fun F => sparesB F t.toU256) == holds)
      (if holds then "H-req: the request burns and mints nothing, and stores none of the token's words"
       else "H-req: the request burns, and its frames store the token's words (the exclusion is not idle)")
  let vs := frames.flatMap fun F => verdictsOf F (if refAfter then after else w) tokens a
  let shown := (clauses.filter fun c => count c vs != 0).map fun c => s!"{c.name} {count c vs}"
  IO.println s!"== {name}: {frames.length} frames of the position manager; instances: {", ".intercalate shown}"
  check (succeeded ex.settled == succeeds) s!"the call {if succeeds then "succeeds" else "reverts"}"
  check (vs.all fun (c, ok) => c == .subscriberQuiet || ok)
    "every clause instance holds, the hash antecedent among them"
  check ([Clause.owner, .approved, .operator, .subscriber, .info, .filed, .liquidityCalls, .unlockCalls,
      .delegates, .minted, .recordChange].all fun c => count c vs == ((expect.filter (·.1 == c)).map (·.2)).sum)
    "the instances are the ones expected"
  check (count .lockRestored vs == frames.length && count .preApart vs == frames.length * tokens.length)
    "the lock clause and the hash antecedent are read once for each frame (and token)"
  check (frames.all fun F => lockKeptB (Frame.Run.spine F.run))
    "every frame's calls return the lock as they found it (LockKept, the carry's antecedent)"
  check ((vs.filter (·.1 == .subscriberQuiet)).all (·.2) == quiet)
    (if quiet then "no outside call lies between any check and its store"
     else "a subscriber store follows an outside call made after its check: CheckedBefore fails, CheckedEarlier holds")
  pure after

/-- The control's code: `PUSH20 who; PUSH32 slot; SSTORE; STOP`. -/
def stubCode (slot : Nat) (who : Address) : ByteArray :=
  ⟨(([0x73] ++ (addrWord who).drop 12 ++ [0x7f] ++ wordOf slot ++ [0x55, 0x00] : List UInt8)).toArray⟩

/-- Replace the position manager's code, keeping its storage. -/
def withPosmCode (w : World) (code : ByteArray) : World :=
  match w.state.get Posm.addr with
  | ⟨nonce, balance, storage, _⟩ =>
    ⟨w.state.insert Posm.addr ⟨nonce, balance, storage, code⟩, w.transientStorage, w.storageWrites⟩

/-- A store that then calls and reverts: `PUSH20 who; PUSH32 slot; SSTORE; CALL(gas, who); REVERT`. -/
def stubCallRevertCode (slot : Nat) (who : Address) : ByteArray :=
  ⟨(([0x73] ++ (addrWord who).drop 12 ++ [0x7f] ++ wordOf slot ++ [0x55] ++
    [0x60, 0, 0x60, 0, 0x60, 0, 0x60, 0, 0x60, 0, 0x73] ++ (addrWord who).drop 12 ++
    [0x5a, 0xf1, 0x50, 0x60, 0, 0x60, 0, 0xfd] : List UInt8)).toArray⟩

/-- A contract that forwards its call data to the position manager with `gas` gas:
`CALLDATACOPY(0, 0, CALLDATASIZE); CALL(gas, posm, 0, 0, CALLDATASIZE, 0, 0); STOP`. -/
def forwarderCode (gas : Nat) : ByteArray :=
  ⟨(([0x36, 0x60, 0, 0x60, 0, 0x37, 0x60, 0, 0x60, 0, 0x36, 0x60, 0, 0x60, 0, 0x73] ++
    (addrWord Posm.addr).drop 12 ++ [0x63] ++ (wordOf gas).drop 28 ++ [0xf1, 0x00] : List UInt8)).toArray⟩

/-- The two forwarders, and the gas each gives (found by a search over the gas, so that the
frame halts where the comment of its run says). -/
def fwdPermit : Address := Nat.toAddress 0xf0a4d001
def fwdSubscribe : Address := Nat.toAddress 0xf0a4d002
def gasPermit : Nat := 22300
def gasSubscribe : Nat := 39800

/-- What a minting stores and calls, but for the pool key; what `subscribe` stores. -/
def minted : List (Clause × Nat) :=
  [(.owner, 1), (.info, 1), (.liquidityCalls, 1), (.unlockCalls, 1), (.minted, 1), (.recordChange, 1)]
def subscribed : List (Clause × Nat) := [(.subscriber, 1), (.info, 1)]

def burnParams (t : Nat) : Bytes := wordOf t ++ wordOf 0 ++ wordOf 0 ++ wordOf 128 ++ wordOf 0

#eval show IO Unit from do
  let bob := Integrity.bob
  let operator := Withdrawal.recipientR
  let relay := Withdrawal.relay
  let sub := Countercase.subRevoke
  let w := Additions.withPosm initWorld
  let w := Withdrawal.withAccount w testEOA 0 (10 ^ 24) ByteArray.empty
  let w := Withdrawal.withAccount w Withdrawal.stranger 1 (10 ^ 18) ByteArray.empty
  let w := Withdrawal.withAccount w Withdrawal.subOk 1 0 Withdrawal.subOkCode
  let w := Withdrawal.withAccount w sub 1 0 Countercase.subRevokeCode
  let w := Integrity.withCode w bob Integrity.bobCode
  let w ← Additions.sessionOn w [mgr (callInitialize Additions.keyA Additions.sqrt0)]
  let mint := additionRequest (.unlocking Additions.deadline)
    (.mint Additions.keyA (tickIx (-600)) (tickIx 1200) testEOA) (Withdrawal.askL Withdrawal.big) Additions.paySettling
  let w ← step "mint 1" w sender mint [1] bob ((.filed, 4) :: minted) (refAfter := true)
  let w ← step "mint 2" w sender mint [1, 2] bob minted (refAfter := true)
  let w ← step "mint 3" w sender mint [3] bob minted (refAfter := true)
  let w ← step "setApprovalForAll(operator)" w testEOA (Countercase.operatorData operator) [1] operator [(.operator, 1)]
  let w ← step "approve(relay, 1) by the operator" w operator (Countercase.approveData relay 1) [1] bob [(.approved, 1)]
  let w ← step "subscribe(1)" w testEOA (Withdrawal.subscribeData 1 Withdrawal.subOk) [1] bob subscribed
  let w ← step "safeTransferFrom(owner, Bob, 1); Bob sends it back" w testEOA
    (sel4 "safeTransferFrom(address,address,uint256)" ++ a32 testEOA ++ a32 bob ++ w32 1) [1] bob
    [(.owner, 2), (.approved, 2), (.subscriber, 1), (.info, 1)]
  let w ← step "subscribe(1) again" w testEOA (Withdrawal.subscribeData 1 Withdrawal.subOk) [1] bob subscribed
  let burnActs : List PosmAction := [⟨0x03, burnParams 1⟩, ⟨0x11, Lp.takePairParams 0 token testEOA⟩]
  let w ← step "burn 1" w testEOA (actionsRequest (.unlocking Additions.deadline) burnActs) [1, 2] bob
    [(.owner, 1), (.approved, 1), (.subscriber, 1), (.info, 1), (.liquidityCalls, 1), (.unlockCalls, 1),
      (.recordChange, 1)] (quiet := false) (request := some (burnActs, 1, false))
  let increaseActs : List PosmAction := Additions.paySettling.before ++
    (Addition.increase 2).action (Withdrawal.askL Withdrawal.big) :: Additions.paySettling.after
  let w ← step "increase 2" w testEOA (additionRequest (.unlocking Additions.deadline) (.increase 2)
    (Withdrawal.askL Withdrawal.big) Additions.paySettling) [2] bob [(.liquidityCalls, 1), (.unlockCalls, 1)]
    (request := some (increaseActs, 2, true))
  let domain ← match runCall w Withdrawal.stranger Posm.addr 0 (sel4 "DOMAIN_SEPARATOR()") with
    | .success out .. => pure (Exec.wordAt out 0)
    | _ => throw (IO.userError "DOMAIN_SEPARATOR failed")
  let w ← step "multicall[permit, transferFrom] of 2 by a stranger" w Withdrawal.stranger
    (bundle (Withdrawal.permitData domain Withdrawal.stranger 2 0 Additions.deadline)
      (Withdrawal.transferFromData testEOA Withdrawal.stranger 2)) [2] Withdrawal.stranger
    [(.owner, 1), (.approved, 2), (.delegates, 2)]
  let w ← step "setApprovalForAll(subscriber)" w testEOA (Countercase.operatorData sub) [3] sub [(.operator, 1)]
  let w ← step "subscribe(3, subscriber)" w testEOA (Withdrawal.subscribeData 3 sub) [3] bob subscribed
  let w ← step "approve(relay, 3)" w testEOA (Countercase.approveData relay 3) [3] bob [(.approved, 1)]
  let h3 := Withdrawal.holdingAt w.state 3
  let w ← step "countercase 1: the relay's multicall[unsubscribe, modifyLiquidities] of 3" w relay
    (requestFor h3 (Withdrawal.L / 2) Withdrawal.recipientR noDeadline) [3] sub
    [(.approved, 1), (.subscriber, 1), (.info, 1), (.unlockCalls, 1), (.delegates, 2)] (succeeds := false)
  let w ← step "increase 3 by a stranger" w Withdrawal.stranger (additionRequest
    (.unlocking Additions.deadline) (.increase 3) (Withdrawal.askL Withdrawal.big) Additions.paySettling)
    [3] sub [(.unlockCalls, 1)] (succeeds := false)
  -- The countercase of `LockerIs`
  IO.println "== countercase of LockerIs: receive() entered from the manager's address, the lock clear"
  let exR ← executionOf w manager []
  let framesR := posmFrames exR
  check (framesR.length == 1 && framesR.all fun F => entrySelector F != selCallbackEntry)
    "one frame of the position manager, not entered by unlockCallback"
  let t2 : U256 := (2 : Nat).toU256
  check (Lp.approved w t2 == 0) "position 2 has no approved address"
  check (framesR.all fun F =>
      let sp := Frame.Run.spine F.run
      sp.all fun n => lockerIsOldB F (nodeWorldN n) &&
        lockerPassesWithB lockerIsOldB F (lockKeptB sp) t2 (nodeWorldN n))
    "the old LockerIs holds at every node, and the old LockerPasses for position 2 with it"
  check (framesR.all fun F =>
      let sp := Frame.Run.spine F.run
      sp.all fun n => !lockerIsB F (nodeWorldN n) && !lockerPassesB F (lockKeptB sp) t2 (nodeWorldN n))
    "the revised LockerIs, and so LockerPasses, fails at every node"
  -- A permit that halts after its store
  let w ← step "permit(stranger, 3) through a contract with too little gas: it halts after its store"
    (Withdrawal.withAccount w fwdPermit 1 0 (forwarderCode gasPermit)) Withdrawal.stranger
    (Withdrawal.permitData domain Withdrawal.stranger 3 1 Additions.deadline) [3] Withdrawal.stranger
    [(.approved, 1)] (via := some fwdPermit) (halted := 1)
  -- A frame that makes a call and then halts
  let w ← step "approve(forwarder, 2) by its owner" w Withdrawal.stranger
    (Countercase.approveData fwdSubscribe 2) [2] bob [(.approved, 1)]
  let w ← step "subscribe(2) through a contract with too little gas: it notifies, then halts"
    (Withdrawal.withAccount w fwdSubscribe 1 0 (forwarderCode gasSubscribe)) Withdrawal.stranger
    (Withdrawal.subscribeData 2 Withdrawal.subOk) [2] bob subscribed (via := some fwdSubscribe) (halted := 1)
  -- The control
  IO.println "== control: a frame that stores Bob to position 3's approval word with no check"
  let t : U256 := (3 : Nat).toU256
  let w' := withPosmCode w (stubCode (tokenSlot t Posm.approvedBase) bob)
  let data := Countercase.approveData bob 3
  let byBob ← executionOf w' bob data
  let byOwner ← executionOf w' testEOA data
  let rootOf (ex : TopLevel.Execution) : Node := ⟨ex.running, ex.outcome, ex.run⟩
  check (posmFrames byBob).isEmpty "the frame is not one the rules are about (it does not run the position manager's code)"
  check (storeVerdicts (rootOf byBob) w' t bob == [(.approved, false)])
    "entered by Bob: one store to the approval word, and the approved clause is false on it"
  check (!Integrity.approvedOrOwnerB w' bob t && Integrity.approvedOrOwnerB (settledWorld byBob) bob t)
    "and the store lets Bob in: he may act on 3 after it, and could not before"
  check (storeVerdicts (rootOf byOwner) w' t bob == [(.approved, true)])
    "entered by the owner: the same store satisfies the clause (the sender's check holds where it is made)"
  -- The controls of the permit clause
  IO.println "== controls of the permit clause"
  let oldPermit (F : Node) (t : U256) : Bool :=
    entrySelector F == selPermit && calldataWord F.start.context.calldata 1 == t.toNat
  let t9 : U256 := (9 : Nat).toU256
  let wU := withPosmCode w (stubCode (tokenSlot t9 Posm.approvedBase) bob)
  let unowned ← executionOf wU bob (Withdrawal.permitData domain bob 9 2 Additions.deadline)
  check (Lp.owner wU t9 == 0 && oldPermit (rootOf unowned) t9 &&
      storeVerdicts (rootOf unowned) wU t9 bob == [(.approved, false)])
    "a store under permit's selector to a token with no owner: the old disjunct admits it, the revised clause does not"
  let wC := withPosmCode w (stubCallRevertCode (tokenSlot t Posm.approvedBase) bob)
  let callThenRevert ← executionOf wC bob (Withdrawal.permitData domain bob 3 2 Additions.deadline)
  check (Lp.owner wC t != 0 && !Frame.rawFinished (rootOf callThenRevert).exit &&
      oldPermit (rootOf callThenRevert) t &&
      storeVerdicts (rootOf callThenRevert) wC t bob == [(.approved, false)])
    "a store under permit's selector, then a call, then a revert: the old disjunct admits it, the revised clause does not"
  IO.println "== every frame of the position manager in the runs satisfies the frame rules; the controls bite"

end Blanc.V4.Witness.Interface
