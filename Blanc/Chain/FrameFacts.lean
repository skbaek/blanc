import Jaune.FrameRun.CallsHistory
import Jaune.SufficiencyWalk
import Jaune.MessageCall.AccountWriteFacts
import Jaune.MessageCall.ResumeFacts
import Jaune.MessageCall.SpawnFacts

/-!
# Facts about how Jaune runs frames: locality, static calls, creation, delegation

General facts about Jaune's frame steps (`Jaune.step`), frame entry (`Jaune.enter`), return
(`Jaune.settle`, `Jaune.resume`), whole frame runs (`Jaune.Frame.Run`) and top-level
preparation (`Jaune.TopLevel.prepare`, the EIP-7702 authorisation loop), about any account `a`.
They are written as Jaune's own facts would be: nothing here names a contract. They live in
Blanc's shared layer for now (goal `blanc-uniswap-line-v1`, unit hist-a); whether they move into
Jaune is a separate question.

Each fact is first stated as a proposition (`…Statement`), then proved
(`theorem … : …Statement`).

* **J1** (locality). A step of a frame whose recipient (the account whose storage it acts on) is
  not `a` leaves `a`'s persistent storage, transient storage, code and nonce unchanged, provided
  `a` is *protected* (`Jaune.State.Protected`: a nonzero nonce or nonempty code). This covers
  every opcode, the child's checkpoint and entry at a spawn, and a child that finishes at entry.
  At a return boundary the same holds unless the child is a creation at `a`.

  *Finding (J1 as designed is false without the protection premise).* Jaune's balance writers
  erase an account that becomes empty (`State.setBalance` uses `EmptyRule.erase`; EIP-161), and
  the erased account's storage goes with it. Counterexample: an account `a` with nonce 0, no
  code, balance 0 and storage `{1 ↦ 1}` (a state Jaune admits, e.g. a genesis allocation); a
  frame at `b ≠ a` runs `SELFDESTRUCT` with beneficiary `a` and balance 0 under a Paris-or-later
  fork. `creditBeneficiary` is `addBalance a 0`, which writes the empty account and erases it,
  so `a`'s storage becomes empty. With `Protected a` no balance write erases `a`. An account with
  code (every contract the corpus proves about) is protected, and J1 keeps it protected.

* **J2** (static calls). A static frame run changes no account and no transient storage: every
  account (balance included) and the whole transient storage are the same at its exit as at its
  entry, provided its recipient is protected or its code is empty.

  *Finding (J2 as designed is false for arbitrary runs).* `CALLCODE` moves value from the frame's
  recipient to itself and is allowed in a static context (as in the EVM). If the recipient is
  unprotected and the value equals its balance, the debit erases it and the credit recreates it
  with empty storage. A static frame entered at an unprotected account `X` (nonce 0, no code,
  balance 5, storage `{1 ↦ 1}`) whose code runs `CALLCODE` with value 5 ends with `X`'s storage
  empty. Such a frame is not reachable as a call to `X` (it would run `X`'s empty code), so the
  premise excludes only unreachable starts; every child of a protected or code-free static frame
  satisfies it again.

* **J11** (creation never enters at an account with code or nonce). The checkpoint of a creation
  child, and a prepared top-level creation, have empty code and nonce 0 at the new address.

* **J10** (EIP-7702 never re-codes a contract). An authorisation leaves every account whose code
  is nonempty and not a delegation designator unchanged in storage, code and nonce.
-/

namespace Blanc.Chain

open Jaune

/-! ## Statements -/

/-- Account `a` has the same persistent storage, transient storage, code and nonce in `w'` as in
`w` (its balance may differ). -/
structure AccountKept (a : Address) (w w' : World) : Prop where
  storage : (w'.state.get a).storage = (w.state.get a).storage
  transient : w'.transientStorage.getD a .empty = w.transientStorage.getD a .empty
  code : (w'.state.get a).code = (w.state.get a).code
  nonce : (w'.state.get a).nonce = (w.state.get a).nonce

/-- What the first transition of a node leaves of `a`, against the node's start world: the next
state of a plain step, the resumed caller of a child that finished at entry, the entered child of
a child that ran code, and the state of an exit. -/
def HeadKeeps (a : Address) (n : Frame.Run.Node) : Prop :=
  match n.head with
  | .halt out => ∀ e, out = .ok e → AccountKept a n.start.state.world e.state.world
  | .next _ s => AccountKept a n.start.state.world s.world
  | .callDone _ _ _ s => AccountKept a n.start.state.world s.world
  | .callRan _ cr _ _ _ => AccountKept a n.start.state.world cr.state.world
  | .callDoneEnd _ _ out => ∀ e, out = .ok e → AccountKept a n.start.state.world e.state.world
  | .callRanEnd _ cr _ _ => AccountKept a n.start.state.world cr.state.world

/-- **J1, one step.** A step of a frame whose recipient is not `a` keeps `a` (protected) on every
outcome: the next state, an exit's state, and a spawned child's checkpoint. -/
def StepKeepsStatement : Prop :=
  ∀ (a : Address) (r : Frame.Running) (out : Step),
    r.context.recipient ≠ a → r.state.world.state.Protected a → step r = .ok out →
      match out with
      | .next _ s => AccountKept a r.state.world s.world
      | .exit e => AccountKept a r.state.world e.state.world
      | .spawn child _ _ => AccountKept a r.state.world child.checkpoint.world

/-- **J1, entry.** Entering a child keeps a protected `a` from the checkpoint to the entered
frame (a value transfer only moves balances), unless the child is a creation at `a`; and a child
that finishes at entry (a precompile) succeeds on a world that keeps `a`. -/
def EnterKeepsStatement : Prop :=
  ∀ (a : Address) (f : Frame),
    f.checkpoint.world.state.Protected a →
      (f.message.kind = .call ∨ f.message.context.recipient ≠ a) →
        (∀ cr, enter f = .run cr → AccountKept a f.checkpoint.world cr.state.world) ∧
        (∀ out gas meters w sub trail, enter f = .done (.ok (.success out gas meters w sub trail)) →
          AccountKept a f.checkpoint.world w)

/-- **J1, the node form** (what a history's consecutive events need). The first transition of a
node whose frame's recipient is not `a` keeps a protected `a`. -/
def HeadKeepsStatement : Prop :=
  ∀ (a : Address) (n : Frame.Run.Node),
    n.start.context.recipient ≠ a → n.start.state.world.state.Protected a → HeadKeeps a n

/-- **J1, return boundary.** At a return boundary of a child that ran code (`callRan`): if the
child's settlement commits, the resumed caller's world keeps `a` against the child's exit world
unless the child is a creation at `a` (whose code deposit sets `a`'s code); if it does not commit,
the resumed caller's world is the child's checkpoint world (the call site's after preparation). -/
def ReturnKeepsStatement : Prop :=
  ∀ (a : Address) (n : Frame.Run.Node) (f : Frame) (cr : Frame.Running) (raw : Except Fault Frame.Exit)
    (pc : Nat) (s : Frame.State),
    n.head = .callRan f cr raw pc s →
      (∀ e, raw = .ok e → Frame.settlementCommits f raw = true →
        (f.message.kind = .call ∨ f.message.context.recipient ≠ a) →
          AccountKept a e.state.world s.world) ∧
      (Frame.settlementCommits f raw = false → s.world = f.checkpoint.world)

/-- A frame start a static run's world facts can rely on: static, and its recipient protected
(or its code empty, so that it runs no instruction). -/
def StaticStart (r : Frame.Running) : Prop :=
  r.context.isStatic = true ∧
    (r.context.code.size = 0 ∨ r.state.world.state.Protected r.context.recipient)

/-- **J2.** A static frame run ends (in any exit) with every account and the whole transient
storage as it was entered. -/
def StaticRunStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit), Frame.Run r (.exit out) → StaticStart r →
    ∀ e, out = .ok e →
      (∀ b, e.state.world.state.get b = r.state.world.state.get b) ∧
        e.state.world.transientStorage = r.state.world.transientStorage

/-- **J2, at the call site.** A call child that moves no value is entered on the call site's
world itself. With J2 and `ReturnKeeps`, a successful static call returns its caller to the
site's world on every account's storage and transient storage. -/
def CallEntryWorldStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat) (cr : Frame.Running),
    step r = .ok (.spawn child p pc) → child.message.kind = .call →
      (child.message.transfersValue = false ∨ child.message.context.value = 0) →
        enter child = .run cr → cr.state.world = r.state.world

/-- **J11, in a frame.** A creation child's checkpoint holds no code and nonce 0 at the new
address (the collision check). So no creation enters at a protected account. -/
def CreateFreshStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    step r = .ok (.spawn child p pc) → child.message.kind = .create →
      (child.checkpoint.world.state.get child.message.context.recipient).code.size = 0 ∧
        (child.checkpoint.world.state.get child.message.context.recipient).nonce = 0

/-- **J11, at top level.** A prepared top-level creation has neither code nor nonce at its
address. -/
def TopCreateFreshStatement : Prop :=
  ∀ (input : TopLevel.Input) (m : Message) (cp : Frame.State) (refund : Nat),
    TopLevel.prepare input = .ok (.frame m cp refund) → m.kind = .create →
      accountHasCodeOrNonce cp.world.state m.context.recipient = false

/-- An account holds contract code: nonempty, and not an EIP-7702 delegation designator. -/
def HoldsContractCode (w : World) (a : Address) : Prop :=
  (w.state.get a).code.size ≠ 0 ∧ ¬ isValidDelegation (w.state.get a).code

/-- **J10.** The EIP-7702 authorisation loop (forks without state gas) keeps every account that
holds contract code. -/
def AuthorizationsKeepStatement : Prop :=
  ∀ (a : Address) (auths : List Authorization) (input input' : TopLevel.Input) (refund refund' : U256),
    HoldsContractCode input.checkpoint.world a →
      TopLevel.authorizationLoop auths input refund = .ok (input', refund') →
        AccountKept a input.checkpoint.world input'.checkpoint.world

end Blanc.Chain
