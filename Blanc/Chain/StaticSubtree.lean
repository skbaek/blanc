import Blanc.Chain.StaticCallFacts
import Blanc.Chain.RunFacts
import Blanc.Chain.SpineBridgeFacts

/-!
# A static subtree keeps every account's storage, in a history

General facts about Jaune's runs (goal `blanc-uniswap-line-v1`, episode mac-uni-owed-b-20261128),
stated for any frame, not for a contract. They give J2's strong form for histories: a static call
that succeeds keeps the storage of **every** account, protected or not.

Why the premise matters. Jaune's balance writers erase an account that becomes empty (EIP-161),
storage included. Inside a static subtree no instruction writes the world (`closed_of_static`); the
only world write left is a child's value transfer at entry (`Message.transfer`). That transfer is
nontrivial only for a `CALLCODE` with value, which moves value from the frame's recipient to
itself (`static_value_self`): a static `CALL` must carry no value, a `STATICCALL` carries none and
a `DELEGATECALL` transfers nothing. A self-transfer at a *protected* account (nonzero nonce or
code) keeps its storage; at an unprotected one whose whole balance moves, it erases it (part A's
finding 2). So the strong form holds whenever every static frame that runs an instruction has a
protected recipient (`StaticOK`), and that holds in every history:

* **(a) the history invariant** (`history_static_ok`): every visit of a history whose frame is
  static has a protected recipient or empty code. A history's roots are not static
  (`roots_dynamic`: transactions and system calls build non-static messages, and preparation keeps
  the flag), and the property passes from a frame to each child it spawns
  (`visits_static_ok`): a `CALL` or `STATICCALL` child runs its recipient's code (or, under
  EIP-7702, the code its recipient's delegation designator names), so nonempty code means a
  protected recipient (`spawn_code`); a `CALLCODE` or `DELEGATECALL` child runs at its caller's
  recipient, with its caller's static flag; and a static frame keeps every protected account
  (J2's proved form, `static_run_keeps`).
* **(b) the static-subtree walk** (`static_value_self`): a static child whose entry moves value is
  spawned by a static frame and moves it from that frame's recipient to itself.
* **the strong form** (`static_run_storage`, `static_child_storage`, `history_static_storage`):
  from (a), (b) and J2's proved form.
-/

namespace Blanc.Chain

open Jaune

/-! ## Statements -/

/-- Every account keeps its storage, every protected account its code and nonce, and the transient
storage is the same (balances may differ). -/
def StorageKept (w w' : World) : Prop :=
  ProtectedKept w w' ∧ ∀ a, (w'.state.get a).storage = (w.state.get a).storage

/-- A frame start that, when static, has a protected recipient or empty code (`StaticStart`). -/
def StaticOK (r : Frame.Running) : Prop :=
  r.context.isStatic = true → StaticStart r

/-- **A spawning step runs code**: a step that spawns decoded a message instruction, so the frame's
code is nonempty. -/
def SpawnRunsCodeStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    step r = .ok (.spawn child p pc) → r.context.code.size ≠ 0

/-- **(b) The only value move into a static child is a self-transfer.** A static child whose
message moves value (`transfersValue` and a nonzero value) was spawned by a static frame, and its
caller and recipient are both that frame's recipient (a `CALLCODE`). -/
def StaticValueSelfStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    step r = .ok (.spawn child p pc) → child.message.context.isStatic = true →
      child.message.transfersValue = true → child.message.context.value ≠ 0 →
        r.context.isStatic = true ∧ child.message.context.caller = r.context.recipient ∧
          child.message.context.recipient = r.context.recipient

/-- **A call child with code runs at a protected recipient or at its caller's.** A call child
whose code is nonempty has a recipient protected in its checkpoint world (a `CALL` or
`STATICCALL`: the code is the recipient's own, or its delegation designator's target, and a
designator is nonempty), or runs at its caller's recipient with its caller's static flag (a
`CALLCODE` or `DELEGATECALL`). -/
def SpawnCodeStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    step r = .ok (.spawn child p pc) → child.message.kind = .call →
      child.message.context.code.size ≠ 0 →
        child.checkpoint.world.state.Protected child.message.context.recipient ∨
          (child.message.context.recipient = r.context.recipient ∧
            child.message.context.isStatic = r.context.isStatic)

/-- **J2, the strong form, for a frame run.** A static frame run from a start whose recipient is
protected or whose code is empty (`StaticStart`) ends, in any exit, with every account's storage as
it was entered (and every protected account's code and nonce, and the transient storage). -/
def StaticRunStorageStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit), Frame.Run r (.exit out) → StaticStart r →
    ∀ e, out = .ok e → StorageKept r.state.world e.state.world

/-- **J2, the strong form, at a call site.** A static child spawned by a frame satisfying
`StaticOK`, that finished at entry or ran code and settled, and that succeeds with world `w'`,
keeps from its entered world every account's storage. -/
def StaticChildStorageStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    step r = .ok (.spawn child p pc) → StaticOK r → child.message.context.isStatic = true →
    ∀ (res : Except Fault Frame.Result),
      (enter child = .done res ∨
        ∃ (cr : Frame.Running) (raw : Except Fault Frame.Exit), Nonempty (Frame.Run cr (.exit raw)) ∧
          enter child = .run cr ∧ res = raw >>= settle child) →
      ∀ out gas sg w' sub trail, res = .ok (.success out gas sg w' sub trail) →
        StorageKept child.enteredWorld w'

/-- **(a) in a run.** In a run whose start satisfies `StaticOK`, every visit's frame start does. -/
def VisitsStaticOKStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit) (t : Frame.Run r (.exit out)),
    StaticOK r → ∀ v ∈ Frame.Run.visits t, StaticOK v.node.start

/-- **(a) at top level.** No root of a kept block is static. -/
def RootsDynamicStatement : Prop :=
  ∀ (kb : KeptBlock) (root : Root), root ∈ kb.run.roots → root.running.context.isStatic = false

/-- **(a) in a history.** Every visit of a history satisfies `StaticOK`: when its frame is static,
its recipient is protected or its code is empty. -/
def HistoryStaticOKStatement : Prop :=
  ∀ (hist : History) (j : hist.Place) (v : Frame.Run.Visit),
    (hist.pt j).visit = some v → StaticOK v.node.start

/-- **J2, the strong form, in a history.** A static child spawned at a visit of a history that
succeeds with world `w'` keeps from its entered world every account's storage. -/
def HistoryStaticStorageStatement : Prop :=
  ∀ (hist : History) (j : hist.Place) (v : Frame.Run.Visit) (sp : Spawn),
    (hist.pt j).visit = some v → spawnOf v = some sp → sp.child.message.context.isStatic = true →
      ∀ out gas sg w' sub trail, sp.result = .ok (.success out gas sg w' sub trail) →
        StorageKept sp.child.enteredWorld w'

end Blanc.Chain
