import Blanc.Chain.StaticSubtree
import Blanc.Chain.SiteFacts

/-!
# A running frame's recipient is protected, in a history (statements)

General facts about Jaune's runs (goal `blanc-uniswap-line-v1`, unit G1, episode
mac-uni-gen-g1-20261128), stated for any frame, not for a contract; proved in
`Blanc/Chain/RecipientsFacts.lean`. They extend part B's invariant (a) (`StaticOK`, static frames
only) to every frame.

**The form proved.** At every visit of a history, the frame's recipient (the account whose storage
it acts on) holds code or a nonzero nonce, *or the frame's code is empty* (`RecipientOK`,
`HistoryRecipientsStatement`). At a visit that spawns a child, the code is nonempty
(`spawn_runs_code`), so there the recipient is protected (`HistorySpawnerProtectedStatement`).

*Finding (the form without the code clause is false).* `RecipientProtectedStatement` (every visit's
recipient holds code or a nonzero nonce) fails in any history whose block carries a plain value
transfer to a fresh address: the transaction's root frame runs the recipient's empty code (one visit,
the `STOP` at `pc = 0`), and its recipient has nonce 0 and no code in that visit's world (a value
credit does not change the nonce). The clause excludes exactly the frames that run no instruction.

**Why it holds.** Protection only grows (`Protects`: a nonzero nonce stays nonzero, a protected
account stays protected) across a step (`StepProtectsStatement`), an entry (`EnterProtectsStatement`),
a settlement (`SettleProtectsStatement`) and a whole run (`RunProtectsStatement`):

* a balance write never erases a protected account (EIP-161 erases only empty accounts);
* a storage write and a transient write change no nonce or code;
* a nonce increment (`CREATE`, `CREATE2`, a creation's set-up) never wraps: the creation guard
  refuses a creator at `UInt64.max` (`MessageOps.prepareCreate.step`), and a creation child's
  checkpoint has a nonce below `UInt64.max` at its new address (`0`, or `1` in the state-gas corner
  where the new address is its creator's own and the collision test ran before the increment);
* a code deposit changes only the new address's code, whose nonce is nonzero from the set-up on;
* a restoration returns to a checkpoint, which grows protection from its call site.

Then a child that runs code starts protected (`VisitsRecipientStatement`): a `CALL` or
`STATICCALL` child with code has a protected recipient (`spawn_code`); a `CALLCODE` or
`DELEGATECALL` child runs at its caller's recipient, protected because its caller spawned; a
creation's set-up gives its new address a nonzero nonce. A history's roots start so
(`RootsRecipientStatement`): a top-level call's code is its recipient's own or its delegation
designator's target; a top-level creation enters at an address with no nonce; a system call runs its
recipient's code.

**The undo step.** H7 (`restore_skip`) keeps an undone creation's creator only when it holds code,
because its closure does not see the creation guard. With the guard, the creator's nonce increment
never empties it: `UndoWorldAllStatement` keeps **every** account's storage and balance across any
undone child, with no premise.
-/

namespace Blanc.Chain

open Jaune

/-! ## Statements -/

/-- A frame start whose recipient holds code or a nonzero nonce, or whose code is empty (so that
it runs no instruction). -/
def RecipientOK (r : Frame.Running) : Prop :=
  r.context.code.size = 0 ∨ r.state.world.state.Protected r.context.recipient

/-- **Protection grows** from `w` to `w'`: every account with a nonzero nonce keeps a nonzero
nonce, and every protected account (nonzero nonce or nonempty code) stays protected. -/
def Protects (w w' : World) : Prop :=
  ∀ a, ((w.state.get a).nonce ≠ 0 → (w'.state.get a).nonce ≠ 0) ∧
    (w.state.Protected a → w'.state.Protected a)

/-- **A step grows protection**, to its next state, its exit's state and a spawned child's
checkpoint; a creation child's checkpoint has a nonce below `UInt64.max` at its new address. -/
def StepProtectsStatement : Prop :=
  ∀ (r : Frame.Running) (out : Step), step r = .ok out →
    match out with
    | .next _ s => Protects r.state.world s.world
    | .exit e => Protects r.state.world e.state.world
    | .spawn child _ _ => Protects r.state.world child.checkpoint.world ∧
        (child.message.kind = .create →
          (child.checkpoint.world.state.get child.message.context.recipient).nonce ≠ UInt64.max)

/-- **Entry grows protection**: from a checkpoint whose new address (for a creation) has a nonce
below `UInt64.max`, the entered frame's world grows protection and gives a creation's new address a
nonzero nonce; a child that finishes at entry and succeeds does so on a world that grows
protection. -/
def EnterProtectsStatement : Prop :=
  ∀ f : Frame, (f.message.kind = .create →
      (f.checkpoint.world.state.get f.message.context.recipient).nonce ≠ UInt64.max) →
    (∀ cr, enter f = .run cr → Protects f.checkpoint.world cr.state.world ∧
        (f.message.kind = .create → (cr.state.world.state.get f.message.context.recipient).nonce ≠ 0)) ∧
    (∀ out gas meters w sub trail, enter f = .done (.ok (.success out gas meters w sub trail)) →
        Protects f.checkpoint.world w)

/-- **Settlement grows protection**: a successful settlement's world grows protection from the
exit's world, given (for a creation) a nonzero nonce at the new address there. -/
def SettleProtectsStatement : Prop :=
  ∀ (f : Frame) (e : Frame.Exit) out gas meters w sub trail,
    settle f e = .ok (.success out gas meters w sub trail) →
      (f.message.kind = .create → (e.state.world.state.get f.message.context.recipient).nonce ≠ 0) →
        Protects e.state.world w

/-- **A frame run grows protection**, from its start to any exit. -/
def RunProtectsStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit), Frame.Run r (.exit out) →
    ∀ e, out = .ok e → Protects r.state.world e.state.world

/-- **In a run**, from a start satisfying `RecipientOK`, every visit's frame start does. -/
def VisitsRecipientStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit) (t : Frame.Run r (.exit out)),
    RecipientOK r → ∀ v ∈ Frame.Run.visits t, RecipientOK v.node.start

/-- **At top level**, every root of a kept block starts as `RecipientOK` asks. -/
def RootsRecipientStatement : Prop :=
  ∀ {cfg : ChainConfig} (r : Block.Run cfg) (root : TopLevel.Execution),
    root ∈ r.body.executions → RecipientOK root.running

/-- **In a history**, every visit's frame start satisfies `RecipientOK`. -/
def HistoryRecipientsStatement : Prop :=
  ∀ (hist : History) (j : hist.Place) (v : Frame.Run.Visit),
    (hist.pt j).visit = some v → RecipientOK v.node.start

/-- **A spawning frame's recipient is protected, in a history**: at a visit whose step spawns a
child, the frame's recipient holds code or a nonzero nonce in the point's world. -/
def HistorySpawnerProtectedStatement : Prop :=
  ∀ (hist : History) (j : hist.Place) (v : Frame.Run.Visit) (sp : Spawn),
    (hist.pt j).visit = some v → spawnOf v = some sp →
      (hist.world j).state.Protected v.node.start.context.recipient

/-- **The form without the code clause** (as the brief first stated it): every visit's recipient
holds code or a nonzero nonce. **False** (see the module note: a value transfer to a fresh
address); stated for the record, not proved. -/
def RecipientProtectedStatement : Prop :=
  ∀ (hist : History) (j : hist.Place) (v : Frame.Run.Visit),
    (hist.pt j).visit = some v → (hist.world j).state.Protected v.node.start.context.recipient

/-- **H7 for every account** (`restore_skip` without its code premise). At a node whose step is a
call whose child ran code and whose settlement does not commit, the resumed state has the call
site's transient storage and every account's storage and balance as at the site. -/
def UndoWorldAllStatement : Prop :=
  ∀ (n : Frame.Run.Node) (f : Frame) (cr : Frame.Running) (raw : Except Fault Frame.Exit) (pc : Nat)
    (st : Frame.State), n.head = .callRan f cr raw pc st → Frame.settlementCommits f raw = false →
      st.world.transientStorage = n.start.state.world.transientStorage ∧
        ∀ x, (st.world.state.get x).storage = (n.start.state.world.state.get x).storage ∧
          (st.world.state.get x).balance = (n.start.state.world.state.get x).balance

end Blanc.Chain
