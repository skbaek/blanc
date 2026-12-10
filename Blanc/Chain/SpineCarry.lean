import Blanc.Chain.HistoryFrames
import Blanc.Chain.RecipientsFacts
import Blanc.Chain.TransientKept
import Blanc.Chain.Rollback
import Blanc.Chain.DoneCallFacts
import Blanc.Chain.MessageTransient

/-!
# Carrying a world invariant along a frame's spine, with jumped calls

Goal `blanc-uniswap-line-v1`, C2 unit U1. Contract-neutral.

`FrameCarry` (`HistoryFrames`) carries an invariant one instruction at a time and cannot see the
frame an instruction belongs to, nor skip a call. `SpineCarry` is the strong-induction form, over
`Frame.Run.Node.lt`, for an invariant `Inv` on worlds:

* every rule receives the frame node `F`, the index `i` of the spine node it is about, and `Inv`
  at every spine node up to `i` (`SpineUpTo`);
* a call whose child ran code and whose settlement commits is crossed either by the induction
  hypothesis (the child is a frame the rules govern, `descend`), or, for a call the caller marks
  `Jumped`, by a hypothesis stated on the call's `Item` (`jumped`);
* a call whose settlement does not commit is crossed by `rollback`; `RanAt.rollback_words` gives
  the resumed world's storage and transient storage as at the call site, which discharges it for
  an invariant that reads only words (`RanAt.rollback_of_words`).

`SpineCarry.frame` concludes `Inv` at every spine node, at a finished exit, and a `Seen`
observation for every item of `everywhere (did F.run)`. `SpineCarry.root` lifts it to a recorded
root, with the failed root's settled world at its checkpoint.

Intended instantiation (the Uniswap v4 integrity carry, C2):

* `Inv w := KeptAt hist read t w ∧ G w`;
* `Frm F := (∀ x ∈ everywhere (did F.run), x ∈ everywhere (blockDid blk)) ∧ ¬ (F runs Posm for a
  member)`; `descend` from `RanAt.listed_child` and the negated `Jumped`;
* `Jumped made := Lp.RunsPosm made.message.context ∧ Lp.ApprovedOrOwner read (sentBy made) t`;
  `jumped` from `KeptBy` parts 1 to 3, the item listed through `Frm F`;
* `next`/`halt` refute `PosmFrameStores` (the Posm per-step rule); `enter` and `returned` keep
  the Posm words (`callRan_entry_words`, `settle_world`); `rollback` by `RanAt.rollback_of_words`;
* `Seen (.call made _ _) := NobodyNew … made.start`, from `Inv` at `made.start` (`callSeen`).
-/

namespace Blanc.Chain.CallView

open Jaune Blanc.Chain

/-! ## The spine nodes a rule is about -/

/-- A plain step at index `i` of the spine of frame `F`. -/
structure NextAt (F : Frame.Run.Node) (i : Nat) where
  r : Frame.Running
  pc : Nat
  state : Frame.State
  out : Except Fault Frame.Exit
  stepped : step r = .ok (.next pc state)
  rest : Frame.Run ⟨pc, r.context, state⟩ (.exit out)
  onSpine : (Frame.Run.spine F.run)[i]? = some ⟨r, out, .next stepped rest⟩

/-- An instruction that ends frame `F`, at index `i` of its spine. -/
structure HaltAt (F : Frame.Run.Node) (i : Nat) where
  r : Frame.Running
  out : Except Fault Frame.Exit
  stepped : step r = out.map Step.exit
  onSpine : (Frame.Run.spine F.run)[i]? = some ⟨r, out, .halt stepped⟩

/-- A call that finished at entry (no code ran), at index `i` of the spine of `F`. -/
structure DoneAt (F : Frame.Run.Node) (i : Nat) where
  r : Frame.Running
  f : Frame
  pending : Pending
  pc : Nat
  result : Except Fault Frame.Result
  state : Frame.State
  out : Except Fault Frame.Exit
  stepped : step r = .ok (.spawn f pending pc)
  entered : enter f = .done result
  returned : resumeCaller r.context.block.rules f pending result = .ok state
  rest : Frame.Run ⟨pc, r.context, state⟩ (.exit out)
  onSpine : (Frame.Run.spine F.run)[i]? = some ⟨r, out, .callDone stepped entered returned rest⟩

/-- A call whose child ran code and whose caller resumed, at index `i` of the spine of `F`. -/
structure RanAt (F : Frame.Run.Node) (i : Nat) where
  r : Frame.Running
  f : Frame
  pending : Pending
  pc : Nat
  cr : Frame.Running
  raw : Except Fault Frame.Exit
  state : Frame.State
  out : Except Fault Frame.Exit
  stepped : step r = .ok (.spawn f pending pc)
  entered : enter f = .run cr
  child : Frame.Run cr (.exit raw)
  returned : resumeCaller r.context.block.rules f pending (raw >>= settle f) = .ok state
  rest : Frame.Run ⟨pc, r.context, state⟩ (.exit out)
  onSpine : (Frame.Run.spine F.run)[i]? = some ⟨r, out, .callRan stepped entered child returned rest⟩

/-- The call item of a call that finished at entry, as `did` lists it. -/
def DoneAt.item {F : Frame.Run.Node} {i : Nat} (c : DoneAt F i) : Item :=
  .call ⟨some c.r.context, c.f.message, false, c.f.enteredWorld, c.result⟩ [] c.state.world

/-- The call, as `did` records it. -/
def RanAt.made {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) : Call :=
  ⟨some c.r.context, c.f.message, true, c.cr.state.world, c.raw >>= settle c.f⟩

/-- The call item, as `did` lists it: what the child did is listed only if it is kept. -/
def RanAt.item {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) : Item :=
  .call c.made (if succeeded c.made.result then did c.child else []) c.state.world

/-- The child's frame. -/
def RanAt.childNode {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) : Frame.Run.Node :=
  ⟨c.cr, c.raw, c.child⟩

/-- The spine node of the call. -/
def RanAt.node {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) : Frame.Run.Node :=
  ⟨c.r, c.out, .callRan c.stepped c.entered c.child c.returned c.rest⟩

/-- `Inv` holds at every node of the spine of `F` up to index `i`. -/
def SpineUpTo (Inv : World → Prop) (F : Frame.Run.Node) (i : Nat) : Prop :=
  ∀ j ≤ i, ∀ n, (Frame.Run.spine F.run)[j]? = some n → Inv n.start.state.world

/-! ## Facts about a call on the spine -/

/-- A call kept in `did` is one whose settlement commits. -/
theorem succeeded_bind_settle (f : Frame) (raw : Except Fault Frame.Exit) :
    succeeded (raw >>= settle f) = Frame.settlementCommits f raw := by
  unfold Frame.settlementCommits
  rcases raw >>= settle f with _ | ⟨⟩ <;> rfl

theorem RanAt.node_mem {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) :
    c.node ∈ Frame.Run.spine F.run :=
  List.mem_of_getElem? c.onSpine

/-- The child's frame is below the frame on whose spine the call is. -/
theorem RanAt.lt {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) :
    Frame.Run.Node.lt c.childNode F := by
  have sub : Frame.Run.Node.Sub c.childNode c.node := List.mem_cons_self
  by_cases same : c.node = F
  · exact .single (Eq.mp (congrArg (Frame.Run.Node.Sub c.childNode) same) sub)
  · exact Relation.TransGen.trans (.single sub)
      (((Frame.Run.Node.prefix_iff_mem_spine F c.node).mpr c.node_mem).lt same)

/-- The call item belongs to the view of the frame on whose spine the call is. -/
theorem RanAt.item_mem {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) :
    c.item ∈ everywhere (did F.run) := by
  apply everywhere_of_spine F.run c.node_mem
  change c.item ∈ everywhere (did (Frame.Run.callRan c.stepped c.entered c.child c.returned c.rest))
  rw [did]
  simp only [everywhere]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- What a kept child did belongs to the view of the frame on whose spine the call is. -/
theorem RanAt.child_mem {F : Frame.Run.Node} {i : Nat} (c : RanAt F i)
    (kept : succeeded c.made.result = true) :
    ∀ x ∈ everywhere (did c.child), x ∈ everywhere (did F.run) :=
  fun x seen => everywhere_of_spine F.run c.node_mem x
    (everywhere_of_keptChild c.stepped c.entered c.child c.returned c.rest kept x seen)

/-- A frame's items listed in `L` stay listed for the frame of a kept call on its spine: the
membership half of a `descend` rule. -/
theorem RanAt.listed_child {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) {L : List Item}
    (listed : ∀ x ∈ everywhere (did F.run), x ∈ L) (kept : succeeded c.made.result = true) :
    ∀ x ∈ everywhere (did c.childNode.run), x ∈ L :=
  fun x seen => listed x (c.child_mem kept x seen)

/-- **Rollback.** After a call whose settlement does not commit, the caller resumes with the
transient storage, and every account's storage and balance, as at the call site. -/
theorem RanAt.rollback_words {F : Frame.Run.Node} {i : Nat} (c : RanAt F i)
    (failed : succeeded c.made.result = false) :
    c.state.world.transientStorage = c.r.state.world.transientStorage ∧
      ∀ x, (c.state.world.state.get x).storage = (c.r.state.world.state.get x).storage ∧
        (c.state.world.state.get x).balance = (c.r.state.world.state.get x).balance := by
  have commits : Frame.settlementCommits c.f c.raw = false := by
    rw [← succeeded_bind_settle]
    exact failed
  exact undo_world_all c.node c.f c.cr c.raw c.pc c.state rfl commits

/-- An invariant that reads only transient storage and account storage. -/
def ReadsWords (Inv : World → Prop) : Prop :=
  ∀ w w', w'.transientStorage = w.transientStorage →
    (∀ x, (w'.state.get x).storage = (w.state.get x).storage) → Inv w → Inv w'

/-- The `rollback` rule for an invariant that reads only words. -/
theorem RanAt.rollback_of_words {Inv : World → Prop} (reads : ReadsWords Inv)
    {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) (failed : succeeded c.made.result = false)
    (before : Inv c.r.state.world) : Inv c.state.world := by
  obtain ⟨transient, accounts⟩ := c.rollback_words failed
  exact reads _ _ transient (fun x => (accounts x).1) before

/-- A finished frame ends at a halt on its spine. -/
theorem halt_of_finished {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (finished : Frame.rawFinished out = true) :
    ∃ (i : Nat) (r' : Frame.Running) (stepped : step r' = out.map Step.exit),
      (Frame.Run.spine t)[i]? = some (Frame.Run.Node.mk r' out (.halt stepped)) := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit) (exited : e = .exit out),
      Frame.rawFinished out = true →
      ∃ (i : Nat) (r' : Frame.Running) (stepped : step r' = out.map Step.exit),
        (Frame.Run.spine (exited ▸ t))[i]? = some (Frame.Run.Node.mk r' out (.halt stepped))
    from aux t out rfl finished
  intro r e t
  induction t with
  | stop => intro out exited; cases exited
  | halt stepped =>
    intro out exited _
    cases exited
    exact ⟨0, _, stepped, by rw [Frame.Run.spine]; rfl⟩
  | next _ _ ih | callDone _ _ _ _ ih | callRan _ _ _ _ _ _ ih =>
    intro out exited finished
    subst exited
    obtain ⟨i, r', stepped, at_⟩ := ih out rfl finished
    exact ⟨i + 1, r', stepped, by rw [Frame.Run.spine, List.getElem?_cons_succ]; exact at_⟩
  | callDoneEnd _ _ returned | callRanEnd _ _ _ returned =>
    intro out exited finished
    cases exited
    rw [resumeCaller_error_rawFinished returned] at finished
    cases finished

/-- **Rollback, node form** (generalizes the manager's `callRan_uncommitted_unlocked`): the node
after a call whose settlement does not commit starts with the call site's transient storage and
every account's storage and balance. -/
theorem parentNext_rollback_words {n m : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (head : n.head = .callRan f cr raw pc s) (next : n.parentNext = some m)
    (failed : Frame.settlementCommits f raw = false) :
    m.start.state.world.transientStorage = n.start.state.world.transientStorage ∧
      ∀ x, (m.start.state.world.state.get x).storage = (n.start.state.world.state.get x).storage ∧
        (m.start.state.world.state.get x).balance = (n.start.state.world.state.get x).balance := by
  rcases parentNext_head next with ⟨_, _, head', _⟩ | ⟨_, _, _, _, head', _⟩ |
      ⟨f', cr', raw', pc', s', head', state⟩
  · rw [head] at head'; cases head'
  · rw [head] at head'; cases head'
  · rw [head] at head'
    cases head'
    rw [state]
    exact undo_world_all n f cr raw pc s head failed

/-- **A call that finished at entry** (generalizes the manager's `callDone_settled_unlocked`):
the caller resumes with the call site's whole transient storage, and with every account
protected at the call site kept (storage, transient storage, code, nonce). -/
theorem DoneAt.kept {F : Frame.Run.Node} {i : Nat} (c : DoneAt F i) :
    c.state.world.transientStorage = c.r.state.world.transientStorage ∧
      ∀ a, c.r.state.world.state.Protected a → AccountKept a c.r.state.world c.state.world := by
  let n : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have next : n.parentNext = some ⟨_, _, c.rest⟩ := rfl
  exact ⟨parentNext_callDone_transient (n := n) rfl next,
    fun a prot => parentNext_done_keeps (n := n) rfl next prot⟩

/-! ## The rules and the carry -/

/-- **The rules that carry `Inv` along every frame `Frm` admits.** Each rule about a spine node
receives the frame `F`, the node's index `i`, and `Inv` at the spine nodes up to `i`. A kept call
the caller marks `Jumped` is crossed by `jumped`, stated on its call item; any other kept call by
the induction hypothesis, its child frame admitted by `descend`, which may use `Inv` up to the
call and where the child starts (a check the caller made before the call); a call that does not
commit by `rollback`. -/
structure SpineCarry (Frm : Frame.Run.Node → Prop) (Jumped : Call → Prop) (Inv : World → Prop)
    (Seen : Item → Prop) : Prop where
  instruction : ∀ {F : Frame.Run.Node} {i : Nat} {n : Frame.Run.Node}, Frm F →
    (Frame.Run.spine F.run)[i]? = some n → SpineUpTo Inv F i → Seen (.step n.start)
  next : ∀ {F : Frame.Run.Node} {i : Nat} (c : NextAt F i), Frm F → SpineUpTo Inv F i →
    Inv c.state.world
  halt : ∀ {F : Frame.Run.Node} {i : Nat} (c : HaltAt F i), Frm F → SpineUpTo Inv F i →
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → Inv e.state.world
  callDone : ∀ {F : Frame.Run.Node} {i : Nat} (c : DoneAt F i), Frm F → SpineUpTo Inv F i →
    Inv c.state.world ∧ Seen c.item
  enter : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), Frm F → SpineUpTo Inv F i →
    Inv c.cr.state.world
  rollback : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), Frm F → SpineUpTo Inv F i →
    succeeded c.made.result = false → Inv c.state.world
  jumped : ∀ {F : Frame.Run.Node} {made : Call} {inside : List Item} {after : World}, Frm F →
    Item.call made inside after ∈ everywhere (did F.run) → Jumped made →
    succeeded made.result = true → Inv made.start → Inv after ∧ ∀ x ∈ everywhere inside, Seen x
  descend : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), Frm F → SpineUpTo Inv F i →
    Inv c.cr.state.world → succeeded c.made.result = true → ¬ Jumped c.made → Frm c.childNode
  returned : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), Frm F → SpineUpTo Inv F i →
    succeeded c.made.result = true → ¬ Jumped c.made →
    (∀ e, c.raw = .ok e → Inv e.state.world) → Inv c.state.world
  callSeen : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), Frm F → SpineUpTo Inv F i →
    Inv c.cr.state.world → Inv c.state.world → Seen c.item

/-- What one spine node gives, once `Inv` holds up to it. -/
private def NodeGives (Inv : World → Prop) (Seen : Item → Prop) (n : Frame.Run.Node) : Prop :=
  (∀ m, n.parentNext = some m → Inv m.start.state.world) ∧ (∀ x ∈ nodeItems n, Seen x)

/-- **The carry.** In a frame the rules admit, entered where `Inv` holds: `Inv` holds at every
node of its spine and at its finished exit, and every item of what it did (nested calls
included) is `Seen`. -/
theorem SpineCarry.frame {Frm : Frame.Run.Node → Prop} {Jumped : Call → Prop}
    {Inv : World → Prop} {Seen : Item → Prop} (rules : SpineCarry Frm Jumped Inv Seen) :
    ∀ F : Frame.Run.Node, Frm F → Inv F.start.state.world →
      (∀ n ∈ Frame.Run.spine F.run, Inv n.start.state.world) ∧
        (∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true → Inv e.state.world) ∧
        ∀ x ∈ everywhere (did F.run), Seen x := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
  intro frm start
  have gives : ∀ i n, (Frame.Run.spine F.run)[i]? = some n → SpineUpTo Inv F i →
      NodeGives Inv Seen n := by
    intro i n at_ upTo
    have seenStep := rules.instruction frm at_ upTo
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt stepped | callDoneEnd stepped entered returned | callRanEnd stepped entered child returned =>
      refine ⟨fun m h => by simp only [Frame.Run.Node.parentNext, reduceCtorEq] at h, ?_⟩
      simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
        everywhere, List.mem_singleton]
      rintro x rfl
      exact seenStep
    | next stepped rest =>
      refine ⟨fun m h => ?_, ?_⟩
      · simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
        subst h
        exact rules.next ⟨r, _, _, out, stepped, rest, at_⟩ frm upTo
      · simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
          everywhere, List.mem_singleton]
        rintro x rfl
        exact seenStep
    | callDone stepped entered returned rest =>
      have done := rules.callDone ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, at_⟩ frm upTo
      refine ⟨fun m h => ?_, ?_⟩
      · simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
        subst h
        exact done.1
      · simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
          everywhere, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl)
        · exact seenStep
        · exact done.2
    | callRan stepped entered child returned rest =>
      let c : RanAt F i := ⟨r, _, _, _, _, _, _, out, stepped, entered, child, returned, rest, at_⟩
      have entry : Inv c.cr.state.world := rules.enter c frm upTo
      have crossed : Inv c.state.world ∧
          (succeeded c.made.result = true → ∀ x ∈ everywhere (did c.child), Seen x) := by
        by_cases kept : succeeded c.made.result = true
        · by_cases jump : Jumped c.made
          · have over := rules.jumped frm c.item_mem jump kept entry
            rw [ite_eq_left kept] at over
            exact ⟨over.1, fun _ => over.2⟩
          · obtain ⟨_, exits, seen⟩ :=
              ih c.childNode c.lt (rules.descend c frm upTo entry kept jump) entry
            refine ⟨rules.returned c frm upTo kept jump fun e raw => exits e raw ?_, fun _ => seen⟩
            have commits : Frame.settlementCommits c.f c.raw = true := by
              rw [← succeeded_bind_settle]
              exact kept
            exact Frame.finished_of_settlementCommits commits
        · exact ⟨rules.rollback c frm upTo (Bool.eq_false_iff.mpr kept), fun h => absurd h kept⟩
      refine ⟨fun m h => ?_, ?_⟩
      · simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
        subst h
        exact crossed.1
      · have callSeen := rules.callSeen c frm upTo entry crossed.1
        simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
          everywhere, List.append_nil, List.mem_cons]
        rintro x (rfl | rfl | inside)
        · exact seenStep
        · exact callSeen
        · split at inside
          · rename_i kept
            exact crossed.2 kept x inside
          · simp only [everywhere, List.not_mem_nil] at inside
  have upTo : ∀ i, SpineUpTo Inv F i := by
    intro i
    induction i with
    | zero =>
      intro j hj n at_
      rw [Nat.le_zero.mp hj] at at_
      rcases F with ⟨r, out, run⟩
      rw [spine_zero run, Option.some.injEq] at at_
      rw [← at_]
      exact start
    | succ i ih' =>
      intro j hj n at_
      rcases Nat.lt_or_eq_of_le hj with lt | rfl
      · exact ih' j (Nat.lt_succ_iff.mp lt) n at_
      · have before : i < (Frame.Run.spine F.run).length :=
          Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1
        let w := (Frame.Run.spine F.run)[i]
        have atPrior : (Frame.Run.spine F.run)[i]? = some w := List.getElem?_eq_getElem before
        exact (gives i w atPrior ih').1 n (spine_next F.run i w n atPrior at_)
  refine ⟨fun n member => ?_, fun e exited finished => ?_, fun x seen => ?_⟩
  · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
    exact upTo i i (Nat.le_refl i) n at_
  · rcases F with ⟨r, out, run⟩
    obtain ⟨i, r', stepped, at_⟩ := halt_of_finished run finished
    exact rules.halt ⟨r', out, stepped, at_⟩ frm (upTo i) e exited finished
  · rw [everywhere_did_eq_spine F.run, List.mem_flatMap] at seen
    obtain ⟨n, member, seen⟩ := seen
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
    exact (gives i n at_ (upTo i)).2 x seen

/-! ## A recorded root, a block -/

/-- The frame a recorded root's code runs in. -/
def rootNode (root : TopLevel.Execution) : Frame.Run.Node := ⟨root.running, root.outcome, root.run⟩

/-- **The carry for a recorded root.** From `Inv` at the checkpoint: `Inv` at the settled world,
and every item of the root's view `Seen`. A root whose settlement does not commit settles at its
checkpoint (`settledWorld_of_not_commits`), so `settles` is asked only of a committing root. -/
theorem SpineCarry.root {Frm : Frame.Run.Node → Prop} {Jumped : Call → Prop}
    {Inv : World → Prop} {Seen : Item → Prop} (rules : SpineCarry Frm Jumped Inv Seen)
    (root : TopLevel.Execution) (frm : Frm (rootNode root))
    (atCheckpoint : Inv root.frame.checkpoint.world)
    (entry : Inv root.frame.checkpoint.world → Inv root.running.state.world)
    (settles : succeeded root.settled = true → (∀ e, root.outcome = .ok e → Inv e.state.world) →
      Inv (settledWorld root))
    (observe : Inv root.running.state.world → Inv (settledWorld root) → Seen (executionDid root)) :
    Inv (settledWorld root) ∧ ∀ x ∈ everywhere [executionDid root], Seen x := by
  have started := entry atCheckpoint
  obtain ⟨_, exits, seen⟩ := rules.frame (rootNode root) frm started
  by_cases kept : succeeded root.settled = true
  · have commits : Frame.settlementCommits root.frame root.outcome = true := by
      rw [← succeeded_bind_settle]
      exact kept
    have settled := settles kept fun e exited =>
      exits e exited (Frame.finished_of_settlementCommits commits ▸ rfl)
    refine ⟨settled, ?_⟩
    unfold executionDid
    rw [ite_eq_left kept]
    simp only [everywhere, List.append_nil, List.forall_mem_cons]
    exact ⟨by have := observe started settled; unfold executionDid at this; rwa [ite_eq_left kept] at this,
      seen⟩
  · have failed : Frame.settlementCommits root.frame root.outcome = false := by
      rw [← succeeded_bind_settle]
      exact Bool.eq_false_iff.mpr kept
    have settled : Inv (settledWorld root) := by
      rw [settledWorld_of_not_commits failed]
      exact atCheckpoint
    refine ⟨settled, ?_⟩
    have observed := observe started settled
    unfold executionDid at observed ⊢
    rw [ite_eq_right kept] at observed ⊢
    simp only [everywhere, List.nil_append, List.mem_singleton]
    rintro _ rfl
    exact observed

/-- What every root of a block observes, the block observes. With `carryHistoryItems` this lifts
root observations to `didAfter`. -/
theorem seen_blockDid {Seen : Item → Prop} {cfg : ChainConfig} {r : Block.Run cfg}
    (roots : ∀ root ∈ r.body.executions, ∀ x ∈ everywhere [executionDid root], Seen x) :
    ∀ x ∈ everywhere (blockDid r), Seen x := by
  intro x seen
  obtain ⟨root, member, inRoot⟩ := mem_everywhere_blockDid.mp seen
  exact roots root member x inRoot

end Blanc.Chain.CallView
