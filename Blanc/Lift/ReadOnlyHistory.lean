import Blanc.Chain.PlaceRange
import Blanc.Lift.StaticReadCert

/-!
# Contracts whose code only reads never change

A set of accounts whose codes have no `SSTORE`, `SELFDESTRUCT`, `CALLCODE` or `DELEGATECALL`
(`OnlyRead`, which a certificate gives by `lift_spine_admitted`). Once these accounts hold their
codes at the end of a block, each of them has the same code and the same storage words at the end of
every later block and at the start of every call made in one, also of a call that is rolled back
(`history_only_read`). Contract-neutral.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry

variable {A : List Address} {codeOf : Address → ByteArray}

/-- A frame that runs the code of a member as a member has no instruction of its own that writes. -/
def OnlyRead (A : List Address) (codeOf : Address → ByteArray) : Prop :=
  ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.recipient ∈ A →
    RunsMemberCode A codeOf F.start.context →
    SpineAll (fun n => staticReadOp n.start.getOp = true) F

theorem OnlyRead.operandSafe (reads : OnlyRead A codeOf) : MemberOperandSafe A codeOf := by
  intro F entered member runs x mem
  have ok : staticReadOp x.start.getOp = true := reads F entered member runs x mem
  refine ⟨?_, ?_, ?_⟩ <;> intro op <;> rw [op] at ok <;> cases ok

/-- A state in which an account has this code and the storage words of the state `s`. -/
def SameAccount (a : Address) (code : ByteArray) (s t : State) : Prop :=
  t.getCode a = code ∧ ∀ k, (t.get a).storage.get k = (s.get a).storage.get k

/-- What a frame of a root runs, if it runs as a member. -/
private theorem visit_only_reads (hm : MemberCodes A codeOf) (reads : OnlyRead A codeOf)
    {root : TopLevel.Execution} (codes : CodesAtRoot A codeOf root)
    (guarded : MemberGuarded A codeOf root.run.visits) (entered : root.running.Entered)
    {F : Frame.Run.Node} (visited : VisitIn (rootNode root) F)
    (member : F.start.context.recipient ∈ A) :
    SpineAll (fun n => staticReadOp n.start.getOp = true) F := by
  obtain ⟨v, mem, start, rfl⟩ := visited
  obtain ⟨event, memEvent, visit⟩ := List.mem_filterMap.mp mem
  cases event with
  | exit => cases visit
  | visit u =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at visit
    subst visit
    exact reads u.node (Frame.Run.visits_entered root.run entered mem start) member
      (frame_visit_member_code hm root.run (codes _ member).noStateGas (fun c hc => (codes c hc).entry)
        (fun self => ⟨_, self, (codes _ self).executes rfl⟩) [] true true [] 0 guarded memEvent member)

/-- **The accounts never change.** From the end of block `i`, where they hold their codes. -/
theorem history_only_read (hist : History) (forks : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (reads : OnlyRead A codeOf)
    {i : Nat} {r : Block.Run hist.cfg} (hr : hist.runs[i]? = some r)
    (held : CodesHeld A codeOf r.post.state) {a : Address} (ha : a ∈ A)
    {j : Nat} {later : Block.Run hist.cfg} (hlater : hist.runs[j]? = some later) (after : i < j) :
    SameAccount a (codeOf a) r.post.state later.post.state ∧
      ∀ root ∈ later.body.executions,
        SameAccount a (codeOf a) r.post.state root.frame.checkpoint.world.state ∧
          ∀ call ∈ Frame.Run.calls root.run,
            SameAccount a (codeOf a) r.post.state call.child.checkpoint.world.state := by
  have size := hm.size_ne a ha
  let words : U256 → U256 := fun k => (r.post.state.get a).storage.get k
  let Inv : (U256 → U256) → Prop := fun w => w = words
  let Frm : TopLevel.Execution → Frame.Run.Node → Prop := fun root => VisitIn (rootNode root)
  have inHist : ∀ {j : Nat} {b : Block.Run hist.cfg}, hist.runs[j]? = some b →
      ∀ root ∈ b.body.executions, root ∈ hist.executions := fun hb root mem =>
    List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hb, mem⟩
  have guard : ∀ root ∈ hist.executions, CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits := fun root mem codes =>
    memberGuarded_of_operands hm codes (hist.executions_run_entered root mem).2
      (fun u _ _ entered member runs => reads.operandSafe u.node entered member runs)
  have rules : ∀ root ∈ hist.executions, CodesAtRoot A codeOf root →
      PlaceRules a Inv (Frm root) ∧ DescendAll a Inv (Frm root) := by
    intro root mem codes
    have only : ∀ {F n : Frame.Run.Node}, Frm root F → n ∈ Frame.Run.spine F.run →
        n.start.context.recipient = a → staticReadOp n.start.getOp = true := by
      intro F n visited onSpine self
      refine visit_only_reads hm reads codes (guard root mem codes)
        (hist.executions_run_entered root mem).2 visited ?_ n onSpine
      rw [← spine_context F.run n onSpine, self]
      exact ha
    refine ⟨⟨?_, ?_, ?_⟩, fun F visited _ n onSpine G child => visitIn_child visited onSpine child⟩
    · intro F i c visited _ self store
      have ok := only visited (List.mem_of_getElem? c.onSpine) self
      have op : (nextNode c).start.getOp = some (.next (.plain .sstore)) := store.1
      rw [op] at ok
      cases ok
    · intro F i c visited _ self destroy
      have ok := only visited (List.mem_of_getElem? c.onSpine) self
      change staticReadOp c.r.getOp = true at ok
      rw [destroy] at ok
      cases ok
    · intro F i c visited _ _ _
      exact visitIn_child visited (List.mem_of_getElem? c.onSpine) rfl
  have carried := history_place_carry_range hist forks hm ha (Inv := Inv) (i + 1) j Frm
    (fun _ b hb _ _ root mem codes _ =>
      ⟨guard root (inHist hb root mem) codes, (rules root (inHist hb root mem) codes).1,
        visitIn_self _⟩)
    (fun h => nomatch h)
    (fun i' b hb eq => by
      cases Nat.succ.inj eq
      rw [hr, Option.some.injEq] at hb
      exact hb ▸ ⟨held, rfl⟩)
    j later hlater after (Nat.le_refl j)
  obtain ⟨codes, kept, roots⟩ := carried
  refine ⟨⟨codes a ha, fun k => congrFun kept k⟩, fun root mem => ?_⟩
  obtain ⟨atRoot, start, -⟩ := roots root mem
  refine ⟨⟨(atRoot a ha).checkpoint, fun k => congrFun start k⟩, fun call called => ?_⟩
  obtain ⟨pending, pc, spawned⟩ := Frame.Run.calls_step_spawn called
  obtain ⟨-, accounts⟩ := spawn_checkpoint_accounts spawned
  obtain ⟨storage, code, -⟩ := accounts a
  have site := Frame.Run.calls_site_mem called
  have entry := (atRoot a ha).entry
  have coded : (root.frame.checkpoint.world.state.get a).code.size ≠ 0 := by
    change (root.frame.checkpoint.world.state.getCode a).size ≠ 0
    rw [(atRoot a ha).checkpoint]
    exact size
  have same := ((enterWith_keeps_account a root.frame root.frame.checkpoint (Or.inr coded)
    (atRoot a ha).depositOther).1 root.running root.entered).storage
  have inside := inHist hlater root mem
  obtain ⟨place, descend⟩ := rules root inside atRoot
  have seen := (visits_place place descend size (rootNode root) (visitIn_self _) entry
    (by rw [show (rootNode root).start = root.running from rfl, words_eq_of_storage same]; exact start)
    _ site).1
  refine ⟨?_, fun k => ?_⟩
  · unfold State.getCode
    rw [code]
    obtain ⟨event, memEvent, visit⟩ := List.mem_filterMap.mp site
    cases event with
    | exit => cases visit
    | visit u =>
      simp only [Frame.Run.Event.visit?, Option.some.injEq] at visit
      subst visit
      exact (frame_events_keep_code root.run size entry [] true true [] 0).2 _ memEvent 0 true []
  · rw [storage]
    exact congrFun seen k

end Blanc.Lift
