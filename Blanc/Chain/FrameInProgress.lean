import Blanc.Chain.HistoryFrames
import Blanc.Chain.DoneCallFacts
import Blanc.Chain.ScanFramesFacts

/-!
# A place reached in a frame in progress

A statement about a call of unknown fate cannot read the call off what its transaction kept: the
call, or a frame around it, may yet fail. It has to follow the frames still running, from the
first instruction of the outermost one to where the call is made. This file names that walk.

* `enteredNode?`: the frame a node's first step enters, when the callee's code runs.
* `headItems`: what a node's first step did, as `did` lists it.
* `ReachedOutside a F before n`: `n` is reached from `F` with every frame in progress on the way
  running as an account other than `a`; `before` is what had been done on the way, as it stood
  then.
* `ReachedOutside.before_eq`: what stood before starts with the first step of the walk.
* `keeping_never_tried`: for a frame that finished, what it tried with failed calls left out is
  what it did.
* `spawn_entry_words`: entering a call keeps the words and code of every account with code,
  whether or not the caller survives the call's reply.
-/

namespace Blanc.Chain

open Jaune Blanc.Chain.CallView

/-- **The frame a node's first step enters**: the callee's run, when the step makes a call whose
callee's code runs, whether or not the caller's frame survives the reply. -/
def enteredNode? (n : Frame.Run.Node) : Option Frame.Run.Node :=
  match n.run with
  | .callRan _ _ child _ _ | .callRanEnd _ _ child _ => some ⟨_, _, child⟩
  | .halt _ | .next .. | .callDone .. | .callDoneEnd .. => none

/-- **What a node's first step did**, as `did` lists it: the step, and, when the frame resumes
from a call the step made, that call, with what its callee's code did if it succeeded. -/
def headItems (n : Frame.Run.Node) : List Item :=
  match n.run with
  | .callDone (child := f) (result := res) (state := s) _ _ _ _ =>
    [.step n.start, .call ⟨some n.start.context, f.message, false, f.enteredWorld, res⟩ [] s.world]
  | .callRan (child := f) (cr := cr) (raw := raw) (state := s) _ _ child _ _ =>
    [.step n.start, .call ⟨some n.start.context, f.message, true, cr.state.world, raw >>= settle f⟩
      (if succeeded (raw >>= settle f) then did child else []) s.world]
  | .halt _ | .next .. | .callDoneEnd .. | .callRanEnd .. => [.step n.start]

/-- **A place reached in a frame in progress, outside `a`'s code.** `ReachedOutside a F before n`:
starting at the node `F`, execution reaches the node `n`, and every frame in progress on the way
runs as an account other than `a`. The node `n` is `F` itself, or is reached from the node `F`
resumes at, or from the first instruction of a callee `F`'s first step enters.

`before` is what had been done on the way, as it stood when `n` was reached: each step of the
frames still running, and each call that had returned, with what its callee's code did if it
succeeded and nothing if it failed. Nothing is asked of how the frames still running end, or of
`n`'s own frame. -/
inductive ReachedOutside (a : Address) : Frame.Run.Node → List Item → Frame.Run.Node → Prop
  /-- A node is reached from itself, with nothing done on the way. -/
  | here (n : Frame.Run.Node) : ReachedOutside a n [] n
  /-- Through the first step of a frame that goes on, and the call it made, if any. -/
  | next {n resumed m : Frame.Run.Node} {before : List Item}
      (other : n.start.context.recipient ≠ a) (resumes : n.parentNext = some resumed)
      (rest : ReachedOutside a resumed before m) : ReachedOutside a n (headItems n ++ before) m
  /-- Into a callee whose code runs, the caller's frame still in progress. -/
  | enter {n callee m : Frame.Run.Node} {before : List Item}
      (other : n.start.context.recipient ≠ a) (enters : enteredNode? n = some callee)
      (rest : ReachedOutside a callee before m) : ReachedOutside a n (.step n.start :: before) m

/-- What stood before a reached place is nothing, the place being the start itself, or starts with
the first step of the walk. -/
theorem ReachedOutside.before_eq {a : Address} {F n : Frame.Run.Node} {before : List Item}
    (reached : ReachedOutside a F before n) :
    (before = [] ∧ n = F) ∨ ∃ rest, before = .step F.start :: rest := by
  induction reached with
  | here n => exact Or.inl ⟨rfl, rfl⟩
  | @next n resumed m before other resumes rest _ =>
    refine Or.inr ?_
    rcases n with ⟨r, out, run⟩
    cases run <;> exact ⟨_, rfl⟩
  | @enter n callee m before other enters rest _ => exact Or.inr ⟨_, rfl⟩

/-- **For a frame that finished, what its code tried, with what failed calls did left out, is what
it did.** So a call that returned and succeeded is listed the same way, with `did`, in what stood
before a place reached later (`ReachedOutside`) and in a reading of everything tried (`tried`,
`keeping`). It fails for a frame that ends taking a call's reply, which `tried` lists with the
call and `did` without it; such a frame did not finish. -/
theorem keeping_never_tried {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    (∀ out, e = .exit out → Frame.rawFinished out = true) →
      keeping (fun _ => False) (tried t) = did t := by
  induction t with
  | stop r => intro _; simp only [tried, did, keeping]
  | halt hs => intro _; simp only [tried, did, keeping]
  | next hs rest ih => intro finished; simp only [tried, did, keeping, ih finished]
  | callDone hs hen hres rest ih =>
    intro finished
    simp only [tried, did, keeping, ih finished, ite_self]
  | @callRan r f pending pc cr raw state e hs hen child hres rest ihChild ihRest =>
    intro finished
    have same : succeeded (raw >>= settle f) = Frame.settlementCommits f raw := by
      unfold Frame.settlementCommits succeeded
      cases raw >>= settle f with
      | error => rfl
      | ok result => cases result <;> rfl
    by_cases kept : succeeded (raw >>= settle f) = true
    · have childFinished : Frame.rawFinished raw = true :=
        Frame.finished_of_settlementCommits (frame := f) (by rw [← same]; exact kept)
      have childSame := ihChild (fun out exited => by cases exited; exact childFinished)
      simp only [tried, did, keeping, ihRest finished, childSame, kept, ↓reduceIte]
    · simp only [tried, did, keeping, ihRest finished, kept, Bool.false_eq_true, ↓reduceIte]
  | callDoneEnd hs hen hres =>
    intro finished
    have ended := finished _ rfl
    rw [resumeCaller_error_raw hres] at ended
    cases ended
  | callRanEnd hs hen child hres =>
    intro finished
    have ended := finished _ rfl
    rw [resumeCaller_error_raw hres] at ended
    cases ended

/-- **Entering a call keeps every account that has code**: its persistent and transient words and
its code, from the caller's world at the calling step to the world the callee's code starts in.
The callee can be a call or a creation, and the caller can itself own the account. It is
`callRan_entry_words` read off the step and the entry, so that it also serves a caller that fails
taking the reply. -/
theorem spawn_entry_words {r cr : Frame.Running} {f : Frame} {p : Pending} {pc : Nat} {a : Address}
    (stepped : step r = .ok (.spawn f p pc)) (entered : enter f = .run cr)
    (coded : (r.state.world.state.get a).code.size ≠ 0) :
    (∀ k, sload a cr.state.world k = sload a r.state.world k) ∧
    (∀ k, tload a cr.state.world k = tload a r.state.world k) ∧
    (cr.state.world.state.get a).code = (r.state.world.state.get a).code := by
  obtain ⟨transient, accounts⟩ := spawn_checkpoint_accounts stepped
  obtain ⟨storage, code, _⟩ := accounts a
  have guarded := protected_of_code (code ▸ coded)
  have kept := (enter_keeps a _ guarded (create_recipient_ne stepped coded)).1 _ entered
  exact ⟨fun k => by rw [kept.sload_eq, sload, storage]; rfl,
    fun k => by rw [kept.tload_eq, tload, transient]; rfl, kept.code.trans code⟩

end Blanc.Chain
