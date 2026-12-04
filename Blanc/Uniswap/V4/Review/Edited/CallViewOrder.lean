import Blanc.Chain.HistoryFrames

/-!
# EDITED COPY (an addition to `Blanc.Chain.CallView`): one walk through what calls did

For the Uniswap v4 restatement (user, 2026-12-04). The call view has one way to list every item
of what calls did, nested calls included: `everywhere`, which puts a call before what its code
did, at the moment it started. The fees-collected statement needs a second order, in which some
calls are listed at the moment they took effect instead. Rather than a second, separate walk,
this file gives one walk with one parameter, and shows that `everywhere` is its simplest case.

* `everywhereBy late` lists every item. A call for which `late` says yes is listed after its
  first call and what that call did; every other call before what its code did.
* `everywhereBy (fun _ _ => false)` is `everywhere` (`everywhereBy_never`).

**To adopt**: add these definitions to `Blanc.Chain.CallView` and define `everywhere` as
`everywhereBy (fun _ _ => false)`, keeping `everywhereBy_never`'s three cases as the equations the
existing proofs use.
-/

namespace Blanc.Chain.CallView

open Jaune

/-- **A list split just after its first call**: the items up to and including that call, and
the items after it. -/
def splitAfterFirstCall : List Item → List Item × List Item
  | [] => ([], [])
  | .step before :: rest =>
    let (upTo, after) := splitAfterFirstCall rest
    (.step before :: upTo, after)
  | .call made inside after :: rest => ([.call made inside after], rest)

theorem splitAfterFirstCall_size (items : List Item) :
    sizeOf (splitAfterFirstCall items).1 ≤ sizeOf items ∧
      sizeOf (splitAfterFirstCall items).2 ≤ sizeOf items := by
  induction items with
  | nil => simp [splitAfterFirstCall]
  | cons item rest ih =>
    cases item with
    | step before => simp only [splitAfterFirstCall, List.cons.sizeOf_spec]; omega
    | call made inside after =>
      have : 1 ≤ sizeOf rest := by cases rest <;> simp <;> omega
      simp only [splitAfterFirstCall, List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega

/-- **Every item of a list, with the items inside its calls, and inside those.** Each
instruction is listed where it was executed. A call is listed before what its code did, unless
`late` says the call takes effect only once its first call has returned: then it is listed after
that first call and what that call did. -/
def everywhereBy (late : Call → List Item → Bool) : List Item → List Item
  | [] => []
  | .step before :: rest => .step before :: everywhereBy late rest
  | .call made inside after :: rest =>
    if late made inside then
      everywhereBy late (splitAfterFirstCall inside).1 ++
        .call made inside after :: everywhereBy late (splitAfterFirstCall inside).2 ++
          everywhereBy late rest
    else
      .call made inside after :: (everywhereBy late inside ++ everywhereBy late rest)
termination_by items => sizeOf items
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := (splitAfterFirstCall_size inside).1; omega)
    | (have := (splitAfterFirstCall_size inside).2; omega)

/-- **Where no call takes effect late, the walk is `everywhere`**: every call listed when it
started, before what its code did. -/
theorem everywhereBy_never : ∀ items : List Item, everywhereBy (fun _ _ => false) items = everywhere items
  | [] => by rw [everywhereBy, everywhere]
  | .step before :: rest => by rw [everywhereBy, everywhere, everywhereBy_never rest]
  | .call made inside after :: rest => by
    rw [everywhereBy, everywhere]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [everywhereBy_never inside, everywhereBy_never rest]
termination_by items => sizeOf items

end Blanc.Chain.CallView
