import Blanc.Chain.SpineNodes
import Blanc.Lift.SpinePred
import Blanc.Lift.SpinePrefixStep

/-! # Stores along a spine segment without child calls -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- All stores on the half-open segment from a to b satisfy P, and no child is spawned. -/
def StorePath (P : Frame.Run.Node → Prop) (a b : Frame.Run.Node) : Prop :=
  ∃ p, p ++ Frame.Run.spine b.run = Frame.Run.spine a.run ∧
    ∀ y ∈ p, nodeSpawn y = none ∧ (IsSStoreNode y → P y)

variable {P : Frame.Run.Node → Prop} {a b c : Frame.Run.Node}

theorem StorePath.refl (a : Frame.Run.Node) : StorePath P a a :=
  ⟨[], rfl, fun _ h => by cases h⟩

theorem StorePath.step {op : Op} (h : StorePath P a b)
    (hop : b.start.context.code.getOp b.start.pc = some op) (quiet : OpQuiet (some op) = true)
    (next : b.parentNext = some c) (store : IsSStoreNode b → P b) : StorePath P a c := by
  obtain ⟨p, eq, safe⟩ := h
  refine ⟨p ++ [b], by rw [List.append_assoc, List.singleton_append, ← spine_of_parentNext_some next, eq], ?_⟩
  intro y hy
  rcases List.mem_append.mp hy with old | last
  · exact safe y old
  cases List.mem_singleton.mp last
  refine ⟨?_, store⟩
  cases sp : nodeSpawn b with
  | none => rfl
  | some child =>
    obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
    rw [hop] at hm
    cases Option.some.inj hm
    cases quiet

/-- Extend a path through an internal helper whose stores and calls can occur
only after it returns. Membership in the two spine segments is disjoint. -/
theorem StorePath.extend (path : StorePath P a b)
    (suffix : Frame.Run.spine c.run <:+ Frame.Run.spine b.run)
    (late : ∀ y ∈ Frame.Run.spine b.run, (IsSStoreNode y → y ∈ Frame.Run.spine c.run) ∧
      ∀ s, nodeSpawn y = some s → y ∈ Frame.Run.spine c.run) : StorePath P a c := by
  obtain ⟨p, ep, before⟩ := path
  obtain ⟨q, eq⟩ := suffix
  refine ⟨p ++ q, by rw [List.append_assoc, eq, ep], ?_⟩
  intro y hy
  rcases List.mem_append.mp hy with old | early
  · exact before y old
  obtain ⟨j, lt, atJ⟩ := List.getElem_of_mem early
  have index : (Frame.Run.spine b.run)[j]? = some y := by
    rw [← eq, List.getElem?_append_left lt, List.getElem?_eq_getElem lt, atJ]
  have outside (inside : y ∈ Frame.Run.spine c.run) : False := by
    obtain ⟨i, bound, atI⟩ := List.getElem_of_mem inside
    have len := spine_drop_length b.run index
    have shorter := spine_drop_length c.run (j := i)
      (show (Frame.Run.spine c.run)[i]? = some y by rw [List.getElem?_eq_getElem bound, atI])
    rw [← eq, List.length_append] at len
    omega
  have ok := late y (List.mem_of_getElem? index)
  refine ⟨?_, fun st => (outside (ok.1 st)).elim⟩
  cases sp : nodeSpawn y with
  | none => rfl
  | some s => exact (outside (ok.2 s sp)).elim

/-- Propagate the segment proof through the quiet steps of a prefix walk. -/
def WithStorePath (P : Frame.Run.Node → Prop) (a : Frame.Run.Node)
    (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
    (n : Frame.Run.Node) (e : Option Frame.Run.Node) : Prop :=
  StorePath P a n → R n e

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop}

instance [SpineStep R] : SpineStep (WithStorePath P a R) where
  step hop quiet free next k path :=
    SpineStep.step hop quiet free next (k (path.step hop quiet next fun st =>
      (free (Option.some.inj (hop.symm.trans st.1))).elim))

instance [SpineCut R] : SpineCut (WithStorePath P a R) where
  cut hop quiet free last _ := SpineCut.cut hop quiet free last

end Blanc.Lift
