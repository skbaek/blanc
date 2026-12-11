import Blanc.Lift.SpineAll
import Blanc.Lift.SpineStoreWalk

/-! A continuation for stores executed by a prefix run, including an aborted internal call.
The caller supplies its own store obligation at a return. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- Every store through the end of this region satisfies P, independently of how it exits. -/
def StoresToReturn (P : Frame.Run.Node → Prop) (nd : Frame.Run.Node)
    (endN : Option Frame.Run.Node) : Prop :=
  (∀ mid, endN = some mid → SpineSStoreP mid P) → SpineSStoreP nd P

variable {P : Frame.Run.Node → Prop} {nd nx : Frame.Run.Node} {endN : Option Frame.Run.Node}

theorem StoresToReturn.next (next : nd.parentNext = some nx) (here : IsSStoreNode nd → P nd)
    (tail : StoresToReturn P nx endN) : StoresToReturn P nd endN :=
  fun after => SpineAll.cons (Φ := fun w => IsSStoreNode w → P w) next here (tail after)

theorem StoresToReturn.last (last : nd.parentNext = none) (here : IsSStoreNode nd → P nd) :
    StoresToReturn P nd none :=
  fun _ => SpineAll.last (Φ := fun w => IsSStoreNode w → P w) last here

theorem StoresToReturn.done (h : StoresToReturn P nd none) : SpineSStoreP nd P :=
  h fun _ eq => by cases eq

instance : SpineStep (StoresToReturn P) where
  step hop _ quiet next k := StoresToReturn.next next
    (fun st => (quiet (Option.some.inj (hop.symm.trans st.1))).elim) k

instance : SpineCut (StoresToReturn P) where
  cut hop _ quiet last := StoresToReturn.last last
    (fun st => (quiet (Option.some.inj (hop.symm.trans st.1))).elim)

theorem StoresToReturn.halt {c : Cert} {l : HaltOp}
    (run : SFunc.RunPrefix c nd (.last l) endN) : StoresToReturn P nd endN := by
  intro _
  apply SpineAll.halt (Φ := fun w => IsSStoreNode w → P w) run
  intro store
  have eq := run.headOp_eq.symm.trans store.1
  cases eq

/-- A store-free internal helper passes the caller's obligation through even if it halts. -/
theorem StoresToReturn.quiet {c : Cert} {mask : List Bool} {f : SFunc}
    (checked : entriesNoSStore c.prog mask = true)
    (run : SFunc.RunPrefix c nd f endN) (free : f.noSStore mask = true) :
    StoresToReturn P nd endN :=
  run.noSStore_of_tree checked free

end Blanc.Lift
