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

/-- A store followed by a checked store-free remainder. -/
theorem StoresToReturn.storeQuietTail {c : Cert} {x : Frame.Run.Node} {mask : List Bool} {e : Option Frame.Run.Node} {t : SFunc}
    (checked : entriesNoSStore c.prog mask = true)
    (hs : SFunc.RunPrefix c x (.next (.plain .sstore) t) e)
    (free : t.noSStore mask = true) (here : P x) : StoresToReturn P x e := by
  cases hs with
  | cut _ last => exact StoresToReturn.last last (fun _ => here)
  | next _ _ next _ tail =>
    exact StoresToReturn.next next (fun _ => here) (StoresToReturn.quiet checked tail free)

/-- Check an internal helper and its caller's suffix separately. No return is
required and either part may stop before reaching its final instruction. -/
theorem StoresToReturn.callNextEdge {o : SpineOrigin} {c : Cert} {idx : Nat} {g f : SFunc}
    (loc : o.At nd)
    (found : c.prog[idx]? = some g)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN)
    (body : ∀ x e, nd.parentNext = some x → o.At x → SFunc.RunPrefix c x g e → StoresToReturn P x e)
    (tail : ∀ x, o.At x → SFunc.RunPrefix c x f endN → StoresToReturn P x endN) :
    StoresToReturn P nd endN := by
  cases run with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | callHalt _ got hop next _ inner =>
    cases Option.some.inj (got.symm.trans found)
    exact SpineStep.step hop rfl (by intro h; cases h) next (body _ _ next (loc.next next) inner)
  | callRet _ _ got hop next _ inner _ cont =>
    cases Option.some.inj (got.symm.trans found)
    refine SpineStep.step hop rfl (by intro h; cases h) next ?_
    intro after
    apply body _ _ next (loc.next next) inner
    intro mid eq
    cases Option.some.inj eq
    exact tail _ (inner.toSpine.returnAt (loc.next next)) cont after

theorem StoresToReturn.callNextAt {o : SpineOrigin} {c : Cert} {idx : Nat} {g f : SFunc}
    (loc : o.At nd)
    (found : c.prog[idx]? = some g)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN)
    (body : ∀ x e, o.At x → SFunc.RunPrefix c x g e → StoresToReturn P x e)
    (tail : ∀ x, o.At x → SFunc.RunPrefix c x f endN → StoresToReturn P x endN) :
    StoresToReturn P nd endN :=
  StoresToReturn.callNextEdge loc found run (fun x e _ => body x e) tail

theorem StoresToReturn.callNext {c : Cert} {idx : Nat} {g f : SFunc}
    (found : c.prog[idx]? = some g)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN)
    (body : ∀ x e, SFunc.RunPrefix c x g e → StoresToReturn P x e)
    (tail : ∀ x, SFunc.RunPrefix c x f endN → StoresToReturn P x endN) :
    StoresToReturn P nd endN :=
  StoresToReturn.callNextAt (o := ⟨none⟩) (fun _ eq => by cases eq) found run
    (fun x e _ => body x e) (fun x _ => tail x)

/-- Follow a straight-line prefix, taking the jump at a branch whose
fall-through is store-free. Stop before the selected suffix. -/
def SFunc.storeSuffix (mask : List Bool) : Nat → SFunc → Option SFunc
  | 0, f => some f
  | n + 1, .next op f => if nextOpIsSStore op then none else storeSuffix mask n f
  | n + 1, .dest f => storeSuffix mask n f
  | n + 1, .branch f g => if f.noSStore mask then storeSuffix mask n g else none
  | _ + 1, _ => none

/-- Reduce a store check to a suffix. A cut before it or a fall-through at
a checked branch cannot hide any stores. -/
theorem StoresToReturn.suffixInv {I : Frame.Run.Node → Prop} {c : Cert} {mask : List Bool} {f g : SFunc}
    (atStart : I nd)
    (step : ∀ x y : Frame.Run.Node, I x → x.parentNext = some y → (¬ IsSStoreNode x) → I y)
    (checked : entriesNoSStore c.prog mask = true)
    (n : Nat) (run : SFunc.RunPrefix c nd f endN)
    (found : f.storeSuffix mask n = some g)
    (tail : ∀ x, I x → SFunc.RunPrefix c x g endN → StoresToReturn P x endN) :
    StoresToReturn P nd endN := by
  induction n generalizing nd f with
  | zero =>
    cases Option.some.inj (show some f = some g from found)
    exact tail _ atStart run
  | succ n ih =>
    cases run with
    | cut hop last =>
      refine StoresToReturn.last last ?_
      intro st
      have eq := hop.symm.trans st.1
      cases f <;> simp only [SFunc.headOp, reduceCtorEq, Option.some.injEq, Op.next.injEq,
        NextOp.plain.injEq] at eq
      subst_vars
      cases found
    | next hop _ next _ sub =>
      simp only [SFunc.storeSuffix] at found
      split at found
      · cases found
      · rename_i quiet
        have free : ¬ IsSStoreNode nd := by
          intro st
          cases Op.next.inj (Option.some.inj (hop.symm.trans st.1))
          exact quiet rfl
        exact StoresToReturn.next next (fun st => (free st).elim)
          (ih (step _ _ atStart next free) sub found)
    | dest hop next _ sub =>
      exact SpineStep.step hop rfl (by intro h; cases h) next (ih (step _ _ atStart next
          (fun st => by cases Option.some.inj (hop.symm.trans st.1))) sub found)
    | zero _ hop next _ sub =>
      simp only [SFunc.storeSuffix] at found
      split at found
      · rename_i quiet
        exact SpineStep.step hop rfl (by intro h; cases h) next (StoresToReturn.quiet checked sub quiet)
      · cases found
    | succ _ _ _ hop next _ sub =>
      simp only [SFunc.storeSuffix] at found
      split at found
      · exact SpineStep.step hop rfl (by intro h; cases h) next (ih (step _ _ atStart next
          (fun st => by cases Option.some.inj (hop.symm.trans st.1))) sub found)
      · cases found
    | toZero | toSucc | jump | ret | callHalt | callRet | last | pcAt => cases found

theorem StoresToReturn.suffixAt {o : SpineOrigin} {c : Cert} {mask : List Bool} {f g : SFunc}
    (loc : o.At nd)
    (checked : entriesNoSStore c.prog mask = true)
    (n : Nat) (run : SFunc.RunPrefix c nd f endN)
    (found : f.storeSuffix mask n = some g)
    (tail : ∀ x, o.At x → SFunc.RunPrefix c x g endN → StoresToReturn P x endN) :
    StoresToReturn P nd endN :=
  StoresToReturn.suffixInv loc (fun _ _ hx next _ => hx.next next) checked n run found tail

theorem StoresToReturn.suffix {c : Cert} {mask : List Bool} {f g : SFunc}
    (checked : entriesNoSStore c.prog mask = true)
    (n : Nat) (run : SFunc.RunPrefix c nd f endN)
    (found : f.storeSuffix mask n = some g)
    (tail : ∀ x, SFunc.RunPrefix c x g endN → StoresToReturn P x endN) :
    StoresToReturn P nd endN :=
  StoresToReturn.suffixAt (o := ⟨none⟩) (fun _ eq => by cases eq) checked n run found (fun x _ => tail x)

/-- Carry the current location in a frame through a prefix walk. This lets a
store proof use a hash taken earlier in the same walk. -/
def LocatedStores (o : SpineOrigin) (P : Frame.Run.Node → Prop)
    (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  o.At nd → StoresToReturn P nd endN

instance {o : SpineOrigin} : SpineStep (LocatedStores o P) where
  step hop quiet free next k loc :=
    SpineStep.step hop quiet free next (k (loc.next next))

instance {o : SpineOrigin} : SpineCut (LocatedStores o P) where
  cut hop quiet free last _ := SpineCut.cut hop quiet free last

end Blanc.Lift
