import Blanc.Lift.StorePrefix

/-! # Stack-aware steps for prefix storage walks -/

namespace Blanc.Lift.StoresToReturn

open Jaune Blanc.Chain

variable {c : Cert} {x : Frame.Run.Node} {e : Option Frame.Run.Node} {f : SFunc}
    {P : Frame.Run.Node → Prop} {rest : List U256}

/-- Enter an internal function with the exact stack after the jump.
A cut, a nonreturning call and a return all preserve the store obligation. -/
theorem callStack {j : Nat} {g : SFunc} {dest : U256}
    (found : c.prog[j]? = some g)
    (hs : SFunc.RunPrefix c x (.callNext j f) e)
    (hst : x.start.state.stack = dest :: rest)
    (body : ∀ y endN, SFunc.RunPrefix c y g endN → y.start.state.stack = rest →
      y.start.state.world = x.start.state.world → y.start.context = x.start.context →
      StoresToReturn P y endN)
    (tail : ∀ y, SFunc.RunPrefix c y f e → StoresToReturn P y e) : StoresToReturn P x e := by
  have enter {y : Frame.Run.Node} {endN : Option Frame.Run.Node} {d : U256}
      (next : x.parentNext = some y) (pb : PopBurn [d] x.start.state y.start.state)
      (sub : SFunc.RunPrefix c y g endN) : StoresToReturn P y endN := by
    have input := pb.stack_eq
    rw [hst, List.singleton_append] at input
    exact body _ _ sub (List.cons.inj input).2.symm pb.world_eq (parentNext_context next).1
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | callHalt _ got hop next pb sub =>
    cases Option.some.inj (got.symm.trans found)
    exact SpineStep.step hop rfl (by intro h; cases h) next (enter next pb sub)
  | callRet _ _ got hop next pb sub _ cont =>
    cases Option.some.inj (got.symm.trans found)
    refine SpineStep.step hop rfl (by intro h; cases h) next ?_
    intro after
    apply enter next pb sub
    intro mid eq
    cases Option.some.inj eq
    exact tail _ cont after

/-- Keep the successor edge available for proofs by induction on the spine. -/
theorem storeStackNext {key value : U256}
    (hs : SFunc.RunPrefix c x (.next (.plain .sstore) f) e)
    (hst : x.start.state.stack = key :: value :: rest)
    (here : IsSStoreNode x → SStoreKey x = key → SStoreVal x = value → P x)
    (tail : IsSStoreNode x → SStoreKey x = key → SStoreVal x = value →
      ∀ y, x.parentNext = some y → SFunc.RunPrefix c y f e → y.start.state.stack = rest → StoresToReturn P y e) :
    StoresToReturn P x e := by
  have hk : SStoreKey x = key := by rw [SStoreKey, hst]; rfl
  have hv : SStoreVal x = value := by rw [SStoreVal, hst]; rfl
  cases hs with
  | cut _ last => exact .last last (fun st => here st hk hv)
  | next op run next step sub =>
    have st := (isSStore_of_runSpine_sstore op run next step).1
    exact .next next (fun _ => here st hk hv) (tail st hk hv _ next sub (step_sstore_world hst run).1)

/-- Pass the executed store and both of its operands into the following proof. -/
theorem storeStackAfter {key value : U256}
    (hs : SFunc.RunPrefix c x (.next (.plain .sstore) f) e)
    (hst : x.start.state.stack = key :: value :: rest)
    (here : IsSStoreNode x → SStoreKey x = key → SStoreVal x = value → P x)
    (tail : IsSStoreNode x → SStoreKey x = key → SStoreVal x = value →
      ∀ y, SFunc.RunPrefix c y f e → y.start.state.stack = rest → StoresToReturn P y e) :
    StoresToReturn P x e := by
  exact storeStackNext hs hst here (fun st k v y _ => tail st k v y)

/-- Classify a store even on a cut, then continue with the remaining stack. -/
theorem storeStack {key value : U256}
    (hs : SFunc.RunPrefix c x (.next (.plain .sstore) f) e)
    (hst : x.start.state.stack = key :: value :: rest)
    (here : SStoreKey x = key → SStoreVal x = value → P x)
    (tail : ∀ y, SFunc.RunPrefix c y f e → y.start.state.stack = rest → StoresToReturn P y e) :
    StoresToReturn P x e := by
  exact storeStackAfter hs hst (fun _ => here) (fun _ _ _ => tail)

end Blanc.Lift.StoresToReturn
