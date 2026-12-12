import Blanc.Lift.DispatchKeys

/-! # Storage analysis after an internal call

A checked suffix may start with only the depth of the resumed stack.
When the handler returns to a terminal STOP the proof covers that
continuation too. Every accepted hash is located on the original frame. -/

namespace Blanc.Lift.BinaryDispatch

open Jaune Blanc.Chain Keys

def unknownStack (n : Nat) : KState := ⟨List.replicate n .top, .top, .top⟩

private theorem matchesUnknown {n : Nat} {s : Frame.State} {H : List Bytes}
    (depth : n ≤ s.stack.length) : (unknownStack n).Matches 0 H s := by
  refine ⟨⟨s.stack.take n, s.stack.drop n, (List.take_append_drop _ _).symm, ?_⟩, trivial, trivial⟩
  have all (words : List U256) :
      List.Forall₂ (SVal.Matches 0 H) (List.replicate words.length .top) words := by
    induction words with
    | nil => exact .nil
    | cons _ _ ih => exact .cons trivial ih
  simpa only [unknownStack, List.length_take, Nat.min_eq_left depth] using all (s.stack.take n)

variable {c : Cert} {F x : Frame.Run.Node} {e : Option Frame.Run.Node}
    {f : SFunc} {n : Nat} {ok : SVal → Bool} {ann : List (Option KState)}

/-- A suffix whose only external continuation is the wrapper's final STOP. -/
theorem suffixKeys
    (checked : entriesK c.prog c.entries ann ok (fun _ => true) = true)
    (valid : checkK c.entries ann ok (fun _ => true) (unknownStack n) f = true)
    (hs : SFunc.RunPrefix c x f e) (depth : n ≤ x.start.state.stack.length)
    (returned : ∀ mid, e = some mid → SFunc.RunPrefix c mid (.dest (.last .stop)) none)
    (loc : (⟨some F⟩ : SpineOrigin).At x) : SpineSStoreP x (Accepted F ok) := by
  have keys : StoreKeysOk 0 [] ok (fun _ => true) x := by
    refine SFunc.RunPrefix.keys_of_tree checked hs valid (matchesUnknown depth) ?_
    intro mid eq pre _
    exact SFunc.RunPrefix.keys_of_tree checked (returned mid eq)
      (a := unknownStack 0) rfl (matchesUnknown (Nat.zero_le _)) (fun _ h => by cases h)
  exact acceptedIn keys loc

/-- Give the callee proof its position and the caller's independent
store classification at the return. -/
theorem callSuffixWith {o : SpineOrigin} {P R : Frame.Run.Node → Prop}
    {g : SFunc} {j : Nat} {dest : U256} {rest : List U256}
    (found : c.prog[j]? = some g)
    (size : ∀ entry, c.entries[j]? = some entry →
      n ≤ entry.rets + (rest.length - entry.frame.length))
    (hs : SFunc.RunPrefix c x (.callNext j f) e) (hst : x.start.state.stack = dest :: rest)
    (body : ∀ y endN, SFunc.RunPrefix c y g endN → y.start.state.stack = rest →
      o.At y → (∀ mid, endN = some mid → SpineSStoreP mid R) → SpineSStoreP y P)
    (tail : ∀ y, SFunc.RunPrefix c y f e → n ≤ y.start.state.stack.length →
      o.At y → SpineSStoreP y R) : LocatedStores o P x e := by
  intro loc
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | callHalt _ got hop next pb sub =>
    cases Option.some.inj (got.symm.trans found)
    have input := pb.stack_eq
    rw [hst, List.singleton_append] at input
    exact SpineStep.step hop rfl (by intro h; cases h) next
      (fun _ => body _ _ sub (List.cons.inj input).2.symm (loc.next next) (fun _ eq => by cases eq))
  | callRet _ entry got hop next pb sub stack cont =>
    cases Option.some.inj (got.symm.trans found)
    have input := pb.stack_eq
    rw [hst, List.singleton_append] at input
    have start := (List.cons.inj input).2.symm
    refine SpineStep.step hop rfl (by intro h; cases h) next ?_
    intro _
    apply body _ _ sub start (loc.next next)
    intro mid eq
    cases Option.some.inj eq
    refine tail _ cont ?_ (sub.toSpine.returnAt (loc.next next))
    obtain ⟨values, count, after⟩ := stack
    rw [after, List.length_append, count, start, List.length_drop]
    exact size _ entry

/-- Call a helper, then restart the caller's analysis from a proved stack
depth. The depth follows from the certificate's frame and return count. -/
theorem callSuffix {o : SpineOrigin} {P : Frame.Run.Node → Prop}
    {g : SFunc} {j : Nat} {dest : U256} {rest : List U256}
    (found : c.prog[j]? = some g)
    (size : ∀ entry, c.entries[j]? = some entry →
      n ≤ entry.rets + (rest.length - entry.frame.length))
    (hs : SFunc.RunPrefix c x (.callNext j f) e) (hst : x.start.state.stack = dest :: rest)
    (body : ∀ y endN, SFunc.RunPrefix c y g endN → y.start.state.stack = rest →
      StoresToReturn P y endN)
    (tail : ∀ y, SFunc.RunPrefix c y f e → n ≤ y.start.state.stack.length →
      o.At y → SpineSStoreP y P) : LocatedStores o P x e := by
  exact callSuffixWith found size hs hst (fun _ _ run input _ => body _ _ run input) tail

end Blanc.Lift.BinaryDispatch
