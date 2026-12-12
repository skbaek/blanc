import Blanc.Lift.SpinePrefixStep

/-! # Returning paths of a certified internal function

The continuation at a return carries the postcondition. A rejected
input may instead take a reverting path through several loop entries.
The no-return check follows jumps through a certified entry mask. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- Postcondition on the actual point where a certified internal helper returns. -/
def AtReturn (Q : Frame.Run.Node → Prop) (_ : Frame.Run.Node)
    (endN : Option Frame.Run.Node) : Prop :=
  ∀ mid, endN = some mid → Q mid

instance {Q : Frame.Run.Node → Prop} : SpineStep (AtReturn Q) where
  step _ _ _ _ returned := returned

instance {Q : Frame.Run.Node → Prop} : SpineCut (AtReturn Q) where
  cut _ _ _ _ := fun _ eq => by cases eq

/-- Decides conservatively that no path of `f` executes `RET` (through entries in `mask`). -/
def noRet (mask : List Bool) : SFunc → Bool
  | .next _ f => noRet mask f
  | .pcAt _ f => noRet mask f
  | .dest f => noRet mask f
  | .branch f g => noRet mask f && noRet mask g
  | .branchTo f k => noRet mask f && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext _ f => noRet mask f
  | .last _ => true
  | .ret => false
  | .undefined => true

def entriesNoRet (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (noRet mask))

private theorem entry_noRet_of_mask {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesNoRet fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : noRet mask g = true := by
  unfold entriesNoRet at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

theorem SFunc.RunSpine.noRet_some_false {c : Cert} {mask : List Bool}
    {nd mid : Frame.Run.Node} {f : SFunc}
    (hent : entriesNoRet c.prog mask = true)
    (hs : SFunc.RunSpine c nd f (some mid)) (hf : noRet mask f = true) : False := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs with
  | zero _ _ _ _ _ ih =>
    simp only [noRet, Bool.and_eq_true] at hf; exact ih hf.1 hend
  | succ _ _ _ _ _ _ _ ih =>
    simp only [noRet, Bool.and_eq_true] at hf; exact ih hf.2 hend
  | toZero _ _ _ _ _ ih =>
    simp only [noRet, Bool.and_eq_true] at hf; exact ih hf.1 hend
  | toSucc _ _ _ hg _ _ _ _ ih =>
    simp only [noRet, Bool.and_eq_true] at hf
    exact ih (entry_noRet_of_mask hent hf.2 hg) hend
  | last => cases hend
  | next _ _ _ _ _ ih => exact ih hf hend
  | dest _ _ _ _ ih => exact ih hf hend
  | jump _ hg _ _ _ _ ih =>
    simp only [noRet] at hf; exact ih (entry_noRet_of_mask hent hf hg) hend
  | ret => simp only [noRet] at hf; cases hf
  | callHalt => cases hend
  | callRet _ _ _ _ _ _ _ _ _ _ ih2 => exact ih2 hf hend
  | pcAt _ _ _ _ _ _ ih => exact ih hf hend

end Blanc.Lift
