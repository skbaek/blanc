import Blanc.Lift.SolcStringStore
import Blanc.Lift.StorePrefixStack

/-! # Bounds supplied by the Solidity 0.6 dynamic calldata decoder

A string can be the first dynamic argument or follow an array of words.
Both paths use the same offset, length and end checks. -/

namespace Blanc.Lift.SolcStringDecode

open Jaune Blanc.Chain SolcStringStore
open Blanc.Lift.SolcPush (tag byte)

abbrev Label := UInt8 × UInt8

structure Dynamic where
  offset : Label
  length : Label
  dataTag : Label

structure Wrapper where
  ret : Label
  first : Label
  arg : Dynamic
  dest : Label
  index : Nat

def reject : SFunc := .next (byte 0) (.next (.plain (.dup 0)) (.last .revert))

def cap : NextOp := .push [1, 0, 0, 0, 0] (by decide)

def readLength (t : Dynamic) (width : UInt8) (tail : SFunc) : SFunc :=
  .dest (.next (.plain (.dup 0)) (.next (.plain .calldataload) (.next (.plain (.swap 0))
    (.next (byte 32) (.next (.plain .add) (.next (.plain (.swap 1)) (.next (.plain (.dup 4))
    (.next (byte width) (.next (.plain (.dup 3)) (.next (.plain .mul) (.next (.plain (.dup 4))
    (.next (.plain .add) (.next (.plain .gt) (.next cap (.next (.plain (.dup 3))
    (.next (.plain .gt) (.next (.plain .or) (.next (.plain .iszero)
    (.next (tag t.dataTag) (.branch reject tail))))))))))))))))))))

def readOffset (t : Dynamic) (width : UInt8) (tail : SFunc) : SFunc :=
  .dest (.next (.plain (.dup 2)) (.next (.plain .add) (.next (.plain (.dup 3))
    (.next (byte 32) (.next (.plain (.dup 2)) (.next (.plain .add)
    (.next (.plain .gt) (.next (.plain .iszero) (.next (tag t.length)
    (.branch reject (readLength t width tail)))))))))))

def checkOffset (t : Dynamic) (width : UInt8) (tail : SFunc) : SFunc :=
  .next (.plain .calldataload) (.next cap (.next (.plain (.dup 1)) (.next (.plain .gt)
    (.next (.plain .iszero) (.next (tag t.offset) (.branch reject (readOffset t width tail)))))))

def enter (w : Wrapper) : SFunc :=
  .dest (.next (.plain .pop) (.next (.plain (.swap 0)) (.next (.plain (.swap 2))
    (.next (.plain .pop) (.next (.plain (.swap 0)) (.next (.plain .pop)
    (.next (tag w.dest) (.callNext w.index (.dest (.last .stop))))))))))

def second (t : Dynamic) (tail : SFunc) : SFunc :=
  .dest (.next (.plain (.swap 1)) (.next (.plain (.swap 3)) (.next (.plain (.swap 0))
    (.next (.plain (.swap 2)) (.next (.plain (.swap 0)) (.next (.plain (.swap 1))
    (.next (byte 32) (.next (.plain (.dup 1)) (.next (.plain .add) (.next (.plain (.swap 0))
    (checkOffset t 1 tail)))))))))))

def first (w : Wrapper) (size width : UInt8) (tail : SFunc) : SFunc :=
  .dest (.next (tag w.ret) (.next (byte 4) (.next (.plain (.dup 0))
    (.next (.plain .calldatasize) (.next (.plain .sub) (.next (byte size)
    (.next (.plain (.dup 1)) (.next (.plain .lt) (.next (.plain .iszero) (.next (tag w.first)
    (.branch reject (.dest (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain (.swap 0)) (.next (byte 32) (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain (.dup 1)) (checkOffset w.arg width tail))))))))))))))))))))

def one (w : Wrapper) := first w 32 1 (enter w)

def two (w : Wrapper) (t : Dynamic) := first w 64 32 (second t (enter w))

variable {o : SpineOrigin} {w : Wrapper} {t : Dynamic} {c : Cert} {P : Frame.Run.Node → Prop}
    {x : Frame.Run.Node} {e : Option Frame.Run.Node} {mask : List Bool} {tail : SFunc}
    {width : UInt8} {rest : List U256}

private theorem bounded {n : U256} (valid : (n.gtCheck (Nat.toU256 (2 ^ 32))).eqCheck 0 ≠ 0) :
    n.toNat ≤ 2 ^ 32 := by
  have h := U256.gtCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp valid)
  rw [U256.lt_iff_toNat_lt_toNat] at h
  exact Nat.le_of_not_gt h

/-- The combined length and end check limits the decoded payload to 2^32 units. -/
theorem boundedLength {n other : U256}
    (valid : (U256.or (n.gtCheck (Nat.toU256 (2 ^ 32))) other).eqCheck 0 ≠ 0) :
    n.toNat ≤ 2 ^ 32 := by
  have h := congrArg U256.toNat (U256.eqCheck_ne_zero_iff.mp valid)
  rw [U256.toNat_or, U256.toNat_zero, Nat.or_eq_zero_iff] at h
  apply bounded
  exact U256.eqCheck_ne_zero_iff.mpr (by apply U256.toNat_inj; exact h.1)

def Decoded (c : Cert) (o : SpineOrigin) (P : Frame.Run.Node → Prop) (tail : SFunc)
    (e : Option Frame.Run.Node) (rest : List U256) : Prop :=
  ∀ y next len ptr stop, SFunc.RunPrefix c y tail e →
    y.start.state.stack = next :: len :: ptr :: 4 :: stop :: rest →
    len.toNat ≤ 2 ^ 32 → ptr.toNat ≤ 2 ^ 32 + 36 → LocatedStores o P y e

private theorem dynamicStores {off next stop : U256}
    (quiet : entriesNoSStore c.prog mask = true)
    (hs : SFunc.RunPrefix c x (checkOffset t width tail) e)
    (hst : x.start.state.stack = off :: next :: 4 :: stop :: rest)
    (k : Decoded c o P tail e rest) : LocatedStores o P x e := by
  have : SpineStep (fun n e => LocatedStores o P n e) := inferInstanceAs (SpineStep (LocatedStores o P))
  have : SpineCut (fun n e => LocatedStores o P n e) := inferInstanceAs (SpineCut (LocatedStores o P))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold checkOffset at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ _ => StoresToReturn.quiet quiet run rfl) ?_
  intro y valid hs hc hst hm hw
  have bound := bounded valid
  unfold readOffset at hs
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ _ => StoresToReturn.quiet quiet run rfl) ?_
  intro z _ hs hc hst hm hw
  unfold readLength at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ _ => StoresToReturn.quiet quiet run rfl) ?_
  intro a valid hs _ stack _ _
  refine k _ _ _ _ _ hs stack (boundedLength valid) ?_
  change ((32 : U256) + (4 + _)).toNat ≤ 2 ^ 32 + 36
  rw [U256.toNat_add, U256.toNat_add, show (32 : U256).toNat = 32 from rfl,
    show (4 : U256).toNat = 4 from rfl, Nat.lowBits, Nat.lowBits]
  apply Nat.le_trans (Nat.mod_le _ _)
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mod_le _ _) _)
  omega

private theorem firstStores {size : UInt8}
    (quiet : entriesNoSStore c.prog mask = true)
    (hs : SFunc.RunPrefix c x (first w size width tail) e)
    (hst : x.start.state.stack = rest)
    (k : ∀ ret, Decoded c o P tail e (ret :: rest)) : LocatedStores o P x e := by
  have : SpineStep (fun n e => LocatedStores o P n e) := inferInstanceAs (SpineStep (LocatedStores o P))
  have : SpineCut (fun n e => LocatedStores o P n e) := inferInstanceAs (SpineCut (LocatedStores o P))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold first at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ _ => StoresToReturn.quiet quiet run rfl) ?_
  intro y _ hs hc hst hm hw
  iterate 8 step_spine
  exact dynamicStores quiet hs hst (k _)

/-- The application obligation at the decoded internal call. -/
def AtString (c : Cert) (o : SpineOrigin) (P : Frame.Run.Node → Prop) (g : SFunc)
    (n : Nat) : Prop :=
  ∀ y endN len ptr rest, SFunc.RunPrefix c y g endN →
    y.start.state.stack = len :: ptr :: rest → n ≤ rest.length → len.toNat ≤ 2 ^ 32 →
    ptr.toNat ≤ 2 ^ 32 + 36 →
    (∀ mid, endN = some mid → SFunc.RunPrefix c mid (.dest (.last .stop)) none) →
    LocatedStores o P y endN

private theorem enterStores {g : SFunc} {n : Nat}
    (found : c.prog[w.index]? = some g)
    (body : AtString c o P g n) (enough : n ≤ rest.length) :
    Decoded c o P (enter w) none rest := by
  have : SpineStep (fun n e => LocatedStores o P n e) := inferInstanceAs (SpineStep (LocatedStores o P))
  have : SpineCut (fun n e => LocatedStores o P n e) := inferInstanceAs (SpineCut (LocatedStores o P))
  intro y _ len ptr _ hs hst small safe
  have hc : y.start.context = y.start.context := rfl
  have hm : y.start.state.memory.ByteEq y.start.state.memory := fun _ => rfl
  have hw : y.start.state.world = y.start.state.world := rfl
  unfold enter at hs
  step_spine_all
  intro loc
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | callHalt _ got hop next pb sub =>
    cases Option.some.inj (got.symm.trans found)
    have input := pb.stack_eq
    rw [hst, List.singleton_append] at input
    exact SpineStep.step hop rfl (by intro h; cases h) next
      (body _ _ len ptr rest sub (List.cons.inj input).2.symm enough small safe
        (fun _ eq => by cases eq) (loc.next next))
  | callRet _ _ got hop next pb sub _ cont =>
    cases Option.some.inj (got.symm.trans found)
    have input := pb.stack_eq
    rw [hst, List.singleton_append] at input
    refine SpineStep.step hop rfl (by intro h; cases h) next ?_
    intro after
    apply body _ _ len ptr rest sub (List.cons.inj input).2.symm enough small safe
      (fun _ eq => by cases Option.some.inj eq; exact cont) (loc.next next)
    intro mid eq
    cases Option.some.inj eq
    cases cont with
    | cut hop last => exact (SpineCut.cut hop rfl (by intro h; cases h) last : StoresToReturn P _ none) after
    | dest hop next _ tail =>
      exact (SpineStep.step hop rfl (by intro h; cases h) next (StoresToReturn.halt tail)) after

theorem oneStores {g : SFunc}
    (quiet : entriesNoSStore c.prog mask = true)
    (found : c.prog[w.index]? = some g) (body : AtString c o P g 1)
    (hs : SFunc.RunPrefix c x (one w) none) : LocatedStores o P x none :=
  firstStores quiet hs rfl fun _ => enterStores found body (Nat.succ_le_succ (Nat.zero_le _))

theorem twoStores {g : SFunc}
    (quiet : entriesNoSStore c.prog mask = true)
    (found : c.prog[w.index]? = some g) (body : AtString c o P g 3)
    (hs : SFunc.RunPrefix c x (two w t) none) : LocatedStores o P x none := by
  have : SpineStep (fun n e => LocatedStores o P n e) := inferInstanceAs (SpineStep (LocatedStores o P))
  have : SpineCut (fun n e => LocatedStores o P n e) := inferInstanceAs (SpineCut (LocatedStores o P))
  refine firstStores quiet hs rfl ?_
  intro ret y _ _ _ _ hs hst _ _
  have hc : y.start.context = y.start.context := rfl
  have hm : y.start.state.memory.ByteEq y.start.state.memory := fun _ => rfl
  have hw : y.start.state.world = y.start.state.world := rfl
  unfold second at hs
  iterate 11 step_spine
  exact dynamicStores quiet hs hst (enterStores found body (by simp only [List.length_set, List.length_cons]; omega))

end Blanc.Lift.SolcStringDecode
