import Blanc.Lift.SpineReturn
import Jaune.WordFacts

/-! # Solidity checked arithmetic on returning paths

The caller needs the natural result and the preserved world. The scratch
memory used to construct an error message need not be preserved. -/

namespace Blanc.Lift.SolcCheckedMath

open Jaune Blanc.Chain

/-- A checked subtraction succeeds only if the debit fits. -/
theorem sub_exact {a b : U256} (valid : a.gtCheck b = 0) :
    (b - a).toNat + a.toNat = b.toNat := by
  have bound : a ≤ b := by
    rw [U256.le_iff_toNat_le_toNat]
    exact Nat.le_of_not_gt fun h => U256.gtCheck_eq_zero_iff.mp valid (U256.lt_of_toNat_lt_toNat h)
  rw [U256.toNat_sub_eq_of_le _ _ bound, Nat.sub_add_cancel (U256.toNat_le_toNat bound)]

/-- Comparing the sum against one summand excludes a wrapped credit. -/
theorem add_exact {a b : U256} (valid : (b + a).ltCheck b = 0) :
    (b + a).toNat = b.toNat + a.toNat := by
  have ge := U256.ltCheck_eq_zero_iff.mp valid
  rw [U256.lt_iff_toNat_lt_toNat, U256.toNat_add, Nat.lowBits] at ge
  have left := U256.toNat_lt b
  have right := U256.toNat_lt a
  have fits : b.toNat + a.toNat < 2 ^ 256 := by
    by_contra over
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at ge
    omega
  rw [U256.toNat_add, Nat.lowBits_eq_of_lt fits]

def finish : SFunc :=
  .dest (.next (.plain (.swap 3)) (.next (.plain (.swap 2)) (.next (.plain .pop)
    (.next (.plain .pop) (.next (.plain .pop) .ret)))))

def credit (bytes : Bytes) (hb : bytes.length ≤ 32) (branch : SFunc) : SFunc :=
  .dest (.next (.push [0] (by decide)) (.next (.plain (.dup 2)) (.next (.plain (.dup 2))
    (.next (.plain .add) (.next (.plain (.dup 3)) (.next (.plain (.dup 1)) (.next (.plain .lt)
    (.next (.plain .iszero) (.next (.push bytes hb) branch)))))))))

def debit (bytes : Bytes) (hb : bytes.length ≤ 32) (fail : SFunc) : SFunc :=
  .dest (.next (.push [0] (by decide)) (.next (.plain (.dup 2)) (.next (.plain (.dup 2))
    (.next (.plain .gt) (.next (.plain .iszero) (.next (.push bytes hb) (.branch fail
      (.dest (.next (.plain .pop) (.next (.plain (.swap 0)) (.next (.plain .sub)
        (.next (.plain (.swap 0)) .ret))))))))))))

def debitMessage (bytes : Bytes) (hb : bytes.length ≤ 32) (fail : SFunc) : SFunc :=
  .dest (.next (.push [0] (by decide)) (.next (.plain (.dup 1)) (.next (.plain (.dup 4))
    (.next (.plain (.dup 4)) (.next (.plain .gt) (.next (.plain .iszero)
    (.next (.push bytes hb) (.branch fail (.dest (.next (.plain .pop) (.next (.plain .pop)
      (.next (.plain .pop) (.next (.plain (.swap 0)) (.next (.plain .sub)
      (.next (.plain (.swap 0)) .ret)))))))))))))))

/-- Postcondition at a call that returns a single value. -/
def Result (fact : Prop) (v : U256) (rest : List U256) (w : World) (mid : Frame.Run.Node) : Prop :=
  fact ∧ mid.start.state.stack = v :: rest ∧ mid.start.state.world = w

variable {c : Cert} {x mid : Frame.Run.Node} {w : World} {a b d : U256} {rest : List U256}
    {bytes : Bytes} {hb : bytes.length ≤ 32} {fail branch : SFunc}

private theorem finish_run {v junk : U256}
    (hs : SFunc.RunSpine c x finish (some mid))
    (hst : x.start.state.stack = v :: junk :: a :: b :: d :: rest)
    (hw : x.start.state.world = w) :
    mid.start.state.stack = v :: rest ∧ mid.start.state.world = w := by
  let Q := fun y : Frame.Run.Node => y.start.state.stack = v :: rest ∧ y.start.state.world = w
  suffices h : AtReturn Q x (some mid) from h mid rfl
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold finish at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro y eq _ stack _ world z same
  cases Option.some.inj (eq.symm.trans same)
  exact ⟨stack, world⟩

def CreditBranch (c : Cert) (branch : SFunc) : Prop :=
  ∃ failed, failed.alwaysHalts = true ∧
    (branch = .branch failed finish ∨
      ∃ j, branch = .branchTo failed j ∧ c.prog[j]? = some finish)

theorem credit_run (form : CreditBranch c branch)
    (hs : SFunc.RunSpine c x (credit bytes hb branch) (some mid))
    (hst : x.start.state.stack = a :: b :: d :: rest)
    (hw : x.start.state.world = w) :
    Result ((b + a).toNat = b.toNat + a.toNat) (b + a) rest w mid := by
  let Q := Result ((b + a).toNat = b.toNat + a.toNat) (b + a) rest w
  suffices h : AtReturn Q x (some mid) from h mid rfl
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold credit at hs
  step_spine_all
  have ok (y : Frame.Run.Node) (passed : ((a + b).ltCheck b).eqCheck 0 ≠ 0)
      (run : SFunc.RunSpine c y finish (some mid))
      (stack : y.start.state.stack = (a + b) :: 0 :: a :: b :: d :: rest)
      (world : y.start.state.world = w) : AtReturn Q y (some mid) := by
    intro z same
    cases Option.some.inj same
    rw [U256.add_comm (xs := a) (ys := b)] at passed stack
    exact ⟨add_exact (U256.eqCheck_ne_zero_iff.mp passed), finish_run run stack world⟩
  obtain ⟨failed, bad, rfl | ⟨j, rfl, found⟩⟩ := form
  · exact cpsStep_branch hs hc hst hm hw
      (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts bad).elim)
      (fun y passed run _ stack _ world => ok y passed run stack world)
  · refine cpsStep_branchTo hs hc hst hm hw
      (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts bad).elim) ?_
    intro y _ passed got run _ stack _ world
    cases Option.some.inj (got.symm.trans found)
    exact ok y passed run stack world

theorem debit_run (bad : fail.alwaysHalts = true)
    (hs : SFunc.RunSpine c x (debit bytes hb fail) (some mid))
    (hst : x.start.state.stack = a :: b :: d :: rest)
    (hw : x.start.state.world = w) :
    Result ((b - a).toNat + a.toNat = b.toNat) (b - a) rest w mid := by
  let Q := Result ((b - a).toNat + a.toNat = b.toNat) (b - a) rest w
  suffices h : AtReturn Q x (some mid) from h mid rfl
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold debit at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts bad).elim) ?_
  intro _ passed hs hc hst hm hw
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro y eq _ stack _ world z same
  cases Option.some.inj (eq.symm.trans same)
  exact ⟨sub_exact (U256.eqCheck_ne_zero_iff.mp passed), stack, world⟩

theorem debitMessage_run {msg : U256} {mask : List Bool}
    (checked : entriesNoRet c.prog mask = true) (bad : noRet mask fail = true)
    (hs : SFunc.RunSpine c x (debitMessage bytes hb fail) (some mid))
    (hst : x.start.state.stack = msg :: a :: b :: d :: rest)
    (hw : x.start.state.world = w) :
    Result ((b - a).toNat + a.toNat = b.toNat) (b - a) rest w mid := by
  let Q := Result ((b - a).toNat + a.toNat = b.toNat) (b - a) rest w
  suffices h : AtReturn Q x (some mid) from h mid rfl
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold debitMessage at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (SFunc.RunSpine.noRet_some_false checked run bad).elim) ?_
  intro _ passed hs hc hst hm hw
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro y eq _ stack _ world z same
  cases Option.some.inj (eq.symm.trans same)
  exact ⟨sub_exact (U256.eqCheck_ne_zero_iff.mp passed), stack, world⟩

/-- The two-argument helper builds its error string in scratch memory before
invoking the three-argument subtraction. -/
def debitViaMessage (returnTag entryTag : Bytes) (hr : returnTag.length ≤ 32)
    (he : entryTag.length ≤ 32) (i : Nat) : SFunc :=
  (.dest
    (.next (.push [0x00] (by decide))
    (.next (.push returnTag hr)
    (.next (.plain (.dup 3))
    (.next (.plain (.dup 3))
    (.next (.push [0x40] (by decide))
    (.next (.plain .mload)
    (.next (.plain (.dup 0))
    (.next (.push [0x40] (by decide))
    (.next (.plain .add)
    (.next (.push [0x40] (by decide))
    (.next (.plain .mstore)
    (.next (.plain (.dup 0))
    (.next (.push [0x1e] (by decide))
    (.next (.plain (.dup 1))
    (.next (.plain .mstore)
    (.next (.push [0x20] (by decide))
    (.next (.plain .add)
    (.next (.push [0x53, 0x61, 0x66, 0x65, 0x4d, 0x61, 0x74, 0x68, 0x3a, 0x20, 0x73, 0x75, 0x62, 0x74,
      0x72, 0x61, 0x63, 0x74, 0x69, 0x6f, 0x6e, 0x20, 0x6f,
      0x76, 0x65, 0x72, 0x66, 0x6c, 0x6f, 0x77, 0x00, 0x00] (by decide))
    (.next (.plain (.dup 1))
    (.next (.plain .mstore)
    (.next (.plain .pop)
    (.next (.push entryTag he) (.callNext i finish))))))))))))))))))))))))

theorem debitViaMessage_run {returnTag entryTag : Bytes} {hr : returnTag.length ≤ 32}
    {he : entryTag.length ≤ 32} {i : Nat} {g : SFunc}
    (found : c.prog[i]? = some g)
    (spec : ∀ {y z : Frame.Run.Node} {msg a b d : U256} {rest : List U256},
      SFunc.RunSpine c y g (some z) →
      y.start.state.stack = msg :: a :: b :: d :: rest → y.start.state.world = w →
      Result ((b - a).toNat + a.toNat = b.toNat) (b - a) rest w z)
    (hs : SFunc.RunSpine c x (debitViaMessage returnTag entryTag hr he i) (some mid))
    (hst : x.start.state.stack = a :: b :: d :: rest)
    (hw : x.start.state.world = w) :
    Result ((b - a).toNat + a.toNat = b.toNat) (b - a) rest w mid := by
  let Q := Result ((b - a).toNat + a.toNat = b.toNat) (b - a) rest w
  suffices h : AtReturn Q x (some mid) from h mid rfl
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold debitViaMessage at hs
  step_spine_all
  cases hs with
  | callRet _ _ got _ _ pb subrun _ cont =>
    cases Option.some.inj (got.symm.trans found)
    have stack := pb.stack_eq
    rw [hst, List.singleton_append] at stack
    obtain ⟨exactSub, returned, world⟩ := spec subrun (List.cons.inj stack).2.symm (pb.world_eq.trans hw)
    intro z same
    cases Option.some.inj same
    exact ⟨exactSub, finish_run cont returned world⟩

end Blanc.Lift.SolcCheckedMath
