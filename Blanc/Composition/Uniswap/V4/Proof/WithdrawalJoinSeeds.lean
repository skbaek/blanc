import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinTxParts
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinRecord
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinTx
import Blanc.Uniswap.V4.Proof.OwedCodeRoot
import Blanc.Chain.CodePersists

/-!
# The withdrawal's words and the code it meets, from the headline's parts

The join of a withdrawal (`withdrawal_join_of_frame_books`) asks that the seeds track the position
manager's two delta words and the bitmap words of the range's ticks, and the transaction's join
(`v4_withdrawn_of_sends`) asks that both contracts hold their code where the block's next
transaction starts. Here:

* `Lp.flipWordPos_aligned`: the word position `flipTick` computes is the model's
  (`TickBitmap.position` of the compressed tick) for an aligned tick;
* `Lp.withdrawalWords_mem`: so the four words `ManagerSlotsApart` watches for a withdrawal are the
  ones the join asks the seeds to hold, for a booked position;
* `Lp.landing_code`, `Lp.managerInPlace_of_fresh`, `Lp.posmInPlace_of_fresh`: code read at a block's
  end is there where the next transaction starts (`blockInProgress_code_cancun`);
* `Lp.call_code_of_now`, `Lp.tokenAtCallback`: code the history ends with is there at the
  transaction's call, so a token whose accounts hold code (`BookReadsApart`) keeps its layout and
  code at the world the removal's callback starts in.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof

/-! ## The bitmap words -/

/-- **`flipTick`'s word position is the model's.** For an aligned tick and a positive spacing (both
`int24`), the word position the manager's bytecode computes (`sdiv`, then an arithmetic shift by
8) is the first part of `TickBitmap.position` of `TickBitmap.compress`. -/
theorem Lp.flipWordPos_aligned (tick spacing : TickIndex) (one : 1 ≤ spacing.val)
    (aligned : tick.val % spacing.val = 0) :
    (PoolManager.flipWordPos (PoolManager.intW tick.val) (PoolManager.intW spacing.val)).toInt =
      (Blanc.CL.TickBitmap.position (Blanc.CL.TickBitmap.compress tick.val spacing.val)).1 := by
  have two : Bytes.toU256 [2] = (2 : U256) := by decide
  have ht : ((Bytes.toU256 [2]).signextend (PoolManager.intW tick.val)).toInt = tick.val := by
    rw [two]
    exact congrArg Subtype.val (PoolManager.tickOf_intW tick)
  have hs : ((Bytes.toU256 [2]).signextend (PoolManager.intW spacing.val)).toInt = spacing.val := by
    rw [two]
    exact congrArg Subtype.val (PoolManager.tickOf_intW spacing)
  unfold PoolManager.flipWordPos PoolManager.flipCompressed Blanc.CL.TickBitmap.position
  rw [U256.toInt_arithmeticShiftRight, U256.toInt_sdiv, ht, hs, ite_eq_right (by omega),
    Blanc.CL.TickBitmap.compress_of_pos _ (by omega),
    Int.tdiv_eq_ediv_of_dvd (Int.dvd_of_emod_eq_zero aligned)]

/-- **The words a withdrawal touches are seeds**, in the form the join asks: where the seeds list
the words that hold a booked position, they hold the position manager's delta words in the pool's
two currencies and the bitmap words (as `flipTick` computes them) of the range's two ticks. -/
theorem Lp.withdrawalWords_mem {W : World} {t : U256} {S : List Bytes}
    (words : ∀ x ∈ Lp.positionWords W t, x ∈ S) (booked : PositionBooked W (Lp.position W t)) :
    deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S ∧
      deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S ∧
      bitmapPre (Lp.poolKey W t)
        (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).lo.val)
          (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S ∧
      bitmapPre (Lp.poolKey W t)
        (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).hi.val)
          (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S := by
  have mem : ∀ x ∈ Lp.withdrawalWords W t, x ∈ S :=
    fun x member => words x (List.mem_append_right _ member)
  have lower := Lp.flipWordPos_aligned (Lp.position W t).lo (Lp.poolKey W t).tickSpacing
    booked.spacing booked.lowerAligned
  have upper := Lp.flipWordPos_aligned (Lp.position W t).hi (Lp.poolKey W t).tickSpacing
    booked.spacing booked.upperAligned
  rw [lower, upper]
  exact ⟨mem _ List.mem_cons_self, mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))⟩

/-! ## The code where the transaction starts -/

/-- **Code read at a block's end is there where the block's next transaction starts**, for
nonempty code that is not a delegation designator, the history and the block in progress under the
manager's forks. -/
theorem Lp.landing_code {hist : History} (landing : BlockInProgress hist)
    (forks : UnderManagerForks hist) {a : Address} {code : ByteArray} (hsize : code.size ≠ 0)
    (hnd : ¬ isValidDelegation code) {j : Nat} (hj : j < hist.runs.length)
    (hc : hist.runs[j].post.state.getCode a = code) : landing.state.getCode a = code :=
  blockInProgress_code_cancun hist (fun r member => codePersistsFork_of_mem (forks r member))
    hsize hnd j hj hc (codePersistsFork_of_mem landing.fork_mem) landing.preRan landing.txsRan

/-- **The manager is in place where the block's next transaction starts**, from its reading
fresh at the end of block `freshAt`. -/
theorem Lp.managerInPlace_of_fresh {hist : History} {freshAt : Nat} (landing : BlockInProgress hist)
    (forks : UnderManagerForks hist) (fresh : FreshAtBlockEnd hist freshAt) :
    landing.state.getCode manager = managerCode :=
  Lp.landing_code landing forks managerCode_size_ne Owed.managerCode_not_designator fresh.1 fresh.2.1

/-- The position manager's runtime is not a delegation designator. -/
theorem Posm.code_not_delegation : ¬ isValidDelegation Posm.code :=
  fun h => absurd h.1 (by decide +kernel)

/-- **The position manager is in place where the block's next transaction starts**, from its
reading fresh at the end of block `posmFreshAt`. -/
theorem Lp.posmInPlace_of_fresh {hist : History} {posmFreshAt : Nat}
    (landing : BlockInProgress hist) (forks : UnderManagerForks hist)
    (fresh : PosmFreshAtBlockEnd hist posmFreshAt) :
    landing.state.getCode Posm.addr = Posm.code :=
  Lp.landing_code landing forks Posm.code_size_ne Posm.code_not_delegation fresh.1 fresh.2.1

/-! ## The code at the transaction's call -/

/-- **Code the history ends with is there at the transaction's call**, for nonempty code that is
not a delegation designator, the block in progress under the manager's forks. -/
theorem Lp.call_code_of_now {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (run : IsRunAs landing tx admitted execution) {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hc : hist.now.state.getCode a = code) :
    execution.running.state.world.state.getCode a = code := by
  obtain ⟨prep, f, ⟨hprep, refund, htop⟩, hex⟩ := run
  have rules := codePersistsFork_of_mem landing.fork_mem
  have pre := body_code_cancun hsize hnd rules.1 rules.2 hc landing.preRan
  exact prepared_call_code hsize hnd rules.1
    (body_code_cancun hsize hnd rules.1 rules.2 pre landing.txsRan) hprep htop hex

/-- **A token whose accounts hold code keeps its layout and code where the removal's callback
starts.** From `BookReadsApart`: its accounts hold code that is no delegation designator where the
history ends, so they hold it at the transaction's call (`Lp.call_code_of_now`), and the
manager's lock writes leave them alone (`Lp.tokenLayout_of_coded`). -/
theorem Lp.tokenAtCallback {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {B : RuleBook} (reads : BookReadsApart B hist) (run : IsRunAs landing tx admitted execution)
    (a : Address) :
    (∀ b ∈ B.token.reads ++ B.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld execution.running.state.world a).state.Protected b) ∧
    ((Lp.callbackWorld execution.running.state.world a).state.get B.token.addr).code.size ≠ 0 := by
  have coded : ∀ b ∈ B.token.addr :: (B.token.reads ++ B.allowanceReads),
      (execution.running.state.world.state.get b).code.size ≠ 0 := by
    intro b member
    obtain ⟨-, -, size, nd⟩ := reads b member
    change (execution.running.state.world.state.getCode b).size ≠ 0
    rw [Lp.call_code_of_now run size nd rfl]
    exact size
  exact Lp.tokenLayout_of_coded a
    (fun b member => ⟨(reads b (List.mem_cons_of_mem _ member)).1.symm,
      coded b (List.mem_cons_of_mem _ member)⟩)
    (coded _ List.mem_cons_self)

end Blanc.V4
