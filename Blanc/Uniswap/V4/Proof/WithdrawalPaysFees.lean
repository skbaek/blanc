import Blanc.Uniswap.V4.Proof.WithdrawalPaysRemoval
import Blanc.Uniswap.V4.Proof.FeesOwedThrough
import Blanc.Uniswap.V4.Proof.FeesOwedReplyBridges
import Blanc.Uniswap.V4.Proof.WithdrawalJoinHeadlinePremises

/-!
# What the withdrawal's removal is owed, from the reading

The fourth clause of `PaidFromReading` (`v4_withdrawal_pays_headline`): on each side, what the
position is owed for the amount where the removal starts is the principal there plus the growth
read and what the moments in between credited, times the liquidity read, over `2^128`.

* `readsPoolIn_of_calls_nil`: a call that made no call reads the pool where it starts; so the
  removal, which makes none (`Lp.RemovalCallIs`), is the moment whose world is where it starts.
* `Lp.RemovalCallIs.paid_fees`: the fourth clause. The moments through the transaction form a
  chain (`momentsThrough_momentChain_as_read`, from the hash premise `CertainThroughout`); over it
  the fee statement's clauses 1 and 3 hold (`feesOwed_of_momentChain`), so an undisturbed position
  keeps its liquidity and accrues what the moments credit (`accrue_undisturbed_of_clauses`). The
  position where the removal starts is the one read (`Lp.RemovalCallIs` and integrity's `same`).
  That no liquidity call on the position is among the moments in between (`Undisturbed`, the
  second clause) is taken as a premise.
* `paidFromReading_of_undisturbed`: `PaidFromReading`, its four clauses together, given the
  second.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- A list of items with no call at its own level has no first call. -/
theorem firstCall_of_calls_nil : ∀ {L : List Item}, calls L = [] → firstCall L = none
  | [], _ => rfl
  | .step _ :: rest, h => firstCall_of_calls_nil (L := rest) h
  | .call _ _ _ :: _, h => by cases h

/-- **A call whose code made no call reads the pool where it starts.** -/
theorem readsPoolIn_of_calls_nil {call : Call} {inside : List Item} (h : calls inside = []) :
    readsPoolIn call inside = call.start := by
  unfold readsPoolIn poolReadIn beforeCallback
  rw [firstCall_of_calls_nil h]
  cases beforeSelOf call <;> rfl

/-- **The fourth clause of `PaidFromReading`.** For the withdrawal's removal (`Lp.RemovalCallIs`
at the world `W0` where the position is the one read at the end of block `readAt`, integrity's
`same`), the moment `count` moments after the reading among the moments through the transaction,
with no liquidity call on the position in between (`undisturbed`): on each side, the moments in
between credit an outcome `ok credited`, and what the position is owed for the amount where the
removal starts is the principal there plus the growth read and `credited` together, times the
liquidity read, over `2^128`. -/
theorem Lp.RemovalCallIs.paid_fees {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {read W0 : World}
    (forks : UnderManagerForks hist)
    (readWorld : ReadAndWorld hist freshAt posmFreshAt readAt held read)
    (certain : CertainThroughout hist readAt landing execution held)
    (admits : AdmittedNext landing tx admitted) (run : IsRunAs landing tx admitted execution)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) W0)
    (distinct : held.pool.currency0 ≠ held.pool.currency1)
    (is : Lp.RemovalCallIs held ask W0 (executionDid execution))
    {count : Nat} {removal : PoolOp}
    (atRemoval : (momentsThrough hist held.pool freshAt landing execution)[
      blockEndPlace hist held.pool freshAt readAt + count]? = some (.op removal))
    (only : liquidityCallsIn (executionDid execution) =
      [⟨removal.call, removal.inside, removal.after⟩])
    (undisturbed : Undisturbed (momentsThrough hist held.pool freshAt landing execution)
      (Lp.position read held.t) (blockEndPlace hist held.pool freshAt readAt) count) :
    ∀ side : Side, ∃ credited,
      creditedFrom (momentsThrough hist held.pool freshAt landing execution)
        (Lp.position read held.t) side (blockEndPlace hist held.pool freshAt readAt) count =
          .ok credited ∧
      Lp.owed removal.call.start held.t ask.amount side.idx =
        Blanc.CL.principalDown side.idx ask.amount (Lp.position read held.t).lo
            (Lp.position read held.t).hi
            (sqrtPrice removal.call.start (Lp.position read held.t).key)
            (tick removal.call.start (Lp.position read held.t).key) +
          (accruedGrowth read (Lp.position read held.t) side + credited).toNat * held.liquidity /
            2 ^ 128 := by
  obtain ⟨readEnds, -, atRead⟩ := readWorld
  obtain ⟨inRead, readIs⟩ := atRead
  subst readIs
  obtain ⟨⟨⟨fresh, -⟩, le, -⟩, ⟨inHist, -, -, pool, liquidity, -⟩, holds, -⟩ := readEnds
  obtain ⟨-, -, quiet, -, -, position, -⟩ := is _ only
  have positionStart : Lp.position removal.call.start held.t =
      Lp.position (stateWorld hist.runs[readAt].post.state) held.t :=
    position.trans (same inHist).2.1
  have reads : removal.reads = removal.call.start := readsPoolIn_of_calls_nil quiet
  obtain ⟨S, listed, preApart, chain⟩ := momentsThrough_momentChain_as_read forks fresh landing
    (Lp.landing_rootsOK landing) admits run (certain.2 inHist).1
  rw [pool] at chain
  have atPlace := momentsOnPool_blockEndPlace hist held.pool freshAt readAt le inHist
  have startAt : (momentsThrough hist held.pool freshAt landing execution)[
      blockEndPlace hist held.pool freshAt readAt]? =
        some (.blockEnd hist.runs[readAt].post.state) := by
    unfold momentsThrough
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atPlace).1]
    exact atPlace
  have holdsRead : 0 < positionLiquidity (stateWorld hist.runs[readAt].post.state)
      (Lp.position (stateWorld hist.runs[readAt].post.state) held.t) := by
    change 0 < Lp.liquidity _ _
    rw [liquidity]
    exact holds
  have keyStart : Lp.poolKey removal.call.start held.t = held.pool :=
    (congrArg Pos.key positionStart).trans pool
  intro side
  obtain ⟨liquidityIs, -, step⟩ := feesOwed_of_momentChain fresh.2 preApart chain pool listed side
  obtain ⟨liquidityLater, credited, creditedIs, growthIs⟩ :=
    accrue_undisturbed_of_clauses liquidityIs step startAt holdsRead count (.op removal) atRemoval
      undisturbed
  simp only [Moment.state, reads] at liquidityLater growthIs
  let reading := stateWorld hist.runs[readAt].post.state
  let x := Lp.position reading held.t
  change positionLiquidity removal.call.start x = positionLiquidity reading x at liquidityLater
  change accruedGrowth removal.call.start x side = accruedGrowth reading x side + credited at growthIs
  refine ⟨credited, creditedIs, ?_⟩
  rw [Lp.owed_eq_principal_add, Lp.feesOwed_eq_feesOwed side (by rw [keyStart]; exact distinct)]
  unfold Lp.principal feesOwed
  rw [positionStart, growthIs, liquidityLater]
  have liquidityRead : positionLiquidity (stateWorld hist.runs[readAt].post.state)
      (Lp.position (stateWorld hist.runs[readAt].post.state) held.t) = held.liquidity := liquidity
  rw [liquidityRead]

/-- **The withdrawal pays what the reading and the moments since say** (`PaidFromReading`), given
its second clause. For the withdrawal made in the transaction's call (`WithdrawnIn`) and its
removal (`Lp.RemovalCallIs` at the world `W0` where the position is the one read, integrity's
`same`): the removal is some number of moments after the reading
(`removal_place_of_removalCallIs`); where it starts the liquidity is the liquidity read
(`Lp.RemovalCallIs.liquidity_read`); and what it is owed is the principal there plus the fees from
the reading (`Lp.RemovalCallIs.paid_fees`).

`undisturbed` is the second clause, taken as a premise: for the removal's first place among the
moments after the reading, no liquidity call on the position is among the moments between the
reading and it. -/
theorem paidFromReading_of_undisturbed {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    {read W0 : World}
    (forks : UnderManagerForks hist)
    (readWorld : ReadAndWorld hist freshAt posmFreshAt readAt held read)
    (certain : CertainThroughout hist readAt landing execution held)
    (admits : AdmittedNext landing tx admitted) (run : IsRunAs landing tx admitted execution)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) W0)
    (distinct : held.pool.currency0 ≠ held.pool.currency1)
    (withdrawn : WithdrawnIn books held ask execution.settled (executionDid execution))
    (is : Lp.RemovalCallIs held ask W0 (executionDid execution))
    (undisturbed : ∀ (count : Nat) (removal : PoolOp),
      (momentsThrough hist held.pool freshAt landing execution)[
        blockEndPlace hist held.pool freshAt readAt + count]? = some (.op removal) →
      (∀ k < count, (momentsThrough hist held.pool freshAt landing execution)[
        blockEndPlace hist held.pool freshAt readAt + k]? ≠ some (.op removal)) →
      liquidityCallsIn (executionDid execution) = [⟨removal.call, removal.inside, removal.after⟩] →
      Undisturbed (momentsThrough hist held.pool freshAt landing execution)
        (Lp.position read held.t) (blockEndPlace hist held.pool freshAt readAt) count) :
    PaidFromReading held ask read (momentsThrough hist held.pool freshAt landing execution)
      (blockEndPlace hist held.pool freshAt readAt) (executionDid execution) := by
  obtain ⟨⟨⟨-, le, -⟩, ⟨inHist, -⟩, -⟩, -⟩ := id readWorld
  obtain ⟨count0, removal, atRemoval0, only⟩ :=
    removal_place_of_removalCallIs (landing := landing) le inHist withdrawn is
  classical
  have placed : ∃ n, (momentsThrough hist held.pool freshAt landing execution)[
      blockEndPlace hist held.pool freshAt readAt + n]? = some (.op removal) := ⟨count0, atRemoval0⟩
  have atRemoval := Nat.find_spec placed
  have quiet := undisturbed (Nat.find placed) removal atRemoval
    (fun k lt => Nat.find_min placed lt) only
  refine ⟨Nat.find placed, removal, ⟨atRemoval, only⟩, quiet, ?_, ?_⟩
  · exact is.liquidity_read (r := ⟨removal.call, removal.inside, removal.after⟩) only
      readWorld.1 same
  · exact is.paid_fees forks readWorld certain admits run same distinct atRemoval only quiet

end Blanc.V4.Headline
