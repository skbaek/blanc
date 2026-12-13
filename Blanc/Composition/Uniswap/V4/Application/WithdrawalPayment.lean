import Blanc.Composition.Uniswap.V4.Application.WithdrawalTrace
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPaysHeadline
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRequestEnvelope
import Blanc.Composition.Uniswap.V4.Proof.RulesOverMoves

/-! # Applying the payment theorem to a specified execution -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- Admission and preparation fix the frame, hence also its execution. -/
theorem IsRun.unique {hist : History} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {x y : TopLevel.Execution} (hx : IsRun landing tx x) (hy : IsRun landing tx y) : x = y := by
  obtain ⟨a, ha, p, ⟨m, state⟩, ⟨prep, _, frame⟩, run⟩ := hx
  obtain ⟨b, hb, q, ⟨n, state'⟩, ⟨prep', _, frame'⟩, run'⟩ := hy
  cases admittedNext_unique ha hb
  cases Except.ok.inj (prep.symm.trans prep')
  cases frame.symm.trans frame'
  exact Option.some.inj (run.symm.trans run')

open Classical in
/-- Each retained removal was attempted at the same starting world. -/
theorem attempted_removal_of_kept {root c : CallMade}
    (member : c ∈ liquidityCallsIn root.kept) :
    ∃ d ∈ liquidityCallsIn root.attempt, d.call = c.call := by
  rw [liquidityCallsIn, contractCalls_eq] at member
  obtain ⟨listed, selected⟩ := List.mem_filter.mp member
  have triedCall : ∃ d ∈ callsAmong (ownCalls [root.attempt]), d.call = c.call := by
    unfold CallMade.kept at listed
    rw [callsAmong_ownCalls_call] at listed
    unfold CallMade.attempt
    rw [callsAmong_ownCalls_call]
    rcases List.mem_cons.mp listed with rfl | later
    · exact ⟨_, List.mem_cons_self, rfl⟩
    rcases List.mem_append.mp later with inner | tail
    · split at inner
      · rename_i ours
        obtain ⟨d, seen, same, _⟩ := callsAmong_ownCalls_keeping_ours _ c inner
        rw [ite_eq_left ours]
        exact ⟨d, List.mem_cons_of_mem _ (List.mem_append_left _ seen), same⟩
      · cases inner
    · rw [ownCalls] at tail
      cases tail
  obtain ⟨d, seen, same⟩ := triedCall
  have chosen : d ∈ liquidityCallsIn root.attempt := by
    rw [liquidityCallsIn, contractCalls_eq]
    exact List.mem_filter.mpr ⟨seen, by rw [same]; exact selected⟩
  exact ⟨d, chosen, same⟩

/-- Signed minima checked on the attempted calls still hold after rollback. -/
theorem MinimaMet.kept {held : Holding} {ask : Ask} {root : CallMade}
    (met : MinimaMet held ask root.attempt) : MinimaMet held ask root.kept := by
  intro c member
  obtain ⟨d, chosen, same⟩ := attempted_removal_of_kept member
  have result := met d chosen
  rw [same] at result
  exact result

/-- A positive signed minimum on the ether side gives a successful payment
to the named recipient of at least that many wei. -/
theorem Withdrawn.ether_of_minimum {hist : History} {landing : BlockInProgress hist}
    {execution : TopLevel.Execution} {held : Holding} {ask : Ask} {books : RuleBooks}
    {tx : Jaune.Transaction} (paid : Withdrawn books held ask landing tx execution)
    (met : MinimaMet held ask (attempt execution)) (ether : held.pool.currency0 = 0)
    (positive : 0 < ask.min0.val) :
    ∃ c ∈ paymentsIn (executionDid execution), ∃ amount,
      ask.min0.val ≤ amount ∧ PaysEther c ask.recipient amount := by
  obtain ⟨_, _, removal, ⟨⟨out, gas, sg, sub, tr, success⟩, _⟩, only, payments, _⟩ := paid
  have kept : MinimaMet held ask (executionDid execution) := by
    rw [← withdrawal_ownCall_kept_eq_executionDid execution (by rw [success]; rfl)]
    exact MinimaMet.kept (root := (ownCall execution).made) met
  have lower := (kept removal (by rw [only]; exact List.mem_singleton_self _)).1
  have bound : ask.min0.val ≤ Lp.owed removal.call.start held.t ask.amount Side.token0.idx := by
    rw [Lp.owed_eq_principal_add]
    exact Nat.le_trans lower (Nat.le_add_right _ _)
  have owes := Nat.lt_of_lt_of_le positive bound
  unfold PaidAsOwedAt Lp.owedSides at payments
  rw [List.filter_cons, ite_eq_left (decide_eq_true owes)] at payments
  obtain ⟨c, tail, first, _, shape⟩ := List.forall₂_cons_left_iff.mp payments
  refine ⟨c, by rw [shape]; exact List.mem_cons_self, _, bound, ?_⟩
  rw [Pays, ite_eq_left (show currencyOf held.pool .token0 = 0 from ether)] at first
  exact first

/-- Use the call observations for the actual execution. The reading, transaction,
currency, price and storage premises remain explicit. -/
theorem withdrawalPays_of_call_trace {hist : History} {freshAt posmFreshAt readAt : Nat}
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (held : Holding)
    (ask : Ask) (choice : Lp.TxChoice) (sig : Lp.Signature) (books : RuleBooks)
    (forks : UnderManagerForks hist)
    (reading : ReadForPayment hist freshAt posmFreshAt readAt held)
    (sent : Lp.SendsWith Lp.walkFigure landing held ask choice sig)
    (observed : IsRun landing (Lp.withdrawalTx landing held ask choice sig) execution)
    (last : readAt + 1 = hist.runs.length) (quiet : SystemCodesQuiet hist)
    (earlier : NoPositionManagerCalls (txsDid landing))
    (outside : ∀ c ∈ contractCalls [attempt execution], ¬ Lp.Ours c.call.message.context →
      NoPositionManagerCalls c.inside)
    (senders : ∀ made inside after, Item.call made inside after ∈ everywhere [attempt execution] →
      Lp.RunsPosm made.message.context → sentBy made = held.owner ∨ sentBy made = manager)
    (owner : held.owner ≠ 0)
    (apart : SlotsApartAsRead hist readAt landing held (attempt execution))
    (zeroCodeless : held.subscribed = true → ZeroCodelessInHistory hist posmFreshAt readAt)
    (tokens : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient))
    (minima : MinimaMet held ask (attempt execution)) :
    Withdrawn books held ask landing (Lp.withdrawalTx landing held ask choice sig) execution ∧
      PaidFromReading held ask (hist.runs[readAt]'(by omega)).post.state
        (momentsThrough hist held.pool freshAt landing execution)
        (blockEndPlace hist held.pool freshAt readAt) (executionDid execution) := by
  have inHist : readAt < hist.runs.length := by omega
  obtain ⟨actual, run, paid⟩ := v4_withdrawal_pays hist freshAt posmFreshAt readAt held ask
    landing choice sig hist.runs[readAt].post.state ⟨inHist, rfl⟩ forks reading sent
  cases observed.unique run
  obtain ⟨conduct, certain⟩ := withdrawalPaysConduct_of_call_trace landing execution held
    last quiet earlier outside senders owner hist.runs[readAt].post.state apart zeroCodeless
  exact paid books conduct tokens minima certain

end Blanc.V4.Headline
