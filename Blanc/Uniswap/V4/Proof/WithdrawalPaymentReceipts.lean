import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvencyPair

/-! # What the LP receives across the two actual payment calls -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (takePairCredit currencyDeltaKey TakeCall)
open PositionManager.GasToCall (managerWord)
open PoolManager.GasUnlock (TakeTransferCall takeTransferPacket takePostedWorld)

/-- The native transfer in the take's call list succeeded with the EVM value-transfer flag
set. This remains a payment if the recipient subsequently spends the ether in a nested call. -/
theorem paysEther_of_takeTransferCall {ctx : CallContext} {W : World} {r : Address}
    {amount : U256} {c : CallMade} {rawInside : List Item}
    (caller : ctx.recipient = manager)
    (paid : TakeTransferCall ctx 0 r.toU256 amount W c.call rawInside) :
    PaysEther c r amount.toNat := by
  obtain ⟨⟨_, _, _, _, _, moves, _, success⟩, _, kind, sender, branch⟩ := paid
  rw [ite_eq_left rfl] at branch
  exact ⟨kind, sender.trans caller, branch.1.trans (toAddress_toU256 r), moves,
    congrArg U256.toNat branch.2.1, success⟩

/-- Recover the public token-payment role and the underlying frame from the take's observed
transfer. The selector and both ABI arguments are read from the actual call message. -/
theorem tokenRole_of_takeTransferCall {ctx : CallContext} {posted : World} {B : RuleBook} {r : Address}
    {amount : U256} {made : Call} {inside : List Item} (caller : ctx.recipient = manager)
    (seen : TakeTransferCall ctx B.token.addr.toU256 r.toU256 amount posted made inside) :
    IsManagerCall (.transfer B.token.addr r amount) made ∧
      ∃ child, made.message = child.message ∧ child.checkpoint.world = posted ∧ CallItemOf child made inside := by
  obtain ⟨⟨child, message, checkpoint, item, target, _, active, _⟩, source, kind, sender, branch⟩ := seen
  have token : B.token.addr.toU256 ≠ 0 := fun eq => B.token.addr_ne_zero (Address.toU256_inj eq)
  rw [ite_eq_right token, toAddress_toU256] at branch
  refine ⟨⟨⟨ctx, source, caller, sender.trans caller, kind⟩, ⟨?_, branch.1⟩, B.token.addr_ne_zero,
    active, branch.2.1, ?_⟩, child, message, checkpoint, item⟩
  · rwa [branch.1] at target
  · rw [branch.2.2]
    unfold takeTransferPacket addrWord
    rw [show (wordOf selTransfer).drop 28 = [0xa9, 0x05, 0x9c, 0xbb] by decide +kernel]

/-- At the actual second take, the manager has the full credit at token-call entry.
The token's public response on the withdrawal attempt therefore supplies a successful
accepted reply and an exact increase of the LP's balance across this particular call. -/
theorem paysToken_of_secondTake {root c : CallMade} {B : RuleBook} {ctx mgr : CallContext}
    {w : World} {cur : U256} {r : Address} {seeds : List Bytes} {U : Int} {K gas depth : Nat}
    {rawInside : List Item} {rawAfter : World} (caller : mgr.recipient = manager)
    (token : cur.toAddress = B.token.addr) (covered : CoveredAt seeds B.token.addr U K w (B.token.balance w manager))
    (pending : 0 ≤ U) (single : deltaCount w ≤ 1) (member : deltaPre ctx.recipient B.token.addr ∈ seeds)
    (small : (takePairCredit ctx w cur).toNat < 2 ^ 127) (positive : takePairCredit ctx w cur ≠ 0)
    (seen : TakeTransferCall mgr B.token.addr.toU256 r.toU256 (takePairCredit ctx w cur)
      (takePostedWorld w managerWord.toAddress (currencyDeltaKey ctx cur)) c.call rawInside)
    (ours : Lp.Ours root.call.message.context) (outside : ¬ Lp.Ours c.call.message.context)
    (found : Item.call c.call rawInside rawAfter ∈ ownCalls root.inside)
    (pays : TokenPaysOut B r gas depth root.attempt)
    (enoughGas : gas ≤ c.call.message.gas) (enoughDepth : depth ≤ c.call.message.context.depthLeft) :
    PaysToken B c r (takePairCredit ctx w cur).toNat := by
  obtain ⟨role, child, message, checkpoint, item⟩ := tokenRole_of_takeTransferCall caller seen
  obtain ⟨_, _, _, sender, kind⟩ := role.1
  have balance := Lp.balance_at_takeTransfer (B := B.token) (c := ⟨c.call, rawInside, rawAfter⟩)
    message item checkpoint kind role.2.2.2.2.1
  have funds := Lp.secondTake_credit_funded covered pending single member token small positive
  have answers := pays.at_raw_payment ours outside found
  obtain ⟨out, next, returned, accepted, credited⟩ := answers _ role enoughGas enoughDepth (balance ▸ funds)
  obtain ⟨g, meter, sub, trail, success, _⟩ := returned.1
  refine ⟨kind, sender, role.2.1.2, role.2.2.2.2.1, ?_, out, g, meter, next, sub, trail,
    success, accepted, credited⟩
  simpa only [Lp.transferCalldata, wordOf, toU256_toNat] using role.2.2.2.2.2

private theorem no_committed_calls {items : List Item} (quiet : CallsAre (calls items) []) :
    callsAmong (keeping (fun _ => False) items) = [] := by
  induction items with
  | nil => rw [keeping]; rfl
  | cons i rest ih =>
    cases i with
    | step r => rw [keeping]; exact ih quiet
    | call => exact quiet.elim

/-- A successful take's committed trace lists its one immediate payment, even when that
payment contains nested calls. The original inside is retained for the token's attempt rule. -/
private theorem single_committed_payment {items : List Item} {P : Call → List Item → Prop}
    (one : CallsAre (calls items) [P]) :
    ∃ (c : CallMade) (inside : List Item) (after : World), callsAmong (keeping (fun _ => False) items) = [c] ∧
      Item.call c.call inside after ∈ items ∧ P c.call inside := by
  induction items with
  | nil => exact one.elim
  | cons i rest ih =>
    cases i with
    | step r =>
      obtain ⟨c, inside, after, kept, seen, holds⟩ := ih one
      exact ⟨c, inside, after, by rw [keeping]; exact kept, List.mem_cons_of_mem _ seen, holds⟩
    | call made body world =>
      obtain ⟨holds, quiet⟩ := one
      rw [keeping]
      exact ⟨_, body, world, congrArg (List.cons _) (no_committed_calls quiet), List.mem_cons_self, holds⟩

/-- The ETH take contributes exactly one payment to the committed withdrawal and that
payment carried the exact posted amount to its recipient. -/
theorem etherTake_committedReceipt {ctx : CallContext} {w : World} {amount : U256}
    {r : Address} {take : CallMade} (observed : TakeCall ctx 0 r.toU256 amount w take.call take.inside) :
    ∃ c, callsAmong (keeping (fun _ => False) take.inside) = [c] ∧ PaysEther c r amount.toNat := by
  obtain ⟨_, _, _, _, mgr, _, _, _, calls⟩ := observed
  obtain ⟨c, inside, _, kept, _, paid⟩ := single_committed_payment calls
  rw [toAddress_toU256] at paid
  exact ⟨c, kept, paysEther_of_takeTransferCall (mgr.trans managerWord_toAddress) paid⟩

/-- The token take contributes exactly one payment. The amount comes from the take's own
starting world, where the first payment has already settled. -/
theorem tokenTake_committedReceipt {root take : CallMade} {ctx : CallContext} {w : World}
    {cur : U256} {r : Address} {B : RuleBook} {seeds : List Bytes} {U : Int} {K gas depth : Nat}
    (observed : TakeCall ctx cur r.toU256 (takePairCredit ctx w cur) w take.call take.inside)
    (token : cur.toAddress = B.token.addr) (covered : CoveredAt seeds B.token.addr U K w (B.token.balance w manager))
    (pending : 0 ≤ U) (single : deltaCount w ≤ 1) (member : deltaPre ctx.recipient B.token.addr ∈ seeds)
    (small : (takePairCredit ctx w cur).toNat < 2 ^ 127) (positive : takePairCredit ctx w cur ≠ 0)
    (ours : Lp.Ours root.call.message.context) (outside : ∀ cr : CallContext, cr.recipient = B.token.addr → ¬ Lp.Ours cr)
    (pays : TokenPaysOut B r gas depth root.attempt)
    (reached : ∀ made inside after, Item.call made inside after ∈ take.inside →
      Item.call made inside after ∈ ownCalls root.inside ∧ gas ≤ made.message.gas ∧
      depth ≤ made.message.context.depthLeft) :
    ∃ c, callsAmong (keeping (fun _ => False) take.inside) = [c] ∧
      PaysToken B c r (takePairCredit ctx w cur).toNat := by
  obtain ⟨_, _, _, _, mgr, _, _, _, calls⟩ := observed
  obtain ⟨c, inside, after, kept, seen, paid⟩ := single_committed_payment calls
  rw [token, toAddress_toU256] at paid
  have managerCtx := mgr.trans managerWord_toAddress
  have role := (tokenRole_of_takeTransferCall managerCtx paid).1
  obtain ⟨found, enoughGas, enoughDepth⟩ := reached _ _ _ seen
  exact ⟨c, kept, paysToken_of_secondTake managerCtx token covered pending single member small positive
    paid ours (outside _ role.2.1.2) found pays enoughGas enoughDepth⟩

private theorem receipts_in_order {P : Side → CallMade → Prop} {bodies : Side → List Item}
    (sides : List Side) (perSide : ∀ side ∈ sides, ∃ c, callsAmong (bodies side) = [c] ∧ P side c) :
    List.Forall₂ P sides ((sides.map bodies).flatMap callsAmong) := by
  induction sides with
  | nil => exact .nil
  | cons side rest ih =>
    obtain ⟨c, onlyCall, paid⟩ := perSide side List.mem_cons_self
    rw [List.map_cons, List.flatMap_cons, onlyCall, List.singleton_append]
    exact .cons paid (ih fun s hs => perSide s (List.mem_cons_of_mem _ hs))

/-- From the ordered committed takes and the two signed lanes of the actual removal reply,
read the public economic conclusion. Only positive lanes require a take or a payment. The
world for the amount owed is the start of the removal; the token is funded after the ETH
payment, at the second take's checkpoint. -/
theorem paidAsOwedAt_etherToken {books : RuleBooks} {held : Holding} {ask : Ask}
    {removal root : CallMade} {kept : Item} {ctx : CallContext} {firstWorld secondWorld : World}
    {cur delta : U256} {seeds : List Bytes} {U : Int} {K gas depth : Nat} {raw : Side → CallMade}
    (native : held.pool.currency0 = 0) (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (address : cur.toAddress = books.forCurrency1.token.addr)
    (amounts : ∀ i : Fin 2, balanceDeltaPart delta.toNat i =
      (Lp.owed removal.call.start held.t ask.amount i : Int)) :
    let B := books.forCurrency1
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let word : Side → U256 := fun side => match side with | .token0 => high | .token1 => low
    let sides := ([.token0, .token1] : List Side).filter fun side => 0 < (word side).toNat
    let body := fun side => keeping (fun _ => False) (raw side).inside
    (takesIn kept).map CallMade.inside = sides.map body →
    (high ≠ 0 → TakeCall ctx 0 ask.recipient.toU256 high firstWorld (raw .token0).call (raw .token0).inside) →
    (low ≠ 0 → TakeCall ctx cur ask.recipient.toU256 low secondWorld (raw .token1).call (raw .token1).inside ∧
      takePairCredit ctx secondWorld cur = low ∧
      CoveredAt seeds B.token.addr U K secondWorld (B.token.balance secondWorld manager) ∧
      deltaCount secondWorld ≤ 1 ∧
      ∀ made inside after, Item.call made inside after ∈ (raw .token1).inside →
        Item.call made inside after ∈ ownCalls root.inside ∧ gas ≤ made.message.gas ∧
        depth ≤ made.message.context.depthLeft) →
    0 ≤ U → deltaPre ctx.recipient B.token.addr ∈ seeds → Lp.Ours root.call.message.context →
    (∀ cr : CallContext, cr.recipient = B.token.addr → ¬ Lp.Ours cr) →
    TokenPaysOut B ask.recipient gas depth root.attempt →
    PaidAsOwedAt books held ask removal.call.start kept := by
  intro B high low word sides body ordered etherTake tokenTake pending member ours outside pays
  have unsigned (side : Side) : (word side).toNat = Lp.owed removal.call.start held.t ask.amount side.idx := by
    have signed : (word side).toInt = (Lp.owed removal.call.start held.t ask.amount side.idx : Int) := by
      cases side with
      | token0 => exact (balanceDeltaPart_word delta).1.symm.trans (amounts 0)
      | token1 => exact (balanceDeltaPart_word delta).2.symm.trans (amounts 1)
    rw [← WordBits.toInt_toNat_of_nonneg (by omega : ¬ (word side).toInt < 0), signed, Int.toNat_natCast]
  have sameSides : sides = Lp.owedSides removal.call.start held.t ask.amount := by
    simp only [sides, Lp.owedSides, unsigned]
  unfold PaidAsOwedAt paymentsIn
  rw [← sameSides]
  change List.Forall₂ _ sides ((takesIn kept).flatMap (fun c => callsAmong c.inside))
  rw [← List.flatMap_map CallMade.inside callsAmong, ordered]
  apply receipts_in_order
  intro side present
  have live : 0 < (word side).toNat := of_decide_eq_true (List.mem_filter.mp present).2
  have nonzero : word side ≠ 0 := by intro h; rw [h] at live; exact (Nat.lt_irrefl 0 live)
  cases side with
  | token0 =>
    obtain ⟨c, listed, receipt⟩ := etherTake_committedReceipt (etherTake nonzero)
    refine ⟨c, listed, ?_⟩
    unfold Pays
    rw [show currencyOf held.pool .token0 = 0 from native, ite_eq_left rfl, ← unsigned .token0]
    exact receipt
  | token1 =>
    obtain ⟨observed, credit, covered, single, reached⟩ := tokenTake nonzero
    have small : low.toNat < 2 ^ 127 := by
      have range := (inI128_signextend delta).2
      have signed := (balanceDeltaPart_word delta).2.symm.trans (amounts 1)
      change low.toInt < _ at range
      change low.toInt = _ at signed
      have n := unsigned .token1
      change low.toNat = Lp.owed removal.call.start held.t ask.amount 1 at n
      omega
    rw [← credit] at observed
    obtain ⟨c, listed, receipt⟩ := tokenTake_committedReceipt observed address covered pending single member
      (credit ▸ small) (credit ▸ nonzero) ours outside pays reached
    refine ⟨c, listed, ?_⟩
    unfold Pays
    rw [show currencyOf held.pool .token1 = B.token.addr from token, ite_eq_right B.token.addr_ne_zero,
      ← unsigned .token1]
    rwa [credit] at receipt

end Blanc.V4.Headline
