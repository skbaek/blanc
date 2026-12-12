import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencyCallback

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

/-- At an actual token take, with at most one other credit open, the manager has the full credit
at token-call entry. The token's response for this transfer therefore supplies a
successful accepted reply and an exact increase of the LP's balance across this particular call. -/
theorem paysToken_of_take {c : CallMade} {B : RuleBook} {ctx mgr : CallContext}
    {w : World} {cur : U256} {r : Address} {seeds : List Bytes} {U : Int} {K gas depth : Nat}
    (caller : mgr.recipient = manager)
    (token : cur.toAddress = B.token.addr) (covered : CoveredAt seeds B.token.addr U K w (B.token.balance w manager))
    (pending : 0 ≤ U) (count : deltaCount w ≤ 1 ∨ ∃ c1, deltaCount w ≤ 2 ∧ deltaPre ctx.recipient c1 ∈ seeds ∧
      B.token.addr ≠ c1 ∧ delta w ctx.recipient c1 ≠ 0)
    (member : deltaPre ctx.recipient B.token.addr ∈ seeds)
    (small : (takePairCredit ctx w cur).toNat < 2 ^ 127) (positive : takePairCredit ctx w cur ≠ 0)
    (seen : TakeTransferCall mgr B.token.addr.toU256 r.toU256 (takePairCredit ctx w cur)
      (takePostedWorld w managerWord.toAddress (currencyDeltaKey ctx cur)) c.call c.inside)
    (answers : TransferAnswers B r gas depth c)
    (enoughGas : gas ≤ c.call.message.gas) (enoughDepth : depth ≤ c.call.message.context.depthLeft) :
    PaysToken B c r (takePairCredit ctx w cur).toNat := by
  obtain ⟨role, child, message, checkpoint, item⟩ := tokenRole_of_takeTransferCall caller seen
  obtain ⟨_, _, _, sender, kind⟩ := role.1
  have balance := Lp.balance_at_takeTransfer (B := B.token) (c := c)
    message item checkpoint kind role.2.2.2.2.1
  have funds := Lp.takeCredit_funded covered pending count member token small positive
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

/-- A token take contributes exactly one payment, with at most one other credit open. The amount
comes from the take's own starting world. -/
theorem tokenTake_committedReceipt {take : CallMade} {ctx : CallContext} {w : World}
    {cur : U256} {r : Address} {B : RuleBook} {seeds : List Bytes} {U : Int} {K gas depth : Nat}
    (observed : TakeCall ctx cur r.toU256 (takePairCredit ctx w cur) w take.call take.inside)
    (token : cur.toAddress = B.token.addr) (covered : CoveredAt seeds B.token.addr U K w (B.token.balance w manager))
    (pending : 0 ≤ U) (count : deltaCount w ≤ 1 ∨ ∃ c1, deltaCount w ≤ 2 ∧ deltaPre ctx.recipient c1 ∈ seeds ∧
      B.token.addr ≠ c1 ∧ delta w ctx.recipient c1 ≠ 0)
    (member : deltaPre ctx.recipient B.token.addr ∈ seeds)
    (small : (takePairCredit ctx w cur).toNat < 2 ^ 127) (positive : takePairCredit ctx w cur ≠ 0)
    (reached : ∀ made inside after, Item.call made inside after ∈ take.inside →
      TransferAnswers B r gas depth ⟨made, inside, after⟩ ∧ gas ≤ made.message.gas ∧
      depth ≤ made.message.context.depthLeft) :
    ∃ c, callsAmong (keeping (fun _ => False) take.inside) = [c] ∧
      PaysToken B c r (takePairCredit ctx w cur).toNat := by
  obtain ⟨_, _, _, _, mgr, _, _, _, calls⟩ := observed
  obtain ⟨c, inside, after, kept, seen, paid⟩ := single_committed_payment calls
  rw [token, toAddress_toU256] at paid
  have managerCtx := mgr.trans managerWord_toAddress
  obtain ⟨answer, enoughGas, enoughDepth⟩ := reached _ _ _ seen
  exact ⟨c, kept, paysToken_of_take (c := ⟨c.call, inside, after⟩) managerCtx token covered
    pending count member small positive paid answer enoughGas enoughDepth⟩

private theorem receipts_in_order {P : Side → CallMade → Prop} {bodies : Side → List Item}
    (sides : List Side) (perSide : ∀ side ∈ sides, ∃ c, callsAmong (bodies side) = [c] ∧ P side c) :
    List.Forall₂ P sides ((sides.map bodies).flatMap callsAmong) := by
  induction sides with
  | nil => exact .nil
  | cons side rest ih =>
    obtain ⟨c, onlyCall, paid⟩ := perSide side List.mem_cons_self
    rw [List.map_cons, List.flatMap_cons, onlyCall, List.singleton_append]
    exact .cons paid (ih fun s hs => perSide s (List.mem_cons_of_mem _ hs))

/-- Read payments from the committed take bodies in execution order. The two signed
halves of the removal reply determine which sides have a payment. Each token response
is local to the actual transfer, so the callback can belong to any manager caller. -/
theorem paidAmounts_pair {books : RuleBooks} {pool : PoolKey} {recipient : Address}
    {amount : Fin 2 → Nat} {bodies : List (List Item)} {ctx : CallContext} {firstWorld secondWorld : World}
    {cur delta : U256} {seeds : List Bytes} {U U0 : Int} {K K0 gas0 depth0 gas depth : Nat}
    {raw : Side → CallMade}
    (token : pool.currency1 = books.forCurrency1.token.addr)
    (address : cur.toAddress = books.forCurrency1.token.addr)
    (amounts : ∀ i : Fin 2, balanceDeltaPart delta.toNat i =
      (amount i : Int)) :
    let B0 := books.forCurrency0
    let B := books.forCurrency1
    let c0 := pool.currency0
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let word : Side → U256 := fun side => match side with | .token0 => high | .token1 => low
    let sides := ([.token0, .token1] : List Side).filter fun side => 0 < (word side).toNat
    let body := fun side => keeping (fun _ => False) (raw side).inside
    bodies = sides.map body →
    (high ≠ 0 → TakeCall ctx c0.toU256 recipient.toU256 high firstWorld (raw .token0).call (raw .token0).inside ∧
      (c0 ≠ 0 → takePairCredit ctx firstWorld c0.toU256 = high ∧
        CoveredAt seeds B0.token.addr U0 K0 firstWorld (B0.token.balance firstWorld manager) ∧
        (deltaCount firstWorld ≤ 1 ∨
          deltaCount firstWorld ≤ 2 ∧ Blanc.V4.delta firstWorld ctx.recipient B.token.addr ≠ 0) ∧
        ∀ made inside after, Item.call made inside after ∈ (raw .token0).inside →
          TransferAnswers B0 recipient gas0 depth0 ⟨made, inside, after⟩ ∧ gas0 ≤ made.message.gas ∧
          depth0 ≤ made.message.context.depthLeft)) →
    (low ≠ 0 → TakeCall ctx cur recipient.toU256 low secondWorld (raw .token1).call (raw .token1).inside ∧
      takePairCredit ctx secondWorld cur = low ∧
      CoveredAt seeds B.token.addr U K secondWorld (B.token.balance secondWorld manager) ∧
      deltaCount secondWorld ≤ 1 ∧
      ∀ made inside after, Item.call made inside after ∈ (raw .token1).inside →
        TransferAnswers B recipient gas depth ⟨made, inside, after⟩ ∧ gas ≤ made.message.gas ∧
        depth ≤ made.message.context.depthLeft) →
    0 ≤ U → deltaPre ctx.recipient B.token.addr ∈ seeds →
    0 ≤ U0 → deltaPre ctx.recipient c0 ∈ seeds →
    (c0 ≠ 0 → B0.token.addr = c0 ∧ c0 ≠ B.token.addr) →
    List.Forall₂ (fun side c =>
      if currencyOf pool side = 0 then PaysEther c recipient (amount side.idx)
      else PaysToken (books.forSide side) c recipient (amount side.idx))
      (([.token0, .token1] : List Side).filter fun side => 0 < amount side.idx)
      (bodies.flatMap callsAmong) := by
  intro B0 B c0 high low word sides body ordered firstTake tokenTake pending member
    pending0 member0 currencies
  have unsigned (side : Side) : (word side).toNat = amount side.idx := by
    have signed : (word side).toInt = (amount side.idx : Int) := by
      cases side with
      | token0 => exact (balanceDeltaPart_word delta).1.symm.trans (amounts 0)
      | token1 => exact (balanceDeltaPart_word delta).2.symm.trans (amounts 1)
    rw [← WordBits.toInt_toNat_of_nonneg (by omega : ¬ (word side).toInt < 0), signed, Int.toNat_natCast]
  have sameSides : sides = ([.token0, .token1] : List Side).filter fun side => 0 < amount side.idx := by
    simp only [sides, unsigned]
  rw [← sameSides, ordered]
  apply receipts_in_order
  intro side present
  have live : 0 < (word side).toNat := of_decide_eq_true (List.mem_filter.mp present).2
  have nonzero : word side ≠ 0 := by intro h; rw [h] at live; exact (Nat.lt_irrefl 0 live)
  cases side with
  | token0 =>
    obtain ⟨observed, tokenFacts⟩ := firstTake nonzero
    by_cases ether : c0 = 0
    · have etherTake : TakeCall ctx 0 recipient.toU256 high firstWorld (raw .token0).call (raw .token0).inside := by
        rw [show c0 = 0 from ether] at observed
        exact observed
      obtain ⟨c, listed, receipt⟩ := etherTake_committedReceipt etherTake
      refine ⟨c, listed, ?_⟩
      rw [show currencyOf pool .token0 = 0 from ether, ite_eq_left rfl, ← unsigned .token0]
      exact receipt
    · obtain ⟨credit, covered, count, reached⟩ := tokenFacts ether
      obtain ⟨addr0, distinct⟩ := currencies ether
      have small : high.toNat < 2 ^ 127 := by
        have range := (Blanc.CL.wrapI_inI (n := 128) (by decide) (bits delta.toNat 128 128 : Int)).2
        rw [PoolManager.wrapI128_high] at range
        have signed := (balanceDeltaPart_word delta).1.symm.trans (amounts 0)
        change high.toInt < _ at range
        change high.toInt = _ at signed
        have n := unsigned .token0
        change high.toNat = amount 0 at n
        omega
      rw [← credit] at observed
      obtain ⟨c, listed, receipt⟩ := tokenTake_committedReceipt observed
        (by rw [toAddress_toU256]; exact addr0.symm) covered pending0
        (count.imp_right fun ⟨double, open1⟩ => ⟨B.token.addr, double, member,
          fun same => distinct (addr0.symm.trans same), open1⟩) (addr0 ▸ member0) (credit ▸ small) (credit ▸ nonzero) reached
      refine ⟨c, listed, ?_⟩
      rw [show currencyOf pool .token0 = c0 from rfl, ite_eq_right ether, ← unsigned .token0]
      rwa [credit] at receipt
  | token1 =>
    obtain ⟨observed, credit, covered, single, reached⟩ := tokenTake nonzero
    have small : low.toNat < 2 ^ 127 := by
      have range := (inI128_signextend delta).2
      have signed := (balanceDeltaPart_word delta).2.symm.trans (amounts 1)
      change low.toInt < _ at range
      change low.toInt = _ at signed
      have n := unsigned .token1
      change low.toNat = amount 1 at n
      omega
    rw [← credit] at observed
    obtain ⟨c, listed, receipt⟩ := tokenTake_committedReceipt observed address covered pending (.inl single)
      member (credit ▸ small) (credit ▸ nonzero) reached
    refine ⟨c, listed, ?_⟩
    rw [show currencyOf pool .token1 = B.token.addr from token, ite_eq_right B.token.addr_ne_zero,
      ← unsigned .token1]
    rwa [credit] at receipt

/-- At a payment reached from the position manager's withdrawal, specialize the token
rule to the transfer and retain both resource bounds. The manager-call role identifies
the currency before we use the outside-code condition. -/
theorem TokenPaysOut.reached {root : CallMade} {items : List Item} {B : RuleBook} {r : Address}
    {gas depth : Nat} (pays : TokenPaysOut B r gas depth root.attempt)
    (ours : Lp.Ours root.call.message.context)
    (outside : ∀ cr : CallContext, cr.recipient = B.token.addr → ¬ Lp.Ours cr)
    (reached : ∀ made inside after, Item.call made inside after ∈ items →
      Item.call made inside after ∈ ownCalls root.inside ∧ gas ≤ made.message.gas ∧
      depth ≤ made.message.context.depthLeft) :
    ∀ made inside after, Item.call made inside after ∈ items →
      TransferAnswers B r gas depth ⟨made, inside, after⟩ ∧ gas ≤ made.message.gas ∧
      depth ≤ made.message.context.depthLeft := by
  intro made inside after present
  obtain ⟨found, g, d⟩ := reached _ _ _ present
  refine ⟨?_, g, d⟩
  intro n role
  exact pays.at_raw_payment ours (outside _ role.2.1.2) found n role

/-- From the ordered committed takes and the two signed lanes of the actual removal reply,
read the public economic conclusion. Only positive lanes require a take or a payment. The
world for the amount owed is the start of the removal. Currency 0 is ether or the token of
`books.forCurrency0` (`Lp.FirstPaysOut`), funded where the first take starts with the second
credit possibly open; the second token is funded at the second take's checkpoint. -/
theorem paidAsOwedAt_pair {books : RuleBooks} {held : Holding} {ask : Ask}
    {removal root : CallMade} {kept : Item} {ctx : CallContext} {firstWorld secondWorld : World}
    {cur delta : U256} {seeds : List Bytes} {U U0 : Int} {K K0 gas0 depth0 gas depth : Nat}
    {raw : Side → CallMade}
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (address : cur.toAddress = books.forCurrency1.token.addr)
    (amounts : ∀ i : Fin 2, balanceDeltaPart delta.toNat i =
      (Lp.owed removal.call.start held.t ask.amount i : Int)) :
    let B0 := books.forCurrency0
    let B := books.forCurrency1
    let c0 := held.pool.currency0
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let word : Side → U256 := fun side => match side with | .token0 => high | .token1 => low
    let sides := ([.token0, .token1] : List Side).filter fun side => 0 < (word side).toNat
    let body := fun side => keeping (fun _ => False) (raw side).inside
    (takesIn kept).map CallMade.inside = sides.map body →
    (high ≠ 0 → TakeCall ctx c0.toU256 ask.recipient.toU256 high firstWorld (raw .token0).call (raw .token0).inside ∧
      (c0 ≠ 0 → takePairCredit ctx firstWorld c0.toU256 = high ∧
        CoveredAt seeds B0.token.addr U0 K0 firstWorld (B0.token.balance firstWorld manager) ∧
        (deltaCount firstWorld ≤ 1 ∨
          deltaCount firstWorld ≤ 2 ∧ Blanc.V4.delta firstWorld ctx.recipient B.token.addr ≠ 0) ∧
        ∀ made inside after, Item.call made inside after ∈ (raw .token0).inside →
          Item.call made inside after ∈ ownCalls root.inside ∧ gas0 ≤ made.message.gas ∧
          depth0 ≤ made.message.context.depthLeft)) →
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
    0 ≤ U0 → deltaPre ctx.recipient c0 ∈ seeds →
    (c0 ≠ 0 → Lp.FirstPaysOut c0 B0 B ask.recipient gas0 depth0 root.attempt) →
    PaidAsOwedAt books held ask removal.call.start kept := by
  intro B0 B c0 high low word sides body ordered firstTake tokenTake pending member ours outside pays
    pending0 member0 firstPays
  have firstToken (h : c0 ≠ 0) : B0.token.addr = c0 ∧ c0 ≠ B.token.addr ∧
      TokenPaysOut B0 ask.recipient gas0 depth0 root.attempt ∧
      ∀ cr : CallContext, cr.recipient = c0 → ¬ Lp.Ours cr := by
    simpa only [Lp.FirstPaysOut, h, ↓reduceIte] using firstPays h
  unfold PaidAsOwedAt paymentsIn
  rw [← List.flatMap_map CallMade.inside callsAmong]
  refine paidAmounts_pair (books := books) (pool := held.pool) (recipient := ask.recipient)
    (amount := Lp.owed removal.call.start held.t ask.amount) (ctx := ctx) (firstWorld := firstWorld)
    (secondWorld := secondWorld) (raw := raw) (gas0 := gas0) (depth0 := depth0) (gas := gas)
    (depth := depth) (K := K) (K0 := K0) token address amounts ordered ?_ ?_ pending member pending0 member0 ?_
  · intro live
    obtain ⟨take, rest⟩ := firstTake live
    refine ⟨take, fun h => ?_⟩
    obtain ⟨credit, covered, count, reached⟩ := rest h
    obtain ⟨addr, _, pays0, outside0⟩ := firstToken h
    exact ⟨credit, covered, count, pays0.reached ours (fun cr hc => outside0 cr (hc.trans addr)) reached⟩
  · intro live
    obtain ⟨take, credit, covered, count, reached⟩ := tokenTake live
    exact ⟨take, credit, covered, count, pays.reached ours outside reached⟩
  · intro h
    exact ⟨(firstToken h).1, (firstToken h).2.1⟩

end Blanc.V4.Headline
