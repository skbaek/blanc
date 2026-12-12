import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCommittedTakes
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalFundedGrants
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExactRun
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPaymentReceipts

/-! # Economic receipts from the actual withdrawal callback -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (TakeCall takeCalls takePairCredit)
open Classical

/-- The first 32 bytes of the two-word removal reply uniquely identify its packed delta. -/
private theorem delta_of_reply {delta fees other charge : U256}
    (same : delta.toBytes ++ fees.toBytes = other.toBytes ++ charge.toBytes) : delta = other := by
  have word (d f : U256) : Bytes.toU256 ((d.toBytes ++ f.toBytes).take 32) = d := by
    rw [← U256.length_toBytes d, List.take_left, U256.toU256_toBytes]
  exact (word delta fees).symm.trans ((congrArg (fun xs : Bytes => Bytes.toU256 (xs.take 32)) same).trans
    (word other charge))

/-- The observed call's result fixes both the world and the packed delta of the exact-removal
theorem. Its amounts are read at the start of this removal. -/
theorem removalExact_at_reply {c : CallMade} {t delta fees : U256} {x : Nat} {w after : World}
    {gas : Nat} {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (exactRemoval : Lp.RemovalExact w t x c.call) (start : w.state = c.call.start.state)
    (reply : c.call.result = .ok (.success (delta.toBytes ++ fees.toBytes) gas meter after sub trail)) :
    Lp.RemovedExactly c.call.start t x after ∧
      ∀ i : Fin 2, balanceDeltaPart delta.toNat i = (Lp.owed c.call.start t x i : Int) := by
  obtain ⟨other, charge, _, _, final, _, _, returned, removed, amounts⟩ := exactRemoval
  have same := Frame.Result.success.inj (Except.ok.inj (returned.symm.trans reply))
  have hd := delta_of_reply same.1
  have hw := same.2.2.2.1
  subst other
  subst final
  suffices changeStart : ∀ v : World, w.state = v.state →
      Lp.RemovedExactly v t x after ∧
        ∀ i : Fin 2, balanceDeltaPart delta.toNat i = (Lp.owed v t x i : Int) from
    changeStart _ start
  intro v eq
  cases w
  cases v
  cases eq
  obtain ⟨enough, liquidity, snapshot, growth, credit⟩ := removed
  exact ⟨⟨enough, liquidity, snapshot, growth, credit⟩, amounts⟩

private theorem own_item_of_immediate {items inner : List Item} {c : Call} {world : World} {item : Item}
    (present : Item.call c inner world ∈ items)
    (wanted : item = .call c inner world ∨ Lp.Ours c.message.context ∧ item ∈ ownCalls inner) :
    item ∈ ownCalls items := by
  induction items with
  | nil => exact (List.not_mem_nil present).elim
  | cons i rest ih =>
    rcases List.mem_cons.mp present with rfl | tail
    · rw [ownCalls]
      rcases wanted with rfl | ⟨ours, below⟩
      · exact List.mem_cons_self
      · rw [ite_eq_left ours]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ below)
    · cases i with
      | step => rw [ownCalls]; exact ih tail
      | call => rw [ownCalls]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih tail))

/-- An immediate call is among the calls made by the enclosing execution. -/
theorem mem_ownCalls_of_immediate {items inner : List Item} {c : Call} {w : World}
    (present : Item.call c inner w ∈ items) : Item.call c inner w ∈ ownCalls items :=
  own_item_of_immediate present (.inl rfl)

private abbrev Role := Call → List Item → Prop

/-- Choose the actual raw call for each side represented in the committed trace. A skipped side
needs no witness. The fallback supplies a value for the total function only on skipped sides. -/
private theorem raw_for_sides {items : List Item} {matched : List CallMade} {role : Side → Role}
    (fallback : CallMade) (sides : List Side) (unique : sides.Nodup)
    (records : List.Forall₂ (CommittedTakeMatches items) (sides.map role) matched) :
    ∃ raw : Side → CallMade,
      matched.map CallMade.inside = sides.map (fun s => keeping (fun _ => False) (raw s).inside) ∧
      ∀ s ∈ sides, Item.call (raw s).call (raw s).inside (raw s).after ∈ items ∧
        role s (raw s).call (raw s).inside := by
  induction sides generalizing matched with
  | nil =>
    obtain rfl := List.forall₂_nil_left_iff.mp records
    exact ⟨fun _ => fallback, rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons s rest ih =>
    obtain ⟨c, tail, first, later, rfl⟩ := List.forall₂_cons_left_iff.mp records
    obtain ⟨inside, member, roleOf, kept⟩ := first
    obtain ⟨apart, distinct⟩ := List.nodup_cons.mp unique
    obtain ⟨others, aligned, seen⟩ := ih distinct later
    let here : CallMade := ⟨c.call, inside, c.after⟩
    let raw := fun side => if side = s then here else others side
    have atHead : raw s = here := ite_eq_left rfl
    have atTail (side : Side) (inTail : side ∈ rest) : raw side = others side :=
      ite_eq_right (fun (eq : side = s) => apart (eq ▸ inTail))
    refine ⟨raw, ?_, ?_⟩
    · rw [List.map_cons, List.map_cons, atHead, kept, aligned]
      exact congrArg (List.cons _) (List.map_congr_left fun side h => by rw [atTail _ h])
    · intro side hit
      rcases List.mem_cons.mp hit with rfl | h
      · rw [atHead]; exact ⟨member, roleOf⟩
      · rw [atTail _ h]; exact seen _ h

/-- Identify the actual raw takes and their committed bodies, keeping any extra
evidence recorded by the two roles. A zero lane contributes no call. -/
private theorem raw_for_pair {items : List Item} {matched : List CallMade}
    (fallback : CallMade) (high low : U256) (role : Side → Call → List Item → Prop)
    (records : List.Forall₂ (CommittedTakeMatches items)
      ((if high = 0 then [] else [role .token0]) ++
       (if low = 0 then [] else [role .token1])) matched) :
    let word := fun side : Side => match side with | .token0 => high | .token1 => low
    let sides := ([.token0, .token1] : List Side).filter fun s => 0 < (word s).toNat
    ∃ raw : Side → CallMade,
      matched.map CallMade.inside = sides.map (fun s => keeping (fun _ => False) (raw s).inside) ∧
      ∀ s, word s ≠ 0 → Item.call (raw s).call (raw s).inside (raw s).after ∈ items ∧
        role s (raw s).call (raw s).inside := by
  intro word sides
  have positive (w : U256) : 0 < w.toNat ↔ w ≠ 0 := by
    constructor
    · intro live hz; subst w; exact Nat.lt_irrefl 0 live
    · intro live
      apply Nat.pos_of_ne_zero
      intro hz
      apply live
      apply U256.toNat_inj
      exact hz
  have aligned : List.Forall₂ (CommittedTakeMatches items) (sides.map role) matched := by
    by_cases hi : high = 0 <;> by_cases lo : low = 0 <;>
      simpa only [sides, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, word,
        positive, decide_eq_true_eq, ne_eq, hi, lo, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append] using records
  have unique : sides.Nodup := List.Nodup.filter _ (by decide : ([.token0, .token1] : List Side).Nodup)
  obtain ⟨raw, bodies, each⟩ := raw_for_sides fallback sides unique aligned
  have onSide (s : Side) (live : word s ≠ 0) : s ∈ sides := by
    apply List.mem_filter.mpr
    exact ⟨by cases s <;> decide, decide_eq_true ((positive _).mpr live)⟩
  exact ⟨raw, bodies, fun s live => each s (onSide s live)⟩

/-- An actual funded token take in the callback. The debit and code identity come from its
deployed walk. Each immediate payment is in scope through the manager frame. -/
private theorem token_arm_seen {items : List Item} {arm : CallMade} {seenAt : CallMade → Prop} {ctx : CallContext} {cur amount : U256}
    {r : Address} {w : World}
    (record : TakeCall ctx cur r.toU256 amount w arm.call arm.inside)
    (present : Item.call arm.call arm.inside arm.after ∈ items)
    (scope : ∀ c : CallMade, Item.call c.call c.inside c.after ∈ ownCalls items → seenAt c) :
    takePairCredit ctx w cur = amount ∧ arm.call.start = w ∧
      ∀ made inside after, Item.call made inside after ∈ arm.inside →
        seenAt ⟨made, inside, after⟩ := by
  obtain ⟨_, _, _, _, atManager, _, _, ⟨start, _, credit, code, _⟩, _⟩ := record
  have own : Lp.Ours arm.call.message.context :=
    .inl ⟨atManager.trans managerWord_toAddress, code.trans PoolManager.code_eq_managerCode⟩
  exact ⟨credit, start, fun _ _ _ found => scope _ (own_item_of_immediate present
    (.inr ⟨own, own_item_of_immediate found (.inl rfl)⟩))⟩

/-- The immediate takes of a successful owner callback pay exactly the positive
sides, in currency order, to the selected recipient. -/
def OwnerPaid (books : RuleBooks) (pool : PoolKey) (recipient : Address)
    (amount : Fin 2 → Nat) (items : List Item) : Prop :=
  List.Forall₂ (fun side c =>
    if currencyOf pool side = 0 then PaysEther c recipient (amount side.idx)
    else PaysToken (books.forSide side) c recipient (amount side.idx))
    (([.token0, .token1] : List Side).filter fun side => 0 < amount side.idx)
    (((ownerTakes items).map CallMade.inside).flatMap callsAmong)

/-- Read the payments from the manager calls made by the owner. Both the amount
and the reserve are observed at the checkpoints of this very removal. -/
theorem ownerRows_paid {W : World} {a o rword r : Address} {t : U256}
    {x min0 min1 access g0 d0 g1 d1 K0 K : Nat} {U0 U : Int}
    {site : Frame.Running} {after middle : World} {delta fees : U256}
    {items : List Item} {books : RuleBooks} {S : List Bytes} {amount : Fin 2 → Nat}
    {seenAt : CallMade → Prop}
    (rows : Lp.WithdrawalCallbackRows W a t x min0 min1 rword site access after middle delta fees
      (calls items) (some (g0,d0)) (some (g1,d1)) o)
    (owner : site.context.recipient = o)
    (chosen : PositionManager.GasCallback.takePairRecipient site.context after
      (PoolManager.GasModify.cw site.context 0x264) = r.toU256)
    (amounts : ∀ i : Fin 2, balanceDeltaPart delta.toNat i = (amount i : Int))
    (scope : ∀ c : CallMade, Item.call c.call c.inside c.after ∈ ownCalls items → seenAt c)
    (token : (Lp.poolKey W t).currency1 = books.forCurrency1.token.addr)
    (first : Lp.FirstOK (Lp.poolKey W t).currency0 books.forCurrency0 books.forCurrency1 S U0 K0 o after)
    (second : TokenState S books.forCurrency1.token U middle K ∧ deltaCount middle ≤ 1)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0)
    (member : deltaPre o books.forCurrency1.token.addr ∈ S)
    (member0 : deltaPre o (Lp.poolKey W t).currency0 ∈ S)
    (outside : ∀ c : CallContext, c.recipient = books.forCurrency1.token.addr → ¬ Lp.Ours c)
    (answers : Lp.FirstAnswersAt seenAt (Lp.poolKey W t).currency0 books.forCurrency0 books.forCurrency1 r g0 d0)
    (pays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → TransferAnswers books.forCurrency1 r g1 d1 c) :
    OwnerPaid books (Lp.poolKey W t) r amount (calls items) := by
  let B := books.forCurrency1
  let c0 := (Lp.poolKey W t).currency0
  obtain ⟨packet, seen⟩ := rows
  have fallback : Nonempty CallMade := by
    generalize calls items = xs at seen
    cases xs with
    | nil => exact seen.elim
    | cons it rest =>
      cases it with
      | step => exact seen.elim
      | call c inner w => exact ⟨⟨c, inner, w⟩⟩
  obtain ⟨base⟩ := fallback
  obtain ⟨word0, word1⟩ := withdrawalCallback_currencyWords packet
    (show Lp.currency W t 0 = c0 from rfl) (show Lp.currency W t 1 = B.token.addr from token)
  have ordered := ownerTakes_of_removalRows (seen := seen) (by
    intro made inside row
    rw [row.1.2.1]
    change calldataSelector (PositionManager.GasCallback.modifyCalldata _) ≠ selTake
    simp only [PositionManager.GasCallback.modifyCalldata, List.append_assoc,
      calldataSelector_append_four (by rfl : ([0x5a, 0x6b, 0xcf, 0xda] : Bytes).length = 4)]
    exact (by decide +kernel : (0x5a6bcfda : Nat) ≠ selTake))
  rw [word0, word1, chosen] at ordered
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let role := fun (s : Side) (c : Call) (xs : List Item) => match s with
    | .token0 => TakeCall site.context c0.toU256 r.toU256 high after c xs ∧
        PositionManager.GasCallback.TakePaysFloor g0 d0 xs
    | .token1 => TakeCall site.context B.token.addr.toU256 r.toU256 low middle c xs ∧
        PositionManager.GasCallback.TakePaysFloor g1 d1 xs
  obtain ⟨raw, bodies, each⟩ := raw_for_pair base high low role ordered
  have currencies (live : c0 ≠ 0) := by
    unfold Lp.FirstAnswersAt at answers
    rw [ite_eq_right live] at answers
    exact answers
  unfold OwnerPaid
  apply paidAmounts_pair (ctx := site.context) (raw := raw) (firstWorld := after) (secondWorld := middle)
    (seeds := S) (K0 := K0) (K := K) (gas0 := g0) (depth0 := d0) (gas := g1) (depth := d1)
    token (toAddress_toU256 B.token.addr) amounts
  · exact bodies
  · intro live
    obtain ⟨atCall, take, floors⟩ := each .token0 live
    refine ⟨take, fun nonzero => ?_⟩
    obtain ⟨addr, _, paid, outside0⟩ := currencies nonzero
    obtain ⟨credit, _, reached⟩ := token_arm_seen (arm := raw .token0) (r := r) take ((call_mem_calls _).mp atCall) scope
    refine ⟨credit, (first.1 nonzero).coveredAt, by rw [owner]; exact first.2.1, ?_⟩
    intro made inside w found
    refine ⟨?_, floors _ _ _ found⟩
    intro n transfer
    exact paid _ (reached _ _ _ found) (outside0 _ (transfer.2.1.2.trans addr)) n transfer
  · intro live
    obtain ⟨atCall, take, floors⟩ := each .token1 live
    obtain ⟨credit, _, reached⟩ := token_arm_seen (arm := raw .token1) (r := r) take ((call_mem_calls _).mp atCall) scope
    refine ⟨take, credit, second.1.coveredAt, second.2, ?_⟩
    intro made inside w found
    refine ⟨?_, floors _ _ _ found⟩
    intro n transfer
    exact pays _ (reached _ _ _ found) (outside _ transfer.2.1.2) n transfer
  · exact pending
  · rw [owner]; exact member
  · exact pending0
  · rw [owner]; exact member0
  · exact fun h => ⟨(currencies h).1, (currencies h).2.1⟩

/-- A withdrawal callback with the exact removal, the reserves at the positive takes, and the
payment gas and depth floors pays the public amount. Currency 0 is ether or the token of
`books.forCurrency0` (`Lp.FirstPaysOut`); a token's reserve at the first take is read where the
removal returned (`resources0`), the second token's at the second take (`resources`). All takes,
raw payment membership, ordering, signed lanes, and the state at which the amount is read come
from the recorded run. The enclosing request supplies the correspondence with its committed trace. -/
theorem withdrawalCallback_paidAsOwedAtWith {min0 min1 : Nat} {firstOK middleOK : World → Prop}
    {running : Frame.Running} {e : Frame.Run.End}
    (run : Frame.Run running e) {W : World} {a rword : Address} {books : RuleBooks} {held : Holding}
    {ask : Ask} {root : CallMade} {kept : Item} {seeds : List Bytes} {U U0 : Int} {K K0 g0 d0 gas depth : Nat}
    (posm : Lp.RunsPosm running.context)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool)
    (paid : Lp.RecipientResolves (Lp.LockedForRemovals (calls (tried run))) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (recorded : Lp.WithdrawalCallbackCallsWith firstOK middleOK W a held.t ask.amount min0 min1 rword
      (calls (tried run)))
    (enclosed : takesIn kept = committedTakes (tried run))
    (scope : ∀ i ∈ ownCalls (tried run), i ∈ ownCalls root.inside)
    (exactAt : ∀ c : CallMade, Item.call c.call c.inside c.after ∈ calls (tried run) →
      ByPosmToManager selModifyLiquidity c.call → Lp.RemovalExact W held.t ask.amount c.call ∧
        W.state = c.call.start.state)
    (pending : 0 ≤ U) (member : deltaPre Posm.addr books.forCurrency1.token.addr ∈ seeds)
    (ours : Lp.Ours root.call.message.context)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (pending0 : 0 ≤ U0) (member0 : deltaPre Posm.addr held.pool.currency0 ∈ seeds)
    (firstPays : held.pool.currency0 ≠ 0 → Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient g0 d0
      root.attempt)
    (resources0 : ∀ (arm : CallMade) (amount : U256), Item.call arm.call arm.inside arm.after ∈ tried run →
      firstOK arm.call.start → amount ≠ 0 → held.pool.currency0 ≠ 0 →
      TakeCall running.context held.pool.currency0.toU256 ask.recipient.toU256 amount
        arm.call.start arm.call arm.inside →
      CoveredAt seeds books.forCurrency0.token.addr U0 K0 arm.call.start
        (books.forCurrency0.token.balance arm.call.start manager) ∧
      (deltaCount arm.call.start ≤ 1 ∨
        deltaCount arm.call.start ≤ 2 ∧ delta arm.call.start Posm.addr books.forCurrency1.token.addr ≠ 0) ∧
      ∀ made inside after, Item.call made inside after ∈ arm.inside →
        g0 ≤ made.message.gas ∧ d0 ≤ made.message.context.depthLeft)
    (resources : ∀ (arm : CallMade) (amount : U256), Item.call arm.call arm.inside arm.after ∈ tried run →
      middleOK arm.call.start → amount ≠ 0 →
      TakeCall running.context books.forCurrency1.token.addr.toU256 ask.recipient.toU256 amount
        arm.call.start arm.call arm.inside →
      CoveredAt seeds books.forCurrency1.token.addr U K arm.call.start
        (books.forCurrency1.token.balance arm.call.start manager) ∧ deltaCount arm.call.start ≤ 1 ∧
      ∀ made inside after, Item.call made inside after ∈ arm.inside →
        gas ≤ made.message.gas ∧ depth ≤ made.message.context.depthLeft) :
    ∃ (removal : CallMade) (after : World) (delta fees : U256),
      Item.call removal.call removal.inside removal.after ∈ calls (tried run) ∧
      ByPosmToManager selModifyLiquidity removal.call ∧
      (∃ g meter sub trail, removal.call.result = .ok (.success (delta.toBytes ++ fees.toBytes) g meter after sub trail)) ∧
      Lp.RemovedExactly removal.call.start held.t ask.amount after ∧
      PaidAsOwedAt books held ask removal.call.start kept := by
  let B := books.forCurrency1
  let c0 := held.pool.currency0
  have currency0 : Lp.currency W held.t 0 = c0 := by change (Lp.poolKey W held.t).currency0 = _; rw [pool]
  have c1 : Lp.currency W held.t 1 = B.token.addr := by change (Lp.poolKey W held.t).currency1 = _; rw [pool, token]
  obtain ⟨removal, after, middle, delta, fees, firstChecked, checked, present, _, role, returned, order⟩ :=
    withdrawalCallback_removalAndTakesWith run posm paid currency0 c1 (Lp.FirstPaysOut.apart firstPays running.context)
      B.token.addr_ne_zero apart recorded
  obtain ⟨exactRemoval, sameState⟩ := exactAt removal present role
  obtain ⟨g, meter, sub, trail, reply⟩ := returned
  obtain ⟨removed, amounts⟩ := removalExact_at_reply exactRemoval sameState reply
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let sideRole := fun s : Side => match s with
    | .token0 => TakeCall running.context c0.toU256 ask.recipient.toU256 high after
    | .token1 => TakeCall running.context B.token.addr.toU256 ask.recipient.toU256 low middle
  have aligned : List.Forall₂ (CommittedTakeMatches (tried run))
      ((if high = 0 then [] else [sideRole .token0]) ++
       (if low = 0 then [] else [sideRole .token1])) (committedTakes (tried run)) := order
  obtain ⟨raw, bodies, each⟩ := raw_for_pair root high low sideRole aligned
  refine ⟨removal, after, delta, fees, present, role, ⟨g, meter, sub, trail, reply⟩, removed, ?_⟩
  apply paidAsOwedAt_pair (ctx := running.context) (firstWorld := after) (secondWorld := middle)
    (raw := raw) token (toAddress_toU256 B.token.addr) amounts
  · rw [enclosed]; exact bodies
  · intro live
    obtain ⟨atCall, observed⟩ := each .token0 live
    have take : TakeCall running.context c0.toU256 ask.recipient.toU256 high after
        (raw .token0).call (raw .token0).inside := observed
    refine ⟨take, fun token0 => ?_⟩
    obtain ⟨credit, start, withinRoot⟩ := token_arm_seen (seenAt := Lp.inWithdrawal root) take atCall (fun _ h => scope _ h)
    obtain ⟨covered, count, floors⟩ :=
      resources0 (raw .token0) high atCall (start.symm ▸ firstChecked) live token0 (start.symm ▸ take)
    rw [start] at covered count
    exact ⟨credit, covered, by rw [posm.1]; exact count, fun made inside w found =>
      ⟨withinRoot _ _ _ found, floors made inside w found⟩⟩
  · intro live
    obtain ⟨atCall, observed⟩ := each .token1 live
    have take : TakeCall running.context B.token.addr.toU256 ask.recipient.toU256 low middle
        (raw .token1).call (raw .token1).inside := observed
    obtain ⟨credit, start, withinRoot⟩ := token_arm_seen (seenAt := Lp.inWithdrawal root) take atCall (fun _ h => scope _ h)
    obtain ⟨covered, count, floors⟩ := resources (raw .token1) low atCall (start.symm ▸ checked) live (start.symm ▸ take)
    rw [start] at covered count
    exact ⟨take, credit, covered, count, fun made inside w found =>
      ⟨withinRoot _ _ _ found, floors made inside w found⟩⟩
  · exact pending
  · rw [posm.1]; exact member
  · exact ours
  · rintro cr atToken (m | p)
    · exact apart.1 (atToken.symm.trans m.1)
    · exact apart.2 (atToken.symm.trans p.1)
  · exact pays
  · exact pending0
  · rw [posm.1]; exact member0
  · exact firstPays

/-- Token solvency and the open count at each positive take come from the recorded callback
checkpoints: `Lp.FirstOK` where the removal returned, for a currency-0 token, and the second
token's state at the second take. The gas and depth of each payment come from the grant recorded at
its take. -/
theorem withdrawalCallback_paidAsOwedAt_of_funded {min0 min1 : Nat} {running : Frame.Running} {e : Frame.Run.End}
    (run : Frame.Run running e) {W : World} {a rword : Address} {books : RuleBooks} {held : Holding}
    {ask : Ask} {root : CallMade} {kept : Item} {seeds : List Bytes} {U U0 : Int} {K K0 g0 d0 gas depth : Nat}
    (posm : Lp.RunsPosm running.context)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool)
    (paid : Lp.RecipientResolves (Lp.LockedForRemovals (calls (tried run))) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (recorded : Lp.WithdrawalFundedCalls
      (Lp.FirstOK held.pool.currency0 books.forCurrency0 books.forCurrency1 seeds U0 K0 Posm.addr)
      (fun w => TokenState seeds books.forCurrency1.token U w K ∧ deltaCount w ≤ 1) g0 d0 gas depth
      W a held.t ask.amount min0 min1 rword (calls (tried run)))
    (enclosed : takesIn kept = committedTakes (tried run))
    (scope : ∀ i ∈ ownCalls (tried run), i ∈ ownCalls root.inside)
    (exactAt : ∀ c : CallMade, Item.call c.call c.inside c.after ∈ calls (tried run) →
      ByPosmToManager selModifyLiquidity c.call → Lp.RemovalExact W held.t ask.amount c.call ∧
        W.state = c.call.start.state)
    (pending : 0 ≤ U) (member : deltaPre Posm.addr books.forCurrency1.token.addr ∈ seeds)
    (ours : Lp.Ours root.call.message.context)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (pending0 : 0 ≤ U0) (member0 : deltaPre Posm.addr held.pool.currency0 ∈ seeds)
    (firstPays : held.pool.currency0 ≠ 0 → Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient g0 d0
      root.attempt) :
    ∃ (removal : CallMade) (after : World) (delta fees : U256),
      Item.call removal.call removal.inside removal.after ∈ calls (tried run) ∧
      ByPosmToManager selModifyLiquidity removal.call ∧
      (∃ g meter sub trail, removal.call.result = .ok (.success (delta.toBytes ++ fees.toBytes) g meter after sub trail)) ∧
      Lp.RemovedExactly removal.call.start held.t ask.amount after ∧
      PaidAsOwedAt books held ask removal.call.start kept := by
  have currency0 : Lp.currency W held.t 0 = held.pool.currency0 := by
    change (Lp.poolKey W held.t).currency0 = _; rw [pool]
  have c1 : Lp.currency W held.t 1 = books.forCurrency1.token.addr := by
    change (Lp.poolKey W held.t).currency1 = _; rw [pool, token]
  have grants {arm : CallMade} {cur amount : U256} (found : Item.call arm.call arm.inside arm.after ∈ tried run)
      (take : TakeCall running.context cur ask.recipient.toU256 amount arm.call.start arm.call arm.inside) :=
    funded_take_grants recorded currency0 c1 (Lp.FirstPaysOut.distinct firstPays) ((CallView.call_mem_calls _).mpr found) take
  apply withdrawalCallback_paidAsOwedAtWith run posm token pool paid apart recorded.forgetFloors
    enclosed scope exactAt pending member ours pays pending0 member0 firstPays
  · intro arm amount found checked _ token0 take
    exact ⟨(checked.1 token0).coveredAt, checked.2.1,
      fun _ _ _ paid => (grants found take).1 (toAddress_toU256 _) _ _ _ paid⟩
  · intro arm amount found checked _ take
    exact ⟨checked.1.coveredAt, checked.2,
      fun _ _ _ paid => (grants found take).2 (toAddress_toU256 _) _ _ _ paid⟩

end Blanc.V4.Headline
