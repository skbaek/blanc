import Blanc.Composition.Lift.UniswapV4.PositionManager.GasCallbackContinue

/-! # The withdrawal owner's two take sites and the manager's count -/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)

/-- The two take sites of the owner's callback. For any intermediate and final
predicates, the owner must continue if the transfers establish them, with
the corresponding skip rules for zero credits. The manager chooses those
predicates to carry the second payment's funds and prove the final count. -/
def OwnerTakes (query : QueryObservation) (r : Frame.Running)
    (Ps : List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop))
    (W : World) (p g0 g1 d0 d1 T0 T1 : Nat) : Prop :=
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    ∀ middle postWorld : World → Prop,
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected ∧ middle W) →
    (∀ W', TakePairStage ctx W' currency1 selected → middle W' →
      takePairCredit ctx W' currency1 = 0 → postWorld W') →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferWithPostedWorld child (recipientTag currency0)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency0))
        g0 d0 (fun W' => TakePairStage ctx W' currency1 selected ∧ middle W')) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → middle child.checkpoint.world →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferWithPostedWorld child (recipientTag currency1)
        (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
          (currencyDeltaKey ctx currency1)) g1 d1 postWorld) →
    PairTariffs r p currency0 currency1 selected W T0 T1 →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (Ps ++ takePairObservedCallsAt query ctx currency0 currency1 selected
        (takePairCredit ctx W currency0) (takePairCredit ctx W1 currency1) W W1 g0 d0 g1 d1)) ∧
      TakePairStage ctx W1 currency1 selected ∧ middle W1 ∧ postWorld out.world

/-- The deployed position manager implements the conditional pair of takes
from the prefix reached after a removal and any subscriber notice. -/
theorem Req.ownerTakes {query : QueryObservation} {r : Frame.Running}
    {Ps : List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop)}
    {W : World} {v : Vals} {m : Memory} {G c p g0 g1 d0 d1 T0 T1 : Nat}
    (R : Req r.context v)
    (reached : ReachKeeps r (Blanc.Chain.CallView.CallsAre · Ps) fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      Sh W q.state ((callRest v).drop 11) m G c)
    (notStatic : r.context.isStatic = false) (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGasOf (takePairWord r.context 0x224) (takePairWord r.context 0x244)
      T0 T1 g0 g1 ≤ G)
    (width : G < 2 ^ 256) :
    OwnerTakes query r Ps W p g0 g1 d0 d1 T0 T1 := by
  unfold OwnerTakes
  intro ctx currency0 currency1 selected middle postWorld stage0 skip0 skip1 transfer0 transfer1 tariffs
  obtain ⟨⟨pc, actual, start⟩, pre, callsPre, atTake, sameContext, initial⟩ := reached
  change pc = 0x379e at atTake
  change actual = r.context at sameContext
  subst pc
  subst actual
  obtain ⟨⟨pc, actual, state⟩, ⟨decode⟩, atHelper, sameContext, ready⟩ :=
    takePair_toTakeHelper R initial (by omega)
  change pc = 0x412c at atHelper
  change actual = r.context at sameContext
  subst pc
  subst actual
  have resolverBudget : takePairRecipientGas (takePairWord r.context 0x264) ≤ 201 := by
    unfold takePairRecipientGas
    split
    · decide
    · split <;> decide
  let path := Frame.Run.append pre decode.val
  obtain ⟨out, W1, tail, post⟩ :=
    takePair_finishCallbackWithMiddleWithQueriesAt query (T0 := T0) (T1 := T1)
      (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1) (middle := middle) (postWorld := postWorld)
      (currency0 := currency0) (currency1 := currency1) (selected := selected)
      R.code R.fork ready notStatic depth size free pointer
      (by dsimp only [currency0, currency1, ctx]; omega) width stage0 skip0 skip1
      (fun site child ⟨later⟩ => transfer0 site child ⟨Frame.Run.append path later⟩)
      (fun site child ⟨later⟩ => transfer1 site child ⟨Frame.Run.append path later⟩)
      (PairTariffs.of_prefix path tariffs)
  obtain ⟨walk, callsTail⟩ := RunKeeps.prefix decode tail
  refine ⟨out, W1, ⟨Frame.Run.append pre walk, ?_⟩, post⟩
  rw [Blanc.Chain.CallView.tried_append, Blanc.Chain.CallView.calls_append]
  exact Blanc.Chain.CallView.CallsAre.append callsPre callsTail

/-- The manager clears the open count across any owner implementing the
two stages. Keep the second credit across the first transfer and carry
the intermediate predicate even when the first take is skipped. -/
theorem takePair_finishFromPrefix_countZeroFinalWithQueriesAt (query : QueryObservation) {carry final : World → Prop} {r : Frame.Running}
    {Ps : List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop)}
    {managerCtx : CallContext} {W : World}
    {key0 key1 credit0 credit1 : U256} {p g0 g1 d0 d1 T0 T1 : Nat}
    (script : OwnerTakes query r Ps W p g0 g1 d0 d1 T0 T1)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey r.context (takePairWord r.context 0x224) = key0)
    (mapped1 : currencyDeltaKey r.context (takePairWord r.context 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1))
    (skipFinal : ∀ w, carry w → final w) :
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → carry W ∧ TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => carry w ∧ TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      (carry child.checkpoint.world ∧ takePairCredit ctx child.checkpoint.world currency1 ≠ 0) →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => final w ∧ count w = count (posted1 child.checkpoint.world))) →
    PairTariffs r p currency0 currency1 selected W T0 T1 →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (Ps ++
        takePairObservedCallsAt query ctx currency0 currency1 selected credit0 credit1 W W1
        g0 d0 g1 d1)) ∧
      carry W1 ∧ count W1 = (if credit1 = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      final out.world := by
  intro ctx currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1 tariffs
  change currencyDeltaKey ctx currency0 = key0 at mapped0
  change currencyDeltaKey ctx currency1 = key1 at mapped1
  have read0 : takePairCredit ctx W currency0 = credit0 := by
    unfold takePairCredit
    rw [mapped0, ← manager]
    exact firstCredit
  have read1 (w : World) : takePairCredit ctx w currency1 = lowCredit w := by
    unfold takePairCredit
    change (w.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency1) =
      (w.transientStorage.getD managerCtx.recipient .empty).get key1
    rw [mapped1, manager]
  have zeroAdd (x : U256) : 0 + x = x :=
    (U256.add_comm (xs := 0) (ys := x)).trans (U256.add_zero x)
  let middle := fun w : World => carry w ∧ lowCredit w = credit1 ∧ count w = (if credit1 = 0 then 0 else 1)
  have finished := script middle (fun w => final w ∧ count w = 0) stage0
    (fun zero => by
      have empty : credit0 = 0 := read0.symm.trans zero
      refine ⟨(skip0 zero).2, (skip0 zero).1, secondCredit, ?_⟩
      simpa only [ite_eq_left empty, zeroAdd] using initialCount)
    (fun w _ mid zero => by
      have empty : credit1 = 0 := ((read1 w).trans mid.2.1).symm.trans zero
      exact ⟨skipFinal w mid.1, by simpa only [ite_eq_left empty] using mid.2.2⟩)
    (fun site child path atCall spawn stack sameWorld live pair => by
      have highLive : credit0 ≠ 0 := fun zero => live (read0.trans zero)
      have postedEq : posted0 = PoolManager.GasUnlock.takePostedWorld W managerCtx.recipient key0 :=
        congrArg (fun a => PoolManager.GasUnlock.takePostedWorld W a key0) manager.symm
      have countBefore : count W = 1 + (if credit1 = 0 then 0 else 1) := by
        simpa only [ite_eq_right highLive] using initialCount
      have countPosted : count posted0 = (if credit1 = 0 then 0 else 1) := by
        rw [postedEq]
        exact takePair_countAfterDebit W managerCtx firstKey countBefore
      have creditPosted : lowCredit posted0 = credit1 := by
        rw [postedEq]
        have sameCredit : lowCredit (PoolManager.GasUnlock.takePostedWorld W managerCtx.recipient key0) =
            lowCredit W := PoolManager.GasUnlock.takePostedWorld_otherWord W managerCtx.recipient keys secondKey
        exact sameCredit.trans secondCredit
      rw [mapped0]
      exact takePairTransfer_mapPost (transfer0 site child path atCall spawn stack sameWorld live pair)
        (fun _ ⟨carried, stage, preservedCount, preservedCredit⟩ =>
          ⟨stage, carried, preservedCredit.trans creditPosted, preservedCount.trans countPosted⟩))
    (fun site child path atCall spawn stack mid live pair => by
      let w := child.checkpoint.world
      have lowLive : credit1 ≠ 0 := fun zero => live (((read1 w).trans mid.2.1).trans zero)
      have postedEq : posted1 w = PoolManager.GasUnlock.takePostedWorld w managerCtx.recipient key1 :=
        congrArg (fun a => PoolManager.GasUnlock.takePostedWorld w a key1) manager.symm
      have countBefore : count w = (1 : U256) + 0 := by
        rw [U256.add_zero]
        simpa only [ite_eq_right lowLive] using mid.2.2
      have countPosted : count (posted1 w) = 0 := by
        rw [postedEq]
        exact takePair_countAfterDebit w managerCtx secondKey countBefore
      rw [mapped1]
      exact takePairTransfer_mapPost
        (transfer1 site child path atCall spawn stack mid.2.1 mid.2.2 ⟨mid.1, live⟩ pair)
        (fun _ ⟨fin, preservedCount⟩ => ⟨fin, preservedCount.trans countPosted⟩))
    tariffs
  obtain ⟨out, W1, run, _, mid, zero⟩ := finished
  rw [read0, (read1 W1).trans mid.2.1] at run
  exact ⟨out, W1, run, mid.1, mid.2.2,
    by simpa only [count, PoolManager.GasModify.tget, manager] using zero.2, zero.1⟩

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
