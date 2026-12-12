import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinBooks
import Blanc.Chain.RecipientsFacts
import Blanc.Chain.RunFacts

/-!
# The position's record as read, the token's reads, and the block's top-level calls

Three premises of the withdrawal's join at the landing world, in the shape the statement's parts
will supply them:

* `Lp.RecordAsRead`: the position manager's record of the position (its pool key and range) is at
  a world what it was at the end of block `readAt`; `Lp.position_eq_of_recordAsRead` reads it as
  the position itself, the `asRead` premise of `Lp.joinBooks_of_landing`.
* `Lp.tokenLayout_of_coded`: the token's state premises at the callback's world (`layout`,
  `code`) from code at the accounts the token's books read, and at the token, where the request
  starts.
* `Lp.rootsOK_of_landing`: the block's top-level calls so far enter as `RootEntry` says, from
  their entered states and short call data (the recipient part is proved here).
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof

/-- **The position's record is as read**: at world `W`, the pool key and the range the position
manager records for position `t` are those it recorded at the end of block `readAt`. -/
def Lp.RecordAsRead (hist : History) (readAt : Nat) (W : World) (t : U256) : Prop :=
  ∀ inHist : readAt < hist.runs.length,
    Lp.poolKey W t = Lp.poolKey (stateWorld hist.runs[readAt].post.state) t ∧
      (Lp.position W t).lo = (Lp.position (stateWorld hist.runs[readAt].post.state) t).lo ∧
      (Lp.position W t).hi = (Lp.position (stateWorld hist.runs[readAt].post.state) t).hi

/-- A record as read names the position as read. -/
theorem Lp.position_eq_of_recordAsRead {hist : History} {readAt : Nat} {W : World} {t : U256}
    (record : Lp.RecordAsRead hist readAt W t) (inHist : readAt < hist.runs.length) :
    Lp.position W t = Lp.position (stateWorld hist.runs[readAt].post.state) t := by
  obtain ⟨key, lo, hi⟩ := record inHist
  change (⟨Lp.poolKey W t, Posm.addr, (Lp.position W t).lo, (Lp.position W t).hi, t⟩ : Pos) =
    ⟨Lp.poolKey (stateWorld hist.runs[readAt].post.state) t, Posm.addr,
      (Lp.position (stateWorld hist.runs[readAt].post.state) t).lo,
      (Lp.position (stateWorld hist.runs[readAt].post.state) t).hi, t⟩
  rw [key, lo, hi]

/-- **The token's layout and code at the callback's world**, from code where the request starts at
each account the token's balances and allowances are read from, none of them the manager, and at
the token itself. -/
theorem Lp.tokenLayout_of_coded {B : RuleBook} {W : World} (a : Address)
    (reads : ∀ b ∈ B.token.reads ++ B.allowanceReads, manager ≠ b ∧ (W.state.get b).code.size ≠ 0)
    (coded : (W.state.get B.token.addr).code.size ≠ 0) :
    (∀ b ∈ B.token.reads ++ B.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W a).state.Protected b) ∧
      ((Lp.callbackWorld W a).state.get B.token.addr).code.size ≠ 0 := by
  rw [Lp.callbackWorld_state]
  exact ⟨fun b member => ⟨(reads b member).1, protected_of_code (reads b member).2⟩, coded⟩

/-- **The block's top-level calls so far enter as `RootEntry` says**, given that each starts in an
entered state with call data shorter than `2^63` bytes: their recipients are in order. -/
theorem Lp.rootsOK_of_landing {hist : History} (landing : BlockInProgress hist)
    (entered : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, root.running.Entered)
    (short : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      root.running.context.calldata.length < 2 ^ 63) :
    ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root := by
  have recipient : ∀ (ran : Body.RecordedResult) {start : Body.InterimResult}
      {ops : List BodyOperation}, Body.runRecorded landing.block start ops = .ok ran →
      ∀ root ∈ ran.executions, RecipientOK root.running := by
    intro ran start ops executed root member
    obtain ⟨records, final⟩ := ran
    obtain ⟨rec, hrec, hroot⟩ := List.mem_filterMap.mp member
    obtain ⟨q, op, next, hstep⟩ := body_run_records executed rec hrec
    exact stepRun_root_recipientOK hstep hroot
  intro root member
  refine ⟨entered root member, short root member, ?_⟩
  rcases List.mem_append.mp member with inPre | inTxs
  · exact recipient landing.pre landing.preRan root inPre
  · exact recipient landing.txs landing.txsRan root inTxs

end Blanc.V4
