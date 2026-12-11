import Blanc.Uniswap.V4.Proof.WithdrawalRequestReceipts
import Blanc.Uniswap.V4.Proof.WithdrawalFundedRun

/-!
# The withdrawal join: `WithdrawnIn` for the request's call

Composes the request envelope, the singleton committed removal, its resumed world and the two
payments into `WithdrawnIn` for the withdrawal request's call. The three endpoint facts at the
call's final world (fees counted afresh, liquidity lower by the amount, no subscriber) are T3,
owned by WSL; they enter as the one named hypothesis `Lp.WithdrawalEndpoints`, in the shape a T3
lemma would conclude from the removal's own facts.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasToCall (lockWord)

/-- **T3, the three endpoint facts of a withdrawal** (WSL-owned): for the removal and the world
`w'` the request's call returns in, the fees owed count afresh from the removal if liquidity
remains, the position's liquidity at `w'` is lower by exactly the amount than where the removal
starts, and the position has no subscriber at `w'`. -/
def Lp.WithdrawalEndpoints (held : Holding) (ask : Ask) (removal : CallMade) (w' : World) : Prop :=
  (ask.amount < Lp.liquidity removal.call.start held.t → FeesCountAfresh removal held.t) ∧
  Lp.liquidity w' held.t = Lp.liquidity removal.call.start held.t - ask.amount ∧
  Lp.hasSubscriber w' held.t = false

/-- **The withdrawal join, for the request's call.** From the funded envelope of the request's
calls, the removal it opens read exactly, the token's payout rule, the call returning at rest in
`w'` (`returns`), and T3 (`endpoints`, WSL's, taken as the one hypothesis: for the request's only
removal, starting where the callback starts, leaving the position as `Lp.RemovedExactly` says in
the world the callback resumed in, and the call returning in `w'`, the three endpoint facts hold),
the withdrawal is made in that call. -/
theorem withdrawal_join {min0 min1 : Nat} {W : World} {root : CallMade} {books : RuleBooks} {held : Holding} {ask : Ask}
    {seeds : List Bytes} {U U0 : Int} {K K0 g0 d0 gas depth : Nat} {w' : World} {rword : Address}
    (posm : Lp.RunsPosm root.call.message.context)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool)
    (paid : Lp.RecipientResolves
      (fun r => r = root.call.message.context.caller ∧ W.state.Protected Posm.addr) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (recorded : Lp.WithdrawalEnvelopeCalls root.call.message.context
      (Lp.WithdrawalFundedCalls
        (Lp.FirstOK held.pool.currency0 books.forCurrency0 books.forCurrency1 seeds U0 K0 Posm.addr)
        (fun w => TokenState seeds books.forCurrency1.token U w K ∧
        deltaCount w ≤ 1) g0 d0 gas depth W root.call.message.context.caller held.t ask.amount min0 min1 rword)
      (calls root.inside))
    (opens : Lp.RemovalOpensThen W root.call.message.context held.t ask.amount min0 min1
      (Lp.currency W held.t 0) (Lp.currency W held.t 1) rword
      (fun c _ => Lp.RemovalExact W held.t ask.amount c) root.inside)
    (pending : 0 ≤ U) (member : deltaPre Posm.addr books.forCurrency1.token.addr ∈ seeds)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (pending0 : 0 ≤ U0) (member0 : deltaPre Posm.addr held.pool.currency0 ∈ seeds)
    (firstPays : held.pool.currency0 ≠ 0 → Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient g0 d0
      root.attempt)
    (returns : ReturnsTo root.call.result w')
    (endpoints : ∀ removal : CallMade, liquidityCallsIn root.kept = [removal] →
      removal.call.start = Lp.callbackWorld W root.call.message.context.caller →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      Lp.WithdrawalEndpoints held ask removal w') :
    WithdrawnIn books held ask root.call.result root.kept := by
  obtain ⟨removal, after, _, _, _, only, _, start, _, resumed, removed, paid⟩ :=
    withdrawalRequest_paidAsOwedAt posm token pool paid apart recorded opens pending member pays pending0 member0
      firstPays
  rw [← resumed] at removed
  obtain ⟨afresh, lower, unsubscribed⟩ := endpoints removal only start removed
  exact ⟨w', removal, returns, only, paid, afresh, lower, unsubscribed⟩

/-- A cleared lock word of a frame running as the position manager is `Lp.NoRequest`. -/
theorem Lp.noRequest_of_lockWord {ctx : CallContext} {W : World} (hrec : ctx.recipient = Posm.addr)
    (h : lockWord W ctx = 0) : Lp.NoRequest W := by
  unfold lockWord at h
  rw [hrec, ← lockSlot_word] at h
  unfold Lp.NoRequest tload
  rw [h]
  rfl

/-- The request's call item, entered with the request frame's run that finishes with the lock
clear and the manager locked: the call returns at rest in the run's final world, and its body is
what that run tried. -/
theorem withdrawal_returnsTo_of_run {f : Frame} {root : CallMade} {s out : Frame.State}
    (item : CallItemOf f root.call root.inside) (entered : enter f = .run ⟨0, f.message.context, s⟩)
    (kind : f.message.kind = .call)
    (run : Frame.Run ⟨0, f.message.context, s⟩ (.exit (.ok (.finished [] out))))
    (hrec : f.message.context.recipient = Posm.addr)
    (cleared : lockWord out.world f.message.context = 0) (locked : Locked out.world) :
    ReturnsTo root.call.result out.world ∧ root.inside = tried run := by
  rcases item with ⟨_, done, _⟩ | ⟨_, cr, raw, c, enters, _, result, contents⟩
  · rw [entered] at done
    contradiction
  · cases enters.symm.trans entered
    cases Frame.Run.exit_unique c run
    cases Subsingleton.elim c run
    have settled := MessageExecution.settle_ok_call f [] out kind
    exact ⟨⟨⟨_, _, _, _, _, result.trans settled⟩, locked, Lp.noRequest_of_lockWord hrec cleared⟩, contents⟩

/-- **The request's call returns where its frame's run does**: for every run of the request's
frame from `⟨0, ctx, s⟩` that finishes with the position manager's lock clear and the manager
locked, the call `root` returns at rest in the run's final world and its body is what that run
tried. A call item of a frame entered there gives it (`Lp.returnsBack_of_item`); so does a
transaction's own call (`Lp.returnsBack_of_execution`). -/
def Lp.ReturnsBack (root : CallMade) (ctx : CallContext) (s : Frame.State) : Prop :=
  ∀ out (run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))),
    lockWord out.world ctx = 0 → Locked out.world →
      ReturnsTo root.call.result out.world ∧ root.inside = tried run

/-- `withdrawal_returnsTo_of_run`, as `Lp.ReturnsBack`. -/
theorem Lp.returnsBack_of_item {f : Frame} {root : CallMade} {s : Frame.State}
    (item : CallItemOf f root.call root.inside) (entered : enter f = .run ⟨0, f.message.context, s⟩)
    (kind : f.message.kind = .call) (hrec : f.message.context.recipient = Posm.addr) :
    Lp.ReturnsBack root f.message.context s :=
  fun _ run cleared locked => withdrawal_returnsTo_of_run item entered kind run hrec cleared locked

/-- **The withdrawal join from the request's frame** (a positive amount, no subscriber). The
request's call item is the frame `f` entered at its first instruction; the request walk on that
frame supplies the funded envelope, the exact removal and the call's return at rest; the join
(`withdrawal_join`) gives `WithdrawnIn`. Still taken: the per-site `core` and `funded` (the
latter is what `Lp.pair_finishRemoval` concludes from its own per-site premises), the
public pool, recipient and token facts, the seed bookkeeping, and T3 (`endpoints`, WSL's). -/
theorem withdrawal_join_of_frame {min0 min1 : Nat} {f : Frame} {root : CallMade} {s : Frame.State} {G : Nat} {W : World}
    {books : RuleBooks} {held : Holding} {ask : Ask} {seeds : List Bytes} {U U0 : Int}
    {K K0 g0 d0 gas depth : Nat} {rword : Address} (deadline : Nat)
    (item : CallItemOf f root.call root.inside) (message : root.call.message = f.message)
    (entered : enter f = .run ⟨0, f.message.context, s⟩) (kind : f.message.kind = .call)
    (hcode : f.message.context.code = Posm.code) (hfork : f.message.context.block.fork ∈ managerForks)
    (hcd : f.message.context.calldata = Lp.withdrawalWith W held.t ask.amount deadline min0 min1 rword)
    (hlive : f.message.context.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : f.message.context.isStatic = false)
    (hdepth : 4 + max d0 depth ≤ f.message.context.depthLeft) (hrec : f.message.context.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W f.message.context.caller held.t) (hx : 0 < ask.amount)
    (hpart : ask.amount ≤ Lp.liquidity W held.t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W held.t)) (wordsApart : Lp.WordsApart W held.t)
    (hfresh : Sh W s [] Memory.empty G 0) (hG : G + 351900 < 2 ^ 256)
    (hgas : Lp.withdrawGasFloor false g0 gas 0 ≤ G)
    (core : ∀ callback state site access,
      Lp.NegativeRemovalSite W f.message.context G held.t ask.amount min0 min1 rword callback state site access →
      Lp.NegativeModifyCore W f.message.context.caller held.t ask.amount min0 min1 site access fun _ _ _ _ => True)
    (funded : ∀ callback state site access,
      Lp.NegativeRemovalSite W f.message.context G held.t ask.amount min0 min1 rword callback state site access →
      ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
        (Lp.WithdrawalFundedCalls
        (Lp.FirstOK held.pool.currency0 books.forCurrency0 books.forCurrency1 seeds U0 K0 Posm.addr)
        (fun w => TokenState seeds books.forCurrency1.token U w K ∧
          deltaCount w ≤ 1) g0 d0 gas depth W f.message.context.caller held.t ask.amount min0 min1 rword) ∧
        (out.world.transientStorage.getD PositionManager.GasToCall.managerWord.toAddress .empty).get
          PoolManager.countSlotU256 = 0)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool)
    (paid : Lp.RecipientResolves (· = f.message.context.caller) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (pending : 0 ≤ U) (member : deltaPre Posm.addr books.forCurrency1.token.addr ∈ seeds)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (pending0 : 0 ≤ U0) (member0 : deltaPre Posm.addr held.pool.currency0 ∈ seeds)
    (firstPays : held.pool.currency0 ≠ 0 → Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient g0 d0
      root.attempt)
    (endpoints : ∀ (removal : CallMade) (w' : World), liquidityCallsIn root.kept = [removal] →
      removal.call.start = Lp.callbackWorld W root.call.message.context.caller →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      ReturnsTo root.call.result w' → Lp.WithdrawalEndpoints held ask removal w') :
    WithdrawnIn books held ask root.call.result root.kept := by
  obtain ⟨out, run, _, cleared, locked, opens, recorded⟩ :=
    Lp.withdrawalUntil_negative_fundedExact (g1 := gas) (d1 := depth) held.t ask.amount rword
      deadline hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside hx hpart quiet
      wordsApart hfresh hG hgas core funded
  obtain ⟨returns, inside⟩ := withdrawal_returnsTo_of_run item entered kind run hrec cleared locked
  have ctxEq : root.call.message.context = f.message.context := by rw [message]
  rw [← inside, ← ctxEq] at opens recorded
  have prot : W.state.Protected Posm.addr := by
    refine .inr ?_
    change (W.state.getCode Posm.addr).size ≠ 0
    rw [hposm]
    decide +kernel
  exact withdrawal_join (by rw [ctxEq]; exact ⟨hrec, hcode⟩) token pool
    (paid.mono fun sender => ⟨sender.trans (by rw [ctxEq]), prot⟩) apart recorded opens
    pending member pays pending0 member0 firstPays returns fun removal only start removed =>
      endpoints removal out.world only start removed returns

end Blanc.V4.Headline
