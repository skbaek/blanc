import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvencyDebit

/-! # Coverage at the two payment calls of a withdrawal -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open PoolManager.GasUnlock (takePostedWorld TakeTransferReturn)
open PositionManager.GasCallback (TakePairTransferWithPostedWorld currencyDeltaKey takePairCredit)
open PositionManager.GasToCall (managerWord)
open Headline

/-- A payment in the withdrawal's raw trace, observed at the frame spawned by
the take. On a successful return its recorded continuation has the settled world. -/
structure Lp.ReachedPayment (root : CallMade) (child : Frame) (c : CallMade) : Prop where
  message : c.call.message = child.message
  item : CallItemOf child c.call c.inside
  seen : CallView.Item.call c.call c.inside c.after ∈ ownCalls root.inside
  after_success : ∀ out gas meter world sub trail,
    c.call.result = .ok (.success out gas meter world sub trail) → c.after = world

/-- A prefix reaching the payment supplies its trace record even when the
enclosing take later fails. The inclusion follows the enclosing contract calls. -/
theorem Lp.ReachedPayment.of_prefix {root : CallMade} {start site : Frame.Running}
    {exit : Except Fault Frame.Exit} {child : Frame} {p : Pending} {pc : Nat}
    (run : Frame.Run start (.exit exit)) (path : Frame.Run.Prefix start site)
    (spawn : step site = .ok (.spawn child p pc)) (room : child.checkpoint.stack.length < 1024)
    (fork : site.context.block.rules.stateGas = none)
    (enclosed : ∀ i ∈ ownCalls (CallView.tried run), i ∈ ownCalls root.inside) :
    ∃ c, c.call.caller = some site.context ∧ Lp.ReachedPayment root child c := by
  obtain ⟨made, inside, after, caller, msg, item, seen, returned⟩ :=
    payment_at_reached_site_world run path spawn room fork
  exact ⟨⟨made, inside, after⟩, caller, msg, item, enclosed _ seen, returned⟩

/-- At a payment reached by a take, the EVM's bound on the child's output
follows from the take's gas grant. This also covers precompile replies. -/
theorem Lp.takePayment_reply_width {take child : Frame} {start site : Frame.Running}
    {p : Pending} {pc gas : Nat} {c : CallMade} {out : Bytes} {world : World}
    (entered : enter take = .run start) (path : Frame.Run.Prefix start site)
    (spawn : step site = .ok (.spawn child p pc)) (fork : take.message.context.block.rules.stateGas = none)
    (grant : take.message.gas < 2 ^ 63) (item : CallItemOf child c.call c.inside)
    (returns : ReturnsWithin c gas out world) : out.length < 2 ^ 256 := by
  let tail := Frame.Run.canonical site
  let F : Frame.Run.Node := ⟨start, _, Frame.Run.append path tail⟩
  let N : Frame.Run.Node := ⟨site, _, tail⟩
  have inside : N ∈ Frame.Run.spine F.run :=
    (Frame.Run.Node.prefix_iff_mem_spine F N).mp ⟨path, rfl, rfl⟩
  obtain ⟨v, same, visit⟩ := spine_visit_exists inside
  have rules : start.context.block.rules.stateGas = none := by rwa [Frame.enter_run_context entered]
  have siteRules := Frame.Run.visits_block F.run visit
  have bound := Frame.Run.visits_memoryPotential_le F.run rules visit
  rw [same] at bound siteRules
  have size : Machine.memoryPotential start.state.machine < 2 ^ 63 := by
    obtain ⟨_, _, machine⟩ := Frame.enterWith_run (f := take) (start := take.startState) entered
    have empty : start.state.machine.memory.size = 0 := by rw [machine]; rfl
    unfold Machine.memoryPotential
    rw [enter_run_gasMeasure entered, empty]
    exact grant
  obtain ⟨⟨left, meter, sub, trail, ok, _⟩, _⟩ := returns
  have result : Frame.ChildResult child c.call.result := by
    rcases item with ⟨_, done, _, _⟩ | ⟨_, _, _, run, ran, _, recorded, _⟩
    · exact .done done
    · rw [recorded, ← (Frame.run_iff ..).mp ⟨run⟩]
      exact .ran ran
  rw [ok] at result
  have width := step_spawn_result_output_length_lt_two_pow_63 spawn
    (siteRules ▸ rules) (bound.trans_lt size) result
  exact Nat.lt_trans width (by decide)

/-- The transfer witness and the trace record describe the same outcome, even
when the child runs code before returning. -/
theorem Lp.takeReturn_result {child : Frame} {made : CallView.Call} {inside : List CallView.Item}
    {P : World → Prop} (item : CallItemOf child made inside) (result : TakeTransferReturn child P) :
    made.result = .ok (.success result.output result.gas result.meter result.world result.sub result.trail) := by
  rcases item with ⟨_, enterDone, _, _⟩ | ⟨_, running, raw, run, enterRan, _, recorded, _⟩
  · rcases result.settled with done | ⟨_, _, ran, _⟩
    · exact Frame.Entry.done.inj (enterDone.symm.trans done)
    · cases enterDone.symm.trans ran
  · rcases result.settled with done | ⟨other, _, entered, ⟨actual⟩, settled⟩
    · cases enterRan.symm.trans done
    · cases Frame.Entry.run.inj (enterRan.symm.trans entered)
      cases Frame.Run.exit_unique run actual
      exact recorded.trans settled

/-- Read the native-payment response at the ETH call the take actually
reaches. The recipient may itself call the manager during that payment. -/
theorem Lp.firstEtherTake_returnsWithin {root : CallMade} {take : Frame} {posted : World}
    {r : Address} {amount : U256} {g d : Nat} (ours : Lp.Ours root.call.message.context)
    (outside : ∀ ctx : CallContext, ctx.recipient = r → ¬ Lp.Ours ctx)
    (pays : EtherPaysOut r g d root.attempt)
    (payments : Lp.TakeNested take 0 posted (fun child => ∃ c, Lp.ReachedPayment root child c ∧
      IsManagerCall (.payEther r amount) c.call)) : Lp.TakeReturnsWithin take 0 posted g d := by
  intro running site child entered path atCall spawn checkpoint
  obtain ⟨c, recorded, role⟩ := payments running site child entered path atCall spawn checkpoint
  have answers := pays.at_raw_payment ours (outside _ role.2.1.2) recorded.seen
  exact ⟨c, recorded.message, recorded.item, Lp.PaymentReturns.ether answers role⟩

/-- Strengthen the first ETH transfer's existing postcondition with coverage
and zero allowances of the second token in the very same returned world. -/
theorem Lp.firstEtherTake_with_coverage {root : CallMade} {take : Frame} {before : World}
    {caller r : Address} {amount : U256} {seeds listed : List Bytes}
    {B : RuleBook} {U : Int} {K g d : Nat} {P : World → Prop}
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member : deltaPre caller 0 ∈ seeds ++ listed)
    (read : (before.transientStorage.getD manager .empty).get
      (PoolManager.deltaSlotU256 caller.toU256 (0 : Address).toU256) = amount)
    (positive : amount ≠ 0) (small : amount.toNat < 2 ^ 127) (token : B.token.addr ≠ 0)
    (unlocked : Unlocked before) (protectedManager : before.state.Protected manager)
    (fits : totalEther before.state < 2 ^ 256) (ours : Lp.Ours root.call.message.context)
    (outside : ∀ ctx : CallContext, ctx.recipient = r → ¬ Lp.Ours ctx)
    (keeps : KeepsRulesInside B root.attempt) (zero : ∀ spender, B.allowance before manager spender = 0)
    (covered : TokenState (seeds ++ listed) B.token U before K) :
    let posted := takePostedWorld before manager (PoolManager.deltaSlotU256 caller.toU256 (0 : Address).toU256)
    TakePairTransferWithPostedWorld take 0 posted g d P →
    Lp.TakeNested take 0 posted (Lp.TransferTracked seeds) →
    Lp.TakeNested take 0 posted (fun child => ∃ c, Lp.ReachedPayment root child c ∧
      IsManagerCall (.payEther r amount) c.call) →
    TakePairTransferWithPostedWorld take 0 posted g d (fun w =>
      P w ∧ TokenState (seeds ++ listed) B.token U w K ∧ ∀ spender, B.allowance w manager spender = 0) := by
  intro posted transfer tracks payments running site child entered path atCall spawn checkpoint gas depth nonstatic
  obtain ⟨result, cap, accepted⟩ := transfer running site child entered path atCall spawn checkpoint gas depth nonstatic
  obtain ⟨c, recorded, role⟩ := payments running site child entered path atCall spawn checkpoint
  have settled := Lp.takeReturn_result recorded.item result
  have found := recorded.seen
  rw [recorded.after_success _ _ _ _ _ _ settled] at found
  have next := firstTake_keeps_secondToken apart member read positive small token.symm unlocked protectedManager
    checkpoint (tracks running site child entered path atCall spawn checkpoint) recorded.message recorded.item role
    (outside _ role.2.1.2) (recorded.message.symm ▸ nonstatic) (.inr role.2.2.2) (fun _ => fits)
    settled ours found keeps zero covered
  exact ⟨⟨result.output, result.gas, result.meter, result.world, result.sub, result.trail,
    result.settled, result.post, next⟩, cap, accepted⟩

/-- Use coverage handed to the second take at its actual checkpoint and the
public token rule on the enclosing attempt to discharge the token response. -/
theorem Lp.secondTokenTake_returnsWithin {root : CallMade} {take : Frame} {B : RuleBook}
    {ctx : CallContext} {cur : U256} {r : Address} {S : List Bytes} {U : Int} {K g d : Nat}
    (covered : TokenState S B.token U take.checkpoint.world K) (pending : 0 ≤ U)
    (single : deltaCount take.checkpoint.world ≤ 1) (member : deltaPre ctx.recipient B.token.addr ∈ S)
    (token : cur.toAddress = B.token.addr) (small : (takePairCredit ctx take.checkpoint.world cur).toNat < 2 ^ 127)
    (positive : takePairCredit ctx take.checkpoint.world cur ≠ 0) (ours : Lp.Ours root.call.message.context)
    (outside : ∀ context : CallContext, context.recipient = B.token.addr → ¬ Lp.Ours context)
    (pays : TokenPaysOut B r g d root.attempt) (fork : take.message.context.block.rules.stateGas = none)
    (grant : take.message.gas < 2 ^ 63) :
    let posted := takePostedWorld take.checkpoint.world managerWord.toAddress (currencyDeltaKey ctx cur)
    Lp.TakeNested take (cur.and addrMask) posted (fun child => ∃ c, Lp.ReachedPayment root child c ∧
      IsManagerCall (.transfer B.token.addr r (takePairCredit ctx take.checkpoint.world cur)) c.call) →
    Lp.TakeReturnsWithin take (cur.and addrMask) posted g d := by
  intro posted payments running site child entered path atCall spawn checkpoint
  obtain ⟨c, recorded, role⟩ := payments running site child entered path atCall spawn checkpoint
  obtain ⟨prefixPath⟩ := path
  have width := fun out world (returned : ReturnsWithin c g out world) =>
    Lp.takePayment_reply_width entered prefixPath spawn fork grant recorded.item returned
  have answers := pays.at_raw_payment ours (outside _ role.2.1.2) recorded.seen
  exact ⟨c, recorded.message, recorded.item, Lp.secondTake_paymentReturns covered.coveredAt pending single
    member token small positive recorded.message recorded.item checkpoint role answers width⟩

end Blanc.V4
