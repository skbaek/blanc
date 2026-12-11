import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvency
import Blanc.Lift.UniswapV4.PositionManager.GasCallbackContinue

/-! # Coverage at the world where removal posted the two credits -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PositionManager.GasCallback

private theorem steps_of_quiet {items : List Item} (quiet : CallsAre (calls items) []) :
    ∃ rs : List Frame.Running, items = rs.map Item.step := by
  induction items with
  | nil => exact ⟨[], rfl⟩
  | cons i rest ih =>
    cases i with
    | call => exact quiet.elim
    | step r =>
      obtain ⟨rs, rfl⟩ := ih quiet
      exact ⟨r :: rs, rfl⟩

private theorem step_items (rs : List Frame.Running) :
    keeping (fun _ => False) (rs.map Item.step) = rs.map Item.step ∧
    everywhere (rs.map Item.step) = rs.map Item.step := by
  induction rs with
  | nil => simp only [List.map_nil, keeping, everywhere, and_self]
  | cons r rs ih => simp only [List.map_cons, keeping, everywhere, ih.1, ih.2, and_self]

private theorem within_constant_steps (rs : List Frame.Running) (token : Address) (amount : Nat)
    (w : World) : ∃ last, within manager token (fun _ => amount) 0 w (rs.map Item.step) =
      some (0, last) := by
  induction rs generalizing w with
  | nil => exact ⟨w, by rw [List.map_nil, within]⟩
  | cons r rs ih =>
    obtain ⟨last, followed⟩ := ih r.state.world
    refine ⟨last, ?_⟩
    rw [List.map_cons, within]
    simp only [fallTo, Nat.sub_self, Nat.le_refl, ite_true]
    change within manager token (fun _ => amount) 0 r.state.world (rs.map Item.step) = _
    exact followed

/-- A successful call-free removal moves the manager's books under the original balance bound.
The real balance is needed only at the two endpoints. There is no balance query inside this
run, so the book induction can use the entry balance throughout. -/
theorem removal_tokenState {seeds listed : List Bytes} {B : RuleBook} {child : Frame}
    {running : Frame.Running} {output : Bytes} {out : Frame.State} {gas : Nat}
    {meter : StateGasMeter} {after : World} {sub : Substate} {trail : Trail} {U : Int} {K K' : Nat}
    (apart : PreApart (seeds ++ listed ++ constantPres)) (tracked : Lp.TransferTracked seeds child)
    (plain : child.message.kind = .call) (value : child.message.context.value = 0)
    (entered : enter child = .run running) (run : Frame.Run running (.exit (.ok (.finished output out))))
    (settled : settle child (.finished output out) = .ok (.success output gas meter after sub trail))
    (quiet : ChildKeeps child (CallsAre · [])) (margin : K' ≤ K)
    (balance : B.token.balance child.checkpoint.world manager + K' ≤ B.token.balance after manager + K)
    (covered : TokenState (seeds ++ listed) B.token U child.checkpoint.world K) :
    TokenState (seeds ++ listed) B.token U after K' := by
  let before := child.checkpoint.world
  let fixed : Token := { B.token with
    balance := fun _ => B.token.balance before
    balance_lt := fun _ => B.token.balance_lt before
    balance_local := fun _ _ _ => rfl }
  have unchanged : child.message.transfer before = .ok before := by
    simp only [Message.transfer, value, ne_self_iff_false, and_false, ↓reduceIte]
  have entry := Except.ok.inj (unchanged.symm.trans ((enter_call_world plain).1 running entered))
  have initial : TokenState (seeds ++ listed) fixed U running.state.world K := entry ▸ covered
  obtain ⟨facts, hashed⟩ := tracked.2 running _ run entered ⟨_, _, _, _, _, _, settled⟩
  obtain ⟨rs, steps⟩ := steps_of_quiet (quiet _ entered _ run)
  have items : did run = rs.map Item.step := by
    rw [← keeping_never_tried run (fun _ eq => by cases eq; rfl), steps, (step_items rs).1]
  have recorded : ∀ item ∈ everywhere (did run), TokenRecorded seeds fixed item := by
    intro item seen
    refine ⟨hashed item seen, ?_⟩
    rw [items, (step_items rs).2] at seen
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp seen
    intro _ _ _ eq
    cases eq
  obtain ⟨last, followed⟩ := within_constant_steps rs fixed.addr (fixed.balance before manager)
    running.state.world
  rw [← items] at followed
  obtain ⟨atLast, exits, _⟩ := seededFrame_token apart ⟨running, _, run⟩ facts rfl recorded
    U 0 K 0 last followed (by simpa only [Nat.zero_add] using initial)
  have same : after = out.world := (settle_world settled).1 plain
  have words := (exits output out rfl).1
  rw [← same] at words
  simp only [Nat.zero_add] at atLast
  have atAfter : TokenState (seeds ++ listed) fixed U after K :=
    atLast.of_words words (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨locked, pending, G, related, bookBound, reserveBound⟩ := atAfter
  refine ⟨locked, pending, G, related, ?_, ?_⟩
  · change book _ after G B.token.addr + _ + (K : ℚ) ≤ (B.token.balance before manager : ℚ) at bookBound
    have bound : (B.token.balance before manager : ℚ) + K' ≤ (B.token.balance after manager : ℚ) + K := by
      exact_mod_cast balance
    linarith
  · intro synced
    have bound := reserveBound synced
    change book _ after G B.token.addr + _ + (K : ℚ) ≤ _ at bound
    have le : (K' : ℚ) ≤ K := by exact_mod_cast margin
    linarith

/-- At a nonzero removal's actual receipt, protected read accounts outside the manager keep
their storage. This discharges both endpoint balance and allowance obligations at the world
used by TAKE_PAIR, even though the manager updated its own persistent and transient books. -/
theorem negativeRemoval_keeps_tokenState {seeds listed : List Bytes} {B : RuleBook}
    {site : Frame.Running} {W : World} {v : Vals} {L access : Nat} {delta fees : U256}
    {after : World} {charge : Nat} {U : Int} {K : Nat}
    (apart : PreApart (seeds ++ listed ++ constantPres)) :
    let child := modifyChild site.context W site.state v L access
    Lp.TransferTracked seeds child →
    NegativeModifyCallbackReceipt site child delta fees after charge →
    ChildKeeps child (CallsAre · []) →
    (∀ a ∈ B.token.reads ++ B.allowanceReads, manager ≠ a ∧ child.checkpoint.world.state.Protected a) →
    TokenState (seeds ++ listed) B.token U child.checkpoint.world K →
    (∀ s, B.allowance child.checkpoint.world manager s = 0) →
    TokenState (seeds ++ listed) B.token U after K ∧ ∀ s, B.allowance after manager s = 0 := by
  intro child tracked receipt quiet layout covered zero
  obtain ⟨_, _, _, _, running, out, gas, meter, sub, trail, entered, ⟨run⟩, settled, _⟩ := receipt
  obtain ⟨rs, steps⟩ := steps_of_quiet (quiet _ entered _ run)
  have kept : ∀ a ∈ B.token.reads ++ B.allowanceReads, AccountKept a child.checkpoint.world after := by
    intro a read
    obtain ⟨away, prot⟩ := layout a read
    apply call_keeps prot (by exact away) entered run _ settled
    apply NoCodeRunsAs.did_of_tried
    intro made inside world seen
    rw [steps, (step_items rs).2] at seen
    obtain ⟨_, _, impossible⟩ := List.mem_map.mp seen
    cases impossible
  have bal := B.token.balance_local after child.checkpoint.world
    (fun a ha k => by rw [(kept a (List.mem_append_left _ ha)).storage])
  have allowance := B.allowance_local after child.checkpoint.world
    (fun a ha k => by rw [(kept a (List.mem_append_right _ ha)).storage])
  exact ⟨removal_tokenState apart tracked rfl rfl entered run settled quiet (le_refl _) (by rw [bal]) covered,
    fun s => by rw [allowance]; exact zero s⟩

/-- Ether coverage passes from the zero-value removal's checkpoint to the very world in which
its two credits are first available. Its manager hashes are those of the actual run. -/
theorem negativeRemoval_keeps_etherState {seeds listed : List Bytes} {site : Frame.Running}
    {W after : World} {v : Vals} {L access charge : Nat} {delta fees : U256} {U : Int}
    (apart : PreApart (seeds ++ listed ++ constantPres)) :
    let child := modifyChild site.context W site.state v L access
    Lp.TransferTracked seeds child → NegativeModifyCallbackReceipt site child delta fees after charge →
    totalEther child.checkpoint.world.state < 2 ^ 256 →
    EtherState (seeds ++ listed) U child.checkpoint.world 0 → EtherState (seeds ++ listed) U after 0 := by
  intro child tracked receipt fits covered
  obtain ⟨_, _, _, _, running, out, gas, meter, sub, trail, entered, ⟨run⟩, settled, _⟩ := receipt
  obtain ⟨facts, hashed⟩ := tracked.2 running _ run entered ⟨_, _, _, _, _, _, settled⟩
  have plain : child.message.kind = .call := rfl
  have value : child.message.context.value = 0 := rfl
  have unchanged : child.message.transfer child.checkpoint.world = .ok child.checkpoint.world := by
    simp only [Message.transfer, value, ne_self_iff_false, and_false, ↓reduceIte]
  have entry := Except.ok.inj (unchanged.symm.trans ((enter_call_world plain).1 running entered))
  have initial : EtherState (seeds ++ listed) U running.state.world 0 := entry ▸ covered
  have carried := seededFrame_ether apart fits ⟨running, _, run⟩ facts rfl hashed
    (run_start_fle fits (Nat.le_refl _) entered) U
  have final : EtherState (seeds ++ listed) U out.world 0 := by
    apply fun h => (carried h).1 _ _ rfl |>.1
    change EtherState _ U _ (if running.context.recipient = manager then running.context.value.toNat else 0)
    rw [Frame.enter_run_context entered, value]
    exact initial
  rw [(settle_world settled).1 plain]
  exact final

/-- When the removal posts a positive ether credit, the other open delta, if any, is the
same position manager's token credit. Coverage at this world funds the first take in full. -/
theorem firstEtherTake_funded {W after : World} {t : U256} {x : Nat} {token : Address}
    {S : List Bytes} {U : Int} {K : Nat}
    (removed : Lp.RemovedExactly W t x after)
    (native : Lp.currency W t 0 = 0) (other : Lp.currency W t 1 = token) (erc20 : token ≠ 0)
    (etherTracked : deltaPre Posm.addr 0 ∈ S) (tokenTracked : deltaPre Posm.addr token ∈ S)
    (covered : CoveredAt S 0 U K after (etherBalance after)) (pending : 0 ≤ U)
    (live : Lp.owed W t x 0 ≠ 0)
    (count : deltaCount after ≤ if Lp.owed W t x 1 = 0 then 1 else 2) :
    Lp.owed W t x 0 ≤ etherBalance after := by
  have eth := removed.credit 0
  have tok := removed.credit 1
  rw [native] at eth
  rw [other] at tok
  have activeEth : delta after Posm.addr 0 ≠ 0 := by rw [eth]; omega
  have limit : delta after Posm.addr 0 + (K : Int) ≤ (etherBalance after : Int) := by
    by_cases zero : Lp.owed W t x 1 = 0
    · rw [ite_eq_left zero] at count
      exact covered.credit_le_of_count pending (opened := [(Posm.addr, 0)])
        (by simp only [List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self])
        (fun p hp => List.mem_singleton.mp hp ▸ etherTracked)
        (fun p hp => List.mem_singleton.mp hp ▸ activeEth) count etherTracked
        (fun _ hp => congrArg Prod.fst (List.mem_singleton.mp hp))
    · rw [ite_eq_right zero] at count
      have activeTok : delta after Posm.addr token ≠ 0 := by rw [tok]; omega
      apply covered.credit_le_of_count pending (opened := [(Posm.addr, 0), (Posm.addr, token)])
      · simp only [List.nodup_cons, List.mem_singleton, Prod.mk.injEq, true_and, erc20.symm,
          not_false_eq_true, List.not_mem_nil, List.nodup_nil, and_self]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact etherTracked
        · exact List.mem_singleton.mp h ▸ tokenTracked
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | h
        · exact activeEth
        · exact List.mem_singleton.mp h ▸ activeTok
      · exact count
      · exact etherTracked
      · intro b hb
        rcases List.mem_cons.mp hb with h | h
        · exact congrArg Prod.fst h
        · exact congrArg Prod.fst (List.mem_singleton.mp h)
  rw [eth] at limit
  omega

/-- The native arm's EVM balance check follows from the removal receipt and the incoming
ether invariant. The count in the receipt decides whether one or two credits are open. -/
theorem negativeRemoval_etherFunds {seeds listed : List Bytes} {site : Frame.Running}
    {W atRemoval after : World} {v : Vals} {L access charge x : Nat} {t packed fees : U256}
    {token : Address} {U : Int} (apart : PreApart (seeds ++ listed ++ constantPres))
    (native : Lp.currency atRemoval t 0 = 0) (other : Lp.currency atRemoval t 1 = token)
    (erc20 : token ≠ 0) (etherTracked : deltaPre Posm.addr 0 ∈ seeds ++ listed)
    (tokenTracked : deltaPre Posm.addr token ∈ seeds ++ listed) (pending : 0 ≤ U) :
    let child := modifyChild site.context W site.state v L access
    let high := packed.arithmeticShiftRight 128
    Lp.TransferTracked seeds child → NegativeModifyCallbackReceipt site child packed fees after charge →
    totalEther child.checkpoint.world.state < 2 ^ 256 → EtherState (seeds ++ listed) U child.checkpoint.world 0 →
    Lp.RemovedExactly atRemoval t x after →
    (∀ i : Fin 2, balanceDeltaPart packed.toNat i = (Lp.owed atRemoval t x i : Int)) →
    high ≠ 0 → ¬ (after.state.get UniswapV4.PositionManager.GasToCall.managerWord.toAddress).balance < high := by
  intro child high tracked receipt fits covered removed amounts active
  have atTake := negativeRemoval_keeps_etherState apart tracked receipt fits covered
  have highInt := (balanceDeltaPart_word packed).1.symm.trans (amounts 0)
  have lowInt := (balanceDeltaPart_word packed).2.symm.trans (amounts 1)
  have highNat : high.toNat = Lp.owed atRemoval t x 0 := by
    change high.toInt = _ at highInt
    rw [← WordBits.toInt_toNat_of_nonneg (by omega : ¬ high.toInt < 0), highInt, Int.toNat_natCast]
  have live : Lp.owed atRemoval t x 0 ≠ 0 := by
    intro zero
    apply active
    apply U256.toNat_inj
    exact highNat.trans zero
  have observed := receipt.2.2.2.1
  change (after.transientStorage.getD UniswapV4.PositionManager.GasToCall.managerWord.toAddress .empty).get
    UniswapV4.PoolManager.countSlotU256 =
      (if high = 0 then 0 else 1) + (if U256.signextend 0xf packed = 0 then 0 else 1) at observed
  rw [managerWord_toAddress, UniswapV4.PoolManager.countSlotU256_eq, ite_eq_right active] at observed
  have count : deltaCount after ≤ if Lp.owed atRemoval t x 1 = 0 then 1 else 2 := by
    by_cases zero : U256.signextend 0xf packed = 0
    · have number := WordBits.U256.toInt_eq_zero_iff.mpr zero
      rw [ite_eq_left zero] at observed
      rw [ite_eq_left (by omega)]
      exact (congrArg U256.toNat observed).le
    · have number : (U256.signextend 0xf packed).toInt ≠ 0 :=
        fun hz => zero (WordBits.U256.toInt_eq_zero_iff.mp hz)
      rw [ite_eq_right zero] at observed
      rw [ite_eq_right (by omega)]
      exact (congrArg U256.toNat observed).le
  have funds := firstEtherTake_funded removed native other erc20 etherTracked tokenTracked
    atTake.coveredAt pending live count
  rw [U256.lt_iff_toNat_lt_toNat, managerWord_toAddress, highNat]
  exact Nat.not_lt_of_ge funds

end Blanc.V4.Headline
