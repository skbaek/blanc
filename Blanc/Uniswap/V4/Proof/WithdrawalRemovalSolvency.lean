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
  obtain ⟨facts, hashed⟩ := tracked.2 running _ run entered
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

end Blanc.V4.Headline
