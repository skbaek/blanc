import Blanc.Lift.UniswapV4.PoolManager.ClaimTransferBody
import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed

/-! Checked world effects for the deployed ERC-6909 `mint` (`0x156e29f6`) and `burn` (`0xf5298aca`)
PoolManager entries, combining transient `_accountDelta` updates with persistent claim/allowance
storage updates. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain Blanc.V4

private theorem claim_read_two_zero (m : Memory) (left right : U256) :
    (((m.write (U256.toNat 0) left.toBytes).write (Bytes.toU256 [0x20]).toNat right.toBytes).read
      (U256.toNat 0) (Bytes.toU256 [0x40]).toNat).1.keccak = keccakTwoWords left right := by
  rw [show U256.toNat 0 = (Bytes.toU256 []).toNat from by decide]
  exact claim_read_two m left right

private theorem u256_toInt_add_of_bounds {a b : U256}
    (hge : -2 ^ 255 ≤ a.toInt + b.toInt) (hlt : a.toInt + b.toInt < 2 ^ 255) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [WordBits.U256.toInt_add]
  exact bmod_eq_self (k := 256) (by decide) hge hlt

private theorem sltCheck_eq_ite (x y : U256) :
    x.sltCheck y = if x.toInt < y.toInt then 1 else 0 := by
  unfold U256.sltCheck
  by_cases h : x.toInt < y.toInt
  · rw [ite_eq_left h, ite_eq_left (U256.signedLt_iff_toInt_lt.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hs => h (U256.signedLt_iff_toInt_lt.mp hs))]

private theorem u256_sub_one_add (x : U256) : (0 - (1 : U256)) + x = x - 1 := by
  apply U256.toInt_inj
  rw [WordBits.U256.toInt_add, WordBits.U256.toInt_sub, WordBits.U256.toInt_sub]
  have h1 : ((0 : U256).toInt - (1 : U256).toInt) = -1 := by decide
  have h1_bmod : ((-1 : Int).bmod (2 ^ 256)) = -1 :=
    bmod_eq_self (k := 256) (by decide) (by decide) (by decide)
  have h : (-1 + x.toInt) = (x.toInt - (1 : U256).toInt) := by
    change -1 + x.toInt = x.toInt - 1
    omega
  rw [h1, h1_bmod, h]

private theorem u256_add_sub_cancel (x y : U256) : x + y - y = x := by
  apply U256.toInt_inj
  rw [WordBits.U256.toInt_sub, WordBits.U256.toInt_add, Int.bmod_sub_bmod]
  have h : (x.toInt + y.toInt - y.toInt) = x.toInt := by omega
  rw [h]
  exact bmod_eq_self (k := 256) (by decide) (U256.le_toInt x) (U256.toInt_lt x)

/-- Exact transient-storage step of `_accountDelta` (`c129`/`c193`) on `w -> w'`. -/
structure ClaimDeltaStep (recipient : Address) (slot delta : U256) (w w' : World) : Prop where
  state : w'.state = w.state
  otherAcct : ∀ a, a ≠ recipient →
    w'.transientStorage.getD a .empty = w.transientStorage.getD a .empty
  slotVal : (w'.transientStorage.getD recipient .empty).get slot =
    (w.transientStorage.getD recipient .empty).get slot + delta
  intAdd : ((w.transientStorage.getD recipient .empty).get slot + delta).toInt =
    ((w.transientStorage.getD recipient .empty).get slot).toInt + delta.toInt
  countVal : (w'.transientStorage.getD recipient .empty).get countSlotU256 =
    (w.transientStorage.getD recipient .empty).get countSlotU256 +
      (if (w.transientStorage.getD recipient .empty).get slot + delta ≠ 0 then 1 else 0) -
      (if (w.transientStorage.getD recipient .empty).get slot ≠ 0 then 1 else 0)
  otherSlot : ∀ k, k ≠ slot → k ≠ countSlotU256 →
    (w'.transientStorage.getD recipient .empty).get k =
      (w.transientStorage.getD recipient .empty).get k

theorem ClaimDeltaStep.refl (recipient : Address) (slot : U256) (w : World) :
    ClaimDeltaStep recipient slot 0 w w :=
  ⟨rfl, fun _ _ => rfl, (U256.add_zero _).symm,
    by rw [U256.add_zero, show (0 : U256).toInt = 0 from rfl, Int.add_zero],
    by rw [U256.add_zero]
       by_cases h : (w.transientStorage.getD recipient .empty).get slot = 0
       · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, U256.add_zero, U256.sub_zero]
       · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, u256_add_sub_cancel],
    fun _ _ _ => rfl⟩

/-- `c173`: checked `int256` addition `(a + b)`, recording exact signed addition without overflow. -/
theorem c173_intAdd_run {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {a b retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3b29_c173 o)
    (hst : s.stack = a :: b :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      s'.stack = (a + b) :: rest ∧ s'.memory.ByteEq mem ∧ s'.world = w0 ∧
        (a + b).toInt = a.toInt + b.toInt) o := by
  dsimp only [t_3b29_c173] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s hcnd hs hst hm hw
    dsimp only [t_3b43_c173] at hs
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    norm_stack_runp hstf
    refine ⟨hstf, hmf, hwf, ?_⟩
    have h0 : (Bytes.toU256 [] : U256) = 0 := rfl
    have h0int : (0 : U256).toInt = 0 := rfl
    rw [h0, sltCheck_eq_ite, sltCheck_eq_ite, h0int] at hcnd
    change (((if a.toInt < 0 then (1 : U256) else 0).eqCheck 0).and
          (if (a + b).toInt < b.toInt then (1 : U256) else 0)).or
        ((if a.toInt < 0 then (1 : U256) else 0).and
          ((if (a + b).toInt < b.toInt then (1 : U256) else 0).eqCheck 0)) = 0 at hcnd
    have ha_lo : (-((2 ^ 255 : Nat) : Int)) ≤ a.toInt := U256.le_toInt a
    have ha_hi : a.toInt < ((2 ^ 255 : Nat) : Int) := U256.toInt_lt a
    have hb_lo : (-((2 ^ 255 : Nat) : Int)) ≤ b.toInt := U256.le_toInt b
    have hb_hi : b.toInt < ((2 ^ 255 : Nat) : Int) := U256.toInt_lt b
    have hmod : (a + b).toInt = Int.bmod (a.toInt + b.toInt) (2 ^ 256) := WordBits.U256.toInt_add a b
    have hdef : Int.bmod (a.toInt + b.toInt) (2 ^ 256) =
        let m := (a.toInt + b.toInt) % ((2 ^ 256 : Nat) : Int)
        if m < (((2 ^ 256 : Nat) : Int) + 1) / 2 then m else m - ((2 ^ 256 : Nat) : Int) :=
      Int.bmod_def _ _
    have h255_half : (((2 ^ 256 : Nat) : Int) + 1) / 2 = ((2 ^ 255 : Nat) : Int) := by decide
    have h255_pos : ((2 ^ 255 : Nat) : Int) < ((2 ^ 256 : Nat) : Int) := by decide
    by_cases ha : a.toInt < 0
    · have hlt : (a + b).toInt < b.toInt := by
        by_contra hnot
        rw [ite_eq_left ha, ite_eq_right hnot] at hcnd
        have hbad : (((1 : U256).eqCheck 0).and 0).or ((1 : U256).and ((0 : U256).eqCheck 0)) = 1 := by decide
        rw [hbad] at hcnd
        exact U256.one_ne_zero hcnd
      have hsum_ge : -((2 ^ 255 : Nat) : Int) ≤ a.toInt + b.toInt := by
        by_contra hlt_lo
        have hk_nn : 0 ≤ a.toInt + b.toInt + ((2 ^ 256 : Nat) : Int) := by omega
        have hk_lt : a.toInt + b.toInt + ((2 ^ 256 : Nat) : Int) < ((2 ^ 255 : Nat) : Int) := by omega
        have hm' : (a.toInt + b.toInt) % ((2 ^ 256 : Nat) : Int) =
            a.toInt + b.toInt + ((2 ^ 256 : Nat) : Int) := by
          rw [← Int.add_emod_right _ ((2 ^ 256 : Nat) : Int)]
          exact Int.emod_eq_of_lt hk_nn (lt_trans hk_lt h255_pos)
        have hab : (a + b).toInt = a.toInt + b.toInt + ((2 ^ 256 : Nat) : Int) := by
          rw [hmod, hdef, hm', h255_half, ite_eq_left hk_lt]
        omega
      exact u256_toInt_add_of_bounds hsum_ge (by omega)
    · have hge : b.toInt ≤ (a + b).toInt := by
        by_contra hnot
        have hlt : (a + b).toInt < b.toInt := by omega
        rw [ite_eq_right ha, ite_eq_left hlt] at hcnd
        have hbad : (((0 : U256).eqCheck 0).and 1).or ((0 : U256).and ((1 : U256).eqCheck 0)) = 1 := by decide
        rw [hbad] at hcnd
        exact U256.one_ne_zero hcnd
      have hsum_lt : a.toInt + b.toInt < ((2 ^ 255 : Nat) : Int) := by
        by_contra hlt_hi
        have hk_lt : a.toInt + b.toInt < ((2 ^ 256 : Nat) : Int) := by omega
        have hm' : (a.toInt + b.toInt) % ((2 ^ 256 : Nat) : Int) = a.toInt + b.toInt :=
          Int.emod_eq_of_lt (by omega) hk_lt
        have hab : (a + b).toInt = a.toInt + b.toInt - ((2 ^ 256 : Nat) : Int) := by
          rw [hmod, hdef, hm', h255_half, ite_eq_right (by omega)]
        omega
      exact u256_toInt_add_of_bounds (by omega) hsum_lt
  · intro s _ hs hst hm hw
    dsimp only [t_1d94_c173] at hs
    step_runp_all
    exact runp_last_revert_ret hs

private theorem c193_delta_run {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {slot delta retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hdelta : delta ≠ 0) (hslot_cnt : slot ≠ countSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3126_c193 o)
    (hst : s.stack = slot :: delta :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      s'.stack = rest ∧ s'.memory.ByteEq mem ∧ ClaimDeltaStep ctx.recipient slot delta w0 s'.world) o := by
  dsimp only [t_3126_c193] at hs
  step_runp_all
  norm_stack_runp hst
  apply runp_callNext_ret hs hst hm hw
  · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
    have hcert173 : cert.prog[173]? = some t_3b29_c173 := rfl
    rw [hcert173] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c173_intAdd_run hs₁ hst₁ hm₁ hw₁
  · intro _ s₂ _ _ _ ⟨hst, hm, hw, hint⟩ hs
    set old := (w0.transientStorage.getD ctx.recipient .empty).get slot
    dsimp only [t_3132_c193] at hs
    step_runp_all
    norm_stack_runp hst
    apply runp_tstore hs hst hm
    intro s hs hst hm hwst_t hself_t hotherk_t hothera_t
    rw [hw] at hwst_t hotherk_t hothera_t
    have hw : s.world = s.world := rfl
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s hnew hs hst hm hw
      have hold_ne : old ≠ 0 := by
        intro h0
        apply hdelta
        have h0' : (0 : U256) + delta = delta := by rw [U256.add_comm, U256.add_zero]
        rw [h0, h0'] at hnew
        exact hnew
      dsimp only [t_313a_c193] at hs
      step_runp_all
      have hw1 := hw
      apply runp_tstore hs hst hm
      intro s hs hst hm hwst_c hself_c hotherk_c hothera_c
      have hw : s.world = s.world := rfl
      dsimp only [t_31a1_c193] at hs
      step_runp_all
      apply runp_ret hs hst hm hw
      intro sf hstf hmf hwf
      have hm1 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = 0 - (1 : U256) := by decide
      have hcnt_slot : Bytes.toU256 [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8,
          0x7b, 0x71, 0x25, 0xa4, 0x4c, 0x58, 0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51,
          0xcf, 0xd7, 0x87, 0x29, 0xc5, 0xd9, 0x9a, 0x0b] = countSlotU256 := rfl
      rw [hcnt_slot] at hself_c
      refine ⟨hstf, hmf, ⟨?_, fun a ha => ?_, ?_, hint, ?_, fun k hk1 hk2 => ?_⟩⟩
      · rw [hwf, hwst_c, hw1, hwst_t]
      · rw [hwf, hothera_c a ha, hw1, hothera_t a ha]
      · rw [hwf, hotherk_c slot hslot_cnt, hw1, hself_t]
      · rw [hwf, hself_c, hotherk_t countSlotU256 hslot_cnt.symm,
          ite_eq_right (not_not.mpr hnew), ite_eq_left hold_ne, U256.add_zero, hm1,
          U256.add_comm, u256_sub_one_add]
      · rw [hwf, hotherk_c k hk2, hw1, hotherk_t k hk1]
    · intro s hnew_ne hs hst hm hw
      dsimp only [t_31a3_c193] at hs
      step_runp_all
      apply runp_branch hs hst hm hw
      · intro s hold_nz hs hst hm hw
        have hold_ne : old ≠ 0 := U256.eqCheck_eq_zero_iff.mp hold_nz
        dsimp only [t_31a9_c193] at hs
        apply runp_ret hs hst hm hw
        intro sf hstf hmf hwf
        refine ⟨hstf, hmf, ⟨?_, fun a ha => ?_, ?_, hint, ?_, fun k hk1 _ => ?_⟩⟩
        · rw [hwf, hwst_t]
        · rw [hwf, hothera_t a ha]
        · rw [hwf, hself_t]
        · rw [hwf, hotherk_t countSlotU256 hslot_cnt.symm, ite_eq_left hnew_ne,
            ite_eq_left hold_ne, u256_add_sub_cancel]
        · rw [hwf, hotherk_t k hk1]
      · intro s hold_z hs hst hm hw
        have hold0 : old = 0 := U256.eqCheck_ne_zero_iff.mp hold_z
        dsimp only [t_31aa_c193] at hs
        step_runp_all
        have hw1 := hw
        apply runp_tstore hs hst hm
        intro s hs hst hm hwst_c hself_c hotherk_c hothera_c
        have hw : s.world = s.world := rfl
        apply runp_ret hs hst hm hw
        intro sf hstf hmf hwf
        have h1 : Bytes.toU256 [0x01] = (1 : U256) := by decide
        have hcnt_slot : Bytes.toU256 [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8,
            0x7b, 0x71, 0x25, 0xa4, 0x4c, 0x58, 0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51,
            0xcf, 0xd7, 0x87, 0x29, 0xc5, 0xd9, 0x9a, 0x0b] = countSlotU256 := rfl
        rw [hcnt_slot] at hself_c
        refine ⟨hstf, hmf, ⟨?_, fun a ha => ?_, ?_, hint, ?_, fun k hk1 hk2 => ?_⟩⟩
        · rw [hwf, hwst_c, hw1, hwst_t]
        · rw [hwf, hothera_c a ha, hw1, hothera_t a ha]
        · rw [hwf, hotherk_c slot hslot_cnt, hw1, hself_t]
        · rw [hwf, hself_c, hotherk_t countSlotU256 hslot_cnt.symm,
            ite_eq_left hnew_ne, ite_eq_right (not_not.mpr hold0), U256.sub_zero, h1, U256.add_comm]
        · rw [hwf, hotherk_c k hk2, hw1, hotherk_t k hk1]

private theorem deltaSlot_keccak_eq (m : Memory) (target tok : U256) :
    (((m.write 0 (target &&& mask160).toBytes).write 0x20 (tok &&& mask160).toBytes).read 0 0x40).1.keccak =
      deltaSlotU256 target tok := by
  rw [clear_delta_preimage]
  rfl

/-- `c129` (`_accountDelta`): updates `tstore[deltaSlot(target, tok)] += signextend 15 delta`,
producing a `ClaimDeltaStep` and preserving memory at offsets `≥ 0x40`. -/
theorem c129_delta_run {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {tok delta target retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hslot_cnt : (Bytes.toU256 [0x0f]).signextend delta ≠ 0 → deltaSlotU256 target tok ≠ countSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_30f0_c129 o)
    (hst : s.stack = tok :: delta :: target :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      s'.stack = rest ∧
        (∀ j, 0x40 ≤ j → s'.memory.byteAt j = mem.byteAt j) ∧
        ClaimDeltaStep ctx.recipient (deltaSlotU256 target tok) ((Bytes.toU256 [0x0f]).signextend delta) w0 s'.world) o := by
  dsimp only [t_30f0_c129] at hs
  step_runp_all
  norm_stack_runp hst
  apply runp_branch hs hst hm hw
  · intro s hse_nz hs hst hm hw
    have hne : (Bytes.toU256 [0x0f]).signextend delta ≠ 0 := U256.eqCheck_eq_zero_iff.mp hse_nz
    dsimp only [t_30fd_c129] at hs
    step_runp_all
    norm_stack_runp hst
    have h0 : (Bytes.toU256 []).toNat = 0 := by decide
    have h20 : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
    have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
    have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
    have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
    rw [h0, h20, h40, hmask, hand_eq target mask160, hand_eq tok mask160, deltaSlot_keccak_eq] at hst
    apply runp_jump hs hst hm hw
    intro s g hg hs hst hm hw
    have hcert193 : cert.prog[193]? = some t_3126_c193 := rfl
    rw [hcert193] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have h193 := c193_delta_run hne (hslot_cnt hne) hs hst hm hw
    cases o with
    | halted e =>
      cases e with
      | finished _ _ => exact False.elim h193
      | reverted _ _ => trivial
      | halted _ _ => trivial
    | returned sf =>
      obtain ⟨hstf, hmf, step⟩ := h193
      refine ⟨hstf, fun j hj => ?_, step⟩
      rw [hmf j]
      exact (Memory.byteAt_write_of_ge (by omega : 0x20 + 32 ≤ j)).trans
        (Memory.byteAt_write_of_ge (by omega : 0 + 32 ≤ j))
  · intro s hwz hs hst hm hw
    have hse0 : (Bytes.toU256 [0x0f]).signextend delta = 0 := U256.eqCheck_ne_zero_iff.mp hwz
    dsimp only [t_31f3_c129] at hs
    step_runp_all
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    rw [hwf, hse0]
    exact ⟨hstf, fun j _ => hmf j, ClaimDeltaStep.refl _ _ _⟩

private theorem mintBurn_runp_log4 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {off sz t0 t1 t2 t3 : U256} {rest : List U256} {mem : Memory} {w : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain (.log 4)) f) o)
    (hst : s.stack = off :: sz :: t0 :: t1 :: t2 :: t3 :: rest) (hm : s.memory.ByteEq mem)
    (hw : s.world = w)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w → Q o) : Q o := by
  cases hs with
  | next step tail =>
    have stack : s.stack = off :: sz :: [t0, t1, t2, t3] ++ rest := hst
    obtain ⟨hst', hm', hw'⟩ := step_log stack rfl step.run
    exact k _ tail hst' (fun j => (hm' j).trans (hm j)) (hw'.trans hw)

theorem c129_delta_state_run {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {tok delta target retAddr : U256} {rest : List U256} {mem : Memory} {ws : State} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_30f0_c129 o)
    (hst : s.stack = tok :: delta :: target :: retAddr :: rest) (hm : s.memory.ByteEq mem)
    (hws : s.world.state = ws) :
    ReturnsPred (fun s' =>
      s'.stack = rest ∧
        (∀ j, 0x40 ≤ j → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world.state = ws) o := by
  dsimp only [t_30f0_c129] at hs
  have hw : s.world = s.world := rfl
  step_runp_all
  norm_stack_runp hst
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_30fd_c129] at hs
    step_runp_all
    apply runp_jump hs hst hm hw
    intro s g hg hs hst hm hw
    have hcert193 : cert.prog[193]? = some t_3126_c193 := rfl
    rw [hcert193] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    dsimp only [t_3126_c193] at hs
    step_runp_all
    norm_stack_runp hst
    apply runp_callNext_ret hs hst hm hw
    · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
      have hcert173 : cert.prog[173]? = some t_3b29_c173 := rfl
      rw [hcert173] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c173_intAdd_run hs₁ hst₁ hm₁ hw₁
    · intro _ s₂ _ _ _ ⟨hst, hm, hw, _⟩ hs
      have hws2 : s₂.world.state = ws := (congrArg World.state hw).trans hws
      have hw : s₂.world = s₂.world := rfl
      dsimp only [t_3132_c193] at hs
      step_runp_all
      norm_stack_runp hst
      apply runp_tstore hs hst hm
      intro s hs hst hm hwst_t _ _ _
      have hwst_t' : s.world.state = ws := hwst_t.trans ((congrArg World.state hw).trans hws2)
      let w_t := s.world
      have hw : s.world = w_t := rfl
      have h0 : (Bytes.toU256 []).toNat = 0 := by decide
      have h20 : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
      step_runp_all
      apply runp_branch hs hst hm hw
      · intro s _ hs hst hm hw
        dsimp only [t_313a_c193] at hs
        step_runp_all
        apply runp_tstore hs hst hm
        intro s hs hst hm hwst_c _ _ _
        have hws_c : s.world.state = ws := hwst_c.trans ((congrArg World.state hw).trans hwst_t')
        let w_c := s.world
        have hw : s.world = w_c := rfl
        dsimp only [t_31a1_c193] at hs
        step_runp_all
        apply runp_ret hs hst hm hw
        intro sf hstf hmf hwf
        refine ⟨hstf, fun j hj => ?_, (congrArg World.state hwf).trans hws_c⟩
        rw [hmf j, h0, h20]
        exact (Memory.byteAt_write_of_ge (by omega : 0x20 + 32 ≤ j)).trans
          (Memory.byteAt_write_of_ge (by omega : 0 + 32 ≤ j))
      · intro s _ hs hst hm hw
        dsimp only [t_31a3_c193] at hs
        step_runp_all
        apply runp_branch hs hst hm hw
        · intro s _ hs hst hm hw
          dsimp only [t_31a9_c193] at hs
          apply runp_ret hs hst hm hw
          intro sf hstf hmf hwf
          refine ⟨hstf, fun j hj => ?_, (congrArg World.state hwf).trans hwst_t'⟩
          rw [hmf j, h0, h20]
          exact (Memory.byteAt_write_of_ge (by omega : 0x20 + 32 ≤ j)).trans
            (Memory.byteAt_write_of_ge (by omega : 0 + 32 ≤ j))
        · intro s _ hs hst hm hw
          dsimp only [t_31aa_c193] at hs
          step_runp_all
          apply runp_tstore hs hst hm
          intro s hs hst hm hwst_c _ _ _
          have hws_c : s.world.state = ws := hwst_c.trans ((congrArg World.state hw).trans hwst_t')
          let w_c := s.world
          have hw : s.world = w_c := rfl
          apply runp_ret hs hst hm hw
          intro sf hstf hmf hwf
          refine ⟨hstf, fun j hj => ?_, (congrArg World.state hwf).trans hws_c⟩
          rw [hmf j, h0, h20]
          exact (Memory.byteAt_write_of_ge (by omega : 0x20 + 32 ≤ j)).trans
            (Memory.byteAt_write_of_ge (by omega : 0 + 32 ≤ j))
  · intro s _ hs hst hm hw
    dsimp only [t_31f3_c129] at hs
    step_runp_all
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    exact ⟨hstf, fun j _ => hmf j, (congrArg World.state hwf).trans hws⟩

theorem c122_claim_decode {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {sz ret : U256} {rest : List U256} {mem : Memory} {w : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2d85_c122 o)
    (hst : s.stack = sz :: ret :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w) :
    ReturnsPred (fun s' =>
      calldataWord ctx.calldata 4 = calldataWord ctx.calldata 4 &&& mask160 ∧
      s'.stack = calldataWord ctx.calldata 0x44 :: calldataWord ctx.calldata 0x24 ::
        calldataWord ctx.calldata 4 :: rest ∧
      s'.memory.ByteEq mem ∧ s'.world = w) o := by
  dsimp only [t_2d85_c122] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_2db0_c122] at hs
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s ok hs hst hm hw
      have h4 : (Bytes.toU256 [0x04]).toNat = 4 := by decide
      have h24 : (Bytes.toU256 [0x24]).toNat = 0x24 := by decide
      have h44 : (Bytes.toU256 [0x44]).toNat = 0x44 := by decide
      have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
      rw [h4, hmask] at ok
      have clean : calldataWord ctx.calldata 4 = calldataWord ctx.calldata 4 &&& mask160 :=
        u256_sub_eq_zero_iff_eq.mp ok
      dsimp only [t_2dd0_c122] at hs
      step_runp_all
      rw [h4, h24, h44] at hst
      apply runp_ret hs hst hm hw
      intro next hst hm hw'
      exact ⟨clean, hst, hm, hw'⟩
    · intro s _ hs hst hm hw
      dsimp only [t_0330_c122] at hs
      step_runp_all
      exact runp_last_revert_ret hs
  · intro s _ hs hst hm hw
    dsimp only [t_0330_c122] at hs
    step_runp_all
    exact runp_last_revert_ret hs

private theorem c132_log4_stop {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {words : List U256} {m : Memory} {w : World} {o : Outcome}
    {x0 x1 x2 x3 x4 x5 x6 : U256}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_03ed_c132 o)
    (hst : s.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: words)
    (hm : s.memory.ByteEq m) (hw : s.world = w) :
    FinishedPred (fun _ st => st.world = w) o := by
  dsimp only [t_03ed_c132] at hs
  step_runp_all
  norm_stack_runp hst
  apply mintBurn_runp_log4 hs hst hm hw
  intro s hs hst hm hw
  exact runp_last_stop hw hs

/-! ### `mint(address,uint256,uint256)` (`0x156e29f6`, `t_29d5_c211`) -/

/-- World effect of a successful deployed `mint` call (`0x156e29f6`). -/
structure MintBodyEffect (ctx : CallContext) (owner : Address) (cur amount : U256)
    (w w' : World) : Prop where
  unlocked : (w.transientStorage.getD ctx.recipient .empty).get unlockedSlotU256 ≠ 0
  fits : amount.toNat < 2 ^ 127
  claimStep : ∃ (wMid : World) (credit : U256),
    ClaimDeltaStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 cur) (0 - amount) w wMid ∧
    credit.toNat = (claimStored ctx wMid (claimKey owner.toU256 cur)).toNat + amount.toNat ∧
    ClaimStore ctx (claimKey owner.toU256 cur) credit wMid w'

private theorem mint_after_credit {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {credit key amount topic ownerW cur : U256} {rest : List U256} {m : Memory}
    {w₁ : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_025f_c211 o)
    (hst : s.stack = credit :: key :: amount :: (Nat.toU256 0x3ed) :: topic :: (0 : U256) ::
      ownerW :: cur :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w₁) :
    FinishedPred (fun _ st => ClaimStore ctx key credit w₁ st.world) o := by
  dsimp only [t_025f_c211] at hs
  step_runp_all
  apply claim_runp_sstore hs hst hm hw
  intro s hs hst hm write
  have hw : s.world = s.world := rfl
  step_runp_all
  apply runp_jump hs hst hm hw
  intro s g hg hs hst hm hw
  have found : cert.prog[132]? = some t_03ed_c132 := rfl
  rw [found] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have ret := c132_log4_stop hs hst hm hw
  cases o with
  | returned _ => exact ret
  | halted ex => cases ex with
    | finished _ _ => dsimp only [FinishedPred] at ret ⊢; rwa [ret]
    | reverted | halted => trivial

/-- Checked deployed `mint` body (`t_29d5_c211`). -/
theorem c211_mint_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hslot_cnt : ∀ amount : U256, amount ≠ 0 →
      deltaSlotU256 ctx.caller.toU256 (calldataWord ctx.calldata 0x24) ≠ countSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_29d5_c211 o)
    (hst : s.stack = rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    FinishedPred (fun _ st =>
      let owner := (calldataWord ctx.calldata 4).toAddress
      let cur := calldataWord ctx.calldata 0x24 &&& mask160
      let amount := calldataWord ctx.calldata 0x44
      MintBodyEffect ctx owner cur amount w0 st.world) o := by
  dsimp only [t_29d5_c211] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_29db_c211] at hs
    step_runp_all
    apply runp_callNext_fin hs hst hm hw
    · intro s g oc hg hst hm hw hs
      have found : cert.prog[122]? = some t_2d85_c122 := rfl
      rw [found] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c122_claim_decode hs hst hm hw
    · intro _ s _ _ _ ⟨hown, hst, hm, hw⟩ hs
      dsimp only [t_29e3_c211] at hs
      step_runp_all
      have huslot : Bytes.toU256 [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84,
          0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d,
          0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] = unlockedSlotU256 := rfl
      rw [huslot] at hst
      apply runp_branch hs hst hm hw
      · intro s hunl hs hst hm hw
        have unlocked : (w0.transientStorage.getD ctx.recipient .empty).get unlockedSlotU256 ≠ 0 :=
          U256.eqCheck_eq_zero_iff.mp hunl
        dsimp only [t_2a0c_c211] at hs
        step_runp_all
        norm_stack_runp hst
        have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
        have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
        rw [hmask, hand_eq] at hst
        apply runp_callNext_fin hs hst hm hw
        · intro s g oc hg hst hm hw hs
          have found : cert.prog[128]? = some t_30aa_c128 := rfl
          rw [found] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c128_spec hs hst hm hw
        · intro _ s _ _ _ ⟨fits, hst, hm, hw⟩ hs
          dsimp only [t_2a55_c211] at hs
          step_runp_all
          norm_stack_runp hst
          have h0f : Bytes.toU256 [0x0f] = (15 : U256) := by decide
          have h0_eq : Bytes.toU256 [] = (0 : U256) := rfl
          rw [clear_amount_signextend fits, h0_eq, h0f, clear_neg_signextend fits] at hst
          apply runp_callNext_fin hs hst hm hw
          · intro s g oc hg hst hm hw hs
            have found : cert.prog[129]? = some t_30f0_c129 := rfl
            rw [found] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            refine c129_delta_run (fun hne => ?_) hs hst hm hw
            rw [h0f, clear_neg_signextend fits] at hne
            have hanz : calldataWord ctx.calldata 0x44 ≠ 0 := by
              intro hz
              apply hne
              rw [hz]
              rfl
            unfold deltaSlotU256
            have hmask_cur : ((calldataWord ctx.calldata 0x24 &&& mask160) &&& mask160) =
                calldataWord ctx.calldata 0x24 &&& mask160 := by
              rw [mask160_and_toAddress_toU256, mask160_and_toAddress_toU256, toAddress_toU256]
            rw [hmask_cur]
            exact hslot_cnt _ hanz
          · intro _ s_mid _ _ _ ⟨hst, hm_mid, hdelta⟩ hs
            have hm : s_mid.memory.ByteEq s_mid.memory := Memory.ByteEq.refl _
            have hw : s_mid.world = s_mid.world := rfl
            dsimp only [t_2a62_c211] at hs
            step_runp_all
            norm_stack_runp hst
            have hown' : (calldataWord ctx.calldata 4).and mask160 =
                (calldataWord ctx.calldata 4).toAddress.toU256 := mask160_and_toAddress_toU256 _
            have h4 : Bytes.toU256 [4] = (4 : U256) := rfl
            rw [hown', h4, claim_read_two_zero, claim_read_two_zero] at hst
            apply claim_runp_sload hs hst hm hw
            intro s hs hst hm hw
            step_runp_all
            apply runp_callNext_fin hs hst hm hw
            · intro s g oc hg hst hm hw hs
              have found : cert.prog[124]? = some t_2ffa_c124 := rfl
              rw [found] at hg
              obtain ⟨rfl⟩ := Option.some.inj hg
              exact claim_credit_run hs hst hm hw
            · intro _ s _ _ _ ⟨more, hst, hm, hw⟩ hs
              have h3ed : Bytes.toU256 [0x03, 0xed] = Nat.toU256 0x3ed := rfl
              rw [h3ed] at hst
              have ret := mint_after_credit hs hst hm hw
              cases o with
              | returned _ => exact ret
              | halted ex => cases ex with
                | finished _ _ =>
                  rw [h0f, clear_neg_signextend fits] at hdelta
                  exact ⟨unlocked, fits, s_mid.world, _, hdelta, more, ret⟩
                | reverted | halted => trivial
      · intro s _ hs hst hm hw
        dsimp only [t_04d7_c211] at hs
        step_runp_all
        exact runp_last_revert_fin hs
  · intro s _ hs hst hm hw
    dsimp only [t_0330_c211] at hs
    step_runp_all
    exact runp_last_revert_fin hs

/-- Top-level world outcome for a finished deployed `mint` frame (`0x156e29f6`). -/
theorem mint_outcome {F : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (raw : F.exit = .ok (.finished out st))
    (hlen : 4 ≤ F.start.context.calldata.length ∧ F.start.context.calldata.length < 2 ^ 128)
    (selector : calldataSelector F.start.context.calldata = 0x156e29f6)
    (hslot_cnt : ∀ amount : U256, amount ≠ 0 →
      deltaSlotU256 F.start.context.caller.toU256 (calldataWord F.start.context.calldata 0x24) ≠ countSlotU256) :
    let ctx := F.start.context
    let owner := (calldataWord ctx.calldata 4).toAddress
    let cur := calldataWord ctx.calldata 0x24 &&& mask160
    let amount := calldataWord ctx.calldata 0x44
    MintBodyEffect ctx owner cur amount F.start.state.world st.world := by
  have word := calldataWord_shr_of_selector selector (by decide : 0x156e29f6 < 2 ^ 32)
  have route : (findSelector (Nat.toU256 0x156e29f6) 32 c0_dispatch_head).map Subtype.val = some 211 := by
    decide +kernel
  rcases F with ⟨r, exit, run⟩
  dsimp only at raw
  subst exit
  obtain ⟨f, found, hrun⟩ := PoolManager.lift (codeEq.trans code_eq_managerCode.symm)
    entered.pc (by trivial) run
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have mem : r.state.memory.ByteEq Memory.empty := by
    have empty : r.state.memory = Memory.empty := entered.memory
    rw [empty]
    exact Memory.ByteEq.refl _
  obtain ⟨s, g, found, hs, hst, hm, hw⟩ := manager_dispatch_entry hlen word (by decide)
    route hrun entered.stack mem rfl
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[211]? = some t_29d5_c211 from rfl))
  exact c211_mint_spec hslot_cnt hs hst hm hw

/-! ### `burn(address,uint256,uint256)` (`0xf5298aca`, `t_0334_c237`) -/

/-- World effect of a successful deployed `burn` call (`0xf5298aca`). -/
structure BurnBodyEffect (ctx : CallContext) (owner : Address) (cur amount : U256)
    (w w' : World) : Prop where
  unlocked : (w.transientStorage.getD ctx.recipient .empty).get unlockedSlotU256 ≠ 0
  fits : amount.toNat < 2 ^ 127
  claimStep : ∃ (wMid : World) (debit : U256),
    ClaimDeltaStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 cur) amount w wMid ∧
    ((ClaimStore ctx (claimKey owner.toU256 cur) debit wMid w' ∧
      debit.toNat + amount.toNat = (claimStored ctx wMid (claimKey owner.toU256 cur)).toNat) ∨
    (∃ (wAllow : World) (val : U256),
      ctx.caller ≠ owner ∧
      (claimStored ctx wMid (claimOperatorKey owner.toU256 ctx.caller.toU256) &&& 0xff) = 0 ∧
      claimStored ctx wMid (claimAllowKey owner.toU256 ctx.caller.toU256 cur) ≠ U256.max ∧
      ClaimStore ctx (claimAllowKey owner.toU256 ctx.caller.toU256 cur) val wMid wAllow ∧
      ClaimStore ctx (claimKey owner.toU256 cur) debit wAllow w' ∧
      debit.toNat + amount.toNat = (claimStored ctx wAllow (claimKey owner.toU256 cur)).toNat))

private theorem burn_after_debit {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {debit key amount topic ownerW cur : U256} {rest : List U256} {m : Memory}
    {w₁ : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_025f_c5 o)
    (hst : s.stack = debit :: key :: amount :: (Nat.toU256 0x3ed) :: topic :: ownerW ::
      (0 : U256) :: cur :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w₁) :
    FinishedPred (fun _ st => ClaimStore ctx key debit w₁ st.world) o := by
  dsimp only [t_025f_c5] at hs
  step_runp_all
  apply claim_runp_sstore hs hst hm hw
  intro s hs hst hm write
  have hw : s.world = s.world := rfl
  step_runp_all
  apply runp_jump hs hst hm hw
  intro s g hg hs hst hm hw
  have found : cert.prog[132]? = some t_03ed_c132 := rfl
  rw [found] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have ret := c132_log4_stop hs hst hm hw
  cases o with
  | returned _ => exact ret
  | halted ex => cases ex with
    | finished _ _ => dsimp only [FinishedPred] at ret ⊢; rwa [ret]
    | reverted | halted => trivial

private theorem burn_c5_body {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {amount topic ownerW cur : U256} {rest : List U256} {m : Memory} {w₁ : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_03cc_c5 o)
    (hst : s.stack = amount :: (Nat.toU256 0x3ed) :: topic :: ownerW :: (0 : U256) :: cur :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w₁) :
    FinishedPred (fun _ st => ∃ debit : U256,
      ClaimStore ctx (claimKey ownerW cur) debit w₁ st.world ∧
      debit.toNat + amount.toNat = (claimStored ctx w₁ (claimKey ownerW cur)).toNat) o := by
  dsimp only [t_03cc_c5] at hs
  step_runp_all
  rw [claim_read_two_zero, claim_read_two_zero] at hst
  apply claim_runp_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  apply runp_callNext_fin hs hst hm hw
  · intro s g oc hg hst hm hw hs
    have found : cert.prog[123]? = some t_2fed_c123 := rfl
    rw [found] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact claim_debit_run hs hst hm hw
  · intro _ s _ _ _ ⟨less, hst, hm, hw⟩ hs
    have ret := burn_after_debit hs hst hm hw
    cases o with
    | returned _ => exact ret
    | halted ex => cases ex with
      | finished _ _ => exact ⟨_, ret, less⟩
      | reverted | halted => trivial

private theorem burn_c6_to_c5 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {x0 x1 amount topic ownerW cur : U256} {rest : List U256} {m : Memory} {w₁ : World}
    {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0452_c6 o)
    (hst : s.stack = x0 :: x1 :: amount :: (Nat.toU256 0x3ed) :: topic :: ownerW :: (0 : U256) ::
      cur :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w₁) :
    FinishedPred (fun _ st => ∃ debit : U256,
      ClaimStore ctx (claimKey ownerW cur) debit w₁ st.world ∧
      debit.toNat + amount.toNat = (claimStored ctx w₁ (claimKey ownerW cur)).toNat) o := by
  dsimp only [t_0452_c6] at hs
  step_runp_all
  apply runp_jump hs hst hm hw
  intro s g hg hs hst hm hw
  have found : cert.prog[5]? = some t_03cc_c5 := rfl
  rw [found] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact burn_c5_body hs hst hm hw

private theorem burn_c4_branch {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {cond amount topic ownerW cur r0 : U256} {rest : List U256} {m : Memory} {w₁ : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_03c7_c4 o)
    (hst : s.stack = cond :: amount :: (Nat.toU256 0x3ed) :: topic :: ownerW :: (0 : U256) ::
      cur :: r0 :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w₁)
    (hown : ownerW = ownerW.toAddress.toU256)
    (hcond : cond ≠ 0 → ctx.caller ≠ ownerW.toAddress ∧
      (claimStored ctx w₁ (claimOperatorKey ownerW.toAddress.toU256 ctx.caller.toU256) &&& 0xff) = 0) :
    FinishedPred (fun _ st => ∃ debit : U256,
      (ClaimStore ctx (claimKey ownerW.toAddress.toU256 cur) debit w₁ st.world ∧
        debit.toNat + amount.toNat = (claimStored ctx w₁ (claimKey ownerW.toAddress.toU256 cur)).toNat) ∨
      (∃ (wAllow : World) (val : U256),
        ctx.caller ≠ ownerW.toAddress ∧
        (claimStored ctx w₁ (claimOperatorKey ownerW.toAddress.toU256 ctx.caller.toU256) &&& 0xff) = 0 ∧
        claimStored ctx w₁ (claimAllowKey ownerW.toAddress.toU256 ctx.caller.toU256 cur) ≠ U256.max ∧
        ClaimStore ctx (claimAllowKey ownerW.toAddress.toU256 ctx.caller.toU256 cur) val w₁ wAllow ∧
        ClaimStore ctx (claimKey ownerW.toAddress.toU256 cur) debit wAllow st.world ∧
        debit.toNat + amount.toNat = (claimStored ctx wAllow (claimKey ownerW.toAddress.toU256 cur)).toNat)) o := by
  dsimp only [t_03c7_c4] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    have res := burn_c5_body hs hst hm hw
    cases o with
    | returned _ => exact res
    | halted ex => cases ex with
      | finished _ _ =>
        obtain ⟨d, hd, hle⟩ := res
        rw [← hown]
        exact ⟨d, Or.inl ⟨hd, hle⟩⟩
      | reverted | halted => trivial
  · intro s nz hs hst hm hw
    obtain ⟨notSelf, notOp⟩ := hcond nz
    dsimp only [t_03f2_c4] at hs
    step_runp_all
    have hcaller : ctx.caller.toU256.and mask160 = ctx.caller.toU256 :=
      (mask160_and_toAddress_toU256 _).trans (congrArg Address.toU256 (toAddress_toU256 _))
    have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
    have h5 : Bytes.toU256 [0x05] = (5 : U256) := by decide
    rw [h5, claim_read_two_zero, hmask, hcaller, claim_read_two_zero, claim_read_two_zero] at hst
    apply claim_runp_sload hs hst hm hw
    intro s hs hst hm hw
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      have res := burn_c6_to_c5 hs hst hm hw
      cases o with
      | returned _ => exact res
      | halted ex => cases ex with
        | finished _ _ =>
          obtain ⟨d, hd, hle⟩ := res
          rw [← hown]
          exact ⟨d, Or.inl ⟨hd, hle⟩⟩
        | reverted | halted => trivial
    · intro s nzMax hs hst hm hw
      have maxEq : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = U256.max := by decide
      have notMax : claimStored ctx w₁ (claimAllowKey ownerW.toAddress.toU256 ctx.caller.toU256 cur) ≠
          U256.max := by
        intro eq
        apply nzMax
        unfold claimAllowKey at eq
        rw [← hown] at eq
        rw [maxEq, eq]
        exact U256.sub_self _
      dsimp only [t_0459_c4] at hs
      step_runp_all
      norm_stack_runp hst
      apply runp_callNext_fin hs hst hm hw
      · intro s g oc hg hst hm hw hs
        have found : cert.prog[123]? = some t_2fed_c123 := rfl
        rw [found] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact claim_debit_run hs hst hm hw
      · intro _ s _ _ _ ⟨_, hst, hm, hw⟩ hs
        dsimp only [t_0462_c4] at hs
        step_runp_all
        rw [h5, claim_read_two_zero, hmask, hcaller, claim_read_two_zero, claim_read_two_zero] at hst
        apply claim_runp_sstore hs hst hm hw
        intro s_st hs hst hm allowStore
        have hallowKey : keccakTwoWords cur (keccakTwoWords ctx.caller.toU256 (keccakTwoWords ownerW 5)) =
            claimAllowKey ownerW ctx.caller.toU256 cur := rfl
        rw [hallowKey] at allowStore
        have hw : s_st.world = s_st.world := rfl
        step_runp_all
        apply runp_jump hs hst hm hw
        intro s g hg hs hst hm hw
        have found : cert.prog[6]? = some t_0452_c6 := rfl
        rw [found] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        have res := burn_c6_to_c5 hs hst hm hw
        cases o with
        | returned _ => exact res
        | halted ex => cases ex with
          | finished _ _ =>
            obtain ⟨d, hd, hle⟩ := res
            rw [← hown] at notOp notMax
            rw [← hown]
            exact ⟨d, Or.inr ⟨s_st.world,
              claimStored ctx w₁ (claimAllowKey ownerW ctx.caller.toU256 cur) - amount,
              notSelf, notOp, notMax, allowStore, hd, hle⟩⟩
          | reverted | halted => trivial

/-- Checked deployed `burn` body (`t_0334_c237`). -/
theorem c237_burn_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {r0 : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hslot_cnt : ∀ amount : U256, amount ≠ 0 →
      deltaSlotU256 ctx.caller.toU256 (calldataWord ctx.calldata 0x24) ≠ countSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0334_c237 o)
    (hst : s.stack = r0 :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    FinishedPred (fun _ st =>
      let owner := (calldataWord ctx.calldata 4).toAddress
      let cur := calldataWord ctx.calldata 0x24 &&& mask160
      let amount := calldataWord ctx.calldata 0x44
      BurnBodyEffect ctx owner cur amount w0 st.world) o := by
  dsimp only [t_0334_c237] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_033a_c237] at hs
    step_runp_all
    apply runp_callNext_fin hs hst hm hw
    · intro s g oc hg hst hm hw hs
      have found : cert.prog[122]? = some t_2d85_c122 := rfl
      rw [found] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c122_claim_decode hs hst hm hw
    · intro _ s _ _ _ ⟨hown, hst, hm, hw⟩ hs
      have hown' : calldataWord ctx.calldata 4 = (calldataWord ctx.calldata 4).toAddress.toU256 :=
        hown.trans (mask160_and_toAddress_toU256 _)
      dsimp only [t_0342_c237] at hs
      step_runp_all
      have huslot : Bytes.toU256 [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84,
          0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d,
          0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] = unlockedSlotU256 := rfl
      rw [huslot] at hst
      apply runp_branch hs hst hm hw
      · intro s hunl hs hst hm hw
        have unlocked : (w0.transientStorage.getD ctx.recipient .empty).get unlockedSlotU256 ≠ 0 :=
          U256.eqCheck_eq_zero_iff.mp hunl
        dsimp only [t_036a_c237] at hs
        step_runp_all
        norm_stack_runp hst
        have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
        have hand_eq : ∀ a b : U256, a.and b = a &&& b := fun _ _ => rfl
        rw [hmask, hand_eq] at hst
        apply runp_callNext_fin hs hst hm hw
        · intro s g oc hg hst hm hw hs
          have found : cert.prog[128]? = some t_30aa_c128 := rfl
          rw [found] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c128_spec hs hst hm hw
        · intro _ s _ _ _ ⟨fits, hst, hm, hw⟩ hs
          dsimp only [t_03b3_c237] at hs
          step_runp_all
          norm_stack_runp hst
          rw [clear_amount_signextend fits] at hst
          apply runp_callNext_fin hs hst hm hw
          · intro s g oc hg hst hm hw hs
            have found : cert.prog[129]? = some t_30f0_c129 := rfl
            rw [found] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            refine c129_delta_run (fun hne => ?_) hs hst hm hw
            have h0f : Bytes.toU256 [0x0f] = (15 : U256) := by decide
            rw [h0f, clear_amount_signextend fits] at hne
            unfold deltaSlotU256
            have hmask_cur : ((calldataWord ctx.calldata 0x24 &&& mask160) &&& mask160) =
                calldataWord ctx.calldata 0x24 &&& mask160 := by
              rw [mask160_and_toAddress_toU256, mask160_and_toAddress_toU256, toAddress_toU256]
            rw [hmask_cur]
            exact hslot_cnt _ hne
          · intro _ s_mid _ _ _ ⟨hst, hm_mid, hdelta⟩ hs
            have hm : s_mid.memory.ByteEq s_mid.memory := Memory.ByteEq.refl _
            have hw : s_mid.world = s_mid.world := rfl
            dsimp only [t_03bb_c237] at hs
            step_runp_all
            norm_stack_runp hst
            have hown_and : (calldataWord ctx.calldata 4).and mask160 =
                calldataWord ctx.calldata 4 := hown.symm
            have h3ed : Bytes.toU256 [0x03, 0xed] = Nat.toU256 0x3ed := rfl
            have h0_eq : Bytes.toU256 [] = (0 : U256) := rfl
            rw [hown_and, h3ed, h0_eq] at hst
            apply runp_branch hs hst hm hw
            · intro s hz hs hst hm hw
              have res := burn_c4_branch hs hst hm hw hown' (fun hn => (hn hz).elim)
              cases o with
              | returned _ => exact res
              | halted ex => cases ex with
                | finished _ _ =>
                  have h0f : Bytes.toU256 [0x0f] = (15 : U256) := by decide
                  rw [h0f, clear_amount_signextend fits] at hdelta
                  obtain ⟨d, hd⟩ := res
                  exact ⟨unlocked, fits, s_mid.world, d, hdelta, hd⟩
                | reverted | halted => trivial
            · intro s nz hs hst hm hw
              have notSelf : ctx.caller ≠ (calldataWord ctx.calldata 4).toAddress := by
                intro eq
                apply nz
                have eq' : calldataWord ctx.calldata 4 = ctx.caller.toU256 := by rw [hown', eq]
                change ((calldataWord ctx.calldata 4).eqCheck ctx.caller.toU256).eqCheck 0 = 0
                rw [U256.eqCheck_eq_zero_iff]
                intro h
                exact (U256.eqCheck_eq_zero_iff.mp h) eq'
              dsimp only [t_04a0_c237] at hs
              step_runp_all
              have hcaller : ctx.caller.toU256.and mask160 = ctx.caller.toU256 :=
                (mask160_and_toAddress_toU256 _).trans (congrArg Address.toU256 (toAddress_toU256 _))
              have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
              have h3 : Bytes.toU256 [0x03] = (3 : U256) := by decide
              rw [h3, claim_read_two_zero, hmask, hcaller, claim_read_two_zero] at hst
              apply claim_runp_sload hs hst hm hw
              intro s hs hst hm hw
              step_runp_all
              apply runp_jump hs hst hm hw
              intro s g hg hs hst hm hw
              have found : cert.prog[4]? = some t_03c7_c4 := rfl
              rw [found] at hg
              obtain ⟨rfl⟩ := Option.some.inj hg
              have res := burn_c4_branch hs hst hm hw hown' fun hn => by
                refine ⟨notSelf, ?_⟩
                have hff : Bytes.toU256 [0xff] = (0xff : U256) := by decide
                rw [hff, hown'] at hn
                exact U256.eqCheck_ne_zero_iff.mp hn
              cases o with
              | returned _ => exact res
              | halted ex => cases ex with
                | finished _ _ =>
                  have h0f : Bytes.toU256 [0x0f] = (15 : U256) := by decide
                  rw [h0f, clear_amount_signextend fits] at hdelta
                  obtain ⟨d, hd⟩ := res
                  exact ⟨unlocked, fits, s_mid.world, d, hdelta, hd⟩
                | reverted | halted => trivial
      · intro s _ hs hst hm hw
        dsimp only [t_04d7_c237] at hs
        step_runp_all
        exact runp_last_revert_fin hs
  · intro s _ hs hst hm hw
    dsimp only [t_0330_c237] at hs
    step_runp_all
    exact runp_last_revert_fin hs

/-- Top-level world outcome for a finished deployed `burn` frame (`0xf5298aca`). -/
theorem burn_outcome {F : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (raw : F.exit = .ok (.finished out st))
    (hlen : 4 ≤ F.start.context.calldata.length ∧ F.start.context.calldata.length < 2 ^ 128)
    (selector : calldataSelector F.start.context.calldata = 0xf5298aca)
    (hslot_cnt : ∀ amount : U256, amount ≠ 0 →
      deltaSlotU256 F.start.context.caller.toU256 (calldataWord F.start.context.calldata 0x24) ≠ countSlotU256) :
    let ctx := F.start.context
    let owner := (calldataWord ctx.calldata 4).toAddress
    let cur := calldataWord ctx.calldata 0x24 &&& mask160
    let amount := calldataWord ctx.calldata 0x44
    BurnBodyEffect ctx owner cur amount F.start.state.world st.world := by
  have word := calldataWord_shr_of_selector selector (by decide : 0xf5298aca < 2 ^ 32)
  have route : (findSelector (Nat.toU256 0xf5298aca) 32 c0_dispatch_head).map Subtype.val = some 237 := by
    decide +kernel
  rcases F with ⟨r, exit, run⟩
  dsimp only at raw
  subst exit
  obtain ⟨f, found, hrun⟩ := PoolManager.lift (codeEq.trans code_eq_managerCode.symm)
    entered.pc (by trivial) run
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have mem : r.state.memory.ByteEq Memory.empty := by
    have empty : r.state.memory = Memory.empty := entered.memory
    rw [empty]
    exact Memory.ByteEq.refl _
  obtain ⟨s, g, found, hs, hst, hm, hw⟩ := manager_dispatch_entry hlen word (by decide)
    route hrun entered.stack mem rfl
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[237]? = some t_0334_c237 from rfl))
  exact c237_burn_spec hslot_cnt hs hst hm hw

end Blanc.Lift.UniswapV4.PoolManager
