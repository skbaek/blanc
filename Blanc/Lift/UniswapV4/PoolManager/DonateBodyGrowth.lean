import Blanc.Lift.UniswapV4.PoolManager.DonateMath
import Blanc.Lift.UniswapV4.PoolManager.SwapIterRel

/-! The two deployed donation growth writes, through their common continuation. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits

private theorem donate_sload {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {slot : U256} {rest : List U256} {mem : Memory} {W : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .sload) f) o)
    (hst : s.stack = slot :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = sget W ctx.recipient slot :: rest → s'.memory.ByteEq mem → s'.world = W → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_sload hst hstep.run
    rw [hw] at hst'
    exact k _ hs' hst' (by rw [hm']; exact hm) (hw'.trans hw)

private theorem donate_sstore {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {slot val : U256} {rest : List U256} {mem : Memory} {W : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .sstore) f) o)
    (hst : s.stack = slot :: val :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem → sget s'.world ctx.recipient slot = val →
      (∀ x, x ≠ slot → sget s'.world ctx.recipient x = sget W ctx.recipient x) → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', _, hval, hother, _, _⟩ := step_sstore_world hst hstep.run
    rw [hw] at hother
    exact k _ hs' hst' (by rw [hm']; exact hm) hval hother

/-- The nonzero side zero arm adds its Q128 quotient to the first global growth word. -/
theorem donate_body_growth0 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {base L x₀ x₁ x₂ x₃ a₀ a₁ : U256} {rest : List U256} {mem : Memory} {W : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2907_c37 o)
    (hst : s.stack = base :: L :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: a₀ :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' t_2826_c38 o →
      s'.stack = base :: L :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: a₀ :: rest → s'.memory.ByteEq mem →
      sget s'.world ctx.recipient (base + 1) = sget W ctx.recipient (base + 1) + (a₀ <<< 128) / L →
      (∀ x, x ≠ base + 1 → sget s'.world ctx.recipient x = sget W ctx.recipient x) → Q o) :
    Q o := by
  dsimp only [t_2907_c37] at hs
  step_runp_all
  apply donate_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  try norm_stack_runp hst
  apply donate_sstore hs hst hm hw
  intro s hs hst hm hval hother
  have hw : s.world = s.world := rfl
  step_runp_all
  apply runp_jump hs hst hm hw
  intro s' g hg hs hst hm hw
  have hg' : cert.prog[38]? = some t_2826_c38 := rfl
  rw [hg'] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have hone : Bytes.toU256 [1] = (1 : U256) := by decide
  have hshift : (Bytes.toU256 [128]).toNat = 128 := by decide
  apply k s' hs hst hm
  · rw [hw]; simpa only [hone, hshift, U256.add_comm] using hval
  · rw [hw]; simpa only [hone] using hother

/-- The nonzero side one arm adds its Q128 quotient to the second global growth word. -/
theorem donate_body_growth1 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {base L x₀ x₁ x₂ x₃ a₁ x₄ x₅ x₆ x₇ x₈ : U256} {rest : List U256} {mem : Memory} {W : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_28f2_c38 o)
    (hst : s.stack = base :: L :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: x₄ :: x₅ :: x₆ :: x₇ :: x₈ :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' t_282c_c39 o →
      s'.stack = x₈ :: x₈ :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: x₄ :: x₅ :: x₆ :: x₇ :: x₈ :: rest →
      s'.memory.ByteEq mem →
      sget s'.world ctx.recipient (base + 2) = sget W ctx.recipient (base + 2) + (a₁ <<< 128) / L →
      (∀ x, x ≠ base + 2 → sget s'.world ctx.recipient x = sget W ctx.recipient x) → Q o) :
    Q o := by
  dsimp only [t_28f2_c38] at hs
  step_runp_all
  try norm_stack_runp hst
  apply donate_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  try norm_stack_runp hst
  apply donate_sstore hs hst hm hw
  intro s hs hst hm hval hother
  have hw : s.world = s.world := rfl
  step_runp_all
  apply runp_jump hs hst hm hw
  intro s' g hg hs hst hm hw
  have hg' : cert.prog[39]? = some t_282c_c39 := rfl
  rw [hg'] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have htwo : Bytes.toU256 [2] = (2 : U256) := by decide
  have hshift : (Bytes.toU256 [128]).toNat = 128 := by decide
  apply k s' hs hst hm
  · rw [hw]; simpa only [htwo, hshift, U256.add_comm] using hval
  · rw [hw]; simpa only [htwo, U256.add_comm] using hother

/-- The two growth words, and the manager words outside them, through the body. -/
structure DonationGrowth (recipient : Address) (base a₀ a₁ L : U256) (before after : World) : Prop where
  first : sget after recipient (base + 1) = sget before recipient (base + 1) + (a₀ <<< 128) / L
  second : sget after recipient (base + 2) = sget before recipient (base + 2) + (a₁ <<< 128) / L
  other : ∀ x, x ≠ base + 1 → x ≠ base + 2 → sget after recipient x = sget before recipient x

private theorem donate_offset_two_ne_one (base : U256) : base + 2 ≠ base + 1 := by
  intro h
  have e := congrArg U256.toNat h
  rw [toNat_add_lt, toNat_add_lt,
    show (1 : U256).toNat = 1 by decide, show (2 : U256).toNat = 2 by decide] at e
  have hb := U256.toNat_lt base
  omega

private theorem donate_zero_div {L : U256} (hL : L ≠ 0) : ((0 : U256) <<< 128) / L = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_div hL, U256.toNat_shiftLeft]
  exact Nat.zero_div _

private theorem donate_add_zero_credit {a L x : U256} (hL : L ≠ 0) (ha : a = 0) :
    x + (a <<< 128) / L = x := by
  rw [ha, donate_zero_div hL, U256.add_zero]

private theorem donate_body_second {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {base L x₀ x₁ x₂ x₃ a₁ a₀ x₄ delta x₅ x₆ x₇ x₈ : U256} {rest : List U256}
    {mem : Memory} {W W₁ : World} {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2826_c38 o)
    (hst : s.stack = base :: L :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: a₀ :: x₄ :: delta ::
      x₅ :: x₆ :: x₇ :: x₈ :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = W₁) (hL : L ≠ 0)
    (hfirst : sget W₁ ctx.recipient (base + 1) = sget W ctx.recipient (base + 1) + (a₀ <<< 128) / L)
    (hrest : ∀ x, x ≠ base + 1 → sget W₁ ctx.recipient x = sget W ctx.recipient x)
    (k : ∀ s' d₀ d₁, SFunc.RunP (StepIn T) cert.prog ctx s' t_282c_c39 o →
      s'.stack = d₀ :: d₁ :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: a₀ :: x₄ :: delta :: x₅ ::
        x₆ :: x₇ :: x₈ :: rest →
      s'.memory.ByteEq mem → DonationGrowth ctx.recipient base a₀ a₁ L W s'.world → Q o) :
    Q o := by
  dsimp only [t_2826_c38] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s ha hs hst hm hw
    refine k s _ _ hs hst hm ?_
    rw [hw]
    refine ⟨hfirst, ?_, fun x hx _ => hrest x hx⟩
    rw [donate_add_zero_credit hL ha]
    exact hrest _ (donate_offset_two_ne_one base)
  · intro s _ hs hst hm hw
    apply donate_body_growth1 hs hst hm hw
    intro s' hs hst hm hsecond hother
    refine k s' _ _ hs hst hm ⟨?_, ?_, ?_⟩
    · exact (hother _ (donate_offset_two_ne_one base).symm).trans hfirst
    · rw [hrest _ (donate_offset_two_ne_one base)] at hsecond
      exact hsecond
    · intro x h₁ h₂
      exact (hother x h₂).trans (hrest x h₁)

/-- On a finishing donation, the guarded body checks a positive liquidity and both amount
bounds, computes its growth, and hands control to the actual post-write entry. -/
theorem donate_body_checked {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {x₀ x₁ x₂ x₃ x₄ a₁ a₀ x₅ base x₆ x₇ x₈ x₉ : U256} {rest : List U256}
    {mem : Memory} {W : World} {o : Outcome} {Q : Bytes → Frame.State → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_27cf_c37 o)
    (hst : s.stack = x₀ :: x₁ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: base ::
      x₆ :: x₇ :: x₈ :: x₉ :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s' d₀ d₁ delta, SFunc.RunP (StepIn T) cert.prog ctx s' t_282c_c39 o →
      s'.stack = d₀ :: d₁ :: x₆ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: delta ::
        Bytes.toU256 [0x20] :: x₇ :: x₈ :: x₉ :: rest →
      s'.memory.ByteEq mem →
      let L := (sget W ctx.recipient (base + 3)).and mask128W
      L ≠ 0 → a₀.toNat < 2 ^ 127 → a₁.toNat < 2 ^ 127 →
      DonationGrowth ctx.recipient base a₀ a₁ L W s'.world → FinishedPred Q o) :
    FinishedPred Q o := by
  let L := (sget W ctx.recipient (base + 3)).and mask128W
  have hthree : Bytes.toU256 [3] = (3 : U256) := by decide
  dsimp only [t_27cf_c37] at hs
  step_runp_all
  rw [hthree] at hst
  apply donate_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  norm_stack_runp hst
  change s.stack = _ :: L.eqCheck 0 :: _ at hst
  apply runp_branch hs hst hm hw
  · intro s hz hs hst hm hw
    have hL := U256.eqCheck_eq_zero_iff.mp hz
    dsimp only [t_27f0_c37] at hs
    step_runp_all
    norm_stack_runp hst
    refine runp_callNext_fin (Pc := fun _ t => a₀.toNat < 2 ^ 127 ∧
      t.stack = U256.signextend 15 a₀ :: L :: x₆ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: base ::
        Bytes.toU256 [0x20] :: x₇ :: x₈ :: x₉ :: rest ∧ t.memory.ByteEq mem ∧ t.world = W)
      hs hst hm hw (fun s g out hg hst hm hw hs => ?_) ?_
    · rw [show cert.prog[128]? = some t_30aa_c128 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c128_spec hs hst hm hw
    intro s s' _ _ _ ⟨ha₀, hst, hm, hw⟩ hs
    dsimp only [t_27fb_c37] at hs
    step_runp_all
    refine runp_callNext_fin (Pc := fun _ t => a₁.toNat < 2 ^ 127 ∧
      t.stack = U256.signextend 15 a₁ :: (Bytes.toU256 [] - U256.signextend 15 a₀) :: L :: x₆ :: x₂ ::
        x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: base :: Bytes.toU256 [0x20] :: x₇ :: x₈ :: x₉ :: rest ∧
      t.memory.ByteEq mem ∧ t.world = W) hs hst hm hw (fun s g out hg hst hm hw hs => ?_) ?_
    · rw [show cert.prog[128]? = some t_30aa_c128 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c128_spec hs hst hm hw
    intro s s' _ _ _ ⟨ha₁, hst, hm, hw⟩ hs
    dsimp only [t_2806_c37] at hs
    step_runp_all
    norm_stack_runp hst
    apply runp_branch hs hst hm hw
    · intro s ha hs hst hm hw
      refine donate_body_second hs hst hm hw hL ?_ (fun _ _ => rfl) ?_
      · exact (donate_add_zero_credit hL ha).symm
      · intro s' d₀ d₁ hs hst hm hg
        exact k s' d₀ d₁ _ hs hst hm hL ha₀ ha₁ hg
    · intro s _ hs hst hm hw
      apply donate_body_growth0 hs hst hm hw
      intro s' hs hst hm hfirst hrest
      refine donate_body_second hs hst hm rfl hL hfirst hrest ?_
      intro s' d₀ d₁ hs hst hm hg
      exact k s' d₀ d₁ _ hs hst hm hL ha₀ ha₁ hg
  · intro s _ hs hst hm hw
    dsimp only [t_291b_c37] at hs
    step_runp_all
    exact runp_last_revert_fin hs

end Blanc.Lift.UniswapV4.PoolManager
