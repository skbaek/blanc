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

end Blanc.Lift.UniswapV4.PoolManager
