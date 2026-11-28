import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.UniswapV4.PoolManager.SwapBitmapWords

/-! The checked delta subroutines along the clear arm. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain

theorem clear_signextend {x : U256} (lo : -2 ^ 127 ≤ x.toInt) (hi : x.toInt < 2 ^ 127) :
    U256.signextend 15 x = x := by
  apply WordBits.U256.toInt_inj
  rw [U256.toInt_signextend, show 8 * (min (15 : U256).toNat 31 + 1) = 128 by decide]
  have emod : (x.toNat : Int) % (↑((2 ^ 128 : Nat)) : Int) = x.toInt % (↑((2 ^ 128 : Nat)) : Int) := by
    exact_mod_cast toNat_emod_eq_toInt_emod x (by decide : 128 ≤ 256)
  rw [Int.bmod_def, emod, ← Int.bmod_def]
  exact bmod_eq_self (k := 128) (by decide) lo hi

theorem clear_amount_signextend {x : U256} (fits : x.toNat < 2 ^ 127) : U256.signextend 15 x = x := by
  have h : x.toInt = (x.toNat : Int) := by
    unfold U256.toInt
    rw [ite_eq_left (by omega)]
  apply clear_signextend <;> rw [h] <;> omega

theorem clear_add_neg (x : U256) : x + (0 - x) = 0 := by
  rw [U256.add_comm]
  exact U256.sub_add_cancel

theorem clear_neg_signextend {x : U256} (fits : x.toNat < 2 ^ 127) :
    U256.signextend 15 (0 - x) = 0 - x := by
  have h : x.toInt = (x.toNat : Int) := by
    unfold U256.toInt
    rw [ite_eq_left (by omega)]
  have hneg : (0 - x : U256).toInt = -(x.toNat : Int) := by
    rw [WordBits.U256.toInt_sub, show (0 : U256).toInt = 0 from rfl, h, Int.zero_sub]
    exact bmod_eq_self (k := 256) (by decide) (by omega) (by omega)
  apply clear_signextend <;> rw [hneg] <;> omega

theorem clear_delta_preimage (m : Memory) (target token : U256) :
    (((m.write 0 target.toBytes).write 0x20 token.toBytes).read 0 0x40).1 =
      target.toBytes ++ token.toBytes := by
  rw [show 0x40 = 32 + 32 from rfl, Memory.read_append]
  congr 1
  · rw [Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ 32 0 32 _ (.inr (by omega))),
      ← U256.length_toBytes target]
    exact Memory.read_write_exact m 0 target.toBytes
  · rw [← U256.length_toBytes token]
    exact Memory.read_write_exact _ 32 token.toBytes

/-- The exact modified words of the clear's accounting subroutine. -/
structure ClearDeltaWords (ctx : CallContext) (slot amount : U256) (w w' : World) : Prop where
  persistent : w'.state = w.state
  value : (w'.transientStorage.getD ctx.recipient .empty).get slot = 0
  count : (w'.transientStorage.getD ctx.recipient .empty).get countSlotU256 =
    if amount = 0 then (w.transientStorage.getD ctx.recipient .empty).get countSlotU256
    else (w.transientStorage.getD ctx.recipient .empty).get countSlotU256 + U256.max
  other : ∀ k, k ≠ slot → k ≠ countSlotU256 →
    (w'.transientStorage.getD ctx.recipient .empty).get k =
      (w.transientStorage.getD ctx.recipient .empty).get k

private theorem c193_clear_delta {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {slot amount retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (amount_ne : amount ≠ 0) (offCount : slot ≠ countSlotU256)
    (old : (w0.transientStorage.getD ctx.recipient .empty).get slot = amount)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3126_c193 o)
    (hst : s.stack = slot :: (0 - amount) :: retAddr :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' => s'.stack = rest ∧ ClearDeltaWords ctx slot amount w0 s'.world) o := by
  dsimp only [t_3126_c193] at hs
  step_runp_all
  norm_stack_runp hst
  rw [old] at hst
  apply runp_callNext_ret hs hst hm hw
  · intro s g o' hg hst hm hw hs
    have callee : cert.prog[173]? = some t_3b29_c173 := rfl
    rw [callee] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c173_checked_add_spec hs hst hm hw
  · intro _ s _ _ _ ⟨hst, hm, hw⟩ hs
    rw [clear_add_neg] at hst
    dsimp only [t_3132_c193] at hs
    step_runp_all
    norm_stack_runp hst
    apply runp_tstore hs hst hm
    intro saved hs hst hm hstate hval hother _
    rw [hw] at hstate hother
    have hw : saved.world = saved.world := rfl
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s hzero hs hst hm hw
      dsimp only [t_313a_c193] at hs
      step_runp_all
      have hw1 := hw
      apply runp_tstore hs hst hm
      intro s hs hst hm hcState hcVal hcOther _
      change (s.world.transientStorage.getD ctx.recipient .empty).get countSlotU256 =
        (saved.world.transientStorage.getD ctx.recipient .empty).get countSlotU256 + U256.max at hcVal
      have hw : s.world = s.world := rfl
      dsimp only [t_31a1_c193] at hs
      step_runp_all
      apply runp_ret hs hst hm hw
      intro sf hst hm hfin
      refine ⟨hst, ⟨?_, ?_, ?_, fun k hk hd => ?_⟩⟩
      · rw [hfin, hcState, hw1, hstate]
      · rw [hfin, hcOther slot offCount, hw1, hval]
      · rw [hfin, hcVal, hother _ (Ne.symm offCount), ite_eq_right amount_ne]
      · rw [hfin, hcOther k hd, hw1, hother k hk]
    · intro _ no _ _ _ _
      exact (no rfl).elim

/-- The checked `_accountDelta` call in the clear arm either leaves a zero delta alone or
sets the positive delta to zero and decrements `NonzeroDeltaCount`. -/
theorem c129_clear_delta {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {tok amount target retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (fits : amount.toNat < 2 ^ 127) (offCount : deltaSlotU256 target tok ≠ countSlotU256)
    (old : (w0.transientStorage.getD ctx.recipient .empty).get (deltaSlotU256 target tok) = amount)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_30f0_c129 o)
    (hst : s.stack = tok :: (0 - amount) :: target :: retAddr :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' => s'.stack = rest ∧
      ClearDeltaWords ctx (deltaSlotU256 target tok) amount w0 s'.world) o := by
  dsimp only [t_30f0_c129] at hs
  step_runp_all
  norm_stack_runp hst
  have byte : Bytes.toU256 [0x0f] = (15 : U256) := by decide
  rw [byte, clear_neg_signextend fits] at hst
  apply runp_branch hs hst hm hw
  · intro s enabled hs hst hm hw
    have amount_ne : amount ≠ 0 := by
      intro zero
      have neg := U256.eqCheck_eq_zero_iff.mp enabled
      apply neg
      rw [zero]
      rfl
    dsimp only [t_30fd_c129] at hs
    step_runp_all
    norm_stack_runp hst
    have h0 : (Bytes.toU256 []).toNat = 0 := by decide
    have h20 : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
    have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
    have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
    rw [h0, h20, h40, hmask, clear_delta_preimage] at hst
    apply runp_jump hs hst hm hw
    intro s g hg hs hst hm hw
    have callee : cert.prog[193]? = some t_3126_c193 := rfl
    rw [callee] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c193_clear_delta amount_ne offCount old hs hst hm hw
  · intro s disabled hs hst hm hw
    have amount_zero : amount = 0 := by
      have z := U256.eqCheck_ne_zero_iff.mp disabled
      exact (u256_sub_eq_zero_iff_eq.mp z).symm
    dsimp only [t_31f3_c129] at hs
    step_runp_all
    apply runp_ret hs hst hm hw
    intro sf hst _ hfin
    rw [hfin]
    exact ⟨hst, ⟨rfl, old.trans amount_zero, (ite_eq_left amount_zero).symm, fun _ _ _ => rfl⟩⟩

end Blanc.Lift.UniswapV4.PoolManager
