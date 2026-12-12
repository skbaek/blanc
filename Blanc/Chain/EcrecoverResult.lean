import Jaune

/-! # Successful ECRECOVER output

An invalid signature can return the empty byte string successfully.
The only other successful output is a zero-padded address. -/

namespace Blanc.Chain

open Jaune

theorem ecrecover_output {input : PrecompileInput} {cost : Nat} {out : Bytes}
    (success : Precompile.ecrecover input = .ok cost out) :
    out = [] ∨ ∃ a : Address, out = a.toU256.toBytes := by
  unfold Precompile.ecrecover Precompile.chargeGas at success
  dsimp only at success
  repeat' split at success
  all_goals cases success
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- The call settlement at entry preserves the precompile's output. -/
theorem enter_ecrecover_output {f : Frame} {out : Bytes} {gas : Nat} {meter : StateGasMeter}
    {w : World} {sub : Substate} {trail : Trail}
    (kind : f.message.kind = .call)
    (code : f.message.codeAddress = some 1)
    (dispatch : (!f.message.disablePrecompiles && f.message.context.block.rules.isPrecompile 1) = true)
    (done : enter f = .done (.ok (.success out gas meter w sub trail))) :
    out = [] ∨ ∃ a : Address, out = a.toU256.toBytes := by
  unfold enter enterWith at done
  dsimp only at done
  split at done
  · cases done
  · rw [code] at done
    simp only [dispatch, ite_true, Frame.Entry.done.injEq] at done
    obtain ⟨exit, run, settled⟩ := Except.bind_eq_ok done
    unfold runPrecompile at run
    change Frame.Exit.ofPrecompileResult _ (Precompile.ecrecover _) = .ok exit at run
    unfold Frame.Exit.ofPrecompileResult at run
    split at run
    · rename_i ok
      cases run
      simp only [settle, kind] at settled
      cases settled
      exact ecrecover_output ok
    · split at run <;> cases run <;> cases settled

end Blanc.Chain
