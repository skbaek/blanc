import Blanc.Composition.Uniswap.V4.Usdc.TraceFrames
import Blanc.Composition.Uniswap.V4.Usdc.TraceInitialized
import Blanc.Composition.Uniswap.V4.Usdc.TraceVersions
import Blanc.Composition.Uniswap.V4.Usdc.V2PaymentFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2StoreDispatch

/-! # Coverage through a committed call of FiatToken V2.2

Each handler preserves the balance bound on the accounts watched over
the trace. Rescue delegates the obligation to its children. It performs
no stores of its own.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.V4.Headline Authorization

variable {hist : History} {run : List Item} {r : Address} {F : Frame.Run.Node}
    {fork : Fork} {w : World} {act : Action}
    (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
include apart t

private theorem payInvariant :
    PaymentInvariant (Covered hist run r) F Blanc.Lift.Usdc.Impl.cert 93 where
  keep h eq := h.of_keys fun k hk => eq k hk.bound
  mark marked h := by
    obtain ⟨owner, nonce, _, inner, outer, written⟩ := marked
    have used := t.seen (by rw [mapPre, List.length_append, U256.length_toBytes, wordOf,
      U256.length_toBytes]) outer
    exact h.mapping apart (U256.length_toBytes nonce) (Nat.mod_lt _ (by decide))
      (nested_ne (key := owner) apart t inner) used written.toWordStore
  move found hs hc asUsdc loc h := by
    have entry : Blanc.Lift.Usdc.Impl.cert.prog[93]? = some Blanc.Lift.Usdc.Impl.t_3f98_c93 := rfl
    cases Option.some.inj (found.symm.trans entry)
    obtain ⟨_, _, _, _, stack⟩ := hs.three_inputs
    exact transfer apart t (Packed.transferWords entry hs hc asUsdc stack rfl loc).2 h

variable (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (init : UsdcInitialized F.start.state.world) (exit : exitWorld? F.exit = some w)
include scope frame exit

theorem signedCovered (checked : Guard F .v22 act) (noPay : act ≠ .pay)
    (h : Covered hist run r F.start.state.world) : Covered hist run r w :=
  h.of_keys fun k hk => checked.keeps scope frame exit k hk.bound
    (fun _ path => (signed apart t noPay path).1 k hk)

include init

theorem classify (h : Covered hist run r F.start.state.world) :
    (word F.start.context.calldata = 0xb2118a8d ∧ SpineSStoreP F (fun _ => False)) ∨
      Covered hist run r w := by
  cases v22Handler_of_flag frame.toUsdcRuns rfl init.1 with
  | outside kind =>
    rcases kind with other | rescue
    · exact .inr (admin apart t other.admin frame exit h)
    · exact .inl rescue
  | approval writes => exact .inr (approval apart t writes frame exit h)
  | single which _ => exact .inr (ordinary frame rfl init exit (.inl which) apart t h)
  | nested which _ =>
    right
    have cover : (nestedSelectors .v22).all (fun k =>
        (0x23b872dd :: (selectors .v22 .cancel ++ selectors .v22 .pay ++
          selectors .v22 .grant)).contains k) = true := by decide +kernel
    have cases := List.contains_iff_mem.mp (List.all_eq_true.mp cover _ which)
    simp only [List.mem_cons, List.mem_append] at cases
    rcases cases with spend | ((cancel | pay) | grant)
    · exact ordinary frame rfl init exit (.inr spend) apart t h
    · exact signedCovered apart t scope frame exit (v22Cancel frame.toUsdcRuns rfl cancel) (by decide) h
    · exact v22PaymentWith scope frame pay (payInvariant apart t) h exit
    · exact signedCovered apart t scope frame exit (v22Grant frame.toUsdcRuns rfl grant) (by decide) h
  | strings which =>
    obtain ⟨ops, none⟩ := noStrings frame.toUsdcRuns rfl init which
    exact .inr (local_covered frame ops exit (fun x mem st => (none x mem st).elim) h)

end Blanc.V4.Usdc.Trace
