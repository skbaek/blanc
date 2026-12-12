import Blanc.Composition.Uniswap.V4.Usdc.TracePause
import Blanc.Composition.Uniswap.V4.Usdc.TraceSlots
import Blanc.Composition.Uniswap.V4.Usdc.V2AdminDispatch

/-! # Preserving the pause byte across the remaining administrative selectors -/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x : Frame.Run.Node} {fork : Fork} {codes : UsdcCodes}
    {hist : History} {run : List CallView.Item} {r : Address} {w : World}

private def others : List U256 :=
  [0x2ab60045, 0x3092afd5, 0x4e44d956, 0xaa20e1e4, 0xad38bf22, 0xf2fde38b]

private def otherKey : SVal → Bool
  | .const k => k.toNat != 1
  | .hash _ _ d => d == 0
  | _ => false

private theorem otherStores (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∈ others) :
    SpineSStoreP F (Accepted F otherKey) := by
  let ids : List Nat := [16, 31, 33, 56, 65, 69, 85, 126, 139, 141, 163, 172, 176]
  exact v22Routes.search.keys (ann := unknownEntries cert ids) (sels := others) cert_check
    (frame.code.trans runtime) frame.entered (by decide +kernel) (by decide +kernel) which

private theorem noPauseOfKey (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
    (asUsdc : RunsAs usdc F.start.context = true) (accepted : Accepted F otherKey x) :
    NoPause x := by
  intro one
  obtain ⟨v, ok, hit⟩ := accepted
  unfold otherKey at ok
  split at ok
  · rename_i k
    change SStoreKey x = k at hit
    rw [hit] at one
    exact (bne_iff_ne.mp ok one).elim
  · rename_i a b d
    cases beq_iff_eq.mp ok
    rw [SVal.Matches] at hit
    obtain ⟨key, slot, _, _, seen, store⟩ := hit
    rw [U256.add_zero] at store
    obtain ⟨_, used, address⟩ := frameMapping asUsdc seen store
    have input := t.seen (by rw [mapPre, List.length_append, U256.length_toBytes, wordOf,
      U256.length_toBytes]) used
    exact (outside (spender := manager) apart (List.mem_append_left _ input)
      (by decide : 1 < usdcPlainSlots) (address.symm.trans one)).elim
  · cases ok

theorem adminNoPause (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∉ v2BookSelectors .v22)
    (init : UsdcInitialized F.start.state.world)
    (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
    (safe : word F.start.context.calldata = 0x8456cb59 →
      F.start.context.caller ≠ wordAddr (sload usdc F.start.state.world 1)) :
    SpineSStoreP F NoPause := by
  by_cases active : word F.start.context.calldata ∈ v22Routes.active
  · have split : v22Routes.active.all (fun s =>
        ([0x8456cb59, 0x3f4ba83a, 0x554bab3c, 0x3357162b, 0xb2118a8d] ++
          others ++ v2BookSelectors .v22).contains s) = true := by decide +kernel
    have sel := List.contains_iff_mem.mp (List.all_eq_true.mp split _ active)
    rcases List.mem_append.mp ((List.mem_append.mp sel).resolve_right which) with cases | other
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
      rcases cases with p | u | change | first | rescue
      · exact noPauseCall frame runtime p (safe p)
      · exact unpause frame runtime u
      · exact replacePauser frame runtime change
      · exact fun x mem st => ((v22Initialized_of_flag frame runtime init.1 first).2 x mem st).elim
      · exact fun x mem st => (v22Rescue_noStores frame runtime rescue x mem st).elim
    · exact fun x mem st => noPauseOfKey apart t frame.runsAs (otherStores frame runtime other x mem st)
  · exact fun x mem st => ((v22Routes.passive frame runtime cert_check active).noStore x mem st).elim

end Blanc.V4.Usdc.Trace
