import Blanc.Lift.UniswapV4.PositionManager.Permit2Census

/-! # Whole-certificate checks behind the pool initializer's call

`initializePool` calls an argument validator five times while it builds the `initialize`
packet. Each validator's return point, `0x28df`, `0x28f2`, `0x2908`, `0x291a` and `0x2931`,
follows only its own internal call (`CallOriginClosed`), checked over every certificate entry in
the Permit2 census's nine batches.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.InitializePool

open Jaune Blanc.Lift
open Permit2 (allEntries batch batches batches_cover)

def sites28df : List (Nat × Nat) := [(0x28de, 155)]
def sites28f2 : List (Nat × Nat) := [(0x28f1, 155)]
def sites2908 : List (Nat × Nat) := [(0x2907, 248)]
def sites291a : List (Nat × Nat) := [(0x2919, 249)]
def sites2931 : List (Nat × Nat) := [(0x2930, 155)]

private def originsOk (Ks : List Nat) : Bool :=
  callOriginClosedOnB cert 0x28df sites28df allEntries Ks &&
    callOriginClosedOnB cert 0x28f2 sites28f2 allEntries Ks &&
    callOriginClosedOnB cert 0x2908 sites2908 allEntries Ks &&
    callOriginClosedOnB cert 0x291a sites291a allEntries Ks &&
    callOriginClosedOnB cert 0x2931 sites2931 allEntries Ks

private theorem origins0 : originsOk (batch 0) = true := by decide +kernel
private theorem origins1 : originsOk (batch 1) = true := by decide +kernel
private theorem origins2 : originsOk (batch 2) = true := by decide +kernel
private theorem origins3 : originsOk (batch 3) = true := by decide +kernel
private theorem origins4 : originsOk (batch 4) = true := by decide +kernel
private theorem origins5 : originsOk (batch 5) = true := by decide +kernel
private theorem origins6 : originsOk (batch 6) = true := by decide +kernel
private theorem origins7 : originsOk (batch 7) = true := by decide +kernel
private theorem origins8 : originsOk (batch 8) = true := by decide +kernel

private theorem origins_parts (Ks : List Nat) (h : Ks ∈ batches) :
    callOriginClosedOnB cert 0x28df sites28df allEntries Ks = true ∧
      callOriginClosedOnB cert 0x28f2 sites28f2 allEntries Ks = true ∧
      callOriginClosedOnB cert 0x2908 sites2908 allEntries Ks = true ∧
      callOriginClosedOnB cert 0x291a sites291a allEntries Ks = true ∧
      callOriginClosedOnB cert 0x2931 sites2931 allEntries Ks = true := by
  have all : originsOk Ks = true := by
    simp only [batches, List.range, List.range.loop, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> subst h
    · exact origins0
    · exact origins1
    · exact origins2
    · exact origins3
    · exact origins4
    · exact origins5
    · exact origins6
    · exact origins7
    · exact origins8
  simp only [originsOk, Bool.and_eq_true] at all
  exact ⟨all.1.1.1.1, all.1.1.1.2, all.1.1.2, all.1.2, all.2⟩

theorem origin28df_closed : CallOriginClosed cert 0x28df sites28df allEntries :=
  callOriginClosed_of_batches batches batches_cover fun Ks h => (origins_parts Ks h).1

theorem origin28f2_closed : CallOriginClosed cert 0x28f2 sites28f2 allEntries :=
  callOriginClosed_of_batches batches batches_cover fun Ks h => (origins_parts Ks h).2.1

theorem origin2908_closed : CallOriginClosed cert 0x2908 sites2908 allEntries :=
  callOriginClosed_of_batches batches batches_cover fun Ks h => (origins_parts Ks h).2.2.1

theorem origin291a_closed : CallOriginClosed cert 0x291a sites291a allEntries :=
  callOriginClosed_of_batches batches batches_cover fun Ks h => (origins_parts Ks h).2.2.2.1

theorem origin2931_closed : CallOriginClosed cert 0x2931 sites2931 allEntries :=
  callOriginClosed_of_batches batches batches_cover fun Ks h => (origins_parts Ks h).2.2.2.2

end Blanc.Lift.UniswapV4.PositionManager.InitializePool
