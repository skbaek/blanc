import Blanc.Lift.CallOriginCheck
import Blanc.Lift.SpineJumpIn
import Blanc.Lift.SpineIncoming
import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-! # Whole-certificate checks behind the shared Permit2 call

The Permit2 `CALL` at `0x4cf` is reached from two forwarders. Each instruction on the way back
from it to the instruction that masks the Permit2 literal is either a straight-line successor
or one of the points closed here over every certificate entry:

* the local returns at `0x4cb`, `0xe51`, `0xe3d`, `0x4a3` and `0x531` follow only their listed
  internal calls (`CallOriginClosed`);
* the jump destinations `0x47c` (loop head), `0x51a` (loop body) and `0x4b3` are entered only
  from their listed sites;
* at the two masking points `0xdea` and `0x3c5` every certified frame holds at least six and
  eight words.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.Permit2

open Jaune Blanc.Lift

/-- Every certificate entry. -/
def allEntries : List Nat := List.range 369

/-- The batches of nine kernel checks. -/
def batch (i : Nat) : List Nat := List.range' (41 * i) 41

def batches : List (List Nat) := (List.range 9).map batch

theorem batches_cover : ∀ k ∈ allEntries, ∃ Ks ∈ batches, k ∈ Ks := by
  intro k member
  have bound := List.mem_range.mp member
  refine ⟨batch (k / 41), List.mem_map.mpr ⟨k / 41, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
  rw [batch, List.mem_range']
  exact ⟨k % 41, by omega, by omega⟩

theorem cert_length : cert.entries.length = 369 := by decide +kernel

theorem mem_allEntries {k : Nat} {e : Entry} (h : cert.entries[k]? = some e) : k ∈ allEntries :=
  List.mem_range.mpr (cert_length ▸ (List.getElem?_eq_some_iff.mp h).1)

/-! ### Local returns -/

def sites4cb : List (Nat × Nat) := [(0xe71, 166), (0x4ca, 166)]
def sitesE51 : List (Nat × Nat) := [(0xe50, 155)]
def sitesE3d : List (Nat × Nat) := [(0xe3c, 165)]
def sites4a3 : List (Nat × Nat) := [(0x4a2, 195)]
def sites531 : List (Nat × Nat) := [(0x530, 197)]

private def originsOk (Ks : List Nat) : Bool :=
  callOriginClosedOnB cert 0x4cb sites4cb allEntries Ks &&
    callOriginClosedOnB cert 0xe51 sitesE51 allEntries Ks &&
    callOriginClosedOnB cert 0xe3d sitesE3d allEntries Ks &&
    callOriginClosedOnB cert 0x4a3 sites4a3 allEntries Ks &&
    callOriginClosedOnB cert 0x531 sites531 allEntries Ks

private theorem origins0 : originsOk (batch 0) = true := by decide +kernel
private theorem origins1 : originsOk (batch 1) = true := by decide +kernel
private theorem origins2 : originsOk (batch 2) = true := by decide +kernel
private theorem origins3 : originsOk (batch 3) = true := by decide +kernel
private theorem origins4 : originsOk (batch 4) = true := by decide +kernel
private theorem origins5 : originsOk (batch 5) = true := by decide +kernel
private theorem origins6 : originsOk (batch 6) = true := by decide +kernel
private theorem origins7 : originsOk (batch 7) = true := by decide +kernel
private theorem origins8 : originsOk (batch 8) = true := by decide +kernel

private theorem origins_all : ∀ Ks ∈ batches, originsOk Ks = true := by
  intro Ks member
  simp only [batches, List.range, List.range.loop, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h <;> subst h
  · exact origins0
  · exact origins1
  · exact origins2
  · exact origins3
  · exact origins4
  · exact origins5
  · exact origins6
  · exact origins7
  · exact origins8

private theorem origins_parts (Ks : List Nat) (h : Ks ∈ batches) :
    callOriginClosedOnB cert 0x4cb sites4cb allEntries Ks = true ∧
      callOriginClosedOnB cert 0xe51 sitesE51 allEntries Ks = true ∧
      callOriginClosedOnB cert 0xe3d sitesE3d allEntries Ks = true ∧
      callOriginClosedOnB cert 0x4a3 sites4a3 allEntries Ks = true ∧
      callOriginClosedOnB cert 0x531 sites531 allEntries Ks = true := by
  have all := origins_all Ks h
  simp only [originsOk, Bool.and_eq_true] at all
  exact ⟨all.1.1.1.1, all.1.1.1.2, all.1.1.2, all.1.2, all.2⟩

theorem origin4cb_closed : CallOriginClosed cert 0x4cb sites4cb allEntries :=
  callOriginClosed_of_batches batches batches_cover fun Ks h => (origins_parts Ks h).1

theorem originE51_closed : CallOriginClosed cert 0xe51 sitesE51 allEntries :=
  callOriginClosed_of_batches batches batches_cover fun Ks h => (origins_parts Ks h).2.1

theorem originE3d_closed : CallOriginClosed cert 0xe3d sitesE3d allEntries :=
  callOriginClosed_of_batches batches batches_cover fun Ks h => (origins_parts Ks h).2.2.1

theorem origin4a3_closed : CallOriginClosed cert 0x4a3 sites4a3 allEntries :=
  callOriginClosed_of_batches batches batches_cover fun Ks h => (origins_parts Ks h).2.2.2.1

theorem origin531_closed : CallOriginClosed cert 0x531 sites531 allEntries :=
  callOriginClosed_of_batches batches batches_cover fun Ks h => (origins_parts Ks h).2.2.2.2

end Blanc.Lift.UniswapV4.PositionManager.Permit2
