import Blanc.Composition.Uniswap.V4.Usdc.UpgraderReports
import Blanc.Uniswap.V4.Usdc.UpgraderFreePtr

/-! # The three deployed upgraders discharge all code obligations

Each window selects a kernel-checked free-pointer certificate and the same
upgrader for all three properties. The V2.2 bound follows from the observed
array length maintained by the storage proof.
-/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Chain Blanc.V4.Headline Blanc.V4.Usdc.ProxyWindows
  Blanc.V4.Usdc.WindowAssembly Blanc.V4.Usdc.UpgraderCarry

theorem observed {w : UsdcWindow} (hw : w ∈ usdcWindows) : Observed w := by
  intro F entered gas code size
  rw [usdcWindows_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact UpgraderFreePtr.v2 entered gas code
  · exact UpgraderFreePtr.v21 entered gas code
  · refine UpgraderFreePtr.v22 entered gas code ?_
    intro z hz
    rw [size rfl z hz]
    decide

theorem lifted {w : UsdcWindow} (hw : w ∈ usdcWindows) :
    ProxyWindows.UpgraderConduct w (liftedUpgraderCode w) ∧
      UpgraderDiesAfterHandback w (liftedUpgraderCode w) :=
  lifted_of_observed hw (observed hw)

/-- Supply only the chain observations, with no separate code obligations. -/
theorem readings {hist : History} {n0 : Nat} {codeOf : Address → ByteArray}
    (numbered : Numbered hist n0)
    (covers : n0 ≤ proxyFrom ∧ proxyTo - n0 < hist.runs.length)
    (proxyCode : CodeAtBlockEnd hist (proxyFrom - n0) usdc Blanc.Lift.Usdc.Proxy.code)
    (implCode : CodeAtBlockEnd hist (proxyFrom - n0) usdcImplV1 (codeOf usdcImplV1) ∧
      ∀ w ∈ usdcWindows, CodeAtBlockEnd hist (w.opens - 1 - n0) w.new (codeOf w.new) ∧
        (w.new = usdcImpl →
          CodeAtBlockEnd hist (w.opens - 1 - n0) usdcSignatureChecker (codeOf usdcSignatureChecker)))
    (start : SlotAtBlockEnd hist (proxyFrom - n0) usdc usdcAdminSlot usdcAdmin ∧
      SlotAtBlockEnd hist (proxyFrom - n0) usdc usdcImplSlot usdcImplV1)
    (edges : ∀ w ∈ usdcWindows,
      SlotAtBlockEnd hist (w.opens - n0) usdc usdcAdminSlot w.upgrader ∧
        SlotAtBlockEnd hist (w.opens - n0) usdc usdcImplSlot w.old ∧
        SlotAtBlockEnd hist (w.closes - n0) usdc usdcAdminSlot usdcAdmin ∧
        SlotAtBlockEnd hist (w.closes - n0) usdc usdcImplSlot w.new)
    (upgraderCodes : ∀ w ∈ usdcWindows, CodeAtBlockEnd hist (w.opens - 1 - n0) w.upgrader (liftedUpgraderCode w))
    (adminNonces : NonceAtBlockEnd hist (proxyFrom - n0) usdcAdmin 0 ∧
      NonceAtBlockEnd hist (proxyTo - n0) usdcAdmin 3 ∧ CodeAtBlockEnd hist (proxyTo - n0) usdcAdmin .empty)
    (upgraderSlots : ∀ w ∈ usdcWindows, SlotAtBlockEnd hist (w.opens - 1 - n0) w.upgrader 1 usdc ∧
      SlotAtBlockEnd hist (w.opens - 1 - n0) w.upgrader 2 w.new ∧
      SlotAtBlockEnd hist (w.opens - 1 - n0) w.upgrader 3 usdcAdmin)
    (upgraderArrayLength : ∀ w ∈ usdcWindows, w.new = usdcImpl →
      ∃ i : w.opens - 1 - n0 < hist.runs.length,
        (hist.runs[w.opens - 1 - n0].post.state.get w.upgrader).storage.get
          (5 : Nat).toU256 = (206 : Nat).toU256) :
    UsdcWindowReadings hist n0 codeOf liftedUpgraderCode where
  numbered := numbered
  covers := covers
  proxyCode := proxyCode
  implCode := implCode
  start := start
  edges := edges
  upgraderCodes := upgraderCodes
  adminNonces := adminNonces
  upgraderSlots := upgraderSlots
  upgraderArrayLength := upgraderArrayLength
  upgraders _ hw := (lifted hw).1
  upgraderKeeps w _ := liftedUpgraderCode_keeps w
  upgraderDies _ hw := (lifted hw).2

end Blanc.V4.Usdc.UpgraderConduct
