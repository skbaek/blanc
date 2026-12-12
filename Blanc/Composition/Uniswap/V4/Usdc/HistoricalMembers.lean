import Blanc.Composition.Uniswap.V4.Usdc.RuntimeFacts
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWindows

/-! # Runtime facts for the USDC proxy window argument

This table identifies the five member runtimes used in the historical
argument. The corresponding account proofs at the window boundaries
remain separate reader inputs. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows

/-- Runtime table for the four implementations and the linked library. -/
def mainnetCodeOf (a : Address) : ByteArray :=
  if a = usdcImplV1 then mainnetCodes.v1
  else if a = usdcImplV2 then mainnetCodes.v2
  else if a = usdcImplV21 then mainnetCodes.v21
  else if a = usdcImpl then mainnetCodes.v22
  else if a = usdcSignatureChecker then mainnetCodes.lib
  else ByteArray.empty

theorem mainnetCodesOf :
    mainnetCodeOf usdcImplV1 = mainnetCodes.v1 ∧
    mainnetCodeOf usdcImplV2 = mainnetCodes.v2 ∧
    mainnetCodeOf usdcImplV21 = mainnetCodes.v21 ∧
    mainnetCodeOf usdcImpl = mainnetCodes.v22 ∧
    mainnetCodeOf usdcSignatureChecker = mainnetCodes.lib :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem memberSizes (a : Address) (member : a ∈ usdcRunsAs) :
    23 < (mainnetCodeOf a).size ∧
      (mainnetCodeOf a).size ≠ Blanc.Lift.Usdc.Proxy.code.size := by
  simp only [usdcRunsAs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem mainnetMemberCodes : MemberCodes usdcRunsAs mainnetCodeOf := by
  constructor
  · intro a member
    exact Nat.ne_of_gt (lt_trans (by decide : 0 < 23) (memberSizes a member).1)
  · intro a member designator
    exact (Nat.ne_of_gt (memberSizes a member).1) designator.1

theorem mainnetProxyApart (a : Address) (member : a ∈ usdcRunsAs) :
    mainnetCodeOf a ≠ Blanc.Lift.Usdc.Proxy.code :=
  fun same => (memberSizes a member).2 (congrArg ByteArray.size same)

end Blanc.V4.Usdc
