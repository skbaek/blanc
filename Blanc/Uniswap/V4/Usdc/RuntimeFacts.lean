import Blanc.Lift.Usdc.HistoricalSpine
import Blanc.Lift.Usdc.Lib.Storage
import Blanc.Uniswap.V4.Usdc.FrameInterface

/-! # Mainnet USDC code parameters and the historical frame guards -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.V4.Headline Blanc.Lift.Usdc

/-- Bytes of the four implementations and their linked library, in implementation order. -/
def mainnetCodes : UsdcCodes where
  v1 := ImplV1.code
  v2 := ImplV2.code
  v21 := ImplV2_1.code
  v22 := Impl.code
  lib := Lib.code
  libAddr := usdcSignatureChecker

/-- Before v2.2, message instructions executed by the implementation only call other accounts. -/
theorem earlyDelegatesOnly (I : UsdcVersion) (early : I ≠ .v22) :
    UsdcDelegatesOnly mainnetCodes I := by
  intro fork F _ _ code entered x hx
  have known : mainnetCodes.code I = ImplV1.code ∨ mainnetCodes.code I = ImplV2.code ∨
      mainnetCodes.code I = ImplV2_1.code ∨ mainnetCodes.code I = Lib.code := by
    cases I with
    | v1 => exact Or.inl rfl
    | v2 => exact Or.inr (Or.inl rfl)
    | v21 => exact Or.inr (Or.inr (Or.inl rfl))
    | v22 => exact (early rfl).elim
  refine ⟨(historicalFrame_noDelegateOrDestruct known code entered.pc x hx).1, ?_⟩
  intro m op
  rcases historicalFrame_message known code entered.pc hx op with call | stat
  · exact Or.inl call
  · exact Or.inr (Or.inl stat)

/-- The signature-checker library supplies its persistence guard in any storage context. -/
theorem libraryPersists : LibraryPersists mainnetCodes := by
  intro fork F _ _ code entered x hx
  have known : Lib.code = ImplV1.code ∨ Lib.code = ImplV2.code ∨
      Lib.code = ImplV2_1.code ∨ Lib.code = Lib.code := Or.inr (Or.inr (Or.inr rfl))
  exact ⟨(historicalFrame_noDelegateOrDestruct known code entered.pc x hx).1,
    (fun _ op => historicalFrame_message known code entered.pc hx op),
    library_noStore code entered.pc x hx⟩

end Blanc.V4.Usdc
