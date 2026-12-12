import Blanc.Lift.SpineStoreCount
import Blanc.Lift.Usdc.Impl.Cert

/-! Upper bounds on persistent stores in the V2.2 selector handlers and their internal callees. -/

namespace Blanc.V4.Usdc.Packed

open Blanc.Lift Blanc.Lift.Usdc.Impl

/-- Entry bounds for the relevant V2.2 handlers and the entries they can reach. -/
def storeCountBudget (i : Nat) : Option Nat :=
  if [4, 6, 7, 11, 12, 13, 76, 77, 78, 79, 83, 96, 98, 100, 106, 107, 110, 111, 112, 115,
      117, 119].contains i then some 0
  else if [9, 10, 17, 36, 58, 67, 71, 80, 81, 86, 92, 99, 102, 104, 109, 113, 127, 144, 165,
      174, 178].contains i then some 1
  else if [8, 24, 37, 41, 54, 88, 93, 94, 132, 145, 149, 161].contains i then some 2
  else if [15, 20, 30, 43, 53, 68, 84, 87, 90, 95, 125, 129, 138, 151, 160, 175].contains i then some 3
  else none

theorem storeCountChecked : StoreCountBounds cert (fun op _ => nextOpIsSStore op) storeCountBudget :=
  StoreCountBounds.of_check (by decide +kernel)

end Blanc.V4.Usdc.Packed
