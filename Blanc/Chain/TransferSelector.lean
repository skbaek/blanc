import Blanc.Chain.TokenPremise

/-! # The selector of an ERC-20 `transfer` calldata

The four bytes that start `transfer(address,uint256)` calldata, as `calldataSelector` reads them. -/

namespace Blanc.Chain

open Jaune

/-- The selector of a transfer's calldata. -/
theorem calldataSelector_transfer (rest : Bytes) :
    calldataSelector ((wordOf selTransfer).drop 28 ++ rest) = selTransfer := by
  have hw : (wordOf selTransfer).drop 28 = [0xa9, 0x05, 0x9c, 0xbb] := by decide +kernel
  unfold calldataSelector
  rw [hw, List.append_assoc, List.take_append_of_le_length (by decide)]
  decide +kernel

end Blanc.Chain
