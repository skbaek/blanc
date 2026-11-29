import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PoolManager.UnknownSelectorQuiet
import Blanc.Uniswap.V4.RuleBookScan

/-!
# The selector word of a classified transfer's calldata

Goal `blanc-uniswap-line-v1`, unit F6 (`v4_self_transfer_quiet`, frame part). `Sent.transfer`'s
calldata `(wordOf selTransfer).drop 28 ++ …` has, as the dispatcher reads it (the first calldata
word shifted right by `0xe0`), the selector `transferSelector`: the hypothesis of
`unknownSelector_quiet`. So a manager frame entered with a classified transfer's calldata is quiet
in every run (`transferCalldata_quiet`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- **The dispatcher's selector word of a transfer's calldata.** -/
theorem transferCalldata_selectorWord (rest : Bytes) :
    Bytes.toU256 (((wordOf selTransfer).drop 28 ++ rest).sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = transferSelector := by
  have h := calldataWord_shr_of_selector (Blanc.V4.calldataSelector_transfer rest)
    (by unfold selTransfer; decide +kernel)
  have he0 : (Bytes.toU256 [0xe0]).toNat = 0xe0 := by decide +kernel
  have hts : transferSelector = Nat.toU256 selTransfer := by
    unfold transferSelector selTransfer; decide +kernel
  rw [he0, hts]
  exact h

/-- **A manager frame entered with a classified transfer's calldata is quiet**, in every run: no
node of its spine executes an `SSTORE` or a message operation. -/
theorem transferCalldata_quiet {F : Frame.Run.Node} {recipient : Address} {amount : U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hcd : F.start.context.calldata =
      (wordOf selTransfer).drop 28 ++ addrWord recipient ++ amount.toBytes) :
    ∀ x ∈ Frame.Run.spine F.run, quietAt code.getOp x.start.pc = true :=
  unknownSelector_quiet hcode hpc hst (by rw [hcd, List.append_assoc]; exact transferCalldata_selectorWord _)

end Blanc.Lift.UniswapV4.PoolManager
