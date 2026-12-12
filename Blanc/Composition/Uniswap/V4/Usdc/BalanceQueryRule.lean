import Blanc.Composition.Uniswap.V4.Usdc.BalanceQuery
import Blanc.Lift.UniswapV4.PoolManager.LayoutBridgeSlices

/-! # The V2.2 balance answer in the solvency rule book -/

namespace Blanc.V4.Usdc.BalanceQuery

open Jaune Blanc.Chain Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager (calldataWord_eq)

/-- A retained manager query is answered truly when its successful output is forwarded from the
committed V2.2 frame and the route keeps the query's calldata and entry balance. -/
theorem rule7 {codes : UsdcCodes} {fork : Fork} {made : CallView.Call}
    (runtime : codes.code .v22 = Blanc.Lift.Usdc.Impl.code)
    (route : IsBalanceQueryBy manager usdc made →
      ∀ out left meter world sub trail, made.result = .ok (.success out left meter world sub trail) →
        ∃ F : Frame.Run.Node, UsdcFrame codes .v22 fork F ∧
          F.start.context.calldata = made.message.context.calldata ∧
          usdcToken.balance F.start.state.world manager = usdcToken.balance made.start manager ∧
          F.exit.map Frame.Exit.output = .ok out) :
    BalanceAnsweredTruly usdcBook made := by
  intro query word decoded
  change IsBalanceQueryBy manager usdc made at query
  rcases result : made.result with _ | r
  · rw [result] at decoded
    cases decoded
  cases r with
  | halt | revert =>
    rw [result] at decoded
    cases decoded
  | success out left meter world sub trail =>
    obtain ⟨F, frame, data, balance, reply⟩ := route query out left meter world sub trail result
    obtain ⟨_, _, _, _, _, selected, arg⟩ := query
    have chosen : calldataSelector F.start.context.calldata = selBalanceOf := by
      rw [data, selected]
    have argWord : (Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)).toNat =
        manager.toU256.toNat := by
      rw [data]
      exact (calldataWord_eq _ 0).trans arg
    have addr : BoolFrame.account F = manager := by
      unfold BoolFrame.account
      rw [U256.toNat_inj _ _ argWord, toAddress_toU256]
    have got := implementation frame runtime chosen
    rw [addr, balance, reply] at got
    have bytes := Except.ok.inj got
    let b := usdcToken.balance made.start manager
    have len : (wordOf b).length = 32 := U256.length_toBytes _
    have wordEq : replyWord (wordOf b) 0 = b := by
      unfold replyWord
      rw [Nat.mul_zero, List.drop_zero, List.take_left' len, wordOf, U256.toU256_toBytes,
        U256.toNat_toU256_of_lt (usdcToken.balance_lt _ _)]
    rw [result, bytes] at decoded
    change (if 32 ≤ (wordOf b).length then some (replyWord (wordOf b) 0) else none) = some word at decoded
    rw [len] at decoded
    change some (replyWord (wordOf b) 0) = some word at decoded
    rw [wordEq] at decoded
    exact (Option.some.inj decoded).symm

end Blanc.V4.Usdc.BalanceQuery
