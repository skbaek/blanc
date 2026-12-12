import Blanc.Composition.Uniswap.V4.Usdc.BalanceQuery
import Blanc.Composition.Uniswap.V4.Usdc.ProxySuccess
import Blanc.Composition.Uniswap.V4.Usdc.RuntimeFacts
import Jaune.MessageCall.MessageExecution

/-! # The actual V2.2 child of a committed USDC proxy balance query -/

namespace Blanc.V4.Usdc.BalanceQuery

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWalk ProxySuccess

/-- A committed non-admin `balanceOf` call to the deployed USDC proxy ran a committed V2.2
child with the same calldata and entry balance. The proxy returned that child's bytes. -/
theorem proxy_route {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.Lift.Usdc.Proxy.code)
    (recipient : F.start.context.recipient = usdc) (entered : F.start.Entered)
    (committed : Frame.rawFinished F.exit = true) (nonadmin : NotAdmin F)
    (selectorWord : selW F.start.context = 0x70a08231)
    (selector : calldataSelector F.start.context.calldata = selBalanceOf)
    (target : implW F.start.context F.start.state.world = usdcImpl.toU256)
    (implCode : F.start.state.world.state.getCode usdcImpl = mainnetCodes.code .v22)
    (libraryCode : F.start.state.world.state.getCode mainnetCodes.libAddr = mainnetCodes.lib)
    (rules : F.start.context.block.rules.stateGas = none)
    (notPrecompile : ¬ F.start.context.block.rules.isPrecompile usdcImpl) :
    ∃ G : Frame.Run.Node, UsdcFrame mainnetCodes .v22 F.start.context.block.fork G ∧
      G.start.context.calldata = F.start.context.calldata ∧
      usdcToken.balance G.start.state.world manager = usdcToken.balance F.start.state.world manager ∧
      F.exit.map Frame.Exit.output = G.exit.map Frame.Exit.output := by
  have direct : ¬ isValidDelegation (F.start.state.world.state.getCode usdcImpl) := by
    rw [implCode]
    intro designator
    have size : (mainnetCodes.code .v22).size = 23464 := by decide +kernel
    have len := designator.1
    rw [size] at len
    cases len
  have delegated := proxy_nonadmin_finish_of_selector hcode entered (.inr selectorWord) nonadmin committed
  obtain ⟨run⟩ := delegate_run delegated entered rules target notPrecompile direct
  have frame : UsdcFrame mainnetCodes .v22 F.start.context.block.fork run.child := {
    runsAs := beq_iff_eq.mpr (run.recipient.trans recipient)
    code := run.code.trans implCode
    fork := congrArg BlockContext.fork run.block
    entered := run.entered
    library := fun _ => by rw [run.state]; exact libraryCode
    committed := run.committed }
  have balance : usdcToken.balance run.child.start.state.world manager =
      usdcToken.balance F.start.state.world manager := by
    change usdcWord run.child.start.state.world manager % 2 ^ 255 =
      usdcWord F.start.state.world manager % 2 ^ 255
    unfold usdcWord
    rw [run.state]
  have reply := implementation frame rfl (by rw [run.calldata]; exact selector)
  obtain ⟨bytes, finalState, raw⟩ := rawFinished_form run.committed
  have size : bytes.length < 2 ^ 256 := by
    rw [raw] at reply
    have eq := Except.ok.inj reply
    change bytes = wordOf _ at eq
    rw [eq, wordOf, U256.length_toBytes]
    decide
  have result := run.settled.symm
  rw [raw] at result
  change run.spawn.result = settle run.spawn.child (.finished bytes finalState) at result
  rw [MessageExecution.settle_ok_call _ _ _ run.kind] at result
  unfold Frame.Result.ofSuccess at result
  have forwarded := proxy_reply run.walk run.site_mem run.next run.spawned result run.rules
    run.args run.stack run.success committed size
  exact ⟨run.child, frame, run.calldata, balance, forwarded.trans (by rw [raw]; rfl)⟩

end Blanc.V4.Usdc.BalanceQuery
