import Blanc.Composition.Uniswap.V4.Usdc.CreationBooks
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderLifted

/-! # USDC books from the recorded mainnet upgrade history

The inputs identify deployed code, block readings, signed calls, layout
conditions and traffic. The three deployed upgrader certificates supply
the code behavior. The manager history starts at the same creation run. -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows PlacePoints WindowAssembly
  UpgraderCarry UpgraderJointAdmin UpgraderPhase AdminHistory AdminForks

structure CreationObservations (hist : History) (n0 : Nat) : Prop where
  cfg : hist.cfg = mainnetChainConfig
  numbered : Numbered hist n0
  covers : n0 ≤ proxyFrom ∧ proxyTo - n0 < hist.runs.length
  proxyCode : CodeAtBlockEnd hist (proxyFrom - n0) usdc Blanc.Lift.Usdc.Proxy.code
  implCode : CodeAtBlockEnd hist (proxyFrom - n0) usdcImplV1 (mainnetCodeOf usdcImplV1) ∧
      ∀ w ∈ usdcWindows, CodeAtBlockEnd hist (w.opens - 1 - n0) w.new (mainnetCodeOf w.new) ∧
        (w.new = usdcImpl →
          CodeAtBlockEnd hist (w.opens - 1 - n0) usdcSignatureChecker (mainnetCodeOf usdcSignatureChecker))
  start : SlotAtBlockEnd hist (proxyFrom - n0) usdc usdcAdminSlot usdcAdmin ∧
      SlotAtBlockEnd hist (proxyFrom - n0) usdc usdcImplSlot usdcImplV1
  edges : ∀ w ∈ usdcWindows,
      SlotAtBlockEnd hist (w.opens - n0) usdc usdcAdminSlot w.upgrader ∧
        SlotAtBlockEnd hist (w.opens - n0) usdc usdcImplSlot w.old ∧
        SlotAtBlockEnd hist (w.closes - n0) usdc usdcAdminSlot usdcAdmin ∧
        SlotAtBlockEnd hist (w.closes - n0) usdc usdcImplSlot w.new
  upgraderCodes : ∀ w ∈ usdcWindows, CodeAtBlockEnd hist (w.opens - 1 - n0) w.upgrader (liftedUpgraderCode w)
  adminNonces : NonceAtBlockEnd hist (proxyFrom - n0) usdcAdmin 0 ∧
      NonceAtBlockEnd hist (proxyTo - n0) usdcAdmin 3 ∧ CodeAtBlockEnd hist (proxyTo - n0) usdcAdmin .empty
  upgraderSlots : ∀ w ∈ usdcWindows, SlotAtBlockEnd hist (w.opens - 1 - n0) w.upgrader 1 usdc ∧
      SlotAtBlockEnd hist (w.opens - 1 - n0) w.upgrader 2 w.new ∧
      SlotAtBlockEnd hist (w.opens - 1 - n0) w.upgrader 3 usdcAdmin
  upgraderArrayLength : ∀ w ∈ usdcWindows, w.new = usdcImpl →
      ∃ i : w.opens - 1 - n0 < hist.runs.length,
        (hist.runs[w.opens - 1 - n0].post.state.get w.upgrader).storage.get
          (5 : Nat).toU256 = (206 : Nat).toU256
  time : (hist.runs[proxyTo - n0]'covers.2).block.header.timestamp = 1737649007
  seed : UsdcSeedAt hist (proxyFrom - n0)
  apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0)
  noAdminCreation : NoCreationAtAdmin hist
  openings : OpeningCalls hist n0
  admin : CodeAtBlockEnd hist (proxyFrom - n0) usdcAdmin .empty
  listed : UsdcListedApart usdcSeedPres
  allowance : OnFrames hist n0 AllowanceApart
  balances : OnFrames hist n0 BalanceApart
  noCreate : NoEarlierCreation hist
  initial : CodeAtBlockEnd hist (proxyFrom - n0) manager .empty
  last : NonceAtBlockEnd hist (proxyTo - 1 - n0) manager 0
  creation : CreationTraffic hist n0

/-- The signature observation is needed up to and including deployment.
Once installed, the manager rejects USDC signature validation in code. -/
structure CreationReadings (hist : History) (n0 : Nat) : Prop extends CreationObservations hist n0 where
  sig : NoManagerRecovery hist n0

theorem CreationReadings.manager_books {hist : History} {n0 : Nat}
    (R : CreationReadings hist n0) :
    let managerHist := fromBlock hist (proxyTo - n0) R.covers.2
    UnderManagerForks managerHist ∧ UsdcFromCreation managerHist 0 := by
  have windows := Blanc.V4.Usdc.UpgraderConduct.readings (codeOf := mainnetCodeOf)
    R.numbered R.covers R.proxyCode R.implCode R.start R.edges R.upgraderCodes
    R.adminNonces R.upgraderSlots R.upgraderArrayLength
  have books := usdcFromCreation_of_reads R.cfg windows R.time.le R.seed R.apart
    R.noAdminCreation R.openings R.admin R.listed R.allowance R.balances R.noCreate
    R.initial R.last R.sig R.creation
  exact on_manager_history R.covers.2 R.cfg (by rw [R.time]; decide) books

end Blanc.V4.Usdc.Books
