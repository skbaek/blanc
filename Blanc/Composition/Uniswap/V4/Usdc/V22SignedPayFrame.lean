import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayRoute

/-! # Signed payment selectors of the deployed USDC V2.2 implementation

The first address decoded at offset four is the account verified by the
signature checker and the source handed to the shared transfer code.
-/

namespace Blanc.V4.Usdc.Authorization.SignedPay22

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline Signature SolcPush
open Blanc.Lift.Usdc.Impl
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

variable {fork : Fork} {F : Frame.Run.Node} {sel : U256}

private def region : List Bool :=
  (List.range cert.prog.length).map fun i =>
    [4, 6, 7, 11, 15, 20, 30, 43, 76, 77, 78, 79, 83, 84, 87, 90, 93, 95, 96, 98, 99,
      100, 106, 107, 110, 111, 112, 113, 117].contains i

private theorem internal : entriesNoFinish true cert.prog region = true := by decide +kernel

private def fixedWrapper (t : Grant.Route) : SFunc :=
  .dest <| .next (tag (4, 0x89)) <| .next (byte 4) <| .next (.plain (.dup 0)) <|
    .next (.plain .calldatasize) <| .next (.plain .sub) <| .next (tag (1, 32)) <|
    .next (.plain (.dup 1)) <| .next (.plain .lt) <| .next (.plain .iszero) <|
    .next (tag t.input) <| .branch t_1135_c125 (Grant.arguments t)

private theorem fixedPay (t : Grant.Route) (one two dest : UInt8 × UInt8) {i : Nat}
    (target : PaymentBody i) (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcFrame mainnetCodes .v22 fork F) (guard : Guard F .v22 .pay)
    (selector : word F.start.context.calldata = sel)
    (lookup : cert.prog[v22Routes.search.index sel]? = some (fixedWrapper t))
    (helper : cert.prog[t.index]? = some (guards 8 t.checks one two (fixedCall t)))
    (entry : cert.prog[t.target]? = some (pack dest i))
    (reject : Rejects t) (marked : region.getD t.index false = true) :
    Accepted F (Grant.owner F) ∧ TransferSite F (Grant.owner F) := by
  apply LocatedClaim.committed frame.committed
  refine v22Routes.enter frame.toUsdcRuns rfl cert_check selector lookup
    (fun _ hs _ => FinishAhead.revert hs) ?_
  intro x hs hc hst hm hw
  unfold fixedWrapper at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_1135_c125 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold Grant.arguments at hs
  repeat step_spine_input
  change _ = _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
    (mask160 &&& calldataWord F.start.context 4) :: _ :: [sel] at hst
  rw [WordBits.U256.and_comm mask160, mask160_and_toAddress_toU256] at hst
  refine LocatedClaim.call internal marked hs hc hst hm ?_
  intro inner start z got run ctx stack mem loc
  cases Option.some.inj (got.symm.trans helper)
  have ptr : initial.wordAt 64 = 128 := by
    unfold initial
    rw [Memory.wordAt_write_self]
    rfl
  have ok := fixed target scope frame guard reject entry run ctx stack mem ptr loc z rfl
  rw [toAddress_toU256] at ok
  exact ok

private def fixedTransfer : Grant.Route :=
  ⟨(0x10, 0x8c), (0x38, 0x89), 20,
    ⟨(0x39, 0x13), (0x39, 0x73), (0x39, 0xd3), t_38ad_c20, t_3923_c20, t_3983_c20⟩,
    (0x4c, 0x3f), 87⟩

private def fixedReceive : Grant.Route :=
  ⟨(0x11, 0x39), (0x3a, 0xa2), 15,
    ⟨(0x3b, 0x2c), (0x3b, 0x8c), (0x3b, 0xec), t_3ac6_c15, t_3b3c_c15, t_3b9c_c15⟩,
    (0x4c, 0x83), 84⟩

private theorem fixedChecked (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcFrame mainnetCodes .v22 fork F) (guard : Guard F .v22 .pay)
    (which : word F.start.context.calldata = 0xe3ee160e ∨ word F.start.context.calldata = 0xef55bec6) :
    Accepted F (Grant.owner F) ∧ TransferSite F (Grant.owner F) := by
  rcases which with sel | sel
  · exact fixedPay fixedTransfer (0x39, 0x1d) (0x39, 0x7d) (0x4b, 0x49) .transfer
      scope frame guard sel rfl rfl rfl ⟨rfl, rfl, rfl⟩ (by decide +kernel)
  · exact fixedPay fixedReceive (0x3b, 0x36) (0x3b, 0x96) (0x45, 0x71) .receivePay
      scope frame guard sel rfl rfl rfl ⟨rfl, rfl, rfl⟩ (by decide +kernel)

private def bytesReceive : Grant.Route :=
  ⟨(0x0a, 0x69), (0x2c, 0x16), 43,
    ⟨(0x2c, 0xa0), (0x2d, 0x00), (0x2d, 0x60), t_2c3a_c43, t_2cb0_c43, t_2d10_c43⟩,
    (0x45, 0x71), 95⟩

private def bytesTransfer : Grant.Route :=
  ⟨(0x0e, 0x96), (0x35, 0x49), 30,
    ⟨(0x35, 0xd3), (0x36, 0x33), (0x36, 0x93), t_356d_c30, t_35e3_c30, t_3643_c30⟩,
    (0x4b, 0x49), 90⟩

private def readLength (pc : UInt8 × UInt8) (t : Grant.Route) : SFunc :=
  .dest <| .next (.plain (.dup 0)) <| .next (.plain .calldataload) <|
    .next (.plain (.swap 0)) <| .next (byte 32) <| .next (.plain .add) <|
    .next (.plain (.swap 1)) <| .next (.plain (.dup 4)) <| .next (byte 1) <|
    .next (.plain (.dup 3)) <| .next (.plain .mul) <| .next (.plain (.dup 4)) <|
    .next (.plain .add) <| .next (.plain .gt) <| .next (.push [1,0,0,0,0] (by decide)) <|
    .next (.plain (.dup 3)) <| .next (.plain .gt) <| .next (.plain .or) <|
    .next (.plain .iszero) <| .next (tag pc) <| .branch t_0af2_c151 (decoder t.entry t.index t_0489_c151)

private def seekLength (pc : UInt8 × UInt8) (tail : SFunc) : SFunc :=
  .dest <| .next (.plain (.dup 2)) <| .next (.plain .add) <| .next (.plain (.dup 3)) <|
    .next (byte 32) <| .next (.plain (.dup 2)) <| .next (.plain .add) <| .next (.plain .gt) <|
    .next (.plain .iszero) <| .next (tag pc) <| .branch t_0ad0_c151 tail

private def bytesArgs (pc : UInt8 × UInt8) (tail : SFunc) : SFunc :=
  .dest <| .next addressMask <| .next (.plain (.dup 2)) <| .next (.plain .calldataload) <|
    .next (.plain (.dup 1)) <| .next (.plain .and) <| .next (.plain (.swap 2)) <|
    .next (byte 32) <| .next (.plain (.dup 1)) <| .next (.plain .add) <|
    .next (.plain .calldataload) <| .next (.plain (.swap 0)) <| .next (.plain (.swap 1)) <|
    .next (.plain .and) <| .next (.plain (.swap 1)) <|
    .next (byte 64) <| .next (.plain (.dup 2)) <| .next (.plain .add) <|
    .next (.plain .calldataload) <| .next (.plain (.swap 1)) <|
    .next (byte 96) <| .next (.plain (.dup 1)) <| .next (.plain .add) <|
    .next (.plain .calldataload) <| .next (.plain (.swap 1)) <|
    .next (byte 128) <| .next (.plain (.dup 2)) <| .next (.plain .add) <|
    .next (.plain .calldataload) <| .next (.plain (.swap 1)) <|
    .next (byte 160) <| .next (.plain (.dup 1)) <| .next (.plain .add) <|
    .next (.plain .calldataload) <| .next (.plain (.swap 1)) <| .next (.plain (.dup 1)) <|
    .next (.plain .add) <| .next (.plain (.swap 0)) <| .next (byte 224) <|
    .next (.plain (.dup 1)) <| .next (.plain .add) <| .next (byte 192) <|
    .next (.plain (.dup 2)) <| .next (.plain .add) <| .next (.plain .calldataload) <|
    .next (.push [1,0,0,0,0] (by decide)) <| .next (.plain (.dup 1)) <| .next (.plain .gt) <|
    .next (.plain .iszero) <| .next (tag pc) <| .branch t_0abe_c151 tail

private def bytesWrapper (t : Grant.Route) (off len copy : UInt8 × UInt8) : SFunc :=
  .dest <| .next (tag (4, 0x89)) <| .next (byte 4) <| .next (.plain (.dup 0)) <|
    .next (.plain .calldatasize) <| .next (.plain .sub) <| .next (byte 224) <|
    .next (.plain (.dup 1)) <| .next (.plain .lt) <| .next (.plain .iszero) <|
    .next (tag t.input) <| .branch t_0a65_c151 (bytesArgs off (seekLength len (readLength copy t)))

private theorem bytesPay (t : Grant.Route) (one two off len copy : UInt8 × UInt8)
    (target : PaymentBody t.target) (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcFrame mainnetCodes .v22 fork F) (guard : Guard F .v22 .pay)
    (selector : word F.start.context.calldata = sel)
    (lookup : cert.prog[v22Routes.search.index sel]? = some (bytesWrapper t off len copy))
    (helper : cert.prog[t.index]? = some (guards 6 t.checks one two (bytesCall t)))
    (reject : Rejects t) (marked : region.getD t.index false = true) :
    Accepted F (Grant.owner F) ∧ TransferSite F (Grant.owner F) := by
  apply LocatedClaim.committed frame.committed
  refine v22Routes.enter frame.toUsdcRuns rfl cert_check selector lookup
    (fun _ hs _ => FinishAhead.revert hs) ?_
  intro x hs hc hst hm hw
  unfold bytesWrapper at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0a65_c151 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold bytesArgs at hs
  repeat step_spine_input
  change _ = _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
    (mask160 &&& calldataWord F.start.context 4) :: _ at hst
  rw [WordBits.U256.and_comm mask160, mask160_and_toAddress_toU256] at hst
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0abe_c151 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold seekLength at hs
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0ad0_c151 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold readLength at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0af2_c151 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx ok run context stack memory _
  refine decodeAt (target := t.entry) (i := t.index) (f := t_0489_c151)
    run context stack memory (SolcStringDecode.boundedLength ok) ?_
  intro y d top m hs hc hst hm base low high size
  refine LocatedClaim.call internal marked hs hc hst hm ?_
  intro inner start z got run ctx stack mem loc
  cases Option.some.inj (got.symm.trans helper)
  have signed := dynamic target scope frame guard reject run ctx stack mem
    ⟨by decide, low, size, base.ptr⟩ high loc z rfl
  rw [toAddress_toU256] at signed
  exact signed

/-- Each signed transfer and receive selector authenticates the account
that the shared replay and transfer continuation debits. -/
theorem checked (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ selectors .v22 .pay) :
    Accepted F (Grant.owner F) ∧ TransferSite F (Grant.owner F) := by
  have guard := v22Pay frame.toUsdcRuns rfl which
  simp only [selectors, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with sel | sel | split
  · exact bytesPay bytesReceive (0x2c, 0xaa) (0x2d, 0x0a) (0x0a, 0xc2) (0x0a, 0xd4) (0x0a, 0xf6)
      .receivePay scope frame guard sel rfl rfl ⟨rfl, rfl, rfl⟩ (by decide +kernel)
  · exact bytesPay bytesTransfer (0x35, 0xdd) (0x36, 0x3d) (0x0e, 0xef) (0x0f, 0x01) (0x0f, 0x23)
      .transfer scope frame guard sel rfl rfl ⟨rfl, rfl, rfl⟩ (by decide +kernel)
  exact fixedChecked scope frame guard split

end Blanc.V4.Usdc.Authorization.SignedPay22
