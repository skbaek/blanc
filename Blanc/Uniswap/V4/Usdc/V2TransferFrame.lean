import Blanc.Uniswap.V4.Usdc.V2BoolFrame
import Blanc.Uniswap.V4.Usdc.V2TransferBody

/-! # Committed transfer calls under USDC V2 and V2.1

The selector decodes the amount and recipient. The three guards for
pause and blacklist status must pass before the internal transfer can
return. The debit account is the caller in the original frame. -/

namespace Blanc.V4.Usdc.RawTransferFrame

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.SolcPush Blanc.V4.Headline
open Blanc.Lift.Usdc.ImplV2 (t_10d8_c28)

structure Tags where
  caller : UInt8 × UInt8
  target : UInt8 × UInt8
  start : UInt8 × UInt8
  ret : UInt8 × UInt8
  entry : UInt8 × UInt8
  index : Nat
  paused : SFunc
  callerBlocked : SFunc
  targetBlocked : SFunc

variable (t : Tags)

private def shift : NextOp := .push (1 :: List.replicate 20 0) (by decide)

def invoke : SFunc :=
  (.dest (.next (tag t.ret) (.next (.plain .caller)
    (.next (.plain (.dup 6)) (.next (.plain (.dup 6)) (.next (tag t.entry) (.callNext t.index t_10d8_c28)))))))

def checkTarget : SFunc :=
  (.dest (.next addressMask (.next (.plain (.dup 4))
    (.next (.plain .and) (.next (byte 0x00) (.next (.plain (.swap 0))
    (.next (.plain (.dup 1)) (.next (.plain .mstore) (.next (byte 0x03)
    (.next (byte 0x20) (.next (.plain .mstore) (.next (byte 0x40)
    (.next (.plain (.swap 0)) (.next (.plain .keccak256) (.next (.plain .sload)
    (.next (.plain (.dup 4)) (.next (.plain (.swap 0)) (.next (byte 0xff)
    (.next (.plain .and) (.next (.plain .iszero) (.next (tag t.start) (.branch t.targetBlocked (invoke t)))))))))))))))))))))))

def checkCaller : SFunc :=
  (.dest (.next (.plain .caller) (.next (byte 0x00)
    (.next (.plain (.dup 1)) (.next (.plain (.dup 1)) (.next (.plain .mstore)
    (.next (byte 0x03) (.next (byte 0x20) (.next (.plain .mstore)
    (.next (byte 0x40) (.next (.plain (.swap 0)) (.next (.plain .keccak256)
    (.next (.plain .sload) (.next (byte 0xff) (.next (.plain .and)
    (.next (.plain .iszero) (.next (tag t.target) (.branch t.callerBlocked (checkTarget t)))))))))))))))))))

def transfer : SFunc :=
  (.dest (.next (byte 0x01) (.next (.plain .sload)
    (.next (byte 0x00) (.next (.plain (.swap 0)) (.next shift
    (.next (.plain (.swap 0)) (.next (.plain .div) (.next (byte 0xff)
    (.next (.plain .and) (.next (.plain .iszero) (.next (tag t.caller)
    (.branch t.paused (checkCaller t))))))))))))))

def Effect (F : Frame.Run.Node) (w : World) : Prop :=
  ∃ target amount, V1TransferEffect F F.start.state.world w F.start.context.caller target amount

variable {c : Cert} {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}

theorem handler {i : Nat} (found : c.prog[i]? = some (transfer t))
    (funds : RawTransfer.Effect c t.index)
    (paused : t.paused.alwaysHalts = true) (blocked : t.callerBlocked.alwaysHalts = true)
    (denied : t.targetBlocked.alwaysHalts = true)
    (asUsdc : F.start.context.recipient = usdc) : BoolFrame.TwoEffect c i F (Effect F) := by
  intro x y f a amount d rest got hs hc hst hw loc
  cases Option.some.inj (got.symm.trans found)
  let Q := fun z : Frame.Run.Node => (∃ b, z.start.state.stack = b :: rest) ∧ Effect F z.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold transfer at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts paused).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold checkCaller at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts blocked).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold checkTarget at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts denied).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold invoke at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run ctx stack before member hs hc
  obtain ⟨hst, effect⟩ := funds load run ctx asUsdc stack before member
  have hw : resumed.start.state.world = resumed.start.state.world := rfl
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_10d8_c28 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro z ended _ out _ world _ last same
  cases Option.some.inj (ended.symm.trans same)
  exact ⟨⟨_, out⟩, _, _, world.symm ▸ effect⟩

open Blanc.Lift.Usdc.ImplV2 in
def v2 : Tags :=
  ⟨(0x2c, 0x45), (0x2c, 0xae), (0x2d, 0x2f), (0x10, 0xd8), (0x3e, 0xf8), 74,
    t_2bdf_c28, t_2c5e_c28, t_2cdf_c28⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Transfer (frame : UsdcFrame codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (selector : word F.start.context.calldata = 0xa9059cbb)
    (exit : exitWorld? F.exit = some w) : Effect F w := by
  let mask := (List.range cert.prog.length).map fun i => [5, 28, 74, 77, 78, 88, 93].contains i
  refine BoolFrame.two v2Routes ⟨(0x04, 0x07), (0x09, 0xdf), (0x2b, 0xb8), 28⟩
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    (handler v2 rfl RawTransfer.v2Effect (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (beq_iff_eq.mp frame.runsAs)) exit
  rfl

open Blanc.Lift.Usdc.ImplV2_1 in
def v21 : Tags :=
  ⟨(0x2b, 0xf2), (0x2c, 0x5b), (0x2c, 0xdc), (0x0f, 0xf4), (0x3b, 0x21), 73,
    t_2b8c_c30, t_2c0b_c30, t_2c8c_c30⟩

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Transfer (frame : UsdcFrame codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (selector : word F.start.context.calldata = 0xa9059cbb)
    (exit : exitWorld? F.exit = some w) : Effect F w := by
  let mask := (List.range cert.prog.length).map fun i => [6, 30, 73, 75, 76, 86, 91].contains i
  refine BoolFrame.two v21Routes ⟨(0x03, 0xf1), (0x09, 0xfc), (0x2b, 0x65), 30⟩
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    (handler v21 rfl RawTransfer.v21Effect (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (beq_iff_eq.mp frame.runsAs)) exit
  rfl

/-- V2 and V2.1 both read the whole balance word. -/
theorem Effect.ledger (effect : Effect F w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin usdcRawToken F.start.state.world (sload usdc F.start.state.world 11)) :
    BalancesWithin usdcRawToken w (sload usdc w 11) := by
  obtain ⟨_, _, writes⟩ := effect
  exact writes.preserves apart covered

theorem Effect.allowance {owner spender : Address} (effect : Effect F w)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance w owner spender = usdcBook.allowance F.start.state.world owner spender := by
  obtain ⟨_, _, writes⟩ := effect
  exact writes.keeps_allowance apart

end Blanc.V4.Usdc.RawTransferFrame
