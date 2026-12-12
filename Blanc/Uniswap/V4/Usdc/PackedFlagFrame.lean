import Blanc.Uniswap.V4.Usdc.PackedFlag
import Blanc.Uniswap.V4.Usdc.V2BoolFrame

/-! # Blacklist and unBlacklist in USDC V2.2

The dispatchers differ in the bit passed to the setter and the event
topic. Both preserve every decoded balance and allowance. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {d : U256} {rest : List U256} {w : World}
    {codes : UsdcCodes} {fork : Fork}

open Blanc.Lift.SolcPush (byte tag addressMask)
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

namespace Blacklist

structure Tags where
  api : BoolFrame.Tags
  denied : SFunc
  allowed : UInt8 × UInt8
  logTag : UInt8 × UInt8
  inner : UInt8 × UInt8
  index : Nat
  flag : UInt8
  topic : Bytes
  fits : topic.length ≤ 32

variable (t : Tags)

def argument : SFunc :=
  .dest (.next (.plain .pop) (.next (.plain .calldataload) (.next addressMask
    (.next (.plain .and) (.next (tag t.api.entry) (.callNext t.api.index (.dest (.last .stop))))))))

def update : SFunc :=
  .dest (.next (tag (0x3d, 0x4d)) (.next (.plain (.dup 1)) (.next (byte t.flag)
    (.next (tag (0x4c, 0xc7)) (.callNext 109 t_3d4d_c86)))))

def logged : SFunc :=
  .dest (.next (byte 64) (.next (.plain .mload) (.next addressMask (.next (.plain (.dup 2))
    (.next (.plain .and) (.next (.plain (.swap 0)) (.next (.push t.topic t.fits)
    (.next (.plain (.swap 0)) (.next (byte 0) (.next (.plain (.swap 0)) (.next (.plain (.log 2))
    (.next (.plain .pop) .ret))))))))))))

def allowed : SFunc :=
  .dest (.next (tag t.logTag) (.next (.plain (.dup 1)) (.next (tag t.inner)
    (.callNext t.index (logged t)))))

def handler : SFunc :=
  .dest (.next (byte 2) (.next (.plain .sload) (.next addressMask (.next (.plain .and)
    (.next (.plain .caller) (.next (.plain .eq) (.next (tag t.allowed)
    (.branch t.denied (allowed t)))))))))

variable {a : Address}

theorem runUpdate (hs : SFunc.RunSpine cert x (update t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = a.toU256 :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    y.start.state.stack = rest ∧ Flag F a w y.start.state.world := by
  let Q := fun r : Frame.Run.Node => r.start.state.stack = rest ∧ Flag F a w r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold update at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world pos hs hc
  obtain ⟨hst, kept⟩ := setFlag got run ctx asUsdc stack world pos
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  have hw : resumed.start.state.world = resumed.start.state.world := rfl
  unfold t_3d4d_c86 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world _ last same
  cases Option.some.inj (ended.symm.trans same)
  unfold Q
  rw [world]
  exact ⟨out, kept⟩

theorem run (denied : t.denied.alwaysHalts = true)
    (lookup : cert.prog[t.index]? = some (update t))
    (hs : SFunc.RunSpine cert x (handler t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = a.toU256 :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    Flag F a w y.start.state.world := by
  let Q := fun r : Frame.Run.Node => Flag F a w r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold handler at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts denied).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold allowed at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world pos hs hc
  cases Option.some.inj (got.symm.trans lookup)
  obtain ⟨hst, kept⟩ := runUpdate t run ctx asUsdc stack world pos
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  have hw : resumed.start.state.world = resumed.start.state.world := rfl
  unfold logged at hs
  step_spine_all
  refine LocatedReturn.logTopics (topics := [_, _]) hs hc hst rfl hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world _ last same
  cases Option.some.inj (ended.symm.trans same)
  unfold Q
  rw [world]
  exact kept

def Effect (F : Frame.Run.Node) (w : World) : Prop :=
  ∃ a, Flag F a F.start.state.world w

theorem committed {sel : U256} {mask : List Bool}
    (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = sel)
    (wrapper : cert.prog[v22Routes.search.index sel]? = some (BoolFrame.wrapper t.api 32 (argument t)))
    (checked : entriesNoFinish false cert.prog mask = true)
    (marked : mask.getD t.api.index false = true)
    (entry : cert.prog[t.api.index]? = some (handler t))
    (denied : t.denied.alwaysHalts = true)
    (lookup : cert.prog[t.index]? = some (update t))
    (exit : exitWorld? F.exit = some w) : Effect F w := by
  refine BoolFrame.decode v22Routes t.api frame runtime cert_check selector wrapper exit ?_
  intro x len d hs hc hst hm hw
  unfold argument at hs
  repeat step_spine_input
  change _ = _ :: (mask160 &&& Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)) :: _ :: [sel] at hst
  rw [WordBits.U256.and_comm mask160, mask160_and_toAddress_toU256] at hst
  refine LocatedFinish.call checked marked hs hc hst hw ?_
  intro g inner y got body ctx stack world loc cont _ pos
  cases Option.some.inj (got.symm.trans entry)
  have kept := run t denied lookup body ctx (beq_iff_eq.mp frame.runsAs) stack world loc
  exact (V1Walk.stopAfter (F := F) (Q := Effect F) cont ⟨_, kept⟩ pos).1

def add : Tags :=
  ⟨⟨(0x04, 0x89), (0x11, 0xd7), (0x3d, 0x50), 17⟩,
    t_3d70_c17, (0x3d, 0xc0), (0x3d, 0xc9), (0x42, 0x24), 86, 1,
    [0xff, 0xa4, 0xe6, 0x18, 0x17, 0x77, 0x69, 0x25, 0x65, 0xcf, 0x28, 0x52, 0x8f, 0xc8, 0x8f, 0xd1,
     0x51, 0x6e, 0xa8, 0x6b, 0x56, 0xda, 0x07, 0x52, 0x35, 0xfa, 0x57, 0x5a, 0xf6, 0xa4, 0xb8, 0x55], by decide⟩

def remove : Tags :=
  ⟨⟨(0x04, 0x89), (0x04, 0x6c), (0x13, 0x7a), 67⟩,
    t_139a_c67, (0x13, 0xea), (0x13, 0xf3), (0x3f, 0x5f), 104, 0,
    [0x11, 0x7e, 0x32, 0x10, 0xbb, 0x9a, 0xa7, 0xd9, 0xba, 0xff, 0x17, 0x20, 0x26, 0x82, 0x02, 0x55,
     0xc6, 0xf6, 0xc3, 0x0b, 0xa8, 0x99, 0x9d, 0x1c, 0x2f, 0xd8, 0x8e, 0x28, 0x48, 0x13, 0x7c, 0x4e], by decide⟩

theorem blacklist (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0xf9f92be4)
    (exit : exitWorld? F.exit = some w) : Effect F w := by
  let mask := (List.range cert.prog.length).map fun i => [10, 17, 86, 96, 109].contains i
  refine committed add (mask := mask) frame runtime selector ?_ (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl exit
  rfl

theorem unBlacklist (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x1a895266)
    (exit : exitWorld? F.exit = some w) : Effect F w := by
  let mask := (List.range cert.prog.length).map fun i => [10, 67, 96, 104, 109].contains i
  refine committed remove (mask := mask) frame runtime selector ?_ (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl exit
  rfl

end Blacklist
end Blanc.V4.Usdc.Packed
