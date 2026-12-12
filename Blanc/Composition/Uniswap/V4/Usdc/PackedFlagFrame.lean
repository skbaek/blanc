import Blanc.Composition.Uniswap.V4.Usdc.PackedFlag
import Blanc.Composition.Uniswap.V4.Usdc.V2AddressFrame

/-! # Blacklist and unBlacklist in USDC V2.2

The dispatchers differ in the bit passed to the setter and the event
topic. Both preserve every decoded balance and allowance. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {d : U256} {rest : List U256} {w : World}
    {codes : UsdcCodes} {fork : Fork}

open Blanc.Lift.SolcPush (byte tag addressMask)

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

theorem updateResult (hs : SFunc.RunSpine cert x (update t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = a.toU256 :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    y.start.state.stack = rest ∧ FlagResult F a (Bytes.toU256 [t.flag]) w y.start.state.world := by
  let Q := fun r : Frame.Run.Node => r.start.state.stack = rest ∧ FlagResult F a (Bytes.toU256 [t.flag]) w r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold update at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world pos hs hc
  obtain ⟨hst, kept⟩ := setFlagResult got run ctx asUsdc stack world pos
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

theorem runUpdate (hs : SFunc.RunSpine cert x (update t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = a.toU256 :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    y.start.state.stack = rest ∧ Flag F a w y.start.state.world := by
  obtain ⟨stack, effect, _⟩ := updateResult t hs hc asUsdc hst hw loc
  exact ⟨stack, effect⟩

def Authorized (F : Frame.Run.Node) (w : World) : Prop :=
  F.start.context.caller = wordAddr (sload usdc w 2)

theorem runResult (denied : t.denied.alwaysHalts = true)
    (lookup : cert.prog[t.index]? = some (update t))
    (hs : SFunc.RunSpine cert x (handler t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = a.toU256 :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    Authorized F w ∧ FlagResult F a (Bytes.toU256 [t.flag]) w y.start.state.world := by
  let Q := fun r : Frame.Run.Node => Authorized F w ∧ FlagResult F a (Bytes.toU256 [t.flag]) w r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold handler at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts denied).elim) ?_
  intro nx yes hs hc hst hm hw
  have auth : Authorized F w := by
    rw [asUsdc] at yes
    have same := U256.eqCheck_ne_zero_iff.mp yes
    change F.start.context.caller.toU256 =
        (Blanc.Lift.UniswapV4.PoolManager.mask160 &&& ((w.state.get usdc).storage.get 2)) at same
    rw [WordBits.U256.and_comm, Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256] at same
    unfold Authorized sload
    rw [Blanc.Lift.UniswapV4.PoolManager.wordAddr_eq_toAddress]
    exact Address.toU256_inj same
  unfold allowed at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world pos hs hc
  cases Option.some.inj (got.symm.trans lookup)
  obtain ⟨hst, kept⟩ := updateResult t run ctx asUsdc stack world pos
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
  exact ⟨auth, kept⟩

theorem run (denied : t.denied.alwaysHalts = true)
    (lookup : cert.prog[t.index]? = some (update t))
    (hs : SFunc.RunSpine cert x (handler t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = a.toU256 :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    Flag F a w y.start.state.world :=
  (runResult t denied lookup hs hc asUsdc hst hw loc).2.1

def Effect (F : Frame.Run.Node) (w : World) : Prop :=
  ∃ a, Flag F a F.start.state.world w

def Result (F : Frame.Run.Node) (w : World) : Prop :=
  Authorized F F.start.state.world ∧
    FlagResult F (BoolFrame.account F) (Bytes.toU256 [t.flag]) F.start.state.world w

theorem Result.effect (h : Result t F w) : Effect F w := ⟨_, h.2.1⟩

theorem checkedResult {sel : U256} {mask : List Bool}
    (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = sel)
    (wrapper : cert.prog[v22Routes.search.index sel]? = some (BoolFrame.wrapper t.api 32 (BoolFrame.addressArg t.api)))
    (checked : entriesNoFinish false cert.prog mask = true)
    (marked : mask.getD t.api.index false = true)
    (entry : cert.prog[t.api.index]? = some (handler t))
    (denied : t.denied.alwaysHalts = true)
    (lookup : cert.prog[t.index]? = some (update t))
    (exit : exitWorld? F.exit = some w) : Result t F w := by
  refine BoolFrame.addressDecoded v22Routes t.api (mask := mask) (P := Result t F)
    frame runtime cert_check selector wrapper checked marked ?_ exit
  intro x y g d rest got body ctx stack world loc
  cases Option.some.inj (got.symm.trans entry)
  exact runResult t denied lookup body ctx (beq_iff_eq.mp frame.runsAs) stack world loc

theorem committed {sel : U256} {mask : List Bool}
    (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = sel)
    (wrapper : cert.prog[v22Routes.search.index sel]? = some (BoolFrame.wrapper t.api 32 (BoolFrame.addressArg t.api)))
    (checked : entriesNoFinish false cert.prog mask = true)
    (marked : mask.getD t.api.index false = true)
    (entry : cert.prog[t.api.index]? = some (handler t))
    (denied : t.denied.alwaysHalts = true)
    (lookup : cert.prog[t.index]? = some (update t))
    (exit : exitWorld? F.exit = some w) : Effect F w :=
  Result.effect t (checkedResult t frame runtime selector wrapper checked marked entry denied lookup exit)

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

theorem blacklistResult (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0xf9f92be4)
    (exit : exitWorld? F.exit = some w) : Result add F w := by
  let mask := (List.range cert.prog.length).map fun i => [10, 17, 86, 96, 109].contains i
  refine checkedResult add (mask := mask) frame runtime selector ?_ (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl exit
  rfl

theorem blacklist (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0xf9f92be4)
    (exit : exitWorld? F.exit = some w) : Effect F w :=
  Result.effect add (blacklistResult frame runtime selector exit)

theorem unBlacklistResult (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x1a895266)
    (exit : exitWorld? F.exit = some w) : Result remove F w := by
  let mask := (List.range cert.prog.length).map fun i => [10, 67, 96, 104, 109].contains i
  refine checkedResult remove (mask := mask) frame runtime selector ?_ (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl exit
  rfl

theorem unBlacklist (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x1a895266)
    (exit : exitWorld? F.exit = some w) : Effect F w :=
  Result.effect remove (unBlacklistResult frame runtime selector exit)

end Blacklist
end Blanc.V4.Usdc.Packed
