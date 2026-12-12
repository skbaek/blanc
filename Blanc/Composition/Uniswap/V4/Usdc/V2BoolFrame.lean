import Blanc.Lift.SolcPush
import Blanc.Composition.Uniswap.V4.Usdc.V1WriteFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2Dispatch

/-! # USDC V2-family ABI wrappers returning a boolean

Transfer and mint share the same decoder. The successful caller resumes
only after an internal return. Reverting and cut prefixes have no finishing
node that can discharge the committed-frame hypothesis. -/

namespace Blanc.V4.Usdc.BoolFrame

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.SolcPush Blanc.V4.Headline
open Blanc.Lift.Usdc.ImplV2 (t_0407_c116 t_09db_c116)
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

structure Tags where
  ret : UInt8 × UInt8
  input : UInt8 × UInt8
  entry : UInt8 × UInt8
  index : Nat

def twoArgs (t : Tags) : SFunc :=
  .dest (.next (.plain .pop) (.next addressMask (.next (.plain (.dup 1))
    (.next (.plain .calldataload) (.next (.plain .and) (.next (.plain (.swap 0))
    (.next (byte 32) (.next (.plain .add) (.next (.plain .calldataload)
    (.next (tag t.entry) (.callNext t.index t_0407_c116)))))))))))

def wrapper (t : Tags) (size : UInt8) (tail : SFunc) : SFunc :=
  .dest (.next (tag t.ret) (.next (byte 4) (.next (.plain (.dup 0))
    (.next (.plain .calldatasize) (.next (.plain .sub) (.next (byte size)
    (.next (.plain (.dup 1)) (.next (.plain .lt) (.next (.plain .iszero)
    (.next (tag t.input) (.branch t_09db_c116 tail)))))))))))

variable {F x : Frame.Run.Node} {Q : World → Prop} {c : Cert} {v : UsdcVersion}
  {codes : UsdcCodes} {fork : Fork} {code : ByteArray} {w : World} {sel : U256}

theorem finish {result : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c x t_0407_c116 none)
    (hst : x.start.state.stack = result :: rest)
    (effect : Q x.start.state.world) : LocatedFinish F Q x none := by
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_0407_c116 at hs
  step_spine_all
  intro _
  exact FinishAhead.returnWorld hs
    (fun _ _ run => (Blanc.Lift.UniswapV4.PoolManager.HaltOp.run_return_finished hst run).2)
    (hw.symm ▸ effect)

def TwoEffect (c : Cert) (i : Nat) (F : Frame.Run.Node) (Q : World → Prop) : Prop :=
  ∀ {x y : Frame.Run.Node} {f : SFunc} {a : Address} {amount d : U256} {rest : List U256},
    c.prog[i]? = some f → SFunc.RunSpine c x f (some y) →
    x.start.context = F.start.context →
    x.start.state.stack = amount :: a.toU256 :: d :: rest →
    x.start.state.world = F.start.state.world → (⟨some F⟩ : SpineOrigin).At x →
    (∃ result, y.start.state.stack = result :: rest) ∧ Q y.start.state.world

theorem decode (routes : Routes v c) (t : Tags) {size : UInt8} {tail : SFunc}
    (frame : UsdcFrame codes v fork F) (runtime : codes.code v = code)
    (certified : Cert.check code c = true) (selector : word F.start.context.calldata = sel)
    (lookup : c.prog[routes.search.index sel]? = some (wrapper t size tail))
    (exit : exitWorld? F.exit = some w)
    (k : ∀ (x : Frame.Run.Node) (len d : U256), SFunc.RunPrefix c x tail none →
      x.start.context = F.start.context → x.start.state.stack = len :: 4 :: d :: [sel] →
      x.start.state.memory.ByteEq initial → x.start.state.world = F.start.state.world →
      LocatedFinish F Q x none) : Q w := by
  suffices route : LocatedFinish F Q F none from
    FinishAhead.committed (route (V1Walk.initialAt F)) frame.committed exit
  refine routes.enter frame.toUsdcRuns runtime certified selector lookup
    (fun _ hs => LocatedFinish.revert hs) ?_
  intro x hs hc hst hm hw
  unfold wrapper at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_09db_c116 at hs
    step_spine_all
    exact LocatedFinish.revert hs
  intro nx _ hs hc hst hm hw
  exact k nx _ _ hs hc hst hm hw

/-- The low address bits and second word actually passed to the handler. -/
def account (F : Frame.Run.Node) : Address :=
  (Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)).toAddress

def quantity (F : Frame.Run.Node) : U256 :=
  Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0)

def Decoded (c : Cert) (i : Nat) (F : Frame.Run.Node) (Q : World → Prop) : Prop :=
  ∀ {x y : Frame.Run.Node} {f : SFunc} {d : U256} {rest : List U256},
    c.prog[i]? = some f → SFunc.RunSpine c x f (some y) →
    x.start.context = F.start.context →
    x.start.state.stack = quantity F :: (account F).toU256 :: d :: rest →
    x.start.state.world = F.start.state.world → (⟨some F⟩ : SpineOrigin).At x →
    (∃ result, y.start.state.stack = result :: rest) ∧ Q y.start.state.world

theorem twoDecoded (routes : Routes v c) (t : Tags) {mask : List Bool}
    (frame : UsdcFrame codes v fork F) (runtime : codes.code v = code)
    (certified : Cert.check code c = true) (selector : word F.start.context.calldata = sel)
    (lookup : c.prog[routes.search.index sel]? = some (wrapper t 64 (twoArgs t)))
    (checked : entriesNoFinish false c.prog mask = true) (marked : mask.getD t.index false = true)
    (body : Decoded c t.index F Q) (exit : exitWorld? F.exit = some w) : Q w := by
  refine decode routes t frame runtime certified selector lookup exit ?_
  intro x len d hs hc hst hm hw
  unfold twoArgs at hs
  repeat step_spine_input
  change _ = _ :: _ :: (Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0) &&& mask160) ::
    _ :: [sel] at hst
  rw [mask160_and_toAddress_toU256] at hst
  refine LocatedFinish.call checked marked hs hc hst hw ?_
  intro g inner y got run ctx stack world loc cont _
  obtain ⟨⟨_, stack⟩, effect⟩ := body got run ctx stack world loc
  exact finish cont stack effect

theorem two (routes : Routes v c) (t : Tags) {mask : List Bool}
    (frame : UsdcFrame codes v fork F) (runtime : codes.code v = code)
    (certified : Cert.check code c = true) (selector : word F.start.context.calldata = sel)
    (lookup : c.prog[routes.search.index sel]? = some (wrapper t 64 (twoArgs t)))
    (checked : entriesNoFinish false c.prog mask = true) (marked : mask.getD t.index false = true)
    (body : TwoEffect c t.index F Q) (exit : exitWorld? F.exit = some w) : Q w := by
  refine twoDecoded routes t frame runtime certified selector lookup checked marked ?_ exit
  intro x y f d rest got run ctx stack world loc
  exact body got run ctx stack world loc

def threeArgs (t : Tags) : SFunc :=
  .dest (.next (.plain .pop) (.next addressMask (.next (.plain (.dup 1))
    (.next (.plain .calldataload) (.next (.plain (.dup 1)) (.next (.plain .and)
    (.next (.plain (.swap 1)) (.next (byte 32) (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain .calldataload) (.next (.plain (.swap 0)) (.next (.plain (.swap 1))
    (.next (.plain .and) (.next (.plain (.swap 0)) (.next (byte 64) (.next (.plain .add)
    (.next (.plain .calldataload) (.next (tag t.entry) (.callNext t.index t_0407_c116))))))))))))))))))))

def ThreeEffect (c : Cert) (i : Nat) (F : Frame.Run.Node) (Q : World → Prop) : Prop :=
  ∀ {x y : Frame.Run.Node} {f : SFunc} {a b : Address} {amount d : U256} {rest : List U256},
    c.prog[i]? = some f → SFunc.RunSpine c x f (some y) →
    x.start.context = F.start.context →
    x.start.state.stack = amount :: b.toU256 :: a.toU256 :: d :: rest →
    x.start.state.world = F.start.state.world → (⟨some F⟩ : SpineOrigin).At x →
    (∃ result, y.start.state.stack = result :: rest) ∧ Q y.start.state.world

theorem three (routes : Routes v c) (t : Tags) {mask : List Bool}
    (frame : UsdcFrame codes v fork F) (runtime : codes.code v = code)
    (certified : Cert.check code c = true) (selector : word F.start.context.calldata = sel)
    (lookup : c.prog[routes.search.index sel]? = some (wrapper t 96 (threeArgs t)))
    (checked : entriesNoFinish false c.prog mask = true) (marked : mask.getD t.index false = true)
    (body : ThreeEffect c t.index F Q) (exit : exitWorld? F.exit = some w) : Q w := by
  refine decode routes t frame runtime certified selector lookup exit ?_
  intro x len d hs hc hst hm hw
  unfold threeArgs at hs
  repeat step_spine_input
  let cd := F.start.context.calldata
  change _ = _ :: _ :: (mask160 &&& Bytes.toU256 (cd.sliceD 36 32 0)) ::
    (mask160 &&& Bytes.toU256 (cd.sliceD 4 32 0)) :: d :: [sel] at hst
  have masked (a : U256) : mask160 &&& a = a.toAddress.toU256 :=
    (WordBits.U256.and_comm mask160 a).trans (mask160_and_toAddress_toU256 a)
  rw [masked, masked] at hst
  refine LocatedFinish.call checked marked hs hc hst hw ?_
  intro g inner y got run ctx stack world loc cont _
  obtain ⟨⟨_, stack⟩, effect⟩ := body got run ctx stack world loc
  exact finish cont stack effect

end Blanc.V4.Usdc.BoolFrame
