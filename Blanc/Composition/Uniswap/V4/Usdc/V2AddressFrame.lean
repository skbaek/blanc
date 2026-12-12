import Blanc.Composition.Uniswap.V4.Usdc.V2BoolFrame

/-! # USDC one-address ABI wrapper ending in STOP

Both the blacklist operations and the V2.1 migration mask a single
address, invoke the selected handler and stop without return data. -/

namespace Blanc.V4.Usdc.BoolFrame

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.SolcPush (tag addressMask)
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

variable {F : Frame.Run.Node} {codes : UsdcCodes} {v : UsdcVersion} {c : Cert}
    {code : ByteArray} {fork : Fork} {w : World}

def addressArg (t : Tags) : SFunc :=
  .dest (.next (.plain .pop) (.next (.plain .calldataload) (.next addressMask
    (.next (.plain .and) (.next (tag t.entry) (.callNext t.index (.dest (.last .stop))))))))

theorem addressDecoded (routes : Routes v c) (t : Tags) {sel : U256}
    {mask : List Bool} {P : World → Prop}
    (frame : UsdcFrame codes v fork F) (runtime : codes.code v = code)
    (certified : Cert.check code c = true)
    (selector : word F.start.context.calldata = sel)
    (lookup : c.prog[routes.search.index sel]? = some (wrapper t 32 (addressArg t)))
    (checked : entriesNoFinish false c.prog mask = true)
    (marked : mask.getD t.index false = true)
    (body : ∀ {x y : Frame.Run.Node} {g : SFunc} {d : U256} {rest : List U256},
      c.prog[t.index]? = some g → SFunc.RunSpine c x g (some y) →
      x.start.context = F.start.context → x.start.state.stack = (account F).toU256 :: d :: rest →
      x.start.state.world = F.start.state.world → (⟨some F⟩ : SpineOrigin).At x →
      P y.start.state.world)
    (exit : exitWorld? F.exit = some w) : P w := by
  refine decode routes t frame runtime certified selector lookup exit ?_
  intro x len d hs hc hst hm hw
  unfold addressArg at hs
  repeat step_spine_input
  change _ = _ :: (mask160 &&& Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)) :: _ :: [sel] at hst
  rw [WordBits.U256.and_comm mask160, mask160_and_toAddress_toU256] at hst
  refine LocatedFinish.call checked marked hs hc hst hw ?_
  intro g inner y got run ctx stack world loc cont _ pos
  exact (V1Walk.stopAfter (F := F) (Q := P) cont (body got run ctx stack world loc) pos).1

theorem addressOnly (routes : Routes v c) (t : Tags) {sel : U256}
    {mask : List Bool} {P : World → Prop}
    (frame : UsdcFrame codes v fork F) (runtime : codes.code v = code)
    (certified : Cert.check code c = true)
    (selector : word F.start.context.calldata = sel)
    (lookup : c.prog[routes.search.index sel]? = some (wrapper t 32 (addressArg t)))
    (checked : entriesNoFinish false c.prog mask = true)
    (marked : mask.getD t.index false = true)
    (body : ∀ {x y : Frame.Run.Node} {g : SFunc} {a : Address} {d : U256} {rest : List U256},
      c.prog[t.index]? = some g → SFunc.RunSpine c x g (some y) →
      x.start.context = F.start.context → x.start.state.stack = a.toU256 :: d :: rest →
      x.start.state.world = F.start.state.world → (⟨some F⟩ : SpineOrigin).At x →
      P y.start.state.world)
    (exit : exitWorld? F.exit = some w) : P w := by
  refine addressDecoded routes t frame runtime certified selector lookup checked marked ?_ exit
  intro x y g d rest got run ctx stack world loc
  exact body got run ctx stack world loc

end Blanc.V4.Usdc.BoolFrame
