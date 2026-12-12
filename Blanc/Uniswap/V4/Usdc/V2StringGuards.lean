import Blanc.Uniswap.V4.Usdc.V2StringSuffix

/-! # The version guards before USDC name and symbol writes -/

namespace Blanc.V4.Usdc.Upgrade

open Jaune Blanc.Chain Blanc.Lift
open Blanc.Lift.SolcStringStore Blanc.Lift.SolcStringDecode Blanc.V4.Headline
open Blanc.Lift.SolcPush (tag byte)

variable {F : Frame.Run.Node} {c : Cert} {n : Nat} {f g : SFunc} {mask : List Bool}

abbrev Guarded (F : Frame.Run.Node) (c : Cert) (g : SFunc) (n : Nat) :=
  AtString c (Origin F) (Classified F) g n

def joinTest (toWrite : Label) (write : SFunc) : SFunc :=
  .dest (.next (tag toWrite) (.branch reject write))

def testBoth (toJoin : Label) (join : SFunc) : SFunc :=
  .dest (.next (byte 8) (.next (.plain .sload)
    (.next (.push (1 :: List.replicate 20 0) (by decide))
    (.next (.plain (.swap 0)) (.next (.plain .div) (.next (byte 255) (.next (.plain .and)
    (.next (.plain (.dup 0)) (.next (.plain .iszero) (.next (tag toJoin)
    (.branchTo (.next (.plain .pop) (.next (byte 18) (.next (.plain .sload)
      (.next (byte 255) (.next (.plain .and) (.next (.plain .iszero) join)))))) 5)))))))))))

private theorem joinStores {toWrite : Label} {x : Frame.Run.Node} {e : Option Frame.Run.Node}
    {flag len ptr : U256} {rest : List U256}
    (quiet : entriesNoSStore c.prog mask = true)
    (write : Guarded F c f n)
    (hs : SFunc.RunPrefix c x (joinTest toWrite f) e)
    (hst : x.start.state.stack = flag :: len :: ptr :: rest)
    (enough : n ≤ rest.length) (small : len.toNat ≤ 2 ^ 32) (safe : ptr.toNat ≤ 2 ^ 32 + 36)
    (returned : ∀ mid, e = some mid → SFunc.RunPrefix c mid (.dest (.last .stop)) none) :
    Region F x e := by
  have : SpineStep (fun a b => Region F a b) := inferInstanceAs (SpineStep (LocatedStores (Origin F) (Classified F)))
  have : SpineCut (fun a b => Region F a b) := inferInstanceAs (SpineCut (LocatedStores (Origin F) (Classified F)))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold joinTest at hs
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ _ => StoresToReturn.quiet quiet run rfl) ?_
  intro y _ run _ stack _ _
  exact write _ _ _ _ _ run stack enough small safe returned

private theorem bothStores {toWrite toJoin : Label}
    (quiet : entriesNoSStore c.prog mask = true)
    (found : c.prog[5]? = some (joinTest toWrite f))
    (write : Guarded F c f n) : Guarded F c (testBoth toJoin (joinTest toWrite f)) n := by
  intro x e len ptr rest hs hst enough small safe returned
  change Region F x e
  have : SpineStep (fun a b => Region F a b) := inferInstanceAs (SpineStep (LocatedStores (Origin F) (Classified F)))
  have : SpineCut (fun a b => Region F a b) := inferInstanceAs (SpineCut (LocatedStores (Origin F) (Classified F)))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold testBoth at hs
  step_spine_all
  refine cpsPre_branchTo hs hc hst hm hw ?_ ?_
  · intro _ _ hs hc hst hm hw
    iterate 6 step_spine
    exact joinStores quiet write hs hst enough small safe returned
  · intro y g _ got run _ stack _ _
    cases Option.some.inj (got.symm.trans found)
    exact joinStores quiet write run stack enough small safe returned

variable (asUsdc : RunsAs usdc F.start.context = true)
include asUsdc

open Blanc.Lift.Usdc.ImplV2 in
theorem v2NameBody : Guarded F cert t_35f6_c18 1 := by
  intro x e len ptr rest hs hst enough small safe returned
  change Region F x e
  have : SpineStep (fun a b => Region F a b) := inferInstanceAs (SpineStep (LocatedStores (Origin F) (Classified F)))
  have : SpineCut (fun a b => Region F a b) := inferInstanceAs (SpineCut (LocatedStores (Origin F) (Classified F)))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ _ => StoresToReturn.quiet nameV2.quiet run rfl) ?_
  intro y _ run _ stack _ _
  exact nameV2.assignStores (ret := (0x36, 0x5e)) (dest := (0x54, 0x45)) (field := 4)
    asUsdc (fun h => by cases h) (p := 4) (by decide) rfl run stack enough small safe returned

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21NameBody : Guarded F cert t_3238_c19 1 := by
  refine bothStores (toJoin := (0x32, 0x65)) (toWrite := (0x32, 0x6e)) (f := t_326e_c5)
    nameV21.quiet rfl ?_
  intro x e len ptr rest hs hst enough small safe returned
  exact nameV21.assignStores (ret := (0x32, 0x7a)) (dest := (0x4d, 0xce)) (field := 4)
    asUsdc (fun h => by cases h) (p := 4) (by decide) rfl hs hst enough small safe returned

open Blanc.Lift.Usdc.Impl in
theorem v22NameBody : Guarded F cert t_3744_c25 1 := by
  refine bothStores (toJoin := (0x37, 0x71)) (toWrite := (0x37, 0x7a)) (f := t_377a_c5)
    nameV22.quiet rfl ?_
  intro x e len ptr rest hs hst enough small safe returned
  exact nameV22.assignStores (ret := (0x37, 0x86)) (dest := (0x55, 0x4b)) (field := 4)
    asUsdc (fun h => by cases h) (p := 4) (by decide) rfl hs hst enough small safe returned

open Blanc.Lift.Usdc.Impl in
theorem v22SymbolBody (symbol : BinaryDispatch.word F.start.context.calldata = 0x430239b4) : Guarded F cert t_2538_c55 3 := by
  intro x e len ptr rest hs hst enough small safe returned
  change Region F x e
  have : SpineStep (fun a b => Region F a b) := inferInstanceAs (SpineStep (LocatedStores (Origin F) (Classified F)))
  have : SpineCut (fun a b => Region F a b) := inferInstanceAs (SpineCut (LocatedStores (Origin F) (Classified F)))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ _ => StoresToReturn.quiet symbolV22.quiet run rfl) ?_
  intro y _ run _ stack _ _
  exact symbolV22.assignStores (ret := (0x25, 0x56)) (dest := (0x55, 0x4b)) (field := 5)
    asUsdc (fun _ => symbol) (p := 5) (by decide) rfl run stack enough small safe returned

end Blanc.V4.Usdc.Upgrade
