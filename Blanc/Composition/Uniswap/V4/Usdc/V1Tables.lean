import Blanc.Lift.PrefixShuffle
import Blanc.Composition.Uniswap.V4.Usdc.V1Admin
import Blanc.Composition.Uniswap.V4.Usdc.V1WriteFrame

/-! # V1 minters and the blacklist

The blacklist uses base 3. Configuring or removing a minter writes a flag under
base 12 and a quota under base 13. The two stores have separate hash observations,
so the proof also applies to a prefix that stops between them.
-/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

namespace V1Tables

private def table (F x : Frame.Run.Node) : Prop := UsdcStoreKind F x ∧ V1AdminKey F x

private abbrev Tables (F : Frame.Run.Node) :=
  LocatedStores (⟨some F⟩ : SpineOrigin) (table F)

variable {F x : Frame.Run.Node} {e : Option Frame.Run.Node} {f : SFunc}

/-- The two words in scratch memory are precisely the mapping input. -/
private theorem tableHash {ctx : CallContext} {mem : Memory} {w : World}
    {key slot : U256} {rest : List U256}
    (recipient : F.start.context.recipient = usdc)
    (hs : SFunc.RunPrefix cert x (.next (.plain .keccak256) f) e)
    (hc : x.start.context = ctx) (hst : x.start.state.stack = 0 :: 64 :: rest)
    (hm : x.start.state.memory.ByteEq ((mem.write 0 key.toBytes).write 32 slot.toBytes))
    (hw : x.start.state.world = w)
    (base : slot.toNat < usdcPlainSlots) (outside : slot.toNat ≠ 9)
    (k : ∀ y digest, SFunc.RunPrefix cert y f e → y.start.context = ctx →
      y.start.state.stack = digest :: rest →
      y.start.state.memory.ByteEq ((mem.write 0 key.toBytes).write 32 slot.toBytes) →
      y.start.state.world = w → (∀ z, SStoreKey z = digest → table F z) →
      Tables F y e) : Tables F x e := by
  intro loc
  have member := (loc F rfl).subset (spine_self_mem x)
  have here : ctx.recipient = usdc := by rw [← hc, spine_context F.run x member, recipient]
  let pre := mapPre key.toBytes slot.toNat
  have input : (((mem.write 0 key.toBytes).write 32 slot.toBytes).read 0 64).1 = pre := by
    rw [readMapping]
    unfold pre mapPre wordOf
    rw [toU256_toNat]
  have seen := hashPairSeen hs hc here hst hm input loc
  refine cpsPre_keccak256 (R := Tables F) hs hc hst hm hw ?_ loc
  intro y run ctxEq stack bytes world
  change _ = keccakBytes (((mem.write 0 key.toBytes).write 32 slot.toBytes).read 0 64).1 :: rest at stack
  rw [input] at stack
  refine k y _ run ctxEq stack bytes world ?_
  intro z stored
  have eq : (SStoreKey z).toNat = hashSlot pre 0 := by rw [stored, hashSlot_zero]; rfl
  have size : pre.length = 64 := by
    rw [show pre = key.toBytes ++ slot.toNat.toU256.toBytes from rfl, List.length_append,
      U256.length_toBytes, U256.length_toBytes]
  exact ⟨.mapping pre size seen eq, .mapping key slot.toNat base outside seen eq⟩

private theorem tableStore (hs : SFunc.RunPrefix cert x (.next (.plain .sstore) f) e)
    (valid : table F x)
    (tail : ∀ y, SFunc.RunPrefix cert y f e → Tables F y e) : Tables F x e := by
  intro loc
  cases hs with
  | cut _ last => exact StoresToReturn.last last (fun _ => valid)
  | next _ _ next _ sub =>
    exact StoresToReturn.next next (fun _ => valid) (tail _ sub (loc.next next))

private theorem tableBody (recipient : F.start.context.recipient = usdc)
    (hs : SFunc.RunPrefix cert x f e)
    (which : f = t_0fb9_c12 ∨ f = t_2d1e_c40 ∨ f = t_15b4_c14 ∨ f = t_205b_c21) :
    Tables F x e := by
  have hc : x.start.context = x.start.context := rfl
  have hst : x.start.state.stack = x.start.state.stack := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  cases e <;> rcases which with rfl | rfl | rfl | rfl
  all_goals
    iterate 4 step_spine
    refine cpsPre_dupInput hs hc hst hm hw ?_
    intro nx value hs hc hst hm hw
    iterate 14 step_spine
    refine tableHash recipient hs hc hst hm hw (by decide) (by decide) ?_
    intro nx digest hs hc hst hm hw valid
    step_spine_all
    refine cpsPre_exp hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    step_spine_all
    refine tableStore hs (valid _ (by rw [SStoreKey, hst, List.headD_cons])) ?_
    intro after suffix loc
  all_goals try exact StoresToReturn.quiet noEntries_checked suffix rfl
  all_goals
    refine StoresToReturn.suffixAt loc noEntries_checked 2 suffix rfl ?_
    intro z place hs
    have hc : z.start.context = z.start.context := rfl
    have hst : z.start.state.stack = z.start.state.stack := rfl
    have hm : z.start.state.memory.ByteEq z.start.state.memory := fun _ => rfl
    have hw : z.start.state.world = z.start.state.world := rfl
    revert place
    change Tables F z _
    iterate 2 step_spine
    refine cpsPre_dupInput hs hc hst hm hw ?_
    intro nx value hs hc hst hm hw
    iterate 14 step_spine
    refine tableHash recipient hs hc hst hm hw (by decide) (by decide) ?_
    intro nx digest hs hc hst hm hw valid
    refine cpsPre_dupInput hs hc hst hm hw ?_
    intro nx v hs hc hst hm hw
    step_spine_all
    refine tableStore hs (valid _ (by rw [SStoreKey, hst, List.headD_cons])) ?_
    exact fun _ sub _ => StoresToReturn.quiet noEntries_checked sub rfl

private theorem tableDispatch {codes : UsdcCodes} {fork : Fork}
    {sel : U256} {idx sub : Nat} (toCall toWrites : Nat) {g tail target : SFunc}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selector : v1SelectorWord F.start.context.calldata = sel)
    (lookup : (Blanc.Lift.UniswapV4.PoolManager.findSelector sel 31 v1FirstComparison).map Subtype.val = some idx)
    (wrapper : cert.prog[idx]? = some f)
    (entry : cert.prog[sub]? = some g)
    (route : f.storeSuffix noEntries toCall = some (.callNext sub tail))
    (free : tail.noSStore noEntries = true)
    (reach : g.storeSuffix noEntries toWrites = some target)
    (which : target = t_0fb9_c12 ∨ target = t_2d1e_c40 ∨ target = t_15b4_c14 ∨ target = t_205b_c21) :
    SpineSStoreP F (table F) := by
  suffices walk : Tables F F none from (walk (initialAt F)).done
  refine v1DispatchTo (R := Tables F) frame runtime selector lookup wrapper
    (fun _ h _ => StoresToReturn.halt h) ?_
  intro x hs _ _ _ loc
  refine StoresToReturn.suffixAt loc noEntries_checked toCall hs route ?_
  intro y p call
  refine StoresToReturn.callNextAt p entry call ?_ (fun _ _ run => StoresToReturn.quiet noEntries_checked run free)
  intro z e q subrun
  refine StoresToReturn.suffixAt q noEntries_checked toWrites subrun reach ?_
  exact fun _ atStore run => tableBody (beq_iff_eq.mp frame.runsAs) run which atStore

/-- All four V1 blacklist and minter selectors write only classified administrative keys. -/
theorem stores {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (which : v1SelectorWord F.start.context.calldata ∈
      [0x1a895266, 0x3092afd5, 0x4e44d956, 0xf9f92be4]) :
    SpineSStoreP F (UsdcStoreKind F) ∧ V1AdminWrites F := by
  suffices walk : SpineSStoreP F (table F) from
    ⟨fun x mem st => (walk x mem st).1, fun x mem st => (walk x mem st).2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with sel | sel | sel | sel
  · exact tableDispatch (idx := 56) (sub := 12) (f := t_02b0_c56) (g := t_0f5d_c12)
      (target := t_0fb9_c12) 32 22 frame runtime sel (by decide +kernel) rfl rfl rfl rfl rfl
      (.inl rfl)
  · exact tableDispatch (idx := 58) (sub := 14) (f := t_0378_c58) (g := t_1556_c14)
      (target := t_15b4_c14) 32 23 frame runtime sel (by decide +kernel) rfl rfl rfl rfl rfl
      (.inr (.inr (.inl rfl)))
  · exact tableDispatch (idx := 65) (sub := 21) (f := t_0686_c65) (g := t_1fe1_c21)
      (target := t_205b_c21) 41 40 frame runtime sel (by decide +kernel) rfl rfl rfl rfl rfl
      (.inr (.inr (.inr rfl)))
  · exact tableDispatch (idx := 82) (sub := 40) (f := t_0c47_c82) (g := t_2cc2_c40)
      (target := t_2d1e_c40) 32 22 frame runtime sel (by decide +kernel) rfl rfl rfl rfl rfl
      (.inr (.inl rfl))

end V1Tables

end Blanc.V4.Usdc
