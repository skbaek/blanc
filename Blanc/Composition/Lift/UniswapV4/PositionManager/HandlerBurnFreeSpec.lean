import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerEntryBurn
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurnFree

/-! # The burn handler as a plug-in, with the clears' paths

Row B2f of goal `blanc-uniswap-line-v1`, brief `v4-mac-burnwalk-20261212`. `burnSpecFree` is
`HandlerEntryBurn.burnSpec` with its front walk replaced by `HandlerBurn.burnFrontFree`: the burn's
record clear gets `RecordClearFacts` (the check's node, no store since it, the next boundary on a
finishing path), and its owner clear gets `OwnerClearFacts` (the record clear before it, with only
balance stores and no call between).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerBurnFreeSpec

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall HandlerBurnNotify
open HandlerEntry
open HandlerMint (StoreFree)

/-- **The facts at the burn's record clear `x` for `tok`**: after the check's node `g`, with no
store and only static calls between, and on a finishing path the next boundary (`0x425f`); the hook data's length bound. -/
def RecordClearFacts (F : Frame.Run.Node) (R : World → U256 → U256 → Prop) (tok : U256)
    (x : Frame.Run.Node) : Prop :=
  ∃ g x4, GuardAt F g tok ∧ (loadedOwner F.start.context g.start.state.world tok).toU256 ≠ 0 ∧
    Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ StaticPrefix g x ∧
    ReachesBoundary F (BurnBoundary F g tok x4 R) x ∧ StoreFree g x ∧ RecordClearNode F tok x ∧
    x4.toNat < 2 ^ 64

/-- **The facts at the burn's owner clear `x` for `tok`**: its key, and a record clear for `tok`
before it with only balance stores and no call between. -/
def OwnerClearFacts (F : Frame.Run.Node) (R : World → U256 → U256 → Prop) (tok : U256)
    (x : Frame.Run.Node) : Prop :=
  tok.toBytes ++ (2 : U256).toBytes ∈ hashed F ∧ SStoreKey x = keccakTwoWords tok 2 ∧
    ∃ x₁, RecordClearFacts F R tok x₁ ∧ BalPath F x₁ x

/-- A store node spawns nothing. -/
theorem nodeSpawn_of_store {x : Frame.Run.Node} (st : IsSStoreNode x) : nodeSpawn x = none :=
  nodeSpawn_eq_none st.1 fun m e => by cases e

/-- A static stretch from `x` extends back over a path from `x₁` whose first node spawns nothing. -/
theorem staticPrefix_of_path {F x₁ x y : Frame.Run.Node} (sx : StaticPrefix x y) (p : BalPath F x₁ x)
    (st : nodeSpawn x₁ = none) : StaticPrefix x₁ y := by
  obtain ⟨q, eqq, hq⟩ := sx
  obtain ⟨pre, eqp, hp⟩ := p
  refine ⟨x₁ :: pre ++ q, ?_, fun n hn s sp => ?_⟩
  · rw [← eqp, ← eqq]
    simp only [List.cons_append, List.append_assoc]
  · rcases List.mem_append.mp hn with m | m
    · rcases List.mem_cons.mp m with rfl | m
      · rw [st] at sp; cases sp
      · rw [(hp n m).1] at sp; cases sp
    · exact hq n m s sp

/-- A static stretch from `g` to `x` is static up to a node `x₁` between. -/
theorem staticPrefix_mid {F g x₁ x : Frame.Run.Node} (h : StaticPrefix g x) (sf : StoreFree g x₁)
    (p : BalPath F x₁ x) : StaticPrefix g x₁ := by
  obtain ⟨q, eqq, hq⟩ := h
  obtain ⟨a, eqa, -⟩ := sf
  obtain ⟨pre, eqp, -⟩ := p
  refine ⟨a, eqa, fun n hn s sp => hq n ?_ s sp⟩
  have : q ++ Frame.Run.spine x.run = (a ++ x₁ :: pre) ++ Frame.Run.spine x.run := by
    rw [eqq, ← eqa, ← eqp]
    simp only [List.cons_append, List.append_assoc]
  rw [List.append_cancel_right this]
  exact List.mem_append_left _ hn

/-- The record clear's boundary is reached from a node after it on a path. -/
theorem reaches_of_path {F x₁ x : Frame.Run.Node} {Q : Frame.Run.Node → Prop}
    (h : ReachesBoundary F Q x) (p : BalPath F x₁ x) (st : nodeSpawn x₁ = none) :
    ReachesBoundary F Q x₁ := fun fin => by
  obtain ⟨y, sy, q⟩ := h fin
  exact ⟨y, staticPrefix_of_path sy p st, q⟩

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **Burn's handler spec with the clears' paths**: `HandlerEntryBurn.burnSpec`, with the record
clear meeting `S` from `RecordClearFacts`, the owner clear from `OwnerClearFacts`, and `_burn`'s
other stores as `SideStore`s. -/
theorem burnSpecFree {R : World → U256 → U256 → Prop} (read : BurnRead F S C R)
    (rules : F.start.context.block.rules.stateGas = none)
    (hRec : ∀ tok x, RecordClearFacts F R tok x → BurnStoreOf F tok x → S x)
    (hS : ∀ tok x, BurnStoreOf F tok x → SideStore F tok x → S x)
    (hOwn : ∀ tok x, OwnerClearFacts F R tok x → BurnStoreOf F tok x → S x)
    (hSub : ∀ x, BurnSubStore F x → S x)
    (safe : SendsSafe C)
    (hLiq : ∀ (x0 : U256) g x s, GuardAt F g x0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      C x s) :
    HandlerSpec F S C t_41c1_c272 5 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4], _, pre, hst =>
    refine burnFrontFree (x0 := x0) (x4 := x4) read rules ?_ (fun x st _ side => hS x0 x st side) ?_
      safe hs hc hst hm rfl ?_ fmp
    · intro g x guard nz loc sp reach sf rc
      exact hRec x0 x ⟨g, x4, guard, nz, loc, sp, reach, sf, rc, pre⟩
        (Or.inr ⟨g, guard, loc, sp, Or.inl ⟨rc.2.1, rc.2.2.1, rc.2.2.2⟩⟩)
    · intro g x₁ x guard nz loc sp reach store seen key sf rc path
      have st₁ := nodeSpawn_of_store rc.1
      exact hOwn x0 x ⟨seen, key, x₁, ⟨g, x4, guard, nz, loc, staticPrefix_mid sp sf path,
        reaches_of_path reach path st₁, sf, rc, pre⟩, path⟩ store
    · intro g mid p1 tl o info liq tu M' guard _ pos _ hs hc hst hm f clearedM
      obtain ⟨W', hw⟩ : ∃ W', mid.start.state.world = W' := ⟨_, rfl⟩
      rw [hw] at clearedM
      refine burnLiquidity rules (fun x s loc pre sp sel word _ => hLiq x0 g x s guard loc pre sp sel word)
        pos pre f hs hc hst hm hw ?_
      intro nx a0 a1 a2 a3 a4 a5 a6 b M'' hs hc hst hm f' bridged
      exact burnNotify rules (fun x h => hSub x (BurnSubStore.of h)) hNotify guard f' ⟨W', clearedM, bridged⟩
        hs hc hst hm k

end Blanc.Lift.UniswapV4.PositionManager.HandlerBurnFreeSpec
