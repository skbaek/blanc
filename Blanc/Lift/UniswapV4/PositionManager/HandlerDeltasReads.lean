import Blanc.Lift.UniswapV4.PositionManager.HandlerMemKeep
import Blanc.Lift.UniswapV4.PositionManager.HandlerFmp

/-! # The two manager reads of `increaseLiquidityFromDeltas` keep the free-memory pointer

Row B2f of goal `blanc-uniswap-line-v1`, family (C). Before it computes its liquidity,
`increaseLiquidityFromDeltas` reads the pool's `slot0` (`0x5264`, entry 297: the pool id's hash
through `0x4bbf`, then a `STATICCALL` of the manager's `extsload`) and each currency's delta
(`0x4ddd`, entry 299, through `0x4e49`: a `STATICCALL` of `exttload`). `slot0S` and `deltaS` walk
them from the check's node, as `HandlerFmp.liquidityS` walks the liquidity read: they store nothing,
their one message is a static call, and they keep `FmpOk`.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerDeltasReads

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **The `slot0` read at `0x5264`, from the check's node**: it keeps `FmpOk`; its one message is a
static call. -/
theorem slot0S {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {a1 a2 ret : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_5264_c297 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a1 :: a2 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v0 v1 v2 v3 : U256) (M' : Memory), ek = some mid →
      mid.start.context = F.start.context → mid.start.state.stack = v0 :: v1 :: v2 :: v3 :: rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  obtain ⟨lo, hi⟩ := fmp
  generalize hx : M.wordAt 0x40 = x at lo hi
  dsimp only [t_5264_c297] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[228]? = some t_4bbf_c228 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_4bbf_c228] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  clear * - rules hC k hs hc hst hm hw lo hi hx cont
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hx] at hst hm
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine allocS hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound _
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek'
  dsimp only [t_2563_c228] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  obtain ⟨M2, hm, e2⟩ : ∃ M2, mid.start.state.memory.ByteEq M2 ∧ M2.wordAt 0x40 = n :=
    ⟨_, hm, by fmp_simp⟩
  have lo2 : 0x80 ≤ n.toNat := by omega
  clear * - rules hC k hs hc hst hm hw lo2 bound e2
  show SAhead F g S C mid ek
  dsimp only [t_527b_c297] at hs
  step_spine_all
  simp only [List.set] at hst
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, e2] at hst hm
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  refine SAhead.staticcallC rules hC hs hc hst hm ?_
  intro nx flag bytes hs hc hst _ hm
  have hw : nx.start.state.world = nx.start.state.world := rfl
  obtain ⟨M4, hm, e4⟩ : ∃ M4, nx.start.state.memory.ByteEq M4 ∧ M4.wordAt 0x40 = n :=
    ⟨_, hm, by fmp_simp; exact e2⟩
  have f4 : FmpOk M4 := by rw [FmpOk, e4]; exact ⟨lo2, bound⟩
  clear * - k hs hc hst hm hw f4 lo2
  show SAhead F g S C nx ek
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_13c9_c297] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[314]? = some t_23fe_c314 from rfl) hs hc hst hm hw ?_
    intro nx hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_52b6_c297] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_52bc_c48] at hs
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    simp only [List.set] at hst
    exact k mid _ _ _ _ _ same hc hst hm f4
  intro nx _ hs hc hst hm hw
  dsimp only [t_52e2_c297] at hs
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_52f3_c297] at hs
    step_spine_all
    refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    refine allocS hs hc hst hm hw ?_
    intro mid n5 same hc hst hm hw above5 bound5 _
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek
    dsimp only [t_2f7a_c297] at hs
    step_spine_all
    refine SAhead.enterCall (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
    intro nx ek' _ _ hs hc hst hm hw cont
    refine decodeWordS hs hc hst hm hw ?_
    intro mid v same hc hst hm hw
    have hs := cont mid same
    clear cont same
    show SAhead F g S C mid ek
    dsimp only [t_52fc_c297] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[48]? = some t_52bc_c48 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_52bc_c48] at hs
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    simp only [List.set] at hst
    exact k mid _ _ _ _ _ same hc hst hm (FmpOk.set (by omega) bound5)
  intro nx _ hs hc hst hm hw
  dsimp only [t_2f86_c297] at hs
  step_spine_all
  apply cpsPre_returndatasize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show SAhead F g S C nx ek
  step_spine_all
  refine SAhead.enterCall (show cert.prog[143]? = some t_2f70_c143 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_2f70_c143] at hs
  show SAhead F g S C nx ek'
  step_spine_all
  refine SAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' _ _ hs hc hst hm hw cont'
  refine allocS hs hc hst hm hw ?_
  intro mid n5 same hc hst hm hw above5 bound5 _
  have hs := cont' mid same
  clear cont' same
  show SAhead F g S C mid ek'
  dsimp only [t_2f7a_c143] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine decodeWordS hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g S C mid ek
  dsimp only [t_52fc_c297] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[48]? = some t_52bc_c48 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_52bc_c48] at hs
  step_spine_all
  refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  simp only [List.set] at hst
  exact k mid _ _ _ _ _ same hc hst hm (FmpOk.set (by omega) bound5)

end Blanc.Lift.UniswapV4.PositionManager.HandlerDeltasReads
