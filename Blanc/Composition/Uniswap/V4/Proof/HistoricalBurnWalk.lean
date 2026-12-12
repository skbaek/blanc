import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnKey
import Blanc.Uniswap.V4.Proof.HistoricalBurnStatic

/-! The position manager's actual liquidity helper returns the masked word of the filed position. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4
open Blanc.Lift.UniswapV4.PositionManager
open HandlerFmp HandlerKit SubscribeWalk
open Blanc.Lift.UniswapV4.PoolManager (lowMask toNat_and_lowMask)

/-- Every return of the burn's liquidity helper carries the token's liquidity from the world
at its read. The pool-key buffer belongs to the same position read. -/
theorem burnLiquidityReadS {F g nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {t ptr ret : U256} {rest : List U256}
    {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C)
    (recipient : F.start.context.recipient = Posm.addr)
    (installed : W.state.getCode manager = managerCode)
    (ordinary : ¬ F.start.context.block.rules.isPrecompile manager) (fmp : FmpOk M)
    (below : ptr.toNat + 160 ≤ (M.wordAt 0x40).toNat)
    (key : PosKeyMem M ptr (Posm.word W) (Posm.word W (keccakTwoWords t (Bytes.toU256 [9]))))
    (hs : SFunc.RunPrefix cert nd t_2e68_c161 ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = t :: ptr ::
      U256.signextend 2 (Posm.word W (keccakTwoWords t (Bytes.toU256 [9])) >>> 8) ::
      U256.signextend 2 (Posm.word W (keccakTwoWords t (Bytes.toU256 [9])) >>> 32) :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      v.toNat = Lp.liquidity W t → SAhead F g S C mid none) :
    SAhead F g S C nd ek := by
  refine liquidityQueryPrefixS fmp hs hc hst hm hw ?_
  intro site gas dst slot M' hs hc hst sw hm _ floor _ packet slotEq
  have hop : site.start.getOp = some (.next (.message .staticcall)) := by
    cases hs with
    | cut op _ => exact op
    | next op _ _ _ _ => exact op
  have slotEq := slotEq below
  rw [recipient, burnReadSlot_of_positionKeyMem key] at slotEq
  rw [slotEq] at packet
  have siteRules : site.start.context.block.rules.stateGas = none := by rw [hc]; exact rules
  have siteOrdinary : ¬ site.start.context.block.rules.isPrecompile manager := by rw [hc]; exact ordinary
  have siteStack := hst
  refine SAhead.staticcall rules hs hc hst hm ?_ ?_
  · intro sp spawn cd
    have data := cd.trans packet
    have head : sp.child.message.context.calldata.headD 0 = 0x1e :=
      congrArg (fun bytes : Bytes => bytes.headD 0) data
    exact safe site sp spawn (by rw [head]; decide) (by rw [head]; decide) (by rw [head]; decide)
  intro nd flag bytes next hs hc hst _ hm'
  have result := burnRead_resumeWord (p := Lp.position W t) hop next
    siteStack hm siteRules
    (by decide +kernel : manager.toU256.toAddress = manager) (by rw [sw]; exact installed) siteOrdinary packet
  have hw : nd.start.state.world = nd.start.state.world := rfl
  rcases result with failed | ⟨resumed, reply, mem⟩
  · have hst := failed
    have hm := hm'
    show SAhead F g S C nd ek
    step_spine_all
    refine cpsPre_branch hs hc hst hm hw ?_ ?_
    · intro _ impossible
      exact False.elim ((by decide : (1 : U256) ≠ 0) impossible)
    · intro _ _ hs _ _ _ _
      exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  · rw [sw] at reply mem
    let raw := (W.state.get manager).storage.get (burnReadSlot (Lp.position W t))
    have low : (raw &&& lowMask 128).toNat = Lp.liquidity W t := by
      rw [toNat_and_lowMask _ (by decide)]
      exact burnReadSlot_liquidity W (Lp.position W t)
    refine liquidityReplyS hs hc resumed mem hw floor (Memory.wordAt_write_self _ _ _) reply ?_
    intro mid mem same midCtx stack memEq fmp _
    exact k mid _ mem same midCtx stack memEq fmp low

end Blanc.V4.Proof
