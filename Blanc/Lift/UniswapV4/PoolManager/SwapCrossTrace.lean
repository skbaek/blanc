import Blanc.Lift.UniswapV4.PoolManager.SwapBitmapTrace
import Blanc.Lift.UniswapV4.PoolManager.SwapIterCross

/-! # The initialized tick record hashed on a crossing iteration -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.Chain
open Blanc.CL

/-- Both directions join at this block with the tick address and mapping base on the stack. -/
private theorem crossHash104 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {u v x y pool : U256} {rest : List U256} {tn : Int}
    (hs : SFunc.RunSpine cert nd t_4e3d_c104 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = u :: v :: x :: y :: rest)
    (hm : nd.start.state.memory.ByteEq M) (ht : (M.wordAt (u + v).toNat).toInt = tn)
    (h1 : -2 ^ 23 ≤ tn) (h2 : tn < 2 ^ 23) (hb : x + y = pool + 4) :
    SpineSegH (NodeOb.hashedBefore (tickPreAt pool tn))
      (fun post _ => tickPreAt pool tn ∈ post) [] nd endN := by
  dsimp only [t_4e3d_c104] at hs
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
  step_h_nom_all
  apply cpsH_keccak256 hs hc hst hm
  intro nx hs hc hst hm
  apply seenSwapReadHash
  rw [scratch_pair_bytes hm1 hm2, sx2_sx2_eq ht h1 h2, signextend_two_wordOfInt h1 h2, hb,
    tickPreAt, mapPre, wordOf_toNat]
  exact List.mem_singleton_self _

/-- Upon reaching the initialized tick's price, the executed crossing hashes its canonical
signed tick word and the actual pool's tick mapping base, in either swap direction. -/
theorem crossTick_hashedBefore {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {lq f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : U256}
    {rest : List U256} {mv : MemView} {tn : Int}
    (hs : SFunc.RunSpine cert nd t_4d79_c100 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      lq :: f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: f6 :: f7 :: f8 :: f9 :: f10 :: f11 :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (L : IterLayout f2 f9 f11) (hM : MemHas M f2 f9 f11 mv)
    (hp : mv.price = mv.pNext) (hi : mv.init ≠ 0)
    (ht : mv.tn.toInt = tn) (h1 : -2 ^ 23 ≤ tn) (h2 : tn < 2 ^ 23) :
    SpineHist (NodeOb.hashedBefore (tickPreAt f10 tn)) [] nd := by
  apply finishSwapReadTrace (endN := endN)
  have hA := L.addrs
  dsimp only [t_4d79_c100] at hs
  step_h_nom_all
  rd
  rw [hp] at hst
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_4db6_c100] at hs
    step_h_nom_all
    rd
    refine cpsH_branch hs hc hst hm (fun _ hz _ _ _ _ => absurd hz hi) ?_
    intro nx _ hs hc hst hm
    dsimp only [t_4e10_c100] at hs
    step_h_nom_all
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_4e16_c100] at hs
      iterate 17 step_h
      apply crossHash104 hs hc hst hm _ h1 h2 _
      · rw [hA.a9_32, hM.tn, ht]
      · rfl
    · intro nx _ hs hc hst hm
      dsimp only [t_4e96_c100] at hs
      step_h_all
      apply cpsH_jump hs hc hst hm
      intro nx g hg hs hc hst hm
      rw [show cert.prog[104]? = some t_4e3d_c104 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      apply crossHash104 hs hc hst hm _ h1 h2 _
      · rw [hA.a9_32, hM.tn, ht]
      · rfl
  · intro nx hz hs hc hst hm
    exact absurd (eqCheck_zero_eqCheck.mpr rfl) hz

end Blanc.Lift.UniswapV4.PoolManager
