import Blanc.Lift.UniswapV4.PoolManager.SettleFunding

/-! The settlement safe cast, delta posting, and public return. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- A returning internal call exposes the actual callee, its return site, and the
unchanged parent world at the first instruction in the callee. -/
private theorem returning_call {call fin : Frame.Run.Node} {i : Nat} {g k : SFunc}
    {d : U256} {args : List U256} (found : cert.prog[i]? = some g)
    (hs : SFunc.RunSpine cert call (.callNext i k) (some fin)) (hst : call.start.state.stack = d :: args) :
    ∃ inner mid, SFunc.RunSpine cert inner g (some mid) ∧ SFunc.RunSpine cert mid k (some fin) ∧
      QuietPrefix call inner ∧ inner.start.context = call.start.context ∧ inner.start.state.stack = args ∧
      inner.start.state.memory = call.start.state.memory ∧ inner.start.state.world = call.start.state.world := by
  cases hs with
  | @callRet _ inner mid _ _ _ _ _ _ _ checked op hn pop body _ cont =>
    cases Option.some.inj (checked.symm.trans found)
    have stack := pop.stack_eq
    rw [hst, List.singleton_append] at stack
    exact ⟨inner, mid, body, cont, QuietPrefix.step hn ((congrArg OpQuiet op).trans rfl),
      (Blanc.Lift.parentNext_context hn).1, (List.cons.inj stack).2.symm, pop.memory_eq, pop.world_eq⟩

/-- The posting routine enters accountDelta with the measured payment itself. The
safe cast bounds it by the positive signed 128-bit range. -/
theorem settle_posting_call {post fin : Frame.Run.Node} {tok target ret paid : U256} {rest : List U256}
    (run : SFunc.RunSpine cert post t_3473_c45 (some fin))
    (stack : post.start.state.stack = tok :: target :: Bytes.toU256 [0x31,0xa1] :: ret :: paid :: rest) :
    paid.toNat < 2^127 ∧ ∃ inner mid, QuietPrefix post inner ∧ inner.start.context = post.start.context ∧
      inner.start.state.world = post.start.state.world ∧ SFunc.RunSpine cert inner t_30f0_c129 (some mid) ∧
      inner.start.state.stack = tok :: paid :: target :: Bytes.toU256 [0x31,0xa1] :: ret :: paid :: rest ∧
      SFunc.RunSpine cert mid t_31a1_c45 (some fin) := by
  let G := paid.toNat < 2^127 ∧ ∃ inner mid, QuietPrefix post inner ∧ inner.start.context = post.start.context ∧
    inner.start.state.world = post.start.state.world ∧ SFunc.RunSpine cert inner t_30f0_c129 (some mid) ∧
    inner.start.state.stack = tok :: paid :: target :: Bytes.toU256 [0x31,0xa1] :: ret :: paid :: rest ∧
    SFunc.RunSpine cert mid t_31a1_c45 (some fin)
  letI : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix post (fun _ _ => G)
  have reach : R post (some fin) := by
    have hc : post.start.context = post.start.context := rfl
    have hw : post.start.state.world = post.start.state.world := rfl
    have hm := Memory.ByteEq.refl post.start.state.memory
    have hs := run
    have hst := stack
    dsimp only [t_3473_c45] at hs
    step_spine_all
    intro pre
    obtain ⟨cast, mid, body, cont, first, cx, st, mem, world⟩ := returning_call (g := t_30aa_c128) rfl hs hst
    have rp := body.toRunP (ex := .reverted [] cast.start.state) (VisitOf.self cast.run) (fun h => by cases h)
    obtain ⟨bound, hst, hm, hw⟩ := c128_spec rp st (fun j => (congrArg (fun m => m.byteAt j) mem).trans (hm j)) (world.trans hw)
    have cx := body.end_context.1.trans (cx.trans hc)
    have toMid := (pre.trans first).trans (body.quietPrefix (entry := fun _ => false) (fun _ _ h _ => by cases h) (by decide +kernel))
    have sign : U256.signextend 15 paid = paid := signextend_15_of_lt bound
    rw [sign] at hst
    have postCast : R mid (some fin) := by
      have hs := cont
      have hc := cx
      dsimp only [t_347c_c45] at hs
      step_spine_all
      try norm_stack hst
      intro prefixPath
      obtain ⟨inner, m, accounting, resume, path, ctxEq, stackEq, _, worldEq⟩ :=
        returning_call (g := t_30f0_c129) rfl hs hst
      exact ⟨bound, inner, m, prefixPath.trans path, ctxEq.trans hc, worldEq.trans hw, accounting, stackEq, resume⟩
    exact postCast toMid
  exact reach (.refl _)

/-- After accountDelta returns, the remaining instructions return the measured payment
as one ABI word and preserve the manager world all the way through RETURN. -/
theorem settle_abi_return {mid fin : Frame.Run.Node} {paid ret sel : U256} {out : Bytes} {sf : Frame.State}
    (resume : SFunc.RunSpine cert mid t_31a1_c45 (some fin)) (abi : SFunc.RunSpine cert fin t_07a2_c210 none)
    (stack : mid.start.state.stack = [ret, paid, Bytes.toU256 [32], sel])
    (finished : mid.exit = .ok (.finished out sf)) :
    ∃ last, QuietPrefix mid last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
      last.start.state.world = mid.start.state.world ∧ sf.world = mid.start.state.world ∧ out = paid.toBytes := by
  let G := ∃ last, QuietPrefix mid last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
    last.start.state.world = mid.start.state.world ∧ sf.world = mid.start.state.world ∧ out = paid.toBytes
  letI : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix mid (fun _ _ => G)
  have reach : R mid (some fin) := by
    have hc : mid.start.context = mid.start.context := rfl
    have hw : mid.start.state.world = mid.start.state.world := rfl
    have hm := Memory.ByteEq.refl mid.start.state.memory
    have hst := stack
    have hs := resume
    dsimp only [t_31a1_c45] at hs
    step_spine_all
    apply cpsStep_ret hs hc hst hm hw
    intro n eq hc hst hm hw
    cases Option.some.inj eq
    have hs := abi
    dsimp only [t_07a2_c210] at hs
    have tail : R fin none := by
      step_spine_all
      try norm_stack hst
      intro path
      have member := path.suffix.subset (List.mem_of_getElem? (spine_zero nx.run))
      obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine mid nx).mpr member
      have lastRun := hs
      cases hs with
      | last _ exec _ exit =>
        have result := exit.symm.trans (exitEq.trans finished)
        have ok := HaltOp.run_return_finished hst (exec.trans result)
        refine ⟨_, path, lastRun, hw, ok.2.trans hw, ?_⟩
        rw [ok.1, Memory.read_eq_of_byteEq' hm, show (Bytes.toU256 [64]).toNat = 64 by decide,
          show (Bytes.toU256 [32]).toNat = 32 by decide]
        simpa only [U256.length_toBytes] using
          Memory.read_write_exact mid.start.state.memory (mid.start.state.memory.wordAt 64).toNat paid.toBytes
    exact tail
  exact reach (.refl _)

/-- No external call occurs between the posting routine and the terminal public RETURN,
including when the payment is zero. This control-flow fact needs no slot separation. -/
theorem settle_posting_terminal {post fin : Frame.Run.Node}
    (posting : SFunc.RunSpine cert post t_3473_c45 (some fin)) (abi : SFunc.RunSpine cert fin t_07a2_c210 none) :
    ∃ last, QuietPrefix post last ∧ SFunc.RunSpine cert last (.last .return_) none := by
  let helpers (i : Nat) := [128, 129, 173, 193].contains i
  have path := posting.quietPrefix
    (SFunc.returnTree_closed (entry := helpers) (messages := false) (by decide +kernel)) (by decide +kernel)
  dsimp only [t_07a2_c210] at abi
  cases abi with
  | dest op next _ hs =>
    have path := path.trans (QuietPrefix.step next ((congrArg OpQuiet op).trans rfl))
    iterate 5
      cases hs
      rename_i nx next op run instruction hs
      have path := path.trans (QuietPrefix.step next ((congrArg OpQuiet op).trans rfl))
    exact ⟨_, path, hs⟩

end Blanc.Lift.UniswapV4.PoolManager
