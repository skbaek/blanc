import Blanc.Lift.UniswapV4.PoolManager.SwapBitmapWords

/-!
# Slice 3 (`swap`): a world-keeping checker and world-carrying calls and jumps

The swap loop reads storage after calling pure-arithmetic callees. `SFunc.noWorldWrite` decides
conservatively that every returning path of a tree runs only instructions that keep the frame's
world (pushes, word and stack operations, memory, reads); `SFunc.RunSpine.world_eq_of_tree` is its
soundness. `noWorldWriteMask` marks the swap's arithmetic callees (checked by the kernel), and
`cpsW_callNext` crosses a call of one of them with the world carried; `cpsW_jump` a jump.
-/

namespace Blanc.Lift

open Jaune

/-- Decides conservatively whether a non-jump instruction keeps the frame's world. -/
def nextOpPreservesWorld : NextOp → Bool
  | .push .. => true
  | .plain op =>
    match PlainOp.family op with
    | .word _ => true
    | .shuffle _ => true
    | .memory _ => true
    | .read _ => true
    | _ => false
  | _ => false

theorem NextOp.Run.world_eq_of_preservesWorld {ctx : CallContext} {s s' : Frame.State}
    {n : NextOp} (hpw : nextOpPreservesWorld n = true) (run : NextOp.Run ctx s n s') :
    s'.world = s.world := by
  cases n with
  | push bs hb => exact (step_push run).2.2
  | plain op =>
    obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
    simp only [PlainOp.run, PlainOp.runCore, Family.run] at h
    dsimp only [nextOpPreservesWorld] at hpw
    cases hfam : PlainOp.family op with
    | word row =>
      rw [hfam] at h
      obtain ⟨m, _, rfl⟩ := liftMachine_ok h
      rfl
    | shuffle row =>
      rw [hfam] at h
      obtain ⟨m, _, rfl⟩ := liftMachine_ok h
      rfl
    | memory row =>
      rw [hfam] at h
      obtain ⟨m, _, rfl⟩ := liftMachine_ok h
      rfl
    | read row =>
      rw [hfam] at h
      simp only [Frame.State.liftRead] at h
      split at h
      · cases h
      · rename_i m t _
        cases h
        exact (Frame.State.applyReadTouch_keeps ctx.block.rules t (s.withMachine m)).2.1
    | log row => rw [hfam] at hpw; cases hpw
    | store kind => rw [hfam] at hpw; cases hpw
  | dupn _ => cases hpw
  | swapn _ => cases hpw
  | exchange _ => cases hpw
  | message _ => cases hpw

/-- Decides conservatively whether every returning path through `f` keeps the frame's world. -/
def SFunc.noWorldWrite (mask : List Bool) : SFunc → Bool
  | .next n f => nextOpPreservesWorld n && f.noWorldWrite mask
  | .pcAt _ f => f.noWorldWrite mask
  | .dest f => f.noWorldWrite mask
  | .branch f g => f.noWorldWrite mask && g.noWorldWrite mask
  | .branchTo f k => f.noWorldWrite mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && f.noWorldWrite mask
  | .last _ => true
  | .ret => true
  | .undefined => true

/-- Checks that `mask` marks entries closed under calls/jumps whose trees keep the world. -/
def entriesNoWorldWrite (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k =>
      !mask.getD k false || (fs[k]?.elim false (SFunc.noWorldWrite mask))

private theorem entry_noWorldWrite_of_mask {fs : List SFunc} {mask : List Bool} {k : Nat}
    {g : SFunc} (hent : entriesNoWorldWrite fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.noWorldWrite mask = true := by
  unfold entriesNoWorldWrite at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

theorem SFunc.RunSpine.world_eq_of_tree {c : Cert} {mask : List Bool}
    {nd mid : Frame.Run.Node} {f : SFunc}
    (hent : entriesNoWorldWrite c.prog mask = true)
    (hs : SFunc.RunSpine c nd f (some mid)) (hf : f.noWorldWrite mask = true) :
    mid.start.state.world = nd.start.state.world := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ _ pb _ ih =>
    simp only [SFunc.noWorldWrite, Bool.and_eq_true] at hf
    exact (ih hf.1 hend).trans (PopBurn.world_eq pb)
  | succ _ _ _ _ _ pb _ ih =>
    simp only [SFunc.noWorldWrite, Bool.and_eq_true] at hf
    exact (ih hf.2 hend).trans (PopBurn.world_eq pb)
  | toZero _ _ _ pb _ ih =>
    simp only [SFunc.noWorldWrite, Bool.and_eq_true] at hf
    exact (ih hf.1 hend).trans (PopBurn.world_eq pb)
  | toSucc _ _ _ hg _ _ pb _ ih =>
    simp only [SFunc.noWorldWrite, Bool.and_eq_true] at hf
    exact (ih (entry_noWorldWrite_of_mask hent hf.2 hg) hend).trans (PopBurn.world_eq pb)
  | last => cases hend
  | next _ hRun _ _ _ ih =>
    simp only [SFunc.noWorldWrite, Bool.and_eq_true] at hf
    exact (ih hf.2 hend).trans (NextOp.Run.world_eq_of_preservesWorld hf.1 hRun)
  | dest _ _ hb _ ih => exact (ih hf hend).trans (Burn.world_eq hb)
  | jump _ hg _ _ pb _ ih =>
    simp only [SFunc.noWorldWrite] at hf
    exact (ih (entry_noWorldWrite_of_mask hent hf hg) hend).trans (PopBurn.world_eq pb)
  | ret _ _ _ pb =>
    cases hend
    exact PopBurn.world_eq pb
  | callHalt => cases hend
  | callRet _ _ hg _ _ pb _ _ _ ih1 ih2 =>
    simp only [SFunc.noWorldWrite, Bool.and_eq_true] at hf
    exact ((ih2 hf.2 hend).trans (ih1 (entry_noWorldWrite_of_mask hent hf.1 hg) rfl)).trans
      (PopBurn.world_eq pb)
  | pcAt _ hRun _ _ _ _ ih =>
    exact (ih hf hend).trans (NextOp.Run.world_eq_of_preservesWorld (n := .plain .pc) rfl hRun)

theorem SFunc.RunSpine.world_eq_of_entry {c : Cert} {mask : List Bool} {k : Nat} {g : SFunc}
    {nd mid : Frame.Run.Node}
    (hent : entriesNoWorldWrite c.prog mask = true) (hmk : mask.getD k false = true)
    (hg : c.prog[k]? = some g) (hs : SFunc.RunSpine c nd g (some mid)) :
    mid.start.state.world = nd.start.state.world :=
  hs.world_eq_of_tree hent (entry_noWorldWrite_of_mask hent hmk hg)

end Blanc.Lift

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The entries of the swap iteration's arithmetic callees, closed under their own calls: every
returning path keeps the world. -/
def noWorldWriteEntries : List Nat :=
  [63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 118, 119,
   120, 121, 124, 158, 160, 161, 164, 173, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 187,
   191, 192, 201]

def noWorldWriteMask : List Bool :=
  maskOfList cert.prog.length noWorldWriteEntries

theorem entriesNoWorldWrite_ok : entriesNoWorldWrite cert.prog noWorldWriteMask = true := by
  decide +kernel

/-- A call of an entry that keeps the world (`noWorldWriteMask`), crossed with the world carried. -/
theorem cpsW_callNext {nd : Frame.Run.Node} {kIdx : Nat} {f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop}
    {Qk : Frame.Run.Node → Frame.Run.Node → Prop} {ctx : CallContext}
    {d : U256} {rest : List U256} {mem : Memory} {W : Jaune.World}
    (hmk : noWorldWriteMask.getD kIdx false = true)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (hcallee : ∀ nx g endK, cert.prog[kIdx]? = some g → SFunc.RunSpine cert nx g endK →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P (Qk nx) nx endK)
    (hcont : ∀ nx mid e, cert.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → Qk nx mid → mid.start.state.world = W →
      SFunc.RunSpine cert mid f endN → SpineSeg P Q mid endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    have hc := hcallee _ _ none hg hs' hc' hs1 hm1
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      ⟨fun _ => hc.1 (fun _ h => by cases h), fun _ h => by cases h⟩
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 hstk hs2 =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    have hc := hcallee _ _ (some mid) hg hs1 hc' hst1 hm1
    have hstk' : ∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length := by
      rw [hst1] at hstk
      exact hstk
    have hmctx := hs1.end_context.1.trans hc'
    have hmw : mid.start.state.world = W :=
      ((hs1.world_eq_of_entry entriesNoWorldWrite_ok hmk hg).trans (PopBurn.world_eq pb)).trans hw
    have hres := hcont _ mid e he hc' hst1 hm1 hstk' hmctx (hc.2 _ rfl) hmw hs2
    refine spineSeg_step_non_sstore hop (by intro h; cases h) hpn ⟨fun hend => ?_, hres.2⟩
    exact hc.1 (fun m hm => by obtain ⟨rfl⟩ := Option.some.inj hm; exact hres.1 hend)


/-- Jump-free stepping with the world: `cpsW_jump`. -/
theorem cpsW_jump {c : Cert} {nd : Frame.Run.Node} {jIdx : Nat} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {d : U256} {rest : List U256} {mem : Memory}
    {W : Jaune.World}
    (hs : SFunc.RunSpine c nd (.jump jIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx g, c.prog[jIdx]? = some g → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | jump d' hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (k _ _ hg hs' hc' hs1 hm1 ((PopBurn.world_eq pb).trans hw))


end Blanc.Lift.UniswapV4.PoolManager
