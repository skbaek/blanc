import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurn
import Blanc.Lift.SpineAll

/-! # Pure helpers keep memory on every path that returns

Row B2f of goal `blanc-uniswap-line-v1`, family (C). `increaseLiquidityFromDeltas` computes its
liquidity with the deployed `TickMath` and `LiquidityAmounts` helpers (entries 298 and 300) before it
encodes its call to the manager, which needs the free-memory pointer afterwards (`FmpOk`). Those
helpers write memory only to build a revert's data. `Store.lean`'s `SFunc.noMemWrite` refuses them for
that; this module refines it:

* `SFunc.halts`: every path through the tree halts in the frame without returning;
  `SFunc.RunSpine.not_halts` shows such a tree has no returning run.
* `SFunc.noMemWriteR`: every instruction keeps memory unless all paths after it halt;
  `SFunc.RunSpine.noMemWriteR_of_tree` shows a returning run keeps every byte.
* `SFunc.RunPrefix.sahead_of_quiet`: a region with neither a store nor a message (`quietOp`,
  `SFunc.opsOk`) passes `SAhead` to its return; no obligation is asked of its spawns (it has none).
* `SAhead.staticOverMem`: pass such a helper from the check's node, keeping memory;
  `memMask`/`haltMask` and their checks cover the closure of entries 294, 298 and 300, which run
  neither a store nor a message (`memQuiet_checked`).

Contract-neutral but for the masks (candidates for hoisting next to `noMemWrite`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerMemKeep

open Jaune Blanc.Lift Blanc.Chain
open HandlerKit

/-- Decides conservatively that every path through `f` halts in the frame without returning,
jumping only into entries in `mask`. -/
def _root_.Blanc.Lift.SFunc.halts (mask : List Bool) : SFunc → Bool
  | .next _ f => f.halts mask
  | .pcAt _ f => f.halts mask
  | .dest f => f.halts mask
  | .branch f g => f.halts mask && g.halts mask
  | .branchTo f k => f.halts mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext _ f => f.halts mask
  | .last _ => true
  | .ret => false
  | .undefined => true

/-- Checks that `mask` marks entries closed under jumps that halt without returning. -/
def entriesHalt (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (SFunc.halts mask))

theorem entry_halts {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesHalt fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.halts mask = true := by
  unfold entriesHalt at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

/-- A tree that halts has no returning run. -/
theorem _root_.Blanc.Lift.SFunc.RunSpine.not_halts {c : Cert} {mask : List Bool}
    {nd mid : Frame.Run.Node} {f : SFunc} (hent : entriesHalt c.prog mask = true)
    (hs : SFunc.RunSpine c nd f (some mid)) (hf : f.halts mask = true) : False := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ _ _ _ ih =>
    simp only [SFunc.halts, Bool.and_eq_true] at hf
    exact ih hf.1 hend
  | succ _ _ _ _ _ _ _ ih =>
    simp only [SFunc.halts, Bool.and_eq_true] at hf
    exact ih hf.2 hend
  | toZero _ _ _ _ _ ih =>
    simp only [SFunc.halts, Bool.and_eq_true] at hf
    exact ih hf.1 hend
  | toSucc _ _ _ hg _ _ _ _ ih =>
    simp only [SFunc.halts, Bool.and_eq_true] at hf
    exact ih (entry_halts hent hf.2 hg) hend
  | last => cases hend
  | next _ _ _ _ _ ih => exact ih hf hend
  | dest _ _ _ _ ih => exact ih hf hend
  | jump _ hg _ _ _ _ ih =>
    simp only [SFunc.halts] at hf
    exact ih (entry_halts hent hf hg) hend
  | ret => simp only [SFunc.halts, Bool.false_eq_true] at hf
  | callHalt => cases hend
  | callRet _ _ _ _ _ _ _ _ _ _ ih2 => exact ih2 hf hend
  | pcAt _ _ _ _ _ _ ih => exact ih hf hend

/-- Decides conservatively that every returning path through `f` keeps every memory byte: an
instruction may write memory only if every path after it halts. -/
def _root_.Blanc.Lift.SFunc.noMemWriteR (hmask mask : List Bool) : SFunc → Bool
  | .next n f => (nextOpPreservesMem n || f.halts hmask) && f.noMemWriteR hmask mask
  | .pcAt _ f => f.noMemWriteR hmask mask
  | .dest f => f.noMemWriteR hmask mask
  | .branch f g => f.noMemWriteR hmask mask && g.noMemWriteR hmask mask
  | .branchTo f k => f.noMemWriteR hmask mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && f.noMemWriteR hmask mask
  | .last _ => true
  | .ret => true
  | .undefined => true

/-- Checks that `mask` marks entries closed under calls and jumps whose returning paths keep
memory. -/
def entriesNoMemWriteR (fs : List SFunc) (hmask mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k =>
      !mask.getD k false || (fs[k]?.elim false (SFunc.noMemWriteR hmask mask))

theorem entry_noMemWriteR {fs : List SFunc} {hmask mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesNoMemWriteR fs hmask mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.noMemWriteR hmask mask = true := by
  unfold entriesNoMemWriteR at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

/-- **A returning run of a tree that writes memory only before halting keeps every byte.** -/
theorem _root_.Blanc.Lift.SFunc.RunSpine.noMemWriteR_of_tree {c : Cert} {hmask mask : List Bool}
    {nd mid : Frame.Run.Node} {f : SFunc}
    (hentH : entriesHalt c.prog hmask = true) (hent : entriesNoMemWriteR c.prog hmask mask = true)
    (hs : SFunc.RunSpine c nd f (some mid)) (hf : f.noMemWriteR hmask mask = true) :
    mid.start.state.memory.ByteEq nd.start.state.memory := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ _ pb _ ih =>
    simp only [SFunc.noMemWriteR, Bool.and_eq_true] at hf
    have hmid := ih hf.1 hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | succ _ _ _ _ _ pb _ ih =>
    simp only [SFunc.noMemWriteR, Bool.and_eq_true] at hf
    have hmid := ih hf.2 hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | toZero _ _ _ pb _ ih =>
    simp only [SFunc.noMemWriteR, Bool.and_eq_true] at hf
    have hmid := ih hf.1 hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | toSucc _ _ _ hg _ _ pb _ ih =>
    simp only [SFunc.noMemWriteR, Bool.and_eq_true] at hf
    have hmid := ih (entry_noMemWriteR hent hf.2 hg) hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | last => cases hend
  | next _ hRun _ _ sub ih =>
    simp only [SFunc.noMemWriteR, Bool.and_eq_true, Bool.or_eq_true] at hf
    rcases hf.1 with pm | h
    · exact (ih hf.2 hend).trans (NextOp.Run.byteEq_of_preservesMem pm hRun)
    · subst hend
      exact (sub.not_halts hentH h).elim
  | dest _ _ hb _ ih =>
    have hmid := ih hf hend
    exact fun j => (hmid j).trans (by rw [Burn.memory_eq hb])
  | jump _ hg _ _ pb _ ih =>
    simp only [SFunc.noMemWriteR] at hf
    have hmid := ih (entry_noMemWriteR hent hf hg) hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | ret _ _ _ pb =>
    cases hend
    intro j
    rw [PopBurn.memory_eq pb]
  | callHalt => cases hend
  | callRet _ _ hg _ _ pb _ _ _ ih1 ih2 =>
    simp only [SFunc.noMemWriteR, Bool.and_eq_true] at hf
    have h1 := ih1 (entry_noMemWriteR hent hf.1 hg) rfl
    have h2 := ih2 hf.2 hend
    exact (h2.trans h1).trans (fun j => by rw [PopBurn.memory_eq pb])
  | pcAt _ hRun _ _ _ _ ih =>
    have hpc : nextOpPreservesMem (.plain .pc) = true := rfl
    exact (ih hf hend).trans (NextOp.Run.byteEq_of_preservesMem hpc hRun)

/-! ### The masks for `increaseLiquidityFromDeltas`'s pure helpers -/

/-- The closure of entries 294 (`toInt256` check), 298 (`TickMath`) and 300 (`LiquidityAmounts`). -/
def memMask : List Bool :=
  (List.range cert.prog.length).map fun i =>
    [36, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 147, 148,
      214, 215, 216, 217, 218, 219, 255, 294, 298, 300, 315].contains i

/-- The entries those helpers jump into to revert. -/
def haltMask : List Bool :=
  (List.range cert.prog.length).map fun i => [315].contains i

theorem halt_checked : entriesHalt cert.prog haltMask = true := by decide +kernel

theorem mem_checked : entriesNoMemWriteR cert.prog haltMask memMask = true := by decide +kernel

/-- Admits every operation but a store and a message. -/
def quietOp : Option Op → Bool
  | some (.next (.message _)) => false
  | some (.next (.plain .sstore)) => false
  | _ => true

/-- The pure helpers run neither a store nor a message. -/
theorem memQuiet_checked : entriesOpsOk quietOp cert.prog memMask = true := by decide +kernel

/-- A node whose operation `quietOp` admits neither stores nor spawns. -/
theorem quietOp_node {x : Frame.Run.Node}
    (ok : quietOp (x.start.context.code.getOp x.start.pc) = true) :
    ¬ IsSStoreNode x ∧ ∀ s, nodeSpawn x ≠ some s := by
  refine ⟨fun st => ?_, fun s sp => ?_⟩
  · rw [st.1] at ok
    cases ok
  · obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
    rw [hm] at ok
    cases ok

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- **A region with neither a store nor a message passes `SAhead` to its return**: every node of
it is quiet, and its steps keep the static prefix from the check's node. -/
theorem _root_.Blanc.Lift.SFunc.RunPrefix.sahead_of_quiet {c : Cert} {mask : List Bool}
    (hent : entriesOpsOk quietOp c.prog mask = true) (hs : SFunc.RunPrefix c nd f endN)
    (hf : f.opsOk quietOp mask = true) (hend : ∀ mid, endN = some mid → SAhead F g S C mid none) :
    SAhead F g S C nd endN := by
  intro loc pre sfx
  refine hs.spineAll_of_tree
    (Φ := fun x => (IsSStoreNode x → S x) ∧ ∀ s, nodeSpawn x = some s → C x s)
    (inv := fun x => StaticPrefix g x ∧ Frame.Run.spine x.run <:+ Frame.Run.spine F.run) hent
    (fun _ _ ok => ⟨fun st => ((quietOp_node ok).1 st).elim,
      fun s sp => ((quietOp_node ok).2 s sp).elim⟩) ?_ hf ⟨pre, sfx⟩
    (fun mid h inv => hend mid h loc inv.1 inv.2)
  intro x y inv ok next
  refine ⟨inv.1.trans (StaticPrefix.step next fun s sp => ((quietOp_node ok).2 s sp).elim), ?_⟩
  exact (List.suffix_cons _ _).trans (spine_of_parentNext_some next ▸ inv.2)

/-- **Pass a pure helper from the check's node, keeping memory**: one of `memMask`'s entries; its
result is not tracked. -/
theorem SAhead.staticOverMem {idx : Nat} {gf : SFunc} {e : Entry} {M : Memory} {d : U256}
    {rest : List U256}
    (found : cert.prog[idx]? = some gf) (entry : cert.entries[idx]? = some e)
    (mk : memMask.getD idx false = true)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = F.start.context →
      mid.start.state.stack = out ++ rest.drop e.frame.length → mid.start.state.memory.ByteEq M →
      SFunc.RunPrefix cert mid f endN → SAhead F g S C mid endN) : SAhead F g S C nd endN := by
  have quiet : gf.opsOk quietOp memMask = true := entry_opsOk memQuiet_checked mk found
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := SAhead F g S C) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    exact SpineStep.step (R := SAhead F g S C) hop rfl (by intro h; cases h) next
      (subrun.sahead_of_quiet memQuiet_checked quiet (fun _ h => by cases h))
  | @callRet _ nx mid _ e' _ _ _ d he hg hop next burn subrun hstack cont =>
    cases Option.some.inj (hg.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack : nx.start.state.stack = rest := (List.cons.inj st).2.symm
    have enterCtx := (parentNext_context next).1.trans hc
    have enterMem : nx.start.state.memory.ByteEq M := byteEq_of_eq burn.memory_eq hm
    have midMem : mid.start.state.memory.ByteEq M :=
      (subrun.toSpine.noMemWriteR_of_tree halt_checked mem_checked
        (entry_noMemWriteR mem_checked mk found)).trans enterMem
    obtain ⟨out, len, stack⟩ := hstack
    rw [enterStack] at stack
    have midCtx := subrun.end_context.1.trans enterCtx
    have body : SAhead F g S C nx (some mid) :=
      subrun.sahead_of_quiet memQuiet_checked quiet (fun _ h => by
        cases Option.some.inj h; exact k mid out len midCtx stack midMem cont)
    exact SpineStep.step (R := SAhead F g S C) hop rfl (by intro h; cases h) next body

end

end Blanc.Lift.UniswapV4.PositionManager.HandlerMemKeep
