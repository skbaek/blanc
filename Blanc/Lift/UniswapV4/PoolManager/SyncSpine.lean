import Blanc.Chain.SegmentBridgeEnd
import Blanc.Lift.UniswapV4.PoolManager.DispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.UniswapV4.PoolManager.SwapWorldKit

/-! The deployed sync selector, its native write, and its call to balanceOfSelf. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The single transient word written by a TSTORE, with its persistent and other transient words kept. -/
structure SyncStore (a : Address) (key value : U256) (w w' : World) : Prop where
  state : w'.state = w.state
  read : (w'.transientStorage.getD a .empty).get key = value
  other : ∀ k, k ≠ key → (w'.transientStorage.getD a .empty).get k = (w.transientStorage.getD a .empty).get k

private theorem syncStore_step {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R]
    {n : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc} {ctx : CallContext} {M : Memory}
    {key value : U256} {rest : List U256} {W : World}
    (hs : SFunc.RunSpine cert n (.next (.plain .tstore) f) endN) (hc : n.start.context = ctx)
    (hst : n.start.state.stack = key :: value :: rest) (hm : n.start.state.memory.ByteEq M) (hw : n.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq M → SyncStore ctx.recipient key value W nx.start.state.world → R nx endN) : R n endN := by
  cases hs with
  | next hop run hn _ hs =>
    obtain ⟨stack, mem, state, val, other, _⟩ := step_tstore_world hst run
    rw [hw] at state other
    rw [hc] at val other
    exact walk.step hop rfl (by intro h; cases h) hn (k _ hs ((Blanc.Lift.parentNext_context hn).1.trans hc) stack
      (fun i => (congrArg (fun m => m.byteAt i) mem).trans (hm i)) ⟨state, val, other⟩)

/-- The native arm ends at the STOP immediately after clearing the saved currency. -/
theorem sync_native_stop {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {n : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {x y : U256} {rest : List U256} (hs : SFunc.RunSpine cert n t_0abb_c230 endN)
    (hc : n.start.context = ctx) (hst : n.start.state.stack = x :: y :: rest)
    (hm : n.start.state.memory.ByteEq M) (hw : n.start.state.world = W)
    (k : ∀ stop, SFunc.RunSpine cert stop (.last .stop) endN → stop.start.context = ctx →
      SyncStore ctx.recipient syncedCurrencySlotU256 0 W stop.start.state.world → R stop endN) : R n endN := by
  dsimp only [t_0abb_c230] at hs
  step_spine_all
  apply syncStore_step hs hc hst hm hw
  intro stop run cx _ _ store
  exact k stop run cx store

/-- The ERC-20 return branch saves the decoded currency and then the returned balance. -/
theorem sync_token_stop {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {n : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {tok bal : U256}
    {rest : List U256} (hs : SFunc.RunSpine cert n t_0aea_c230 endN)
    (hc : n.start.context = ctx) (hst : n.start.state.stack = bal :: tok :: rest)
    (k : ∀ stop w, SFunc.RunSpine cert stop (.last .stop) endN →
      SyncStore ctx.recipient syncedCurrencySlotU256 tok n.start.state.world w →
      SyncStore ctx.recipient syncedReserveSlotU256 bal w stop.start.state.world → R stop endN) : R n endN := by
  have hm := Memory.ByteEq.refl n.start.state.memory
  have hw : n.start.state.world = n.start.state.world := rfl
  dsimp only [t_0aea_c230] at hs
  step_spine_all
  apply syncStore_step hs hc hst hm hw
  intro nx hs hc hst hm currency
  have hw : nx.start.state.world = nx.start.state.world := rfl
  step_spine_all
  apply syncStore_step hs hc hst hm hw
  intro stop run _ _ _ reserve
  exact k stop _ run currency reserve

/-- Both successful ABI guards lead to the clean decoded currency. The branch on it
either clears the saved currency or queries its balance. -/
theorem sync_entry {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {M : Memory} {W : World}
    {sel : U256} (hs : SFunc.RunSpine cert nd t_0a66_c230 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (native : ∀ stop, SFunc.RunSpine cert stop (.last .stop) none → stop.start.context = ctx →
      SyncStore ctx.recipient syncedCurrencySlotU256 0 W stop.start.state.world →
      WithQuietPrefix F (BeforeBoundary F m G) stop none)
    (token : let tok := Bytes.toU256 (ctx.calldata.sliceD 4 32 0)
      ∀ call, SFunc.RunSpine cert call (.callNext 149 t_0aea_c230) none → call.start.context = ctx →
        call.start.state.stack = [Bytes.toU256 [0x3a,0x92], tok, Bytes.toU256 [0x0a,0xea], tok, sel] →
        call.start.state.memory.ByteEq M → call.start.state.world = W → tok ≠ 0 → tok = tok &&& mask160 →
        WithQuietPrefix F (BeforeBoundary F m G) call none) :
    WithQuietPrefix F (BeforeBoundary F m G) nd none := by
  let tok := Bytes.toU256 (ctx.calldata.sliceD 4 32 0)
  have reject {v : Frame.Run.Node} (run : SFunc.RunSpine cert v t_0330_c230 none) :
      WithQuietPrefix F (BeforeBoundary F m G) v none := by
    intro _ _ ahead bound
    obtain ⟨_, no, _⟩ := run.return_before_boundary (entry := fun _ => false)
      (fun _ _ h _ => by cases h) (by decide +kernel) ahead bound
    cases no
  dsimp only [t_0a66_c230] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => reject run)
  intro nx _ hs hc hst hm hw
  dsimp only [t_0a6c_c230] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => reject run)
  intro nx _ hs hc hst hm hw
  dsimp only [t_0a96_c230] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_2d3f_c126) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (Q := fun mid => mid.start.state.stack = [tok, sel] ∧ mid.start.state.memory.ByteEq M ∧ tok = tok &&& mask160) ?_ ?_
  · intro inner mid run cx st mem world
    have rp := run.toRunP (ex := .reverted [] inner.start.state) (VisitOf.self inner.run) (fun h => by cases h)
    rw [cx] at rp
    obtain ⟨clean, stack, memory, _⟩ := c126_spec rp st mem world
    exact ⟨stack, memory, clean⟩
  · intro mid hs hc facts hw
    obtain ⟨hst, hm, clean⟩ := facts
    dsimp only [t_0a9d_c230] at hs
    step_spine_all
    try norm_stack hst
    refine cpsStep_branch hs hc hst hm hw ?_ ?_
    · intro nx _ run cx st mem world
      exact sync_native_stop run cx st mem world native
    · intro nx nonzero hs hc hst hm hw
      dsimp only [t_0ae1_c230] at hs
      step_spine_all
      try norm_stack hst
      change nx.start.state.stack = [_, tok, _, tok &&& mask160, sel] at hst
      change tok &&& mask160 ≠ 0 at nonzero
      rw [← clean] at hst nonzero
      exact token _ hs hc hst hm hw nonzero clean

/-- The actual parent spine either stops after the native write, or reaches the internal
balance query of the decoded ERC-20 before it makes any external call. -/
theorem manager_sync_path {F : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (word : managerSelectorWord F.start.context = Nat.toU256 0xa5841194) :
    let tok := Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)
    (∃ stop, SFunc.RunSpine cert stop (.last .stop) none ∧ QuietPrefix F stop ∧
      SyncStore V4.manager syncedCurrencySlotU256 0 F.start.state.world stop.start.state.world) ∨
      (tok ≠ 0 ∧ tok = tok &&& mask160 ∧ ∃ call, QuietPrefix F call ∧
        SFunc.RunSpine cert call (.callNext 149 t_0aea_c230) none ∧ call.start.context = F.start.context ∧
        call.start.state.stack = [Bytes.toU256 [0x3a,0x92], tok, Bytes.toU256 [0x0a,0xea], tok, Nat.toU256 0xa5841194] ∧
        call.start.state.memory.ByteEq c0InitMem ∧ call.start.state.world = F.start.state.world) := by
  intro tok
  obtain ⟨last, atLast, final⟩ := spine_last_finish F.run finish
  have member : last ∈ Frame.Run.spine F.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  refine manager_frame_selectSpine (R := WithQuietPrefix F (BeforeBoundary F last _))
    (idx := 230) (fuel := 32) frame finish sized word (by decide) (by decide +kernel) rfl ?_
    (.refl _) List.suffix_rfl member (by rw [final, Bool.or_true])
  intro body run cx stack mem world
  refine sync_entry run cx stack mem world ?_ ?_
  · intro stop halt _ store pre _ _ _
    exact Or.inl ⟨_, halt, pre, (eq_of_beq frame.runsAs) ▸ store⟩
  · intro currency call run cx stack mem world nonzero clean pre _ _ _
    exact Or.inr ⟨nonzero, clean, _, pre, run, cx, stack, mem, world⟩

end Blanc.Lift.UniswapV4.PoolManager
