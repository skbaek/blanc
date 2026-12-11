import Blanc.Lift.UniswapV4.PositionManager.CallbackActions

/-! # `modifyLiquiditiesWithoutUnlock` runs only the actions its request names

The `callbackFrameOk` analogue for the position manager's own-frame entry. `ShellLoop.withoutUnlockFrame`
walks `modifyLiquiditiesWithoutUnlock(bytes,bytes[])` for obligations under which every supported
action's walk is given. Here the walk keeps the values the decoder `157` computes for the `actions`
argument: its start `withoutUnlockData` and its length `withoutUnlockCount`. So
`withoutUnlockFrameOk` needs the walks only of the actions whose codes appear among the first
`withoutUnlockCount` bytes from `withoutUnlockData` (`ActionSpecs F S C ActOk`). -/

namespace Blanc.Lift.UniswapV4.PositionManager.WithoutUnlockActions

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerEntry ShellLoop ModifyCallHead CallbackActions

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- Where the `actions` bytes of `modifyLiquiditiesWithoutUnlock(bytes,bytes[])` begin in the call
data: past the selector, the offset word read at `4`, and the length word. -/
def withoutUnlockData (cd : Bytes) : U256 :=
  Bytes.toU256 [4] + Bytes.toU256 (cd.sliceD (Bytes.toU256 [4]).toNat 32 0) + Bytes.toU256 [32]

/-- The number of actions `modifyLiquiditiesWithoutUnlock` runs, as its decoder reads it: the
length word of its `actions` argument. -/
def withoutUnlockCount (cd : Bytes) : U256 :=
  Bytes.toU256 (cd.sliceD (Bytes.toU256 [4] + Bytes.toU256 (cd.sliceD (Bytes.toU256 [4]).toNat 32 0)).toNat 32 0)

/-- **The `modifyLiquiditiesWithoutUnlock` arm, from its wrapper, for a request whose codes `ActOk`
admits**: as `ShellLoop.withoutUnlockArm`, with the decoder `157` walked so the loop gets the action
bytes' start and length. -/
theorem withoutUnlockArmOk {ActOk : U256 → Prop} (specs : ActionSpecs F S C ActOk)
    (ok : ∀ j : U256, j.toNat < (withoutUnlockCount F.start.context.calldata).toNat →
      ActOk (actionCode F.start.context.calldata (withoutUnlockData F.start.context.calldata) j))
    {nd : Frame.Run.Node}
    {M : Memory} {W : World} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_0236_c349 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Ahead F S C nd none := by
  dsimp only [t_0236_c349] at hs
  step_spine_all
  refine cpsPre_jump (R := Ahead F S C) (show cert.prog[90]? = some t_14d7_c90 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_14d7_c90] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_14e4_c90] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  clear * - specs ok fmp hs hc hst hm
  dsimp only [t_14f6_c90] at hs
  have hw : nx.start.state.world = nx.start.state.world := rfl
  repeat step_spine_input
  simp only [List.set] at hst
  refine Ahead.enterCall prog157 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  clear * - specs ok fmp hs hc hst hm hw cont
  generalize hoff : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4]).toNat 32 0) = off
    at hst
  dsimp only [t_02b7_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  clear * - specs ok fmp hs hc hst hm hw cont hoff
  dsimp only [t_02c4_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by cb_close)
  intro nx short hs hc hst hm hw
  clear * - specs ok fmp hs hc hst hm hw cont hoff
  dsimp only [t_02d6_c157] at hs
  show Ahead F S C nx ek
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  clear * - specs ok fmp hs hc hst hm hw cont hoff
  dsimp only [t_02e4_c157] at hs
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F S C mid none
  clear * - specs ok fmp hs hc hst hm hw hoff
  generalize hLd : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4] + off).toNat 32 0) = L
    at hst
  generalize hq : Bytes.toU256 [4] + off + Bytes.toU256 [32] = q at hst
  have ok : ∀ j : U256, j.toNat < L.toNat → ActOk (actionCode F.start.context.calldata q j) := by
    rw [← hLd, ← hq, ← hoff]
    exact ok
  simp only [List.set] at hst
  clear * - specs ok fmp hs hc hst hm
  dsimp only [t_1503_c90] at hs
  have hw : mid.start.state.world = mid.start.state.world := rfl
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  clear * - specs ok fmp hs hc hst hm hw
  dsimp only [t_1516_c90] at hs
  repeat step_spine_input
  simp only [List.set] at hst
  refine Ahead.callKeepWith shellQuiet_checked shellMem_checked rfl rfl (by decide +kernel)
    (by decide +kernel) hs hc hst hm ?_
  intro mid out len hc hst hm hs
  obtain ⟨p, q', rfl⟩ := pair_of_length len
  simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.cons_append,
    List.nil_append] at hst
  clear * - specs ok fmp hs hc hst hm
  dsimp only [t_1523_c90] at hs
  have hw : mid.start.state.world = mid.start.state.world := rfl
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  clear * - specs ok fmp hs hc hst hm hw
  dsimp only [t_1554_c90] at hs
  repeat step_spine_input
  refine cpsPre_tstore (R := Ahead F S C) hs hc hst hm ?_
  intro nx hs hc hst hm _
  have hw : nx.start.state.world = nx.start.state.world := rfl
  repeat step_spine_input
  refine Ahead.enterCall (show cert.prog[177]? = some t_376b_c177 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm _ cont
  refine loopWalk specs ok fmp hs hc hst hm ?_
  intro mid M' same _ _ _ _
  exact (cont mid same).ahead_of_quiet shellQuiet_checked (by decide +kernel) (fun _ h => by cases h)

/-- **`modifyLiquiditiesWithoutUnlock`, from the frame's first instruction, for a request whose
codes `ActOk` admits**: every store and spawn of the frame satisfies `S` and `C`, given the walks of
the admitted actions, if every code among the first `withoutUnlockCount` bytes from
`withoutUnlockData` is admitted. The `callbackFrameOk` analogue: serves the additions and removals
headlines' without-unlock entry (a request runs only the actions it names). -/
theorem withoutUnlockFrameOk {ActOk : U256 → Prop} (specs : ActionSpecs F S C ActOk)
    (ok : ∀ j : U256, j.toNat < (withoutUnlockCount F.start.context.calldata).toNat →
      ActOk (actionCode F.start.context.calldata (withoutUnlockData F.start.context.calldata) j))
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      ShellLock.Shell.selector .withoutUnlock)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  fromStart (idx := 349) (by decide +kernel) rfl (by decide) selector long sized hs hc hst hm hw
    fun _ _ _ fmp hs hc hst hm hw => withoutUnlockArmOk specs ok fmp hs hc hst hm hw

end

end Blanc.Lift.UniswapV4.PositionManager.WithoutUnlockActions
