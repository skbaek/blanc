import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerModifyCall

/-! # The increase's maximum check, its comparisons kept

The helper at `0x57de` (entry 296, `validateMaxIn(delta, amount0Max, amount1Max)`) checks each
amount of the delta: when the amount's `int128` value is negative, its negation (checked against
`int256`'s minimum by `0x3e06`, entry 150) must not exceed the maximum's low 128 bits. `validate296R`
walks it and hands its continuation exactly these comparisons, in the words the code compares.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerSlippage

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall HandlerModifyCall TailKit

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}

/-- **The negation at `0x3e06`, its value kept**: it reverts on `int256`'s minimum and returns
`0 - a` otherwise. -/
theorem neg150R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {a ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_3e06_c150 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = (Bytes.toU256 [] - a) :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → R mid none) :
    R nd ek := by
  dsimp only [t_3e06_c150] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2bd1_c150] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[220]? = some t_2b92_c220 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_2b92_c220] at hs
    step_spine_all
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩
  intro nx _ hs hc hst hm hw
  dsimp only [t_3e2e_c150] at hs
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  exact TailWalk.irr (k mid same hc hst hm hw)

/-- **The tail at `0x5803` (entry 72), its condition kept**: it returns only when `c0 = 0`. -/
theorem path72R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {c0 x y ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_5803_c72 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = c0 :: x :: y :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → c0 = 0 → R mid none) :
    R nd ek := by
  dsimp only [t_5803_c72] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx z hs hc hst hm hw
    dsimp only [t_5808_c72] at hs
    step_spine_all
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact TailWalk.irr (k mid same hc hst hm hw z)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_580b_c72] at hs
    step_spine_all
    refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine neg150E hs hc hst hm hw ?_
    intro mid v same hc hst hm hw
    have hs := cont mid same
    refine TailWalk.irr (e := ek) ?_
    dsimp only [t_4222_c72] at hs
    step_spine_all
    refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[152]? = some t_581b_c152 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    dsimp only [t_581b_c152] at hs
    step_spine_all
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont mid same
    refine TailWalk.irr (e := ek) ?_
    dsimp only [t_1028_c72] at hs
    step_spine_all
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩
/-- **The middle at `0x57f4` (entry 71), its comparisons kept**: it returns only when `c0 = 0` and,
if `a3` is negative (signed), `0 - a3`'s low 128 bits do not exceed `a4`'s. -/
theorem path71R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {c0 a1 a2 a3 a4 ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_57f4_c71 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = c0 :: a1 :: a2 :: a3 :: a4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → c0 = 0 →
      (a3.sltCheck (Bytes.toU256 []) ≠ 0 →
        (a4.and mask128).ltCheck (((Bytes.toU256 [] - a3).and mask128).and mask128) = 0) →
      R mid none) :
    R nd ek := by
  dsimp only [t_57f4_c71] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx z0 hs hc hst hm hw
    dsimp only [t_57f9_c71] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      refine path72R hs hc hst hm hw ?_
      intro mid same hc hst hm hw z1
      exact TailWalk.irr (k mid same hc hst hm hw z0 fun h => absurd z1 h)
    · intro nx n1 hs hc hst hm hw
      dsimp only [t_585e_c71] at hs
      step_spine_all
      refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
      intro nx ek' hs hc hst hm hw cont
      refine neg150R hs hc hst hm hw ?_
      intro mid same hc hst hm hw
      have hs := cont mid same
      refine TailWalk.irr (e := ek) ?_
      dsimp only [t_587a_c71] at hs
      step_spine_all
      refine cpsPre_jump (show cert.prog[72]? = some t_5803_c72 from rfl) hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      refine path72R hs hc hst hm hw ?_
      intro mid same hc hst hm hw z1
      exact TailWalk.irr (k mid same hc hst hm hw z0 fun _ => z1)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5895_c71] at hs
    step_spine_all
    refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    refine neg150E hs hc hst hm hw ?_
    intro mid v same hc hst hm hw
    have hs := cont mid same
    refine TailWalk.irr (e := ek) ?_
    dsimp only [t_58b3_c71] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[151]? = some t_1028_c151 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_1028_c151] at hs
    step_spine_all
    exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩, by decide +kernel⟩

/-- **The increase's maximum check at `0x57de`, its comparisons kept**: on the delta `a` and the
maxima `b`, `c`, it returns only when, for each amount whose `int128` value is negative (signed), the
low 128 bits of its negation do not exceed the maximum's (unsigned); otherwise it reverts. -/
theorem validate296R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {a b c ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_57de_c296 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: c :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W →
      ((amt1 (amt0 a)).sltCheck (Bytes.toU256 []) ≠ 0 →
        (b.and mask128).ltCheck ((Bytes.toU256 [] - amt1 (amt0 a)).and mask128) = 0) →
      ((amt1 a).sltCheck (Bytes.toU256 []) ≠ 0 →
        (c.and mask128).ltCheck (((Bytes.toU256 [] - amt1 a).and mask128).and mask128) = 0) →
      R mid none) :
    R nd ek := by
  dsimp only [t_57de_c296] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx z0 hs hc hst hm hw
    simp only [List.set] at hst
    refine path71R hs hc hst hm hw ?_
    intro mid same hc hst hm hw _ p1
    exact TailWalk.irr (k mid same hc hst hm hw (fun h => absurd z0 h) p1)
  intro nx n0 hs hc hst hm hw
  dsimp only [t_58f7_c296] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine neg150R hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_5912_c296] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[71]? = some t_57f4_c71 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  simp only [List.set] at hst
  refine path71R hs hc hst hm hw ?_
  intro mid same hc hst hm hw z1 p1
  exact TailWalk.irr (k mid same hc hst hm hw (fun _ => z1) p1)

end

/-! ### The checks, as facts about a frame

What the decrease, the increase and the mint hand their return nodes: the manager's call and reply
(`ModReply`) and the slippage comparison the code made on the reply. -/

/-- **The principal delta**: the manager's reply words `v2` (the caller's delta) less `v1` (the fees
accrued), amount by amount, packed (`delta145`). -/
def principal (v1 v2 : U256) : U256 := packDelta (amt0 v2 - amt0 v1) (amt1 v2 - amt1 v1)

/-- **Both amounts of `v2 - v1` fit `int128`** (`delta145`'s two range checks). -/
def PrincipalFits (v1 v2 : U256) : Prop :=
  amt1 (amt0 v2 - amt0 v1) = amt0 v2 - amt0 v1 ∧ amt1 (amt1 v2 - amt1 v1) = amt1 v2 - amt1 v1

/-- **`validateMinOut(d, b, c)` passed** (`minima146`), in the words it compares: each amount of `d`
is non-negative as an `int128`, and its low 128 bits are at least the minimum's (unsigned). -/
def MinOut (d b c : U256) : Prop :=
  (amt1 (amt0 d)).sltCheck (Bytes.toU256 []) = 0 ∧
    ((mask128.and (amt0 d)).and mask128).ltCheck (b.and mask128) = 0 ∧
    (amt1 (amt1 d)).sltCheck (Bytes.toU256 []) = 0 ∧
    ((mask128.and (amt1 d)).and mask128).ltCheck (c.and mask128) = 0

/-- **`validateMaxIn(d, b, c)` passed** (`validate296`), in the words it compares: each amount of `d`
that is negative as an `int128` has a negation whose low 128 bits do not exceed the maximum's
(unsigned). -/
def MaxIn (d b c : U256) : Prop :=
  ((amt1 (amt0 d)).sltCheck (Bytes.toU256 []) ≠ 0 →
      (b.and mask128).ltCheck ((Bytes.toU256 [] - amt1 (amt0 d)).and mask128) = 0) ∧
    ((amt1 d).sltCheck (Bytes.toU256 []) ≠ 0 →
      (c.and mask128).ltCheck (((Bytes.toU256 [] - amt1 d).and mask128).and mask128) = 0)

/-- **A decrease of token `x0` by liquidity `x1` with minima `x2`, `x3` and hook data `x4`/`x5`,
checked**: after a check's node for `x0`, the manager's `modifyLiquidity` call (with `0 - x1`)
succeeded with a reply whose principal delta fits and passes the minima. -/
def DecreaseChecked (F : Frame.Run.Node) (x0 x1 x2 x3 x4 x5 : U256) : Prop :=
  ∃ g, GuardAt F g x0 ∧ ∃ v1 v2, ModReply F g (Bytes.toU256 [] - x1) x0 x4 x5 v1 v2 ∧
    PrincipalFits v1 v2 ∧ MinOut (principal v1 v2) x2 x3

/-- **An increase of token `x0` by liquidity `x1` with maxima `x2`, `x3` and hook data `x4`/`x5`,
checked**: after a check's node for `x0`, the manager's `modifyLiquidity` call (with `x1`)
succeeded with a reply whose principal delta fits and passes the maxima. -/
def IncreaseChecked (F : Frame.Run.Node) (x0 x1 x2 x3 x4 x5 : U256) : Prop :=
  ∃ g, GuardAt F g x0 ∧ ∃ v1 v2, ModReply F g x1 x0 x4 x5 v1 v2 ∧
    PrincipalFits v1 v2 ∧ MaxIn (principal v1 v2) x2 x3

end Blanc.Lift.UniswapV4.PositionManager.HandlerSlippage
