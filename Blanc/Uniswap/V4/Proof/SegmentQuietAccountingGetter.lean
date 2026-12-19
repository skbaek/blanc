import Blanc.Uniswap.V4.Proof.SegmentQuietAccountingSpine
import Blanc.Lift.UniswapV4.PoolManager.Lift
import Blanc.Lift.UniswapV4.PoolManager.Layout
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers
import Blanc.Lift.UniswapV4.PoolManager.CodeBridge
import Blanc.Uniswap.V4.Proof.SolvencyInterface

/-! Read-only native spine for the deployed manager's supportsInterface selector. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- The deployed manager dispatches this selector to supportsInterface(bytes4). -/
def SupportsInterfaceSelector (ctx : CallContext) : Prop :=
  Blanc.Lift.UniswapV4.PoolManager.calldataWord ctx.calldata 0 >>> 0xe0 = Nat.toU256 0x01ffc9a7

private def interfaceReturnTarget (k : Nat) : Bool := k == 43

private theorem interfaceReturn_readOnly (k : Nat) (g : SFunc) (hk : interfaceReturnTarget k = true)
    (hg : cert.prog[k]? = some g) : readOnlyTree interfaceReturnTarget g = true := by
  have he : k = 43 := beq_iff_eq.mp hk
  subst k
  rw [show cert.prog[43]? = some t_2ca0_c43 from rfl, Option.some.injEq] at hg
  subst g
  decide +kernel

private theorem readOnly_next {nd : Frame.Run.Node} {op : NextOp} {tail : SFunc} {ctx : CallContext}
    (hs : SFunc.RunSpine cert nd (.next op tail) none) (hc : nd.start.context = ctx)
    (hread : nextReadOnly op = true)
    (k : ∀ nx, NextOp.Run ctx nd.start.state op nx.start.state → nx.start.context = ctx →
      SFunc.RunSpine cert nx tail none → ReadOnlySpine nx) : ReadOnlySpine nd := by
  cases hs with
  | next hop hr hpn _ htail =>
    exact ReadOnlySpine.prepend_next hop hpn hr hread
      (k _ (hc ▸ hr) ((Blanc.Lift.UniswapV4.PoolManager.parentNext_context hpn).trans hc) htail)

private theorem readOnly_branch {nd : Frame.Run.Node} {f g : SFunc} {ctx : CallContext}
    {d w : U256} {stack : List U256}
    (hs : SFunc.RunSpine cert nd (.branch f g) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: stack)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine cert nx f none → nx.start.context = ctx →
      nx.start.state.stack = stack → ReadOnlySpine nx)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine cert nx g none → nx.start.context = ctx →
      nx.start.state.stack = stack → ReadOnlySpine nx) : ReadOnlySpine nd := by
  cases hs with
  | zero _ hop hpn hb hf =>
    have h := hst.symm.trans (PopBurn.stack_eq hb)
    obtain ⟨hz, htail⟩ := List.cons.inj (List.cons.inj h).2
    exact ReadOnlySpine.prepend hop hpn (PopBurn.world_eq hb) (by intro he; cases he)
      (by intro _ he; cases he) (kz _ hz hf ((Blanc.Lift.UniswapV4.PoolManager.parentNext_context hpn).trans hc) htail.symm)
  | succ _ _ hnz hop hpn hb hg =>
    have h := hst.symm.trans (PopBurn.stack_eq hb)
    obtain ⟨hw, htail⟩ := List.cons.inj (List.cons.inj h).2
    exact ReadOnlySpine.prepend hop hpn (PopBurn.world_eq hb) (by intro he; cases he)
      (by intro _ he; cases he)
      (knz _ (fun he => hnz (hw.symm.trans he)) hg ((Blanc.Lift.UniswapV4.PoolManager.parentNext_context hpn).trans hc) htail.symm)

private theorem readOnly_branchTo_taken {nd : Frame.Run.Node} {f : SFunc} {k : Nat}
    {d w : U256} {stack : List U256}
    (hs : SFunc.RunSpine cert nd (.branchTo f k) none)
    (hst : nd.start.state.stack = d :: w :: stack) (hnz : w ≠ 0)
    (body : ∀ nx g, cert.prog[k]? = some g → SFunc.RunSpine cert nx g none → ReadOnlySpine nx) :
    ReadOnlySpine nd := by
  cases hs with
  | toZero _ _ _ hb _ =>
    exact (hnz (List.cons.inj (List.cons.inj (hst.symm.trans (PopBurn.stack_eq hb))).2).1).elim
  | toSucc _ _ _ hg hop hpn hb hr =>
    exact ReadOnlySpine.prepend hop hpn (PopBurn.world_eq hb) (by intro he; cases he)
      (by intro _ he; cases he) (body _ _ hg hr)

private theorem readOnly_dest {nd : Frame.Run.Node} {tail : SFunc} {ctx : CallContext} {stack : List U256}
    (hs : SFunc.RunSpine cert nd (.dest tail) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = stack)
    (k : ∀ nx, SFunc.RunSpine cert nx tail none → nx.start.context = ctx →
      nx.start.state.stack = stack → ReadOnlySpine nx) : ReadOnlySpine nd := by
  cases hs with
  | dest hop hpn hb hr =>
    exact ReadOnlySpine.prepend hop hpn (Burn.world_eq hb) (by intro he; cases he)
      (by intro _ he; cases he)
      (k _ hr ((Blanc.Lift.UniswapV4.PoolManager.parentNext_context hpn).trans hc) ((Burn.stack_eq hb).trans hst))

local syntax "getter_step " term : tactic

open Lean in
macro_rules
  | `(tactic| getter_step $e) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let nx := mkIdent `nx
    let hrun := mkIdent `hrun
    `(tactic|
      (apply readOnly_next $hs $hc rfl; intro $nx $hrun $hc $hs; have $hst := $e))

private theorem interfaceSelector_dispatch {nd : Frame.Run.Node} {ctx : CallContext}
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hsel : SupportsInterfaceSelector ctx) :
    ReadOnlySpine nd := by
  dsimp only [t_0000_c0] at hs
  getter_step (step_push hrun).1.trans (by rw [hst])
  getter_step (step_dup (by rw [hst]; rfl) hrun).1.trans (by rw [hst])
  getter_step (step_push hrun).1.trans (by rw [hst])
  getter_step (step_mstore hst hrun).1
  getter_step (step_push hrun).1.trans (by rw [hst])
  getter_step (step_calldatasize hrun).1.trans (by rw [hst])
  getter_step (step_binary (op := .lt) rfl hst hrun).1
  getter_step (step_unary (op := .iszero) rfl hst hrun).1
  getter_step (step_push hrun).1.trans (by rw [hst])
  refine readOnly_branch hs hc hst (fun nx _ hs hc hst => ?_) (fun nx _ hs hc hst => ?_)
  · exact readOnlySpine_of_tree interfaceReturn_readOnly hs (by decide +kernel)
  · dsimp only [t_0012_c0] at hs
    apply readOnly_dest hs hc hst
    intro nx hs hc hst
    getter_step (step_push hrun).1.trans (by rw [hst])
    getter_step (step_calldataload hst hrun).1
    getter_step (step_push hrun).1.trans (by rw [hst])
    getter_step (step_binary_shift (op := .shr) rfl hst hrun).1
    have hword : (Bytes.toU256 (ctx.calldata.sliceD 0 32 0)) >>> 0xe0 = Nat.toU256 0x01ffc9a7 := hsel
    change nx.start.state.stack = (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> 0xe0) :: _ at hst
    rw [hword] at hst
    getter_step (step_swap hst (by rfl) hrun).1
    norm_stack hst
    getter_step (step_dup (by rw [hst]; rfl) hrun).1.trans (by rw [hst])
    getter_step (step_push hrun).1.trans (by rw [hst])
    getter_step (step_binary (op := .eq) rfl hst hrun).1
    getter_step (step_push hrun).1.trans (by rw [hst])
    refine readOnly_branch hs hc hst (fun nx _ hs hc hst => ?_) (fun _ hnz _ _ _ => ?_)
    · dsimp only [t_0023_c0] at hs
      getter_step (step_pop hst hrun).1
      getter_step (step_dup (by rw [hst]; rfl) hrun).1.trans (by rw [hst])
      getter_step (step_push hrun).1.trans (by rw [hst])
      getter_step (step_binary (op := .eq) rfl hst hrun).1
      getter_step (step_push hrun).1.trans (by rw [hst])
      refine readOnly_branchTo_taken hs hst (by decide +kernel) (fun nx g hg hbody => ?_)
      rw [show cert.prog[207]? = some t_2c16_c207 from rfl, Option.some.injEq] at hg
      subst g
      exact readOnlySpine_of_tree interfaceReturn_readOnly hbody (by decide +kernel)
    · exact (hnz (by decide +kernel)).elim

/-- Every successful deployed supportsInterface frame has unchanged worlds and no hashes or
child messages at any of its spine nodes. -/
theorem supportsInterface_readOnlySpine {F : Frame.Run.Node} (hF : ManagerFrame F)
    (hfinished : Frame.rawFinished F.exit = true) (hsel : SupportsInterfaceSelector F.start.context) :
    ReadOnlySpine F := by
  rcases F with ⟨r, out, run⟩
  cases out with
  | error => cases hfinished
  | ok ex =>
    cases ex with
    | halted | reverted => cases hfinished
    | finished out s =>
      have hcode : r.context.code = Blanc.Lift.UniswapV4.PoolManager.code := hF.code.trans code_eq_managerCode.symm
      obtain ⟨f, hf, hrun⟩ :=
        lift_sound_spine cert_check (cert_law _) hcode hF.entered.pc (by trivial) run
      rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at hf
      subst f
      apply interfaceSelector_dispatch hrun rfl
      · exact hF.entered.stack
      · exact hsel

end Blanc.V4.Proof
