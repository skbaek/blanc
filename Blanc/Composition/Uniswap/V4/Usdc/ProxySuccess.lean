import Blanc.Lift.DelegateCallBoundary
import Blanc.Uniswap.V4.Usdc.BalanceQueryTail
import Blanc.Lift.SpineEnds
import Blanc.Composition.Uniswap.V4.Usdc.AdminMiss
import Blanc.Chain.PlaceRange
import Blanc.Chain.DelegateOperand

/-! # A proxy frame for anyone but the admin finishes only if its implementation did

Goal `blanc-uniswap-line-v1`, the USDC upgraders (step 1 of the upgrader discharge). A frame
running the deployed FiatTokenProxy whose caller is not the admin (as read where it is entered)
and whose calldata selects `changeAdmin`, `upgradeTo`, `upgradeToAndCall` or `balanceOf` reaches
the proxy's `_fallback`. It delegates to the implementation and returns only if the
`DELEGATECALL` resumed with a nonzero flag (`proxy_nonadmin_finish_of_selector`).
-/

namespace Blanc.V4.Usdc.ProxySuccess

open Jaune Blanc.Chain Blanc.Chain.PlaceCarry Blanc.Lift Blanc.Lift.Usdc.Proxy Blanc.V4.Usdc.ProxyWalk

/-! ## 1. Walking in `Ends` through internal calls -/

section

variable {F : Frame.Run.Node} {Q : Prop} {c : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}

/-- **An internal call in `Ends`**: the callee is walked from its entry with the caller's
continuation at hand (`hcont`) for where it returns. -/
theorem Ends.callNextW {idx : Nat} {f : SFunc} {ctx : CallContext} {M : Memory} {W : World}
    {d : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ nx g e, c.prog[idx]? = some g → SFunc.RunPrefix c nx g e →
      (∀ mid, e = some mid → SFunc.RunPrefix c mid f endN) → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq M → nx.start.state.world = W →
      Ends F Q nx e) : Ends F Q nd endN := by
  have facts : ∀ nx, nd.parentNext = some nx → PopBurn [d] nd.start.state nx.start.state →
      nx.start.context = ctx ∧ nx.start.state.stack = rest ∧ nx.start.state.memory.ByteEq M ∧
        nx.start.state.world = W := fun nx hpn pb => by
    have st := pb.stack_eq
    rw [hst, List.singleton_append] at st
    exact ⟨(parentNext_context hpn).1.trans hc, (List.cons.inj st).2.symm,
      fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j), pb.world_eq.trans hw⟩
  cases hs with
  | cut hop hpn => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
  | callHalt d' hg _ hpn pb sub =>
    obtain ⟨h1, h2, h3, h4⟩ := facts _ hpn (by
      have st := pb.stack_eq; rw [hst, List.singleton_append] at st
      cases (List.cons.inj st).1; exact pb)
    exact Ends.cons hpn (k _ _ none hg sub (fun _ h => by cases h) h1 h2 h3 h4)
  | callRet d' _ hg _ hpn pb sub _ cont =>
    obtain ⟨h1, h2, h3, h4⟩ := facts _ hpn (by
      have st := pb.stack_eq; rw [hst, List.singleton_append] at st
      cases (List.cons.inj st).1; exact pb)
    exact Ends.cons hpn (k _ _ _ hg sub (fun _ h => by cases h; exact cont) h1 h2 h3 h4)

/-- A `REVERT` ends the walk: it does not finish the frame. -/
theorem Ends.revert (hs : SFunc.RunPrefix c nd (.last .revert) endN) : Ends F Q nd endN := by
  cases hs with
  | cut hop hpn => exact Ends.last hpn (not_finish_of_revert hop)
  | last hop _ hpn _ => exact Ends.last hpn (not_finish_of_revert hop)

/-- A tree that only reverts: straight-line steps, `JUMPDEST`s and branches, every leaf `REVERT`. -/
def revertOnly : SFunc → Bool
  | .next _ f => revertOnly f
  | .dest f => revertOnly f
  | .branch f g => revertOnly f && revertOnly g
  | .last l => l == .revert
  | _ => false

/-- **A region that only reverts ends the walk.** -/
theorem Ends.of_revertOnly {f : SFunc} (hs : SFunc.RunPrefix c nd f endN)
    (hf : revertOnly f = true) : Ends F Q nd endN := by
  induction hs with
  | cut hop hpn =>
    rename_i x g
    cases g with
    | last l =>
      simp only [revertOnly, beq_iff_eq] at hf
      subst hf
      exact Ends.last hpn (not_finish_of_revert hop)
    | _ => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
  | zero _ _ hpn _ _ ih =>
    simp only [revertOnly, Bool.and_eq_true] at hf
    exact Ends.cons hpn (ih hf.1)
  | succ _ _ _ _ hpn _ _ ih =>
    simp only [revertOnly, Bool.and_eq_true] at hf
    exact Ends.cons hpn (ih hf.2)
  | last hop _ hpn _ =>
    simp only [revertOnly, beq_iff_eq] at hf
    subst hf
    exact Ends.last hpn (not_finish_of_revert hop)
  | next _ _ hpn _ _ ih => exact Ends.cons hpn (ih hf)
  | dest _ hpn _ _ ih => exact Ends.cons hpn (ih hf)
  | _ => simp only [revertOnly, Bool.false_eq_true] at hf

/-- **Any step in `Ends`**, its effect read off the step's run. -/
theorem Ends.nextAny {n : NextOp} {f : SFunc}
    (hs : SFunc.RunPrefix c nd (.next n f) endN)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nd.parentNext = some nx →
      NextOp.Run nd.start.context nd.start.state n nx.start.state → Ends F Q nx endN) :
    Ends F Q nd endN := by
  cases hs with
  | cut hop hpn => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
  | next _ hrun hpn _ hs' => exact Ends.cons hpn (k _ hs' hpn hrun)

/-- **A step whose stack effect is known, in `Ends`**, memory and world kept. -/
theorem Ends.stepW {n : NextOp} {f : SFunc} {ctx : CallContext} {M : Memory} {W : World}
    {st' : List U256} (hs : SFunc.RunPrefix c nd (.next n f) endN) (hc : nd.start.context = ctx)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (eff : ∀ s', NextOp.Run nd.start.context nd.start.state n s' →
      s'.stack = st' ∧ s'.memory = nd.start.state.memory ∧ s'.world = nd.start.state.world)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx → nx.start.state.stack = st' →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → Ends F Q nx endN) :
    Ends F Q nd endN :=
  Ends.nextAny hs fun nx hs' hpn run => by
    obtain ⟨h1, h2, h3⟩ := eff _ run
    exact k nx hs' ((parentNext_context hpn).1.trans hc) h1
      (fun j => (congrArg (fun m => m.byteAt j) h2).trans (hm j)) (h3.trans hw)

end

/-! ## 2. The delegation -/

/-- **The implementation answered**: a node of `F`'s spine, in `F`'s context and entry world, runs
`DELEGATECALL` to the implementation word read at entry with the calldata copied to memory at
`0` as input, and the frame resumed after it with a nonzero flag. The certified prefix retains
the proxy's return tail. -/
def DelegateOK (F : Frame.Run.Node) : Prop :=
  ∃ x ∈ Frame.Run.spine F.run, x.start.context.code.getOp x.start.pc = some (.next (.message .delegatecall)) ∧
    x.start.context = F.start.context ∧ x.start.state.world = F.start.state.world ∧
    (∃ M : Memory, x.start.state.memory.ByteEq
      (M.write 0 (F.start.context.calldata.sliceD 0 F.start.context.calldata.length.toU256.toNat 0))) ∧
    ∃ g rest, x.start.state.stack = g :: implW F.start.context F.start.state.world :: 0 ::
      F.start.context.calldata.length.toU256 :: 0 :: 0 :: rest ∧
      ∃ nx flag, x.parentNext = some nx ∧ nx.start.state.stack = flag :: rest ∧ flag ≠ 0 ∧
        ∃ e, SFunc.RunPrefix cert x (.next (.message .delegatecall) BalanceQuery.proxyTail) e

set_option hygiene false in
/-- The walk relation's instances, in the shape the `cpsPre_*` lemmas unify to. -/
local macro "ends_instances" : tactic => `(tactic|
  (have stepInst : SpineStep (fun nx ek => Ends F (DelegateOK F) nx ek) :=
    inferInstanceAs (SpineStep (Ends F (DelegateOK F)))
   have cutInst : SpineCut (fun nx ek => Ends F (DelegateOK F) nx ek) :=
    inferInstanceAs (SpineCut (Ends F (DelegateOK F)))))

/-- `_delegate`'s body (entry 23; its copies are the same tree). -/
abbrev dtree : SFunc := t_0682_c23

theorem delegate_ends {F nd : Frame.Run.Node} {e : Option Frame.Run.Node} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd dtree e) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = implW F.start.context F.start.state.world :: rest)
    (hw : nd.start.state.world = F.start.state.world) : Ends F (DelegateOK F) nd e := by
  ends_instances
  have hm := Memory.ByteEq.refl nd.start.state.memory
  dsimp only [dtree, t_0682_c23] at hs
  step_spine_input
  step_spine_input
  step_spine_input
  step_spine_input
  refine Ends.nextAny hs fun nx hs' hpn run => ?_
  obtain ⟨hst', hmem', hw'⟩ := step_calldatacopy hst run
  have hc' := (parentNext_context hpn).1.trans hc
  obtain ⟨M, hm⟩ : ∃ M : Memory, nx.start.state.memory.ByteEq (M.write 0
      (F.start.context.calldata.sliceD 0 F.start.context.calldata.length.toU256.toNat 0)) := by
    rw [hmem', hc]
    exact ⟨_, Memory.ByteEq.refl _⟩
  replace hw := hw'.trans hw
  replace hs := hs'
  replace hst := hst'
  replace hc := hc'
  clear hs' hst' hw' hc' hmem' run hpn
  iterate 5 step_spine_input
  refine Ends.nextAny hs fun x hs' hpn run => ?_
  obtain ⟨hst', hmem', hw'⟩ := step_gas run
  rw [hst] at hst'
  replace hm : x.start.state.memory.ByteEq _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hm j)
  replace hw := hw'.trans hw
  replace hc := (parentNext_context hpn).1.trans hc
  replace hs := hs'
  replace hst := hst'
  clear hs' hst' hw' hmem' run hpn
  have hop := hs.headOp_eq
  intro loc fin
  refine Ends.nextAny hs (fun nx hs' hpn run => ?_) loc fin
  obtain ⟨flag, hfl⟩ := NextOp.delegatecall_run_stack hst run
  by_cases hz : flag = 0
  · subst hz
    have hs := hs'
    have hst := hfl
    have hc := (parentNext_context hpn).1.trans hc
    have hm := Memory.ByteEq.refl nx.start.state.memory
    have hw : nx.start.state.world = nx.start.state.world := rfl
    clear hs' hfl
    refine Ends.nextAny hs fun y hs hpn run => ?_
    obtain ⟨hst', -, -⟩ := step_returndatasize run
    rw [hst] at hst'
    have hc := (parentNext_context hpn).1.trans hc
    clear hst run hpn hm hw
    have hm := Memory.ByteEq.refl y.start.state.memory
    have hw : y.start.state.world = y.start.state.world := rfl
    have hst := hst'
    clear hst'
    iterate 2 step_spine_input
    refine Ends.nextAny hs fun z hs hpn run => ?_
    obtain ⟨hst'', -, -⟩ := step_returndatacopy hst run
    have hc := (parentNext_context hpn).1.trans hc
    clear hst run hpn hm hw
    have hm := Memory.ByteEq.refl z.start.state.memory
    have hw : z.start.state.world = z.start.state.world := rfl
    have hst := hst''
    clear hst''
    iterate 5 step_spine_input
    refine cpsPre_branch hs hc hst hm hw (fun _ h0 _ _ _ _ _ => absurd h0 (by decide)) ?_
    intro y _ hs _ _ _ _
    exact Ends.of_revertOnly hs rfl
  · exact Ends.of_true ⟨x, loc.subset (spine_self_mem x), hop, hc, hw, ⟨_, hm⟩, _, _, hst, nx, flag, hpn,
      hfl, hz, _, hs⟩

/-! ## 3. The internal functions on the fallback path -/

section
variable {F : Frame.Run.Node} {Q : Prop} {nd : Frame.Run.Node} {e : Option Frame.Run.Node}
  {ctx : CallContext} {M : Memory} {W : World} {ret : U256} {rest : List U256}

set_option hygiene false in
local macro "ends_inst" : tactic => `(tactic|
  (have stepInst : SpineStep (fun nx ek => Ends F Q nx ek) := inferInstanceAs (SpineStep (Ends F Q))
   have cutInst : SpineCut (fun nx ek => Ends F Q nx ek) := inferInstanceAs (SpineCut (Ends F Q))))

/-- `_admin()` (entry 8) returns the admin word. -/
theorem adminE (hs : SFunc.RunPrefix cert nd t_06a8_c8 e) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, e = some mid → mid.start.context = ctx → mid.start.state.stack = admW ctx W :: rest →
      mid.start.state.world = W → Ends F Q mid e) : Ends F Q nd e := by
  ends_inst
  dsimp only [t_06a8_c8] at hs
  iterate 14 step_spine_input
  refine cpsPre_ret hs hc hst hm hw fun mid he hc hst _ hw => k mid he hc ?_ hw
  rw [hst, adminKey]
  rfl

/-- `_implementation()` (entry 14) returns the implementation word. -/
theorem implE (hs : SFunc.RunPrefix cert nd t_0651_c14 e) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, e = some mid → mid.start.context = ctx → mid.start.state.stack = implW ctx W :: rest →
      mid.start.state.world = W → Ends F Q mid e) : Ends F Q nd e := by
  ends_inst
  dsimp only [t_0651_c14] at hs
  iterate 14 step_spine_input
  refine cpsPre_ret hs hc hst hm hw fun mid he hc hst _ hw => k mid he hc ?_ hw
  rw [hst, implKey]
  rfl

/-- Entry 31 (`Proxy._willFallback`, empty). -/
theorem baseE (hs : SFunc.RunPrefix cert nd t_0777_c31 e) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, e = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.world = W → Ends F Q mid e) : Ends F Q nd e := by
  ends_inst
  dsimp only [t_0777_c31] at hs
  step_spine_input
  exact cpsPre_ret hs hc hst hm hw fun mid he hc hst _ hw => k mid he hc hst hw

/-- `_willFallback()` (entry 22): its admin branch reverts. -/
theorem willFallbackE (hs : SFunc.RunPrefix cert nd t_0576_c22 e) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, e = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.world = W → Ends F Q mid e) : Ends F Q nd e := by
  ends_inst
  dsimp only [t_0576_c22] at hs
  iterate 3 step_spine_input
  refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub cont hc hst hm hw => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[8]? = some t_06a8_c8 from rfl))
  refine adminE sub hc hst hm hw fun mid he hc hst hw => Ends.irr (e := e) ?_
  have hs := cont mid he
  have hm := Memory.ByteEq.refl mid.start.state.memory
  clear cont sub
  dsimp only [t_057e_c22] at hs
  iterate 11 step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun _ _ hs _ _ _ _ => Ends.of_revertOnly hs rfl) ?_
  intro nx _ hs hc hst hm hw
  dsimp only [t_0647_c22] at hs
  iterate 3 step_spine_input
  refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub cont hc hst hm hw => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[31]? = some t_0777_c31 from rfl))
  refine baseE sub hc hst hm hw fun mid he hc hst hw => Ends.irr (e := e) ?_
  have hs := cont mid he
  have hm := Memory.ByteEq.refl mid.start.state.memory
  clear cont sub
  dsimp only [t_064f_c22] at hs
  step_spine_input
  exact cpsPre_ret hs hc hst hm hw fun mid he hc hst _ hw => k mid he hc hst hw

end

/-- **The fallback path ends only after a successful delegation.** -/
theorem fbE {F nd : Frame.Run.Node} {e : Option Frame.Run.Node} {M : Memory} {rest : List U256}
    {j : Nat} (hj : cert.prog[j]? = some t_0682_c23)
    (hs : SFunc.RunPrefix cert nd (fbTree j) e) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = F.start.state.world) : Ends F (DelegateOK F) nd e := by
  ends_instances
  dsimp only [fbTree] at hs
  iterate 3 step_spine_input
  refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub cont hc hst hm hw => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[22]? = some t_0576_c22 from rfl))
  refine willFallbackE sub hc hst hm hw fun mid he hc hst hw => Ends.irr (e := e) ?_
  have hs := cont mid he
  have hm := Memory.ByteEq.refl mid.start.state.memory
  clear cont sub
  iterate 4 step_spine_input
  refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub cont hc hst hm hw => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[14]? = some t_0651_c14 from rfl))
  refine implE sub hc hst hm hw fun mid he hc hst hw => Ends.irr (e := e) ?_
  have hs := cont mid he
  have hm := Memory.ByteEq.refl mid.start.state.memory
  clear cont sub
  iterate 2 step_spine_input
  exact cpsPre_jump hj hs hc hst hm hw fun nx hs hc hst _ hw => delegate_ends hs hc hst hw

/-! ## 4. The admin-only functions, for anyone else -/

/-- The caller is not the admin read at entry, as the proxy compares them. -/
abbrev NotAdmin (F : Frame.Run.Node) : Prop :=
  F.start.context.caller.toU256 ≠ admW F.start.context F.start.state.world &&& mask160

set_option hygiene false in
/-- `ifAdmin` for anyone else: `_admin()`, the comparison, and the jump to the fallback. -/
local macro "if_admin " t1:ident ", " t2:ident ", " tfb:ident ", " n:num ", " j:num : tactic => `(tactic| (
  ends_instances
  dsimp only [$t1:ident] at hs
  iterate 3 step_spine_input
  refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub cont hc hst hm hw => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[8]? = some t_06a8_c8 from rfl))
  refine adminE sub hc hst hm hw fun mid he hc hst hw => Ends.irr (e := e) ?_
  have hs := cont mid he
  have hm := Memory.ByteEq.refl mid.start.state.memory
  clear cont sub
  dsimp only [$t2:ident] at hs
  iterate 9 step_spine_input
  refine cpsPre_branch hs hc hst hm hw
    (fun _ hz _ _ _ _ _ => absurd (cal_of_eq hz (caller_mask _)) hne) ?_
  intro nx _ hs hc hst hm hw
  dsimp only [$tfb:ident] at hs
  iterate 3 step_spine_input
  exact cpsPre_jump (show cert.prog[$n]? = some (fbTree $j) from rfl) hs hc hst hm hw
    fun nx hs hc hst hm hw => fbE (show cert.prog[$j]? = some t_0682_c23 from rfl) hs hc hst hm hw))

section
variable {F nd : Frame.Run.Node} {e : Option Frame.Run.Node} {M : Memory} {st : List U256}

theorem changeAdminE (hs : SFunc.RunPrefix cert nd t_0360_c4 e) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = F.start.state.world) (hne : NotAdmin F) :
    Ends F (DelegateOK F) nd e := by
  if_admin t_0360_c4, t_0368_c4, t_0512_c4, 19, 29

theorem upgradeToE (hs : SFunc.RunPrefix cert nd t_0213_c1 e) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = F.start.state.world) (hne : NotAdmin F) :
    Ends F (DelegateOK F) nd e := by
  if_admin t_0213_c1, t_021b_c1, t_025c_c1, 11, 26

theorem upgradeToAndCallE (hs : SFunc.RunPrefix cert nd t_0268_c2 e)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = F.start.state.world) (hne : NotAdmin F) :
    Ends F (DelegateOK F) nd e := by
  if_admin t_0268_c2, t_0270_c2, t_02fa_c2, 13, 27

variable {x : U256} {rest : List U256}

theorem changeAdminExtE (hs : SFunc.RunPrefix cert nd t_015f_c36 e)
    (hc : nd.start.context = F.start.context) (hst : nd.start.state.stack = x :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = F.start.state.world)
    (hne : NotAdmin F) : Ends F (DelegateOK F) nd e := by
  ends_instances
  dsimp only [t_015f_c36] at hs
  iterate 5 step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun _ _ hs _ _ _ _ => Ends.of_revertOnly hs rfl) ?_
  intro nx _ hs hc hst hm hw
  dsimp only [t_016b_c36] at hs
  iterate 26 step_spine_input
  refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub _ hc hst hm hw => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[4]? = some t_0360_c4 from rfl))
  exact changeAdminE sub hc hst hm hw hne

theorem upgradeToExtE (hs : SFunc.RunPrefix cert nd t_0077_c33 e)
    (hc : nd.start.context = F.start.context) (hst : nd.start.state.stack = x :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = F.start.state.world)
    (hne : NotAdmin F) : Ends F (DelegateOK F) nd e := by
  ends_instances
  dsimp only [t_0077_c33] at hs
  iterate 5 step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun _ _ hs _ _ _ _ => Ends.of_revertOnly hs rfl) ?_
  intro nx _ hs hc hst hm hw
  dsimp only [t_0083_c33] at hs
  iterate 26 step_spine_input
  refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub _ hc hst hm hw => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[1]? = some t_0213_c1 from rfl))
  exact upgradeToE sub hc hst hm hw hne

theorem upgradeToAndCallExtE (hs : SFunc.RunPrefix cert nd t_00ba_c34 e)
    (hc : nd.start.context = F.start.context) (hst : nd.start.state.stack = x :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = F.start.state.world)
    (hne : NotAdmin F) : Ends F (DelegateOK F) nd e := by
  ends_instances
  dsimp only [t_00ba_c34] at hs
  iterate 47 step_spine_input
  refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub _ hc hst hm hw => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[2]? = some t_0268_c2 from rfl))
  exact upgradeToAndCallE sub hc hst hm hw hne

end

/-! ## 5. The dispatcher -/

set_option hygiene false in
/-- One rung of the selector ladder, the side the concrete selector rules out closed. -/
local macro "rung" : tactic => `(tactic|
  ((refine cpsPre_branchTo hs hc hst hm hw (fun nx hz hs hc hst hm hw => ?_)
      (fun nx g hz found hs hc hst hm hw => ?_)) <;> try exact absurd hz (by decide +kernel)))

set_option hygiene false in
/-- Fall through a rung to the next one, at tree `t`. -/
local macro "miss " t:ident : tactic => `(tactic| (
  rung
  dsimp only [$t:ident] at hs
  iterate 4 step_spine_input))

set_option hygiene false in
/-- Take the rung to entry `n` (tree `t`), walked by `l`. -/
local macro "hit " n:num ", " t:ident ", " l:ident : tactic => `(tactic| (
  rung
  cases Option.some.inj (found.symm.trans (show cert.prog[$n]? = some $t from rfl))
  exact $l hs hc hst hm hw hne))

theorem dispatchE {F nd : Frame.Run.Node} {e : Option Frame.Run.Node} {M : Memory}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 e) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = F.start.state.world)
    (hsel : AdminSelector F.start.context ∨ selW F.start.context = 0x70a08231)
    (hne : NotAdmin F) : Ends F (DelegateOK F) nd e := by
  ends_instances
  dsimp only [t_0000_c0] at hs
  iterate 7 step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun nx _ hs hc hst hm hw => ?_)
    (fun nx _ hs hc hst hm hw => ?_)
  · dsimp only [t_000d_c0] at hs
    iterate 11 step_spine_input
    rw [selW_eq] at hst
    rcases hsel with (h | h | h) | h <;> rw [h] at hst
    · miss t_0041_c0
      miss t_004c_c0
      miss t_0057_c0
      hit 36, t_015f_c36, changeAdminExtE
    · hit 33, t_0077_c33, upgradeToExtE
    · miss t_0041_c0
      hit 34, t_00ba_c34, upgradeToAndCallExtE
    · miss t_0041_c0
      miss t_004c_c0
      miss t_0057_c0
      miss t_0062_c0
      rung
      dsimp only [t_006d_c0] at hs
      iterate 3 step_spine_input
      exact cpsPre_jump (show cert.prog[6]? = some (fbTree 23) from rfl) hs hc hst hm hw
        fun nx hs hc hst hm hw => fbE (show cert.prog[23]? = some t_0682_c23 from rfl) hs hc hst hm hw
  · dsimp only [t_006d_c0_1] at hs
    iterate 3 step_spine_input
    exact cpsPre_jump (show cert.prog[7]? = some (fbTree 24) from rfl) hs hc hst hm hw
      fun nx hs hc hst hm hw => fbE (show cert.prog[24]? = some t_0682_c23 from rfl) hs hc hst hm hw

/-- A non-admin frame selecting an admin function or `balanceOf` finishes only after a
successful delegation to the implementation word read at entry. -/
theorem proxy_nonadmin_finish_of_selector {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.Proxy.code)
    (hent : F.start.Entered) (hsel : AdminSelector F.start.context ∨ selW F.start.context = 0x70a08231)
    (hne : NotAdmin F)
    (fin : Frame.rawFinished F.exit = true) : DelegateOK F := by
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check hcode hent.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  exact dispatchE spine rfl hent.stack (Memory.ByteEq.refl _) rfl hsel hne
    (List.suffix_refl _) fin

/-- A non-admin frame selecting an admin function finishes only after a successful delegation. -/
theorem proxy_nonadmin_finish {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.Proxy.code)
    (hent : F.start.Entered) (hsel : AdminSelector F.start.context) (hne : NotAdmin F)
    (fin : Frame.rawFinished F.exit = true) : DelegateOK F :=
  proxy_nonadmin_finish_of_selector hcode hent (.inl hsel) hne fin

/-! ## 6. The child of a successful call ran and finished -/

/-- Recover the actual child and its settled result when a successful call ran bytecode. -/
private theorem success_child_execution {x : Frame.Run.Node} {sp : Spawn} (hsp : nodeSpawn x = some sp)
    (ok : ∃ out g m w sub tr, sp.result = .ok (.success out g m w sub tr))
    (notPre : ∀ p pc, step x.start = .ok (.spawn sp.child p pc) → ∀ a,
      sp.child.message.codeAddress = some a → sp.child.message.disablePrecompiles = false →
      ¬ sp.child.message.context.block.rules.isPrecompile a) :
    ∃ G p pc, childNode? x = some G ∧ step x.start = .ok (.spawn sp.child p pc) ∧
      enter sp.child = .run G.start ∧ Frame.rawFinished G.exit = true ∧
      (G.exit >>= settle sp.child) = sp.result := by
  obtain ⟨out, g, m, w, sub, tr, hres⟩ := ok
  rcases x with ⟨r, ex, t⟩
  have done_absurd : ∀ {f : Frame} {res : Except Fault Frame.Result}, enter f = .done res →
      (∀ a, f.message.codeAddress = some a → f.message.disablePrecompiles = false →
        ¬ f.message.context.block.rules.isPrecompile a) →
      res = .ok (.success out g m w sub tr) → False := by
    intro f res he hp hr
    subst hr
    unfold enter enterWith at he
    dsimp only at he
    split at he
    · cases he
    · split at he
      · rename_i a ha
        split at he
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
          exact hp a ha hc.1 hc.2
        · cases he
      · cases he
  cases t with
  | callDone hs he _ _ =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    exact (done_absurd he (notPre _ _ hs) hres).elim
  | callDoneEnd hs he _ =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    exact (done_absurd he (notPre _ _ hs) hres).elim
  | callRan hs he ct _ _ =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    exact ⟨_, _, _, rfl, hs, he,
      Frame.finished_of_settlementCommits (Frame.settlementCommits_iff.mpr ⟨_, _, _, _, _, _, hres⟩), rfl⟩
  | callRanEnd hs he ct _ =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    exact ⟨_, _, _, rfl, hs, he,
      Frame.finished_of_settlementCommits (Frame.settlementCommits_iff.mpr ⟨_, _, _, _, _, _, hres⟩), rfl⟩
  | _ => simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at hsp

/-- A successful non-precompile call ran a child that finished. -/
theorem success_child_finished {x : Frame.Run.Node} {sp : Spawn} (hsp : nodeSpawn x = some sp)
    (ok : ∃ out g m w sub tr, sp.result = .ok (.success out g m w sub tr))
    (notPre : ∀ p pc, step x.start = .ok (.spawn sp.child p pc) → ∀ a,
      sp.child.message.codeAddress = some a → sp.child.message.disablePrecompiles = false →
      ¬ sp.child.message.context.block.rules.isPrecompile a) :
    ∃ G p pc, childNode? x = some G ∧ step x.start = .ok (.spawn sp.child p pc) ∧
      enter sp.child = .run G.start ∧ Frame.rawFinished G.exit = true := by
  obtain ⟨G, p, pc, child, step, entered, finished, -⟩ := success_child_execution hsp ok notPre
  exact ⟨G, p, pc, child, step, entered, finished⟩

/-- The delegate site and the actual entered child of a finished proxy frame. -/
structure DelegateRun (F : Frame.Run.Node) (t : Address) where
  site : Frame.Run.Node
  resumed : Frame.Run.Node
  child : Frame.Run.Node
  spawn : Spawn
  gas : U256
  rest : List U256
  flag : U256
  tailEnd : Option Frame.Run.Node
  site_mem : site ∈ Frame.Run.spine F.run
  rules : site.start.context.block.rules.stateGas = none
  next : site.parentNext = some resumed
  args : site.start.state.stack = gas :: t.toU256 :: 0 ::
    F.start.context.calldata.length.toU256 :: 0 :: 0 :: rest
  stack : resumed.start.state.stack = flag :: rest
  success : flag ≠ 0
  walk : SFunc.RunPrefix cert site (.next (.message .delegatecall) BalanceQuery.proxyTail) tailEnd
  spawned : nodeSpawn site = some spawn
  childAt : childNode? site = some child
  kind : spawn.child.message.kind = .call
  entered : child.start.Entered
  committed : Frame.rawFinished child.exit = true
  settled : (child.exit >>= settle spawn.child) = spawn.result
  recipient : child.start.context.recipient = F.start.context.recipient
  block : child.start.context.block = F.start.context.block
  calldata : child.start.context.calldata = F.start.context.calldata
  state : child.start.state.world.state = F.start.state.world.state
  code : child.start.context.code = F.start.state.world.state.getCode t

/-- Recover the delegated bytecode frame, including its input and exact settlement. -/
theorem delegate_run {F : Frame.Run.Node} (delegated : DelegateOK F)
    (hent : F.start.Entered) (rules : F.start.context.block.rules.stateGas = none) {t : Address}
    (himpl : implW F.start.context F.start.state.world = t.toU256)
    (notPre : ¬ F.start.context.block.rules.isPrecompile t)
    (hnd : ¬ isValidDelegation (F.start.state.world.state.getCode t)) :
    Nonempty (DelegateRun F t) := by
  obtain ⟨x, hx, hop, hcx, hwx, ⟨M, hm⟩, g, rest, hst, nx, flag, hpn, hfl, hz, tail, walk⟩ :=
    delegated
  have rx : x.start.context.block.rules.stateGas = none := by rw [hcx]; exact rules
  rw [himpl] at hst
  obtain ⟨sp, hsp, -, hrecipient, hcd, out, gl, mt, w, sub, tr, hres⟩ :=
    delegatecallNode_success hop hpn rx hst hfl hz
  have spawnStep : ∀ p pc, step x.start = .ok (.spawn sp.child p pc) →
      MessageOp.step x.start.context x.start.state .delegatecall = .spawn sp.child p := fun p pc hs => by
    obtain ⟨op, hop', ho⟩ := spawn_opcode hs
    change x.start.context.code.getOp x.start.pc = _ at hop'
    rw [hop] at hop'
    cases hop'
    exact ho
  have codeAddr : ∀ p pc, step x.start = .ok (.spawn sp.child p pc) →
      sp.child.message.codeAddress = some t := fun p pc hs =>
    delegatecall_spawn_codeAddress rx hst (by rw [hwx]) hnd (spawnStep p pc hs)
  obtain ⟨G, p, pc, hG, hstep, henter, hfinG, settled⟩ :=
    success_child_execution hsp ⟨_, _, _, _, _, _, hres⟩ fun p pc hs a ha _ => by
      rw [Option.some.inj (ha.symm.trans (codeAddr p pc hs))]
      rw [(MessageOp.step_spawn_context (spawnStep p pc hs)).1, hcx]
      exact notPre
  have hentG : G.start.Entered := by
    obtain ⟨u, hu, hfs, rfl⟩ := Blanc.Chain.PlaceCarry.visitIn_child (Blanc.Chain.PlaceCarry.visitIn_self F) hx hG
    exact Frame.Run.visits_entered F.run hent hu hfs
  obtain ⟨-, hcodeG⟩ := delegate_spawn_route hstep rx (.inl hop)
  have hctxG := Frame.enter_run_context henter
  obtain ⟨kind, noTransfer, block⟩ := delegatecall_spawn_fields rx (spawnStep p pc hstep)
  have state := (call_entry_world _ _ _ _ _ hstep kind (.inl noTransfer) henter).1
  have hlen : (Nat.toU256 F.start.context.calldata.length).toNat = F.start.context.calldata.length := by
    rw [U256.toNat_toU256]
    exact Nat.mod_eq_of_lt hent.calldata
  have hcdG : G.start.context.calldata = F.start.context.calldata := by
    rw [hctxG, hcd, Memory.read_eq_map]
    have hw' : ∀ k, x.start.state.memory.byteAt (U256.toNat 0 + k) =
        (M.write 0 (F.start.context.calldata.sliceD 0
          (Nat.toU256 F.start.context.calldata.length).toNat 0)).byteAt (0 + k) := fun k => hm _
    simp only [hw', ← Memory.read_eq_map, hlen]
    have hsl : F.start.context.calldata.sliceD 0 F.start.context.calldata.length 0 =
        F.start.context.calldata := by
      unfold List.sliceD
      rw [List.drop_zero, List.takeD_eq_take 0 (Nat.le_refl _), List.take_length]
    rw [hsl]
    exact Memory.read_write_exact _ _ _
  have hcodeG' : G.start.context.code = F.start.state.world.state.getCode t := by
    rw [hctxG, hcodeG t (codeAddr _ _ hstep), hwx]
  exact ⟨{
    site := x
    resumed := nx
    child := G
    spawn := sp
    gas := g
    rest := rest
    flag := flag
    tailEnd := tail
    site_mem := hx
    rules := rx
    next := hpn
    args := hst
    stack := hfl
    success := hz
    walk := walk
    spawned := hsp
    childAt := hG
    kind := kind
    entered := hentG
    committed := hfinG
    settled := settled
    recipient := (congrArg CallContext.recipient hctxG).trans
      (hrecipient.trans (congrArg CallContext.recipient hcx))
    block := (congrArg CallContext.block hctxG).trans (block.trans (congrArg CallContext.block hcx))
    calldata := hcdG
    state := state.trans (congrArg World.state hwx)
    code := hcodeG' }⟩

/-- **With (M): a proxy frame selecting an admin function finishes only for the admin**, with the
implementation `t` no precompile under the frame's own fork (`proxy_caller_admin` asks it under
every rule set). -/
theorem proxy_caller_admin_at {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.Proxy.code)
    (hent : F.start.Entered) (rules : F.start.context.block.rules.stateGas = none)
    (hsel : AdminSelector F.start.context) (fin : Frame.rawFinished F.exit = true) {t : Address}
    (himpl : implW F.start.context F.start.state.world = t.toU256)
    (notPre : ¬ F.start.context.block.rules.isPrecompile t)
    (hnd : ¬ isValidDelegation (F.start.state.world.state.getCode t))
    (miss : ∀ G : Frame.Run.Node, G.start.Entered →
      G.start.context.code = F.start.state.world.state.getCode t → AdminSelector G.start.context →
      Frame.rawFinished G.exit = false) :
    F.start.context.caller.toU256 = admW F.start.context F.start.state.world &&& mask160 := by
  by_contra hne
  obtain ⟨run⟩ := delegate_run (proxy_nonadmin_finish hcode hent hsel hne fin) hent rules himpl notPre hnd
  have hselG : AdminSelector run.child.start.context := by
    unfold AdminSelector selW at hsel ⊢
    rw [run.calldata]
    exact hsel
  have hfinG := run.committed
  rw [miss run.child run.entered run.code hselG] at hfinG
  cases hfinG

/-- **With (M): a proxy frame selecting an admin function finishes only for the admin.** The
implementation word at entry is `t`, a precompile under no fork's rules, whose code at entry is no
delegation designator; and no frame entered fresh running
`t`'s code at the call finishes on an admin selector. Then the caller is the admin word read at
entry. -/
theorem proxy_caller_admin {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.Proxy.code)
    (hent : F.start.Entered) (rules : F.start.context.block.rules.stateGas = none)
    (hsel : AdminSelector F.start.context) (fin : Frame.rawFinished F.exit = true) {t : Address}
    (himpl : implW F.start.context F.start.state.world = t.toU256)
    (notPre : ∀ rules : ForkRules, ¬ rules.isPrecompile t)
    (hnd : ¬ isValidDelegation (F.start.state.world.state.getCode t))
    (miss : ∀ G : Frame.Run.Node, G.start.Entered →
      G.start.context.code = F.start.state.world.state.getCode t → AdminSelector G.start.context →
      Frame.rawFinished G.exit = false) :
    F.start.context.caller.toU256 = admW F.start.context F.start.state.world &&& mask160 :=
  proxy_caller_admin_at hcode hent rules hsel fin himpl (notPre _) hnd miss

end Blanc.V4.Usdc.ProxySuccess
