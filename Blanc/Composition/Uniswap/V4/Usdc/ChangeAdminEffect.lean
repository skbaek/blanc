import Blanc.Composition.Uniswap.V4.Usdc.ProxySuccess
import Blanc.Chain.DeletionWord
import Blanc.Chain.CodeHistoryRoute
import Blanc.Chain.SpawnFinished

/-! # A finished `changeAdmin` from the admin sets the admin word to its argument

Goal `blanc-uniswap-line-v1`, the USDC upgraders (the death-implies-home carry). A frame running
the deployed FiatTokenProxy whose caller is the admin read at entry and whose calldata selects
`changeAdmin` finishes only after an `SSTORE` on its spine (`changeAdmin_stores`, a walk of the
certified lift in `Ends`: the dispatcher, `ifAdmin`, the zero-address check and `_setAdmin`; the
fallback side of `ifAdmin` ends only after a delegation, which the guard forbids the admin). From
that store on, every store of the frame writes the admin word with the call's argument and the
frame spawns nothing (`ProxyWalk.proxy_frame`), so the frame exits with the admin word the
argument (`changeAdmin_effect`).
-/

namespace Blanc.V4.Usdc.ChangeAdminEffect

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.Proxy Blanc.V4.Usdc.ProxyWalk
  Blanc.V4.Usdc.ProxySuccess Blanc.V4.Headline

/-- **The frame stored**: a node of its spine runs `SSTORE` and the frame went on after it. -/
def Stores (F : Frame.Run.Node) : Prop :=
  ∃ x ∈ Frame.Run.spine F.run, ∃ nx, IsSStoreNode x ∧ x.parentNext = some nx

/-- What the walk shows a finished frame did: it stored, or it delegated successfully. -/
abbrev StoreOrDelegate (F : Frame.Run.Node) : Prop := Stores F ∨ DelegateOK F

/-! ## 1. Walking without stack facts -/

section
variable {F : Frame.Run.Node} {Q : Prop} {c : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}

theorem Ends.mono' {Q' : Prop} (h : Ends F Q nd endN) (f : Q → Q') : Ends F Q' nd endN :=
  fun loc fin => f (h loc fin)

theorem Ends.destAny {f : SFunc} (hs : SFunc.RunPrefix c nd (.dest f) endN)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → Ends F Q nx endN) : Ends F Q nd endN := by
  cases hs with
  | cut hop hpn => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
  | dest _ hpn _ hs' => exact Ends.cons hpn (k _ hs')

theorem Ends.callAny {idx : Nat} {f : SFunc} (hs : SFunc.RunPrefix c nd (.callNext idx f) endN)
    (k : ∀ nx g e, c.prog[idx]? = some g → SFunc.RunPrefix c nx g e → Ends F Q nx e) :
    Ends F Q nd endN := by
  cases hs with
  | cut hop hpn => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
  | callHalt d' hg _ hpn _ sub => exact Ends.cons hpn (k _ _ none hg sub)
  | callRet d' _ hg _ hpn _ sub _ _ => exact Ends.cons hpn (k _ _ _ hg sub)

/-- **An `SSTORE` the frame goes on after** ends the walk with `Stores`. -/
theorem Ends.sstore {f : SFunc} (hs : SFunc.RunPrefix c nd (.next (.plain .sstore) f) endN) :
    Ends F (StoreOrDelegate F) nd endN := by
  cases hs with
  | cut hop hpn => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
  | next hAt hRun hpn hstep _ =>
    exact fun loc _ => .inl ⟨nd, loc.subset (spine_self_mem nd), _,
      (isSStore_of_runSpine_sstore hAt hRun hpn hstep).1, hpn⟩

end

set_option hygiene false in
/-- One step of a region walked without stack facts. -/
local macro "any_step" : tactic => `(tactic|
  first
  | refine Ends.nextAny hs fun nx hs _ _ => ?_
  | refine Ends.destAny hs fun nx hs => ?_)

set_option hygiene false in
local macro "ends_instances" : tactic => `(tactic|
  (have stepInst : SpineStep (fun nx ek => Ends F (StoreOrDelegate F) nx ek) :=
    inferInstanceAs (SpineStep (Ends F (StoreOrDelegate F)))
   have cutInst : SpineCut (fun nx ek => Ends F (StoreOrDelegate F) nx ek) :=
    inferInstanceAs (SpineCut (Ends F (StoreOrDelegate F)))))

/-! ## 2. The admin's `changeAdmin` path -/

section
variable {F nd : Frame.Run.Node} {e : Option Frame.Run.Node} {M : Memory} {st : List U256}

/-- `_setAdmin` (entry 17), entered from `changeAdmin`'s body after its event: it stores. -/
theorem setAdminA (hs : SFunc.RunPrefix cert nd t_048f_c4 e) : Ends F (StoreOrDelegate F) nd e := by
  dsimp only [t_048f_c4] at hs
  iterate 37 any_step
  refine Ends.callAny hs fun nx g e' hg sub => Ends.irr (e := e') ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[17]? = some t_0748_c17 from rfl))
  have hs := sub
  clear sub
  dsimp only [t_0748_c17] at hs
  iterate 9 any_step
  exact Ends.sstore hs

/-- `changeAdmin` behind `ifAdmin` (entry 4): the admin side stores or reverts; the other side
falls back. -/
theorem changeAdminA {a ret : U256} {rest : List U256} (hs : SFunc.RunPrefix cert nd t_0360_c4 e)
    (hc : nd.start.context = F.start.context) (hst : nd.start.state.stack = a :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = F.start.state.world) : Ends F (StoreOrDelegate F) nd e := by
  ends_instances
  dsimp only [t_0360_c4] at hs
  iterate 3 step_spine_input
  refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub cont hc hst hm hw => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[8]? = some t_06a8_c8 from rfl))
  refine adminE sub hc hst hm hw fun mid he hc hst hw => Ends.irr (e := e) ?_
  have hs := cont mid he
  have hm := Memory.ByteEq.refl mid.start.state.memory
  clear cont sub
  dsimp only [t_0368_c4] at hs
  iterate 9 step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun nx _ hs hc hst hm hw => ?_)
    (fun nx _ hs hc hst hm hw => ?_)
  · dsimp only [t_039c_c4] at hs
    iterate 11 step_spine_input
    refine cpsPre_branch hs hc hst hm hw (fun _ _ hs _ _ _ _ => Ends.of_revertOnly hs rfl)
      (fun nx _ hs hc hst hm hw => ?_)
    dsimp only [t_0466_c4] at hs
    iterate 4 step_spine_input
    refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub cont hc hst hm hw => ?_
    cases Option.some.inj (hg.symm.trans (show cert.prog[8]? = some t_06a8_c8 from rfl))
    exact adminE sub hc hst hm hw fun mid he _ _ _ => Ends.irr (setAdminA (cont mid he))
  · dsimp only [t_0512_c4] at hs
    iterate 3 step_spine_input
    exact cpsPre_jump (show cert.prog[19]? = some (fbTree 29) from rfl) hs hc hst hm hw
      fun nx hs hc hst hm hw =>
        Ends.mono' (fbE (show cert.prog[29]? = some t_0682_c23 from rfl) hs hc hst hm hw) .inr

variable {x : U256} {rest : List U256}

theorem changeAdminExtA (hs : SFunc.RunPrefix cert nd t_015f_c36 e)
    (hc : nd.start.context = F.start.context) (hst : nd.start.state.stack = x :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = F.start.state.world) :
    Ends F (StoreOrDelegate F) nd e := by
  ends_instances
  dsimp only [t_015f_c36] at hs
  iterate 5 step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun _ _ hs _ _ _ _ => Ends.of_revertOnly hs rfl) ?_
  intro nx _ hs hc hst hm hw
  dsimp only [t_016b_c36] at hs
  iterate 26 step_spine_input
  refine Ends.callNextW hs hc hst hm hw fun nx g e' hg sub _ hc hst hm hw => ?_
  cases Option.some.inj (hg.symm.trans (show cert.prog[4]? = some t_0360_c4 from rfl))
  exact changeAdminA sub hc hst hm hw

end

set_option hygiene false in
local macro "rung" : tactic => `(tactic|
  ((refine cpsPre_branchTo hs hc hst hm hw (fun nx hz hs hc hst hm hw => ?_)
      (fun nx g hz found hs hc hst hm hw => ?_)) <;> try exact absurd hz (by decide +kernel)))

set_option hygiene false in
local macro "miss " t:ident : tactic => `(tactic| (
  rung
  dsimp only [$t:ident] at hs
  iterate 4 step_spine_input))

theorem dispatchA {F nd : Frame.Run.Node} {e : Option Frame.Run.Node} {M : Memory}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 e) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = F.start.state.world) (hsel : selW F.start.context = selChangeAdmin) :
    Ends F (StoreOrDelegate F) nd e := by
  ends_instances
  dsimp only [t_0000_c0] at hs
  iterate 7 step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun nx _ hs hc hst hm hw => ?_)
    (fun nx _ hs hc hst hm hw => ?_)
  · dsimp only [t_000d_c0] at hs
    iterate 11 step_spine_input
    rw [selW_eq, hsel] at hst
    miss t_0041_c0
    miss t_004c_c0
    miss t_0057_c0
    rung
    cases Option.some.inj (found.symm.trans (show cert.prog[36]? = some t_015f_c36 from rfl))
    exact changeAdminExtA hs hc hst hm hw
  · dsimp only [t_006d_c0_1] at hs
    iterate 3 step_spine_input
    exact cpsPre_jump (show cert.prog[7]? = some (fbTree 24) from rfl) hs hc hst hm hw
      fun nx hs hc hst hm hw =>
        Ends.mono' (fbE (show cert.prog[24]? = some t_0682_c23 from rfl) hs hc hst hm hw) .inr

/-- **A proxy frame from the admin selecting `changeAdmin` finishes only after storing.** -/
theorem changeAdmin_stores {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.Proxy.code)
    (hent : F.start.Entered) (hsel : selW F.start.context = selChangeAdmin)
    (hcal : F.start.context.caller.toU256 = admW F.start.context F.start.state.world &&& mask160)
    (fin : Frame.rawFinished F.exit = true) : Stores F := by
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check hcode hent.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  rcases dispatchA spine rfl hent.stack (Memory.ByteEq.refl _) rfl hsel (List.suffix_refl _) fin with
    h | ⟨x, hx, hop, -⟩
  · exact h
  · exact absurd hcal ((proxy_frame hcode hent x hx).2.2.2.2 hop).1

/-! ## 3. The effect -/

open Blanc.Chain.PlaceCarry in
/-- **A finished `changeAdmin` from the admin exits with the admin word its argument.** A frame
running the deployed proxy code, entered fresh under a fork without state gas, from the admin read
at entry, selecting `changeAdmin`, with its account holding code at every node of its spine: where
it finishes, its admin word is the call's address argument. -/
theorem changeAdmin_effect {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.Proxy.code)
    (hent : F.start.Entered) (rules : F.start.context.block.rules.stateGas = none)
    (hsel : selW F.start.context = selChangeAdmin)
    (hcal : F.start.context.caller.toU256 = admW F.start.context F.start.state.world &&& mask160)
    (hC : ∀ n ∈ Frame.Run.spine F.run,
      (n.start.state.world.state.getCode F.start.context.recipient).size ≠ 0) :
    ∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true →
      wordsOf F.start.context.recipient e.state.world usdcAdminSlot.toU256 = argW F.start.context := by
  intro e hex fin
  have guard := proxy_frame hcode hent
  have selNe : selChangeAdmin ≠ selUpgradeTo ∧ selChangeAdmin ≠ selUpgradeToAndCall := by
    decide +kernel
  -- a store of the frame writes the admin word with the argument, or another word
  have storeKV : ∀ y ∈ Frame.Run.spine F.run, IsSStoreNode y →
      SStoreKey y = usdcAdminSlot.toU256 → SStoreVal y = argW F.start.context := by
    intro y hy st hk
    obtain ⟨-, k, rest, hst, -⟩ := (guard y hy).2.2.1 st.1
    simp only [SStoreVal, hst, List.headD_cons, List.tail_cons]
  have hrecip : ∀ y ∈ Frame.Run.spine F.run, y.start.context = F.start.context :=
    fun y hy => spine_context F.run y hy
  obtain ⟨x, hx, nx, hstore, hpn⟩ := changeAdmin_stores hcode hent hsel hcal fin
  obtain ⟨-, k, rest, hst, hk⟩ := (guard x hx).2.2.1 hstore.1
  have hkey : SStoreKey x = usdcAdminSlot.toU256 := by
    rcases hk with ⟨hk, -⟩ | ⟨-, hs | hs⟩
    · simp only [SStoreKey, hst, List.headD_cons, hk]
    · exact absurd (hsel.symm.trans hs) selNe.1
    · exact absurd (hsel.symm.trans hs) selNe.2
  have hnx : nx ∈ Frame.Run.spine F.run :=
    spine_mem_trans hx (by rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ (spine_self_mem nx))
  have post := (sstore_post_world hstore hpn (congrArg CallContext.recipient (hrecip x hx))).1
  rw [hkey, storeKV x hx hstore hkey] at post
  have rulesD : PlaceRulesD F.start.context.recipient
      (fun wd => wd usdcAdminSlot.toU256 = argW F.start.context) (· ∈ Frame.Run.spine F.run) := by
    refine ⟨fun {G} {i'} c frm upTo hrec st => ?_, fun {G} frm => ?_, fun {G} {i'} c frm _ _ _ => ?_⟩
    · have member : nextNode c ∈ Frame.Run.spine F.run :=
        spine_mem_trans frm (List.mem_of_getElem? c.onSpine)
      by_cases hk : SStoreKey (nextNode c) = usdcAdminSlot.toU256
      · rw [hk, Function.update_self]
        exact storeKV _ member st hk
      · rw [Function.update_of_ne (Ne.symm hk)]
        exact upTo i' (Nat.le_refl _) (nextNode c) c.onSpine
    · rw [hrecip G frm]
      exact rules
    · exfalso
      have hnode : c.node ∈ Frame.Run.spine F.run := spine_mem_trans frm c.node_mem
      obtain ⟨op, hop, -⟩ := spawn_opcode c.stepped
      have g := guard _ hnode
      rcases g.2.1 op hop with rfl | rfl
      · exact absurd (hsel.symm.trans (g.2.2.2.1 hop).2.1) selNe.2
      · exact (g.2.2.2.2 hop).1 hcal
  have carry := (place_carry_frameD rulesD (hC nx hnx) nx hnx rfl post).2.1
  rw [CallView.spine_exit_eq hnx] at carry
  exact carry e hex fin

end Blanc.V4.Usdc.ChangeAdminEffect
