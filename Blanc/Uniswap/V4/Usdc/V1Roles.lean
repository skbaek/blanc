import Blanc.Lift.PackedAddress
import Blanc.Lift.ShuffleInputs
import Blanc.Uniswap.V4.Usdc.V1Admin
import Blanc.Uniswap.V4.Usdc.V1WriteWalk

/-! V1 role changes and the initialization byte above the master minter. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

private abbrev roleStore (x : Frame.Run.Node) := (SStoreKey x).toNat < 3

private def minterStore (x : Frame.Run.Node) : Prop :=
  (SStoreKey x).toNat = 8 ∧
    (SStoreVal x).toNat / 2 ^ 160 =
      sload x.start.context.recipient x.start.state.world 8 / 2 ^ 160

private theorem roleLast {P : Frame.Run.Node → Prop} {x : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunPrefix cert x (.next (.plain .sstore) f) endN)
    (small : P x) (free : f.noSStore noEntries = true) :
    StoresToReturn P x endN := by
  cases hs with
  | cut _ last => exact StoresToReturn.last last (fun _ => small)
  | next _ _ next _ tail =>
    exact StoresToReturn.next next (fun _ => small) (StoresToReturn.quiet noEntries_checked tail free)

private theorem pauseBody {x : Frame.Run.Node} (endN : Option Frame.Run.Node) {f : SFunc}
    (hs : SFunc.RunPrefix cert x f endN) (which : f = t_1933_c18 ∨ f = t_22d1_c25) :
    StoresToReturn roleStore x endN := by
  cases endN <;> rcases which with rfl | rfl
  all_goals
    refine StoresToReturn.suffix noEntries_checked 22 hs rfl ?_
    intro y hs
    have hc : y.start.context = y.start.context := rfl
    have hst : y.start.state.stack = y.start.state.stack := rfl
    have hm : y.start.state.memory.ByteEq y.start.state.memory := fun _ => rfl
    have hw : y.start.state.world = y.start.state.world := rfl
    step_spine_all
    refine cpsPre_exp hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    step_spine_all
    refine roleLast hs ?_ rfl
    unfold roleStore SStoreKey
    rw [hst, List.headD_cons]
    decide

private theorem roleBody {P : Frame.Run.Node → Prop} {x : Frame.Run.Node} (e : Option Frame.Run.Node) {f : SFunc}
    (hs : SFunc.RunPrefix cert x f e)
    (which : (f = t_21cc_c22 ∧ P = roleStore) ∨ (f = t_29a7_c34 ∧ P = roleStore) ∨
      (f = t_2e47_c47 ∧ P = roleStore) ∨ (f = t_282b_c32 ∧ P = minterStore)) :
    StoresToReturn P x e := by
  rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    cases hs with
    | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
    | dest hop next _ tail =>
      refine SpineStep.step hop rfl (by intro h; cases h) next ?_
      cases tail with
      | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
      | next hop run next _ hs =>
        refine SpineStep.step hop rfl (by intro h; cases h) next ?_
        rename_i nx _
        obtain ⟨value, atDup⟩ := step_dup_input run
        obtain ⟨hst, _, _⟩ := step_dup atDup run
        have hc : nx.start.context = nx.start.context := rfl
        have hm : nx.start.state.memory.ByteEq nx.start.state.memory := fun _ => rfl
        have hw : nx.start.state.world = nx.start.state.world := rfl
        cases e
        all_goals
          step_spine_all
          refine cpsPre_exp hs hc hst hm hw ?_
          intro nx hs hc hst hm hw
          step_spine_all
          refine roleLast hs ?_ rfl
          first
          | unfold roleStore SStoreKey
            rw [hst, List.headD_cons]
            decide
          | unfold minterStore SStoreKey SStoreVal sload
            simp only [hst, List.set, List.headD_cons, List.tail_cons, hc, hw]
            exact ⟨rfl, WordBits.U256.packedAddress_high _ value⟩

private theorem roleUpdate {P : Frame.Run.Node → Prop} {x : Frame.Run.Node} {e : Option Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunPrefix cert x f e)
    (which : (f = t_214f_c22 ∧ P = roleStore) ∨ (f = t_292a_c34 ∧ P = roleStore) ∨
      (f = t_2b9b_c39 ∧ P = roleStore) ∨ (f = t_27ae_c32 ∧ P = minterStore)) :
    StoresToReturn P x e := by
  rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine StoresToReturn.suffix noEntries_checked 3 hs rfl ?_
    intro y sub
    refine StoresToReturn.callNext (show cert.prog[27]? = some t_23be_c27 from rfl) sub
      (fun _ _ run => StoresToReturn.quiet noEntries_checked run rfl) ?_
    intro z cont
    refine StoresToReturn.suffix noEntries_checked 24 cont rfl ?_
    intro w store
  · exact roleBody _ store (.inl ⟨rfl, rfl⟩)
  · exact roleBody _ store (.inr (.inl ⟨rfl, rfl⟩))
  · refine StoresToReturn.suffix noEntries_checked 4 store rfl ?_
    intro a sub
    refine StoresToReturn.callNext (show cert.prog[27]? = some t_23be_c27 from rfl) sub
      (fun _ _ run => StoresToReturn.quiet noEntries_checked run rfl) ?_
    intro b cont
    refine StoresToReturn.suffix noEntries_checked 37 cont rfl ?_
    intro c last
    exact StoresToReturn.callNext (show cert.prog[47]? = some t_2e47_c47 from rfl) last
      (fun _ _ run => roleBody _ run (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      (fun _ run => StoresToReturn.quiet noEntries_checked run rfl)
  · exact roleBody _ store (.inr (.inr (.inr ⟨rfl, rfl⟩)))

private theorem roleDispatch {P : Frame.Run.Node → Prop} {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    {sel : U256} {idx sub n : Nat} {f g tail : SFunc}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selector : v1SelectorWord F.start.context.calldata = sel)
    (lookup : (Blanc.Lift.UniswapV4.PoolManager.findSelector sel 31 v1FirstComparison).map Subtype.val = some idx)
    (wrapper : cert.prog[idx]? = some f)
    (entry : cert.prog[sub]? = some g)
    (route : f.storeSuffix noEntries n = some (.callNext sub tail))
    (free : tail.noSStore noEntries = true)
    (body : ∀ x e, SFunc.RunPrefix cert x g e → StoresToReturn P x e) :
    StoresToReturn P F none := by
  refine v1DispatchTo frame runtime selector lookup wrapper (fun _ h => StoresToReturn.halt h) ?_
  intro x hs _ _ _
  refine StoresToReturn.suffix noEntries_checked n hs route ?_
  intro y call
  exact StoresToReturn.callNext entry call body (fun _ run => StoresToReturn.quiet noEntries_checked run free)

/-- Pause, unpause, updatePauser, updateBlacklister and transferOwnership
touch only slots 0 through 2, even on prefixes that eventually revert. -/
theorem v1Role_stores {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (which : v1SelectorWord F.start.context.calldata ∈
      [0x3f4ba83a, 0x8456cb59, 0x554bab3c, 0xad38bf22, 0xf2fde38b]) : V1RoleWrites F := by
  apply StoresToReturn.done (P := roleStore)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with sel | sel | sel | sel | sel
  · exact roleDispatch (idx := 62) (sub := 18) (n := 10) (f := t_05dd_c62)
      (g := t_1933_c18) frame runtime sel (by decide +kernel) rfl rfl rfl rfl
      (fun _ _ run => pauseBody _ run (.inl rfl))
  · exact roleDispatch (idx := 69) (sub := 25) (n := 10) (f := t_07b4_c69)
      (g := t_22d1_c25) frame runtime sel (by decide +kernel) rfl rfl rfl rfl
      (fun _ _ run => pauseBody _ run (.inr rfl))
  · exact roleDispatch (idx := 66) (sub := 22) (n := 32) (f := t_06eb_c66)
      (g := t_214f_c22) frame runtime sel (by decide +kernel) rfl rfl rfl rfl
      (fun _ _ run => roleUpdate run (.inl ⟨rfl, rfl⟩))
  · exact roleDispatch (idx := 77) (sub := 34) (n := 32) (f := t_0a63_c77)
      (g := t_292a_c34) frame runtime sel (by decide +kernel) rfl rfl rfl rfl
      (fun _ _ run => roleUpdate run (.inr (.inl ⟨rfl, rfl⟩)))
  · exact roleDispatch (idx := 81) (sub := 39) (n := 32) (f := t_0c04_c81)
      (g := t_2b9b_c39) frame runtime sel (by decide +kernel) rfl rfl rfl rfl
      (fun _ _ run => roleUpdate run (.inr (.inr (.inl ⟨rfl, rfl⟩))))

/-- Setting the master minter writes only slot 8, keeping the initialized byte.
The bound and the packed value hold at each store, before any return. -/
theorem v1MasterMinter_stores {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (sel : v1SelectorWord F.start.context.calldata = 0xaa20e1e4) :
    SpineSStoreP F (UsdcStoreKind F) ∧ V1AdminWrites F := by
  have stores : SpineSStoreP F minterStore :=
    (roleDispatch (P := minterStore) (idx := 75) (sub := 32) (n := 32) (f := t_09c5_c75)
      (g := t_27ae_c32) frame runtime sel (by decide +kernel) rfl rfl rfl rfl
      (fun _ _ run => roleUpdate run (.inr (.inr (.inr ⟨rfl, rfl⟩))))).done
  constructor
  · intro x mem st
    obtain ⟨key, high⟩ := stores x mem st
    have recipient : F.start.context.recipient = usdc := beq_iff_eq.mp frame.runsAs
    rw [spine_context F.run x mem, recipient] at high
    refine .plain (by rw [key]; decide) ?_ ?_
    · intro _ formed
      rw [high]
      exact formed.1
    · rw [key]
      exact fun bad => (show 8 ∉ usdcStringSlots by decide) bad |>.elim
  · intro x mem st
    exact .plain (by rw [(stores x mem st).1]; decide)

end Blanc.V4.Usdc
