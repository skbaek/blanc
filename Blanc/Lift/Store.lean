import Blanc.Lift.FrameBridge
import Blanc.Lift.StepFacts

/-!
# J10 store interface, computable spine checkers, and world-carrying combinators

Fixes the J10 store representation (`FrameStore` indexed by visit position in `Frame.Run.visits`,
carrying persistent `SSTORE` at the target storage account regardless of whether the written value
differs), bridges spine walks to `Frame.Run.visits` (both at the root and inside nested frames of
arbitrary depth), provides computable kernel checkers for `SSTORE`-free (`entriesNoSStore`),
memory-preserving (`entriesNoMemWriteOnRet`), and world-preserving (`entriesNoWorldWrite` /
`SFunc.RunSpine.world_eq_of_tree`) certificate entries, and exports `SpineSeg` and world-carrying
CPS steppers (`cpsW_sstore`, `cpsW_jump`, `cpsW_branchTo`, `cpsW_ternary`).
-/

namespace Blanc.Lift

open Jaune

/-! ### J10 store predicates and structures -/

/-- A node of a frame run whose instruction is a successful in-frame `SSTORE`. -/
def IsSStoreNode (nd : Frame.Run.Node) : Prop :=
  nd.start.context.code.getOp nd.start.pc = some (.next (.plain .sstore)) ∧
    ∃ pc s', nd.head = .next pc s'

/-- Storage key popped by an `SSTORE` node (top stack word before the step). -/
def SStoreKey (nd : Frame.Run.Node) : U256 :=
  nd.start.state.stack.headD 0

/-- Value popped by an `SSTORE` node (second stack word before the step). -/
def SStoreVal (nd : Frame.Run.Node) : U256 :=
  nd.start.state.stack.tail.headD 0

/-- Every `SSTORE` node along `nd.run`'s spine satisfies `P`. -/
def SpineSStoreP (nd : Frame.Run.Node) (P : Frame.Run.Node → Prop) : Prop :=
  ∀ w ∈ Frame.Run.spine nd.run, IsSStoreNode w → P w

/-- **J10 store of a complete run**, indexed by position in `Frame.Run.visits t` (`store.md`),
whether or not the store changes the slot value or is later overwritten. -/
structure FrameStore {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (target : Address) where
  idx : Fin (Frame.Run.visits t).length
  atTarget : ((Frame.Run.visits t)[idx]).node.start.context.recipient = target
  isSStore : IsSStoreNode ((Frame.Run.visits t)[idx]).node

namespace FrameStore

def visit {r out} {t : Frame.Run r (.exit out)} {target : Address}
    (s : FrameStore t target) : Frame.Run.Visit :=
  (Frame.Run.visits t)[s.idx]

def node {r out} {t : Frame.Run r (.exit out)} {target : Address}
    (s : FrameStore t target) : Frame.Run.Node :=
  s.visit.node

def path {r out} {t : Frame.Run r (.exit out)} {target : Address}
    (s : FrameStore t target) : List Nat :=
  s.visit.path

def key {r out} {t : Frame.Run r (.exit out)} {target : Address}
    (s : FrameStore t target) : U256 :=
  SStoreKey s.node

def val {r out} {t : Frame.Run r (.exit out)} {target : Address}
    (s : FrameStore t target) : U256 :=
  SStoreVal s.node

/-- A root-run store is kept iff its visit survived its enclosing frames and the root committed. -/
def Kept (root : TopLevel.Execution) {target : Address} (s : FrameStore root.run target) : Prop :=
  s.visit.kept = true ∧ Frame.settlementCommits root.frame root.outcome = true

end FrameStore

/-! ### Relating `Frame.Run.spine` and `Frame.Run.visits` -/

theorem spine_of_parentNext_none {nd : Frame.Run.Node} (h : nd.parentNext = none) :
    Frame.Run.spine nd.run = [nd] := by
  rcases nd with ⟨start, exit, run⟩
  cases run <;> simp only [Frame.Run.Node.parentNext, Frame.Run.spine, reduceCtorEq] at h ⊢

theorem spine_of_parentNext_some {nd nx : Frame.Run.Node} (h : nd.parentNext = some nx) :
    Frame.Run.spine nd.run = nd :: Frame.Run.spine nx.run := by
  rcases nd with ⟨start, exit, run⟩
  cases run <;> simp only [Frame.Run.Node.parentNext, Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; simp only [Frame.Run.spine])

theorem spine_self_mem (nd : Frame.Run.Node) : nd ∈ Frame.Run.spine nd.run := by
  rcases nd with ⟨start, exit, run⟩
  cases run <;> simp only [Frame.Run.spine, List.mem_cons, true_or]

private theorem eventsFrom_path_shape {r out} (t : Frame.Run r (.exit out))
    (path : List Nat) (kept frameStart : Bool) (enclosing : List CallContext) (counter : Nat) :
    ∀ v ∈ (Frame.Run.eventsFrom t path kept frameStart enclosing counter).filterMap
        Frame.Run.Event.visit?,
      path <+: v.path ∧
        ((v.path = path ∧ (v.frameStart = true → frameStart = true)) ∨
          ∃ c, counter ≤ c ∧ (path ++ [c]) <+: v.path) := by
  intro v hv
  cases t with
  | halt _ | callDoneEnd _ _ _ =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_nil,
      List.mem_singleton] at hv
    subst hv
    exact ⟨List.prefix_rfl, .inl ⟨rfl, fun h => h⟩⟩
  | next _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨List.prefix_rfl, .inl ⟨rfl, fun h => h⟩⟩
    · obtain ⟨hp, hshape⟩ := eventsFrom_path_shape rest path kept false enclosing counter v hv
      refine ⟨hp, ?_⟩
      rcases hshape with ⟨heq, hfs⟩ | ⟨c, hc, hcp⟩
      · exact .inl ⟨heq, fun h => Bool.noConfusion (hfs h)⟩
      · exact .inr ⟨c, hc, hcp⟩
  | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨List.prefix_rfl, .inl ⟨rfl, fun h => h⟩⟩
    · obtain ⟨hp, hshape⟩ := eventsFrom_path_shape rest path kept false enclosing (counter + 1) v hv
      refine ⟨hp, ?_⟩
      rcases hshape with ⟨heq, hfs⟩ | ⟨c, hc, hcp⟩
      · exact .inl ⟨heq, fun h => Bool.noConfusion (hfs h)⟩
      · exact .inr ⟨c, by omega, hcp⟩
  | callRan _ _ child _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact ⟨List.prefix_rfl, .inl ⟨rfl, fun h => h⟩⟩
    · obtain ⟨hp, _⟩ := eventsFrom_path_shape child (path ++ [counter]) _ true _ 0 v hv
      exact ⟨List.IsPrefix.trans ⟨[counter], rfl⟩ hp, .inr ⟨counter, Nat.le_refl _, hp⟩⟩
    · obtain ⟨hp, hshape⟩ := eventsFrom_path_shape rest path kept false enclosing (counter + 1) v hv
      refine ⟨hp, ?_⟩
      rcases hshape with ⟨heq, hfs⟩ | ⟨c, hc, hcp⟩
      · exact .inl ⟨heq, fun h => Bool.noConfusion (hfs h)⟩
      · exact .inr ⟨c, by omega, hcp⟩
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.filterMap_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | hv
    · exact ⟨List.prefix_rfl, .inl ⟨rfl, fun h => h⟩⟩
    · obtain ⟨hp, _⟩ := eventsFrom_path_shape child (path ++ [counter]) false true _ 0 v hv
      exact ⟨List.IsPrefix.trans ⟨[counter], rfl⟩ hp, .inr ⟨counter, Nat.le_refl _, hp⟩⟩
termination_by sizeOf t

private theorem prefix_ne_of_prefix_append_lt {p : List Nat} {c₁ c₂ : Nat} {a b : List Nat}
    (h1 : (p ++ [c₁]) <+: a) (h2 : (p ++ [c₂]) <+: b) (hne : c₁ ≠ c₂) : a ≠ b := by
  intro heq
  subst heq
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := h2
  have h12 := hr1.trans hr2.symm
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append,
    List.nil_append, List.cons.injEq] at h12
  exact hne h12.1

private theorem path_ne_of_prefix_append {p : List Nat} {c : Nat} {b : List Nat}
    (h : (p ++ [c]) <+: b) : b ≠ p := by
  intro heq
  subst heq
  have hlen := h.length_le
  rw [List.length_append, List.length_singleton] at hlen
  omega

private theorem eventsFrom_spine_of_path_eq {r out} (t : Frame.Run r (.exit out))
    (path : List Nat) (kept frameStart : Bool) (enclosing : List CallContext) (counter : Nat) :
    ∀ v ∈ (Frame.Run.eventsFrom t path kept frameStart enclosing counter).filterMap
        Frame.Run.Event.visit?,
      v.path = path → v.node ∈ Frame.Run.spine t := by
  intro v hv heq
  cases t with
  | halt _ | callDoneEnd _ _ _ =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_nil,
      List.mem_singleton] at hv
    subst hv
    rw [Frame.Run.spine]
    exact List.mem_cons_self
  | next _ rest | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.mem_cons] at hv
    rw [Frame.Run.spine]
    rcases hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (eventsFrom_spine_of_path_eq rest path kept false enclosing _ v hv heq)
  | callRan _ _ child _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.mem_cons, List.mem_append] at hv
    rw [Frame.Run.spine]
    rcases hv with rfl | hv | hv
    · exact List.mem_cons_self
    · obtain ⟨hp, _⟩ := eventsFrom_path_shape child (path ++ [counter]) _ true _ 0 v hv
      exact False.elim (path_ne_of_prefix_append hp heq)
    · exact List.mem_cons_of_mem _
        (eventsFrom_spine_of_path_eq rest path kept false enclosing (counter + 1) v hv heq)
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.filterMap_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rw [Frame.Run.spine]
    rcases hv with rfl | hv
    · exact List.mem_cons_self
    · obtain ⟨hp, _⟩ := eventsFrom_path_shape child (path ++ [counter]) false true _ 0 v hv
      exact False.elim (path_ne_of_prefix_append hp heq)
termination_by sizeOf t

private theorem eventsFrom_same_path_mem_spine {r out} (t : Frame.Run r (.exit out))
    (path : List Nat) (kept frameStart : Bool) (enclosing : List CallContext) (counter : Nat) :
    ∀ v₀ ∈ (Frame.Run.eventsFrom t path kept frameStart enclosing counter).filterMap
        Frame.Run.Event.visit?,
      v₀.frameStart = true →
      ∀ v ∈ (Frame.Run.eventsFrom t path kept frameStart enclosing counter).filterMap
          Frame.Run.Event.visit?,
        v.path = v₀.path → v.node ∈ Frame.Run.spine v₀.node.run := by
  intro v₀ hv₀ hfs₀ v hv hp
  cases t with
  | halt _ | callDoneEnd _ _ _ =>
    rw [Frame.Run.eventsFrom] at hv₀ hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_nil,
      List.mem_singleton] at hv₀ hv
    subst hv₀ hv
    exact spine_self_mem _
  | next _ rest =>
    rw [Frame.Run.eventsFrom] at hv₀ hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.mem_cons] at hv₀ hv
    rcases hv₀ with rfl | hv₀
    · rcases hv with rfl | hv
      · exact spine_self_mem _
      · rw [Frame.Run.spine]
        exact List.mem_cons_of_mem _ (eventsFrom_spine_of_path_eq rest path kept false enclosing counter v hv hp)
    · rcases hv with rfl | hv
      · obtain ⟨_, hshape⟩ := eventsFrom_path_shape rest path kept false enclosing counter v₀ hv₀
        rcases hshape with ⟨heq, hfalse⟩ | ⟨c, _, hcp⟩
        · exact absurd (hfalse hfs₀) Bool.false_ne_true
        · exact False.elim (path_ne_of_prefix_append hcp hp.symm)
      · exact eventsFrom_same_path_mem_spine rest path kept false enclosing counter v₀ hv₀ hfs₀ v hv hp
  | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom] at hv₀ hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.mem_cons] at hv₀ hv
    rcases hv₀ with rfl | hv₀
    · rcases hv with rfl | hv
      · exact spine_self_mem _
      · rw [Frame.Run.spine]
        exact List.mem_cons_of_mem _
          (eventsFrom_spine_of_path_eq rest path kept false enclosing (counter + 1) v hv hp)
    · rcases hv with rfl | hv
      · obtain ⟨_, hshape⟩ :=
          eventsFrom_path_shape rest path kept false enclosing (counter + 1) v₀ hv₀
        rcases hshape with ⟨heq, hfalse⟩ | ⟨c, _, hcp⟩
        · exact absurd (hfalse hfs₀) Bool.false_ne_true
        · exact False.elim (path_ne_of_prefix_append hcp hp.symm)
      · exact eventsFrom_same_path_mem_spine rest path kept false enclosing (counter + 1)
          v₀ hv₀ hfs₀ v hv hp
  | callRan _ _ child _ rest =>
    rw [Frame.Run.eventsFrom] at hv₀ hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.mem_cons, List.mem_append] at hv₀ hv
    rcases hv₀ with rfl | hv₀ | hv₀
    · rcases hv with rfl | hv | hv
      · exact spine_self_mem _
      · obtain ⟨hcp, _⟩ := eventsFrom_path_shape child (path ++ [counter]) _ true _ 0 v hv
        exact False.elim (path_ne_of_prefix_append hcp hp)
      · rw [Frame.Run.spine]
        exact List.mem_cons_of_mem _
          (eventsFrom_spine_of_path_eq rest path kept false enclosing (counter + 1) v hv hp)
    · rcases hv with rfl | hv | hv
      · obtain ⟨hcp, _⟩ := eventsFrom_path_shape child (path ++ [counter]) _ true _ 0 v₀ hv₀
        exact False.elim (path_ne_of_prefix_append hcp hp.symm)
      · exact eventsFrom_same_path_mem_spine child (path ++ [counter]) _ true _ 0 v₀ hv₀ hfs₀ v hv hp
      · obtain ⟨h1, _⟩ := eventsFrom_path_shape child (path ++ [counter]) _ true _ 0 v₀ hv₀
        obtain ⟨_, hshape⟩ :=
          eventsFrom_path_shape rest path kept false enclosing (counter + 1) v hv
        rcases hshape with ⟨heq, _⟩ | ⟨c, hc, h2⟩
        · exact False.elim (path_ne_of_prefix_append h1 (hp.symm.trans heq))
        · exact False.elim (prefix_ne_of_prefix_append_lt h1 h2 (by omega) hp.symm)
    · rcases hv with rfl | hv | hv
      · obtain ⟨_, hshape⟩ :=
          eventsFrom_path_shape rest path kept false enclosing (counter + 1) v₀ hv₀
        rcases hshape with ⟨heq, hfalse⟩ | ⟨c, _, hcp⟩
        · exact absurd (hfalse hfs₀) Bool.false_ne_true
        · exact False.elim (path_ne_of_prefix_append hcp hp.symm)
      · obtain ⟨h1, _⟩ := eventsFrom_path_shape child (path ++ [counter]) _ true _ 0 v hv
        obtain ⟨_, hshape⟩ :=
          eventsFrom_path_shape rest path kept false enclosing (counter + 1) v₀ hv₀
        rcases hshape with ⟨heq, hfalse⟩ | ⟨c, hc, h2⟩
        · exact absurd (hfalse hfs₀) Bool.false_ne_true
        · exact False.elim (prefix_ne_of_prefix_append_lt h1 h2 (by omega) hp)
      · exact eventsFrom_same_path_mem_spine rest path kept false enclosing (counter + 1)
          v₀ hv₀ hfs₀ v hv hp
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.eventsFrom] at hv₀ hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.filterMap_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv₀ hv
    rcases hv₀ with rfl | hv₀
    · rcases hv with rfl | hv
      · exact spine_self_mem _
      · obtain ⟨hcp, _⟩ := eventsFrom_path_shape child (path ++ [counter]) false true _ 0 v hv
        exact False.elim (path_ne_of_prefix_append hcp hp)
    · rcases hv with rfl | hv
      · obtain ⟨hcp, _⟩ := eventsFrom_path_shape child (path ++ [counter]) false true _ 0 v₀ hv₀
        exact False.elim (path_ne_of_prefix_append hcp hp.symm)
      · exact eventsFrom_same_path_mem_spine child (path ++ [counter]) false true _ 0 v₀ hv₀ hfs₀ v hv hp
termination_by sizeOf t

/-- Any visit of `rootRun` at path `[]` lies on `Frame.Run.spine rootRun`. -/
theorem mem_spine_of_visit_nil {r out} {t : Frame.Run r (.exit out)}
    {v : Frame.Run.Visit} (hv : v ∈ Frame.Run.visits t) (hp : v.path = []) :
    v.node ∈ Frame.Run.spine t :=
  eventsFrom_spine_of_path_eq t [] true true [] 0 v hv hp

/-- At any depth of `rootRun`, if `v₀` marks the start of a frame (`v₀.frameStart = true`), then
every visit of `rootRun` with the same call-tree path `v.path = v₀.path` lies on
`Frame.Run.spine v₀.node.run`. -/
theorem mem_spine_of_visit_same_path {r out} {t : Frame.Run r (.exit out)}
    {v₀ v : Frame.Run.Visit} (hv₀ : v₀ ∈ Frame.Run.visits t) (hfs₀ : v₀.frameStart = true)
    (hv : v ∈ Frame.Run.visits t) (hp : v.path = v₀.path) :
    v.node ∈ Frame.Run.spine v₀.node.run :=
  eventsFrom_same_path_mem_spine t [] true true [] 0 v₀ hv₀ hfs₀ v hv hp

/-! ### Kept visits: their frame finished -/

private theorem eventsFrom_level {r out} (t : Frame.Run r (.exit out))
    (path : List Nat) (kept frameStart : Bool) (enclosing : List CallContext) (counter : Nat) :
    ∀ v ∈ (Frame.Run.eventsFrom t path kept frameStart enclosing counter).filterMap
        Frame.Run.Event.visit?,
      v.path = path → v.kept = kept ∧ v.node.exit = out := by
  intro v hv heq
  cases t with
  | halt _ | callDoneEnd _ _ _ =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_nil,
      List.mem_singleton] at hv
    subst hv
    exact ⟨rfl, rfl⟩
  | next _ rest | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨rfl, rfl⟩
    · exact eventsFrom_level rest path kept false enclosing _ v hv heq
  | callRan _ _ child _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · exact ⟨rfl, rfl⟩
    · obtain ⟨hp, _⟩ := eventsFrom_path_shape child (path ++ [counter]) _ true _ 0 v hv
      exact False.elim (path_ne_of_prefix_append hp heq)
    · exact eventsFrom_level rest path kept false enclosing (counter + 1) v hv heq
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.filterMap_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | hv
    · exact ⟨rfl, rfl⟩
    · obtain ⟨hp, _⟩ := eventsFrom_path_shape child (path ++ [counter]) false true _ 0 v hv
      exact False.elim (path_ne_of_prefix_append hp heq)
termination_by sizeOf t

private theorem eventsFrom_not_kept {r out} (t : Frame.Run r (.exit out))
    (path : List Nat) (frameStart : Bool) (enclosing : List CallContext) (counter : Nat) :
    ∀ v ∈ (Frame.Run.eventsFrom t path false frameStart enclosing counter).filterMap
        Frame.Run.Event.visit?, v.kept = false := by
  intro v hv
  cases t with
  | halt _ | callDoneEnd _ _ _ =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_nil,
      List.mem_singleton] at hv
    subst hv; rfl
  | next _ rest | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.mem_cons] at hv
    rcases hv with rfl | hv
    · rfl
    · exact eventsFrom_not_kept rest path false enclosing _ v hv
  | callRan _ _ child _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.mem_cons, List.mem_append, Bool.false_and] at hv
    rcases hv with rfl | hv | hv
    · rfl
    · exact eventsFrom_not_kept child (path ++ [counter]) true _ 0 v hv
    · exact eventsFrom_not_kept rest path false enclosing (counter + 1) v hv
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.eventsFrom] at hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.filterMap_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | hv
    · rfl
    · exact eventsFrom_not_kept child (path ++ [counter]) true _ 0 v hv
termination_by sizeOf t

private theorem eventsFrom_kept_frame {r out} (t : Frame.Run r (.exit out))
    (path : List Nat) (kept frameStart : Bool) (enclosing : List CallContext) (counter : Nat) :
    ∀ v₀ ∈ (Frame.Run.eventsFrom t path kept frameStart enclosing counter).filterMap
        Frame.Run.Event.visit?,
      ∀ v ∈ (Frame.Run.eventsFrom t path kept frameStart enclosing counter).filterMap
          Frame.Run.Event.visit?,
        v.path = v₀.path → v.kept = true →
          v₀.node.exit = out ∨ ∃ f : Frame, Frame.settlementCommits f v₀.node.exit = true := by
  intro v₀ hv₀ v hv hp hk
  by_cases h0 : v₀.path = path
  · exact .inl (eventsFrom_level t path kept frameStart enclosing counter v₀ hv₀ h0).2
  cases t with
  | halt _ | callDoneEnd _ _ _ =>
    rw [Frame.Run.eventsFrom] at hv₀
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_nil,
      List.mem_singleton] at hv₀
    subst hv₀; exact absurd rfl h0
  | next _ rest | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom] at hv₀ hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.mem_cons] at hv₀ hv
    rcases hv₀ with rfl | hv₀
    · exact absurd rfl h0
    rcases hv with rfl | hv
    · exact absurd hp.symm h0
    exact eventsFrom_kept_frame rest path kept false enclosing _ v₀ hv₀ v hv hp hk
  | @callRan _ f _ _ _ raw _ _ _ _ child _ rest =>
    rw [Frame.Run.eventsFrom] at hv₀ hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.mem_cons, List.mem_append] at hv₀ hv
    rcases hv₀ with rfl | hv₀ | hv₀
    · exact absurd rfl h0
    · rcases hv with rfl | hv | hv
      · exact absurd hp.symm h0
      · rcases eventsFrom_kept_frame child (path ++ [counter]) _ true _ 0 v₀ hv₀ v hv hp hk with
          hex | hc
        · refine .inr ⟨f, ?_⟩
          rw [hex]
          cases hcm : Frame.settlementCommits f raw with
          | true => rfl
          | false =>
            rw [hcm, Bool.and_false] at hv
            rw [eventsFrom_not_kept child (path ++ [counter]) true _ 0 v hv] at hk
            cases hk
        · exact .inr hc
      · obtain ⟨h1, _⟩ := eventsFrom_path_shape child (path ++ [counter]) _ true _ 0 v₀ hv₀
        obtain ⟨_, hshape⟩ :=
          eventsFrom_path_shape rest path kept false enclosing (counter + 1) v hv
        rcases hshape with ⟨heq, _⟩ | ⟨c, hc, h2⟩
        · exact False.elim (path_ne_of_prefix_append h1 (hp.symm.trans heq))
        · exact False.elim (prefix_ne_of_prefix_append_lt h1 h2 (by omega) hp.symm)
    · rcases hv with rfl | hv | hv
      · exact absurd hp.symm h0
      · obtain ⟨h1, _⟩ := eventsFrom_path_shape child (path ++ [counter]) _ true _ 0 v hv
        obtain ⟨_, hshape⟩ :=
          eventsFrom_path_shape rest path kept false enclosing (counter + 1) v₀ hv₀
        rcases hshape with ⟨heq, _⟩ | ⟨c, hc, h2⟩
        · exact absurd heq h0
        · exact False.elim (prefix_ne_of_prefix_append_lt h1 h2 (by omega) hp)
      · exact eventsFrom_kept_frame rest path kept false enclosing (counter + 1) v₀ hv₀ v hv hp hk
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.eventsFrom] at hv₀ hv
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.filterMap_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv₀ hv
    rcases hv₀ with rfl | hv₀
    · exact absurd rfl h0
    rcases hv with rfl | hv
    · exact absurd hp.symm h0
    rw [eventsFrom_not_kept child (path ++ [counter]) true _ 0 v hv] at hk
    cases hk
termination_by sizeOf t

/-- A raw exit some settlement commits stopped the frame by its own halting instruction. -/
theorem stops_of_settlementCommits {f : Frame} {raw : Except Fault Frame.Exit}
    (h : Frame.settlementCommits f raw = true) : ∃ ex, raw = .ok ex ∧ Stops ex := by
  have hf := Frame.finished_of_settlementCommits h
  rcases raw with fault | ⟨output, st⟩ | ⟨output, st⟩ | ⟨reason, st⟩
  · cases hf
  · exact ⟨_, rfl, trivial⟩
  · cases hf
  · cases hf

/-- **A kept store's frame finished**: the frame-start visit at a kept store's path exited
`.ok ex` with `Stops ex` (it committed, or it is the committed root). -/
theorem FrameStore.kept_frame_stops (root : TopLevel.Execution) {v₀ : Frame.Run.Visit}
    (hv₀ : v₀ ∈ Frame.Run.visits root.run) {target : Address}
    (s : FrameStore root.run target) (hk : s.Kept root) (hpath : s.path = v₀.path) :
    ∃ ex, v₀.node.exit = .ok ex ∧ Stops ex := by
  have hv : s.visit ∈ Frame.Run.visits root.run := List.getElem_mem s.idx.isLt
  rcases eventsFrom_kept_frame root.run [] true true [] 0 v₀ hv₀ s.visit hv hpath hk.1 with
    hex | ⟨f, hc⟩
  · rw [hex]; exact stops_of_settlementCommits hk.2
  · exact stops_of_settlementCommits hc

/-! ### `SSTORE` and non-`SSTORE` node lemmas -/

theorem not_isSStore_of_code_ne {nd : Frame.Run.Node}
    (h : nd.start.context.code.getOp nd.start.pc ≠ some (.next (.plain .sstore))) :
    ¬ IsSStoreNode nd := fun hs => h hs.1

private theorem node_head_next_of_nonspawn {nd nx : Frame.Run.Node} {n : NextOp}
    (hstep : step nd.start = .ok (NextOp.step nd.start n))
    (hpn : nd.parentNext = some nx)
    (hnospawn : ∀ pc ctx s c p pc', NextOp.step ⟨pc, ctx, s⟩ n ≠ .spawn c p pc') :
    ∃ pc s', nd.head = .next pc s' := by
  rcases nd with ⟨⟨pc0, ctx0, st0⟩, out0, run0⟩
  cases run0 with
  | halt _ | callDoneEnd _ _ _ | callRanEnd _ _ _ _ =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
  | @next _ pc s' _ rest =>
    exact ⟨pc, s', rfl⟩
  | callDone h _ _ _ =>
    rw [hstep] at h
    exact False.elim (hnospawn pc0 ctx0 st0 _ _ _ (Except.ok.inj h))
  | callRan h _ _ _ _ =>
    rw [hstep] at h
    exact False.elim (hnospawn pc0 ctx0 st0 _ _ _ (Except.ok.inj h))

theorem isSStore_of_runSpine_sstore {nd nx : Frame.Run.Node}
    (hAt : NextOp.At nd.start.context.code nd.start.pc (.plain .sstore))
    (hRun : NextOp.Run nd.start.context nd.start.state (.plain .sstore) nx.start.state)
    (hpn : nd.parentNext = some nx)
    (hstep : step nd.start = .ok (NextOp.step nd.start (.plain .sstore))) :
    IsSStoreNode nd ∧ ∃ key val rest,
      nd.start.state.stack = key :: val :: rest ∧
      SStoreKey nd = key ∧ SStoreVal nd = val ∧
      nx.start.state.stack = rest ∧ nx.start.state.memory = nd.start.state.memory := by
  have hhead : ∃ pc s', nd.head = .next pc s' := by
    refine node_head_next_of_nonspawn hstep hpn ?_
    intro pc ctx s c p pc' heq
    exact ofHalt_ne_spawn heq
  obtain ⟨key, val, rest, hs, hout, hmem⟩ :
      ∃ key val rest, nd.start.state.stack = key :: val :: rest ∧
        nx.start.state.stack = rest ∧ nx.start.state.memory = nd.start.state.memory := by
    obtain ⟨key, val, rest, hst⟩ : ∃ key val rest, nd.start.state.stack = key :: val :: rest := by
      obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hRun)
      simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
        Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m t hm
        obtain ⟨key, val, rest, _, hms, _⟩ := SstoreRow.step_ok hm
        exact ⟨key, val, rest, hms⟩
    obtain ⟨hst', hmem'⟩ := step_sstore hst hRun
    exact ⟨key, val, rest, hst, hst', hmem'⟩
  refine ⟨⟨hAt, hhead⟩, key, val, rest, hs, ?_, ?_, hout, hmem⟩
  · simp only [SStoreKey, hs, List.headD_cons]
  · simp only [SStoreVal, hs, List.tail_cons, List.headD_cons]

/-! ### Computable `noSStore` checker over `SFunc` -/

/-- Decides whether a `NextOp` is `SSTORE`. -/
def nextOpIsSStore : NextOp → Bool
  | .plain .sstore => true
  | _ => false

/-- Decides conservatively whether every path through `f` executes zero `SSTORE` instructions. -/
def SFunc.noSStore (mask : List Bool) : SFunc → Bool
  | .next n f => !nextOpIsSStore n && f.noSStore mask
  | .pcAt _ f => f.noSStore mask
  | .dest f => f.noSStore mask
  | .branch f g => f.noSStore mask && g.noSStore mask
  | .branchTo f k => f.noSStore mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && f.noSStore mask
  | .last _ => true
  | .ret => true
  | .undefined => true

/-- Checks that `mask` marks a subset of entries closed under calls/jumps with zero `SSTORE`s. -/
def entriesNoSStore (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k =>
      !mask.getD k false || (fs[k]?.elim false (SFunc.noSStore mask))

private theorem entry_noSStore_of_mask {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesNoSStore fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.noSStore mask = true := by
  unfold entriesNoSStore at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

theorem SFunc.RunSpine.noSStore_of_tree {c : Cert} {mask : List Bool}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop}
    (hent : entriesNoSStore c.prog mask = true)
    (hs : SFunc.RunSpine c nd f endN) (hf : f.noSStore mask = true)
    (hend : ∀ mid, endN = some mid → SpineSStoreP mid P) :
    SpineSStoreP nd P := by
  induction hs generalizing P with
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro heq; cases heq) hst)
    · exact ih hf.1 hend w hw hst
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro heq; cases heq) hst)
    · exact ih hf.2 hend w hw hst
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro heq; cases heq) hst)
    · exact ih hf.1 hend w hw hst
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    have hgk := entry_noSStore_of_mask hent hf.2 hg
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro heq; cases heq) hst)
    · exact ih hgk hend w hw hst
  | last hop _ hpn _ =>
    intro w hw hst
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at hw
    subst hw
    have hc : w.start.context.code.getOp w.start.pc = some (.halt _) := hop
    exact False.elim (not_isSStore_of_code_ne (by rw [hc]; intro heq; cases heq) hst)
  | @next nd nx n f endN hAt _ hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true, Bool.not_eq_true'] at hf
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · have hne : w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore)) := by
        rw [hAt]
        intro heq
        have hnop := Op.next.inj (Option.some.inj heq)
        subst hnop
        cases hf.1
      exact False.elim (not_isSStore_of_code_ne hne hst)
    · exact ih hf.2 hend w hw hst
  | dest hop hpn _ _ ih =>
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro heq; cases heq) hst)
    · exact ih hf hend w hw hst
  | jump _ hg hop hpn _ _ ih =>
    simp only [SFunc.noSStore] at hf
    have hgk := entry_noSStore_of_mask hent hf hg
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro heq; cases heq) hst)
    · exact ih hgk hend w hw hst
  | ret _ hop hpn _ =>
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro heq; cases heq) hst)
    · exact hend _ rfl w hw hst
  | callHalt _ hg hop hpn _ _ ih =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    have hgk := entry_noSStore_of_mask hent hf.1 hg
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro heq; cases heq) hst)
    · exact ih hgk (fun _ hc => by cases hc) w hw hst
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [SFunc.noSStore, Bool.and_eq_true] at hf
    have hgk := entry_noSStore_of_mask hent hf.1 hg
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro heq; cases heq) hst)
    · exact ih1 hgk (fun _ hc => by cases hc; exact ih2 hf.2 hend) w hw hst
  | pcAt hAt _ hpn _ _ _ ih =>
    intro w hw hst
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact False.elim (not_isSStore_of_code_ne (by rw [hAt]; intro heq; cases heq) hst)
    · exact ih hf hend w hw hst

theorem SFunc.RunSpine.noSStore_of_entry {c : Cert} {mask : List Bool} {k : Nat} {g : SFunc}
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    (hent : entriesNoSStore c.prog mask = true) (hmk : mask.getD k false = true)
    (hg : c.prog[k]? = some g) (hs : SFunc.RunSpine c nd g endN)
    (hend : ∀ mid, endN = some mid → SpineSStoreP mid P) :
    SpineSStoreP nd P :=
  hs.noSStore_of_tree hent (entry_noSStore_of_mask hent hmk hg) hend

/-! ### Computable `noMemWrite` checker over `SFunc` -/

/-- Decides conservatively whether a non-jump instruction preserves every byte of EVM memory. -/
def nextOpPreservesMem : NextOp → Bool
  | .push .. => true
  | .plain op =>
    match PlainOp.family op with
    | .word _ => true
    | .shuffle _ => true
    | .log _ => true
    | .store _ => true
    | .memory ⟨_, _, .load, _⟩ => true
    | .memory ⟨_, _, .digest, _⟩ => true
    | .memory _ => false
    | .read ⟨_, _, _, .push _⟩ => true
    | .read _ => false
  | _ => false

theorem NextOp.Run.byteEq_of_preservesMem {ctx : CallContext} {s s' : Frame.State} {n : NextOp}
    (hpm : nextOpPreservesMem n = true) (run : NextOp.Run ctx s n s') :
    s'.memory.ByteEq s.memory := by
  cases n with
  | push bs hb =>
    rw [(step_push run).2.1]
    exact Memory.ByteEq.refl _
  | plain op =>
    obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
    simp only [PlainOp.step, PlainOp.stepCore, Family.step] at h
    dsimp only [nextOpPreservesMem] at hpm
    cases hfam : PlainOp.family op with
    | word row =>
      rw [hfam] at h
      obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
      obtain ⟨_, _, _, _, _, _, hmem, _⟩ := WordRow.step_ok hm
      intro j
      rw [Frame.State.memory, Frame.State.withMachine_machine, hmem]
    | shuffle row =>
      rw [hfam] at h
      obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := ShuffleRow.step_ok hm
      exact Memory.ByteEq.refl _
    | log row =>
      rw [hfam] at h
      simp only [Frame.State.liftLog] at h
      split at h
      · cases h
      · rename_i m log hm
        cases h
        obtain ⟨_, _, _, _, _, _, _, _, _, hm'⟩ := LogRow.step_ok hm
        rw [hm']
        intro j
        exact Memory.byteAt_extend _ _ _ _
    | store kind =>
      rw [hfam] at h
      cases kind with
      | persistent =>
        simp only [Frame.State.liftStore] at h
        split at h
        · cases h
        · rename_i m t hm
          cases h
          obtain ⟨_, _, _, _, _, _, _, _, hmem, _⟩ := SstoreRow.step_ok hm
          intro j
          simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine,
            Frame.State.withMachine_machine, hmem]
      | transient =>
        simp only [Frame.State.liftStore] at h
        split at h
        · cases h
        · rename_i m t hm
          cases h
          obtain ⟨_, _, _, _, _, _, -, rfl, -⟩ := TstoreRow.step_ok hm
          intro j
          simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine,
            Frame.State.withMachine_machine]
    | memory row =>
      rw [hfam] at h hpm
      obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
      obtain ⟨_, args, _, _, _, _, happ, _⟩ := MemoryRow.step_ok hm
      rcases row with ⟨avail, arity, eff, base⟩
      cases eff with
      | copy _ => cases hpm
      | move => cases hpm
      | storeWord => cases hpm
      | storeByte => cases hpm
      | load =>
        simp only [MemoryEffect.apply] at happ
        have hmem := (Prod.mk.inj (Option.some.inj happ)).1
        intro j
        simp only [Frame.State.memory, Frame.State.withMachine_machine, ← hmem]
        exact Memory.byteAt_extend _ _ _ _
      | digest =>
        rcases args with ⟨index, size⟩
        dsimp only at happ
        rw [MemoryEffect.apply_digest] at happ
        have hmem := (Prod.mk.inj (Option.some.inj happ)).1
        intro j
        simp only [Frame.State.memory, Frame.State.withMachine_machine, ← hmem]
        exact Memory.byteAt_extend _ _ _ _
    | read row =>
      rw [hfam] at h hpm
      simp only [Frame.State.liftRead] at h
      split at h
      · cases h
      · rename_i m t hm
        cases h
        obtain ⟨_, key, m1, hpop, _, _, _, hdone⟩ := ReadRow.step_ok hm
        rcases row with ⟨avail, target, price, res⟩
        cases res with
        | copyCode _ => cases hpm
        | push f =>
          obtain ⟨_, _, hm1⟩ := hdone
          have hmemPop : m1.memory = s.memory := by
            cases target with
            | recipient => cases hpop; rfl
            | account =>
              simp only [ReadTarget.pop, Machine.popToAddress] at hpop
              split at hpop
              · cases hpop
              · rename_i w m' hp
                cases hpop
                obtain ⟨_, _, rfl⟩ := InstructionStep.pop_eq_ok hp
                rfl
            | slot | transient =>
              obtain ⟨_, _, rfl⟩ := InstructionStep.pop_eq_ok hpop
              rfl
          have hkeeps := Frame.State.applyReadTouch_keeps ctx.block.rules t
            (s.withMachine m)
          intro j
          rw [Frame.State.memory, hkeeps.1, Frame.State.withMachine_machine, hm1, hmemPop]
  | dupn _ => cases hpm
  | swapn _ => cases hpm
  | exchange _ => cases hpm
  | message _ => cases hpm

/-- Decides conservatively whether every terminating or returning path through `f` preserves all
memory bytes. -/
def SFunc.noMemWrite (mask : List Bool) : SFunc → Bool
  | .next n f => nextOpPreservesMem n && f.noMemWrite mask
  | .pcAt _ f => f.noMemWrite mask
  | .dest f => f.noMemWrite mask
  | .branch f g => f.noMemWrite mask && g.noMemWrite mask
  | .branchTo f k => f.noMemWrite mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && f.noMemWrite mask
  | .last _ => true
  | .ret => true
  | .undefined => true

/-- Checks that `mask` marks a subset of entries closed under calls/jumps that preserve memory. -/
def entriesNoMemWrite (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k =>
      !mask.getD k false || (fs[k]?.elim false (SFunc.noMemWrite mask))

private theorem entry_noMemWrite_of_mask {fs : List SFunc} {mask : List Bool} {k : Nat}
    {g : SFunc} (hent : entriesNoMemWrite fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.noMemWrite mask = true := by
  unfold entriesNoMemWrite at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

theorem SFunc.RunSpine.noMemWrite_of_tree {c : Cert} {mask : List Bool}
    {nd mid : Frame.Run.Node} {f : SFunc}
    (hent : entriesNoMemWrite c.prog mask = true)
    (hs : SFunc.RunSpine c nd f (some mid)) (hf : f.noMemWrite mask = true) :
    mid.start.state.memory.ByteEq nd.start.state.memory := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ _ pb _ ih =>
    simp only [SFunc.noMemWrite, Bool.and_eq_true] at hf
    have hmid := ih hf.1 hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | succ _ _ _ _ _ pb _ ih =>
    simp only [SFunc.noMemWrite, Bool.and_eq_true] at hf
    have hmid := ih hf.2 hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | toZero _ _ _ pb _ ih =>
    simp only [SFunc.noMemWrite, Bool.and_eq_true] at hf
    have hmid := ih hf.1 hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | toSucc _ _ _ hg _ _ pb _ ih =>
    simp only [SFunc.noMemWrite, Bool.and_eq_true] at hf
    have hmid := ih (entry_noMemWrite_of_mask hent hf.2 hg) hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | last => cases hend
  | next _ hRun _ _ _ ih =>
    simp only [SFunc.noMemWrite, Bool.and_eq_true] at hf
    exact (ih hf.2 hend).trans (NextOp.Run.byteEq_of_preservesMem hf.1 hRun)
  | dest _ _ hb _ ih =>
    have hmid := ih hf hend
    exact fun j => (hmid j).trans (by rw [Burn.memory_eq hb])
  | jump _ hg _ _ pb _ ih =>
    simp only [SFunc.noMemWrite] at hf
    have hmid := ih (entry_noMemWrite_of_mask hent hf hg) hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | ret _ _ _ pb =>
    cases hend
    intro j
    rw [PopBurn.memory_eq pb]
  | callHalt => cases hend
  | callRet _ _ hg _ _ pb _ _ _ ih1 ih2 =>
    simp only [SFunc.noMemWrite, Bool.and_eq_true] at hf
    have h1 := ih1 (entry_noMemWrite_of_mask hent hf.1 hg) rfl
    have h2 := ih2 hf.2 hend
    exact (h2.trans h1).trans (fun j => by rw [PopBurn.memory_eq pb])
  | pcAt _ hRun _ _ _ _ ih =>
    have hpc : nextOpPreservesMem (.plain .pc) = true := rfl
    exact (ih hf hend).trans (NextOp.Run.byteEq_of_preservesMem hpc hRun)

theorem SFunc.RunSpine.noMemWrite_of_entry {c : Cert} {mask : List Bool} {k : Nat} {g : SFunc}
    {nd mid : Frame.Run.Node}
    (hent : entriesNoMemWrite c.prog mask = true) (hmk : mask.getD k false = true)
    (hg : c.prog[k]? = some g) (hs : SFunc.RunSpine c nd g (some mid)) :
    mid.start.state.memory.ByteEq nd.start.state.memory :=
  hs.noMemWrite_of_tree hent (entry_noMemWrite_of_mask hent hmk hg)

/-- Decides conservatively whether every execution path through `f` halts or exits rather than
returning/jumping to a caller continuation. -/
def SFunc.alwaysHalts : SFunc → Bool
  | .next _ f => f.alwaysHalts
  | .pcAt _ f => f.alwaysHalts
  | .dest f => f.alwaysHalts
  | .branch f g => f.alwaysHalts && g.alwaysHalts
  | .branchTo _ _ => false
  | .jump _ => false
  | .callNext _ f => f.alwaysHalts
  | .last _ => true
  | .ret => false
  | .undefined => true

theorem SFunc.RunSpine.false_of_alwaysHalts {c : Cert} {nd mid : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunSpine c nd f (some mid)) (hh : f.alwaysHalts = true) : False := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ _ _ _ ih =>
    simp only [SFunc.alwaysHalts, Bool.and_eq_true] at hh
    exact ih hh.1 hend
  | succ _ _ _ _ _ _ _ ih =>
    simp only [SFunc.alwaysHalts, Bool.and_eq_true] at hh
    exact ih hh.2 hend
  | toZero _ _ _ _ _ ih => cases hh
  | toSucc => cases hh
  | last => cases hend
  | next _ _ _ _ _ ih => exact ih hh hend
  | dest _ _ _ _ ih => exact ih hh hend
  | jump => cases hh
  | ret => cases hh
  | callHalt => cases hend
  | callRet _ _ _ _ _ _ _ _ _ _ ih2 => exact ih2 hh hend
  | pcAt _ _ _ _ _ _ ih => exact ih hh hend

/-- Decides conservatively whether every returning path through `f` preserves all memory bytes,
ignoring memory writes on unconditionally halting branches. -/
def SFunc.noMemWriteOnRet (mask : List Bool) : SFunc → Bool
  | .next n f => (nextOpPreservesMem n && f.noMemWriteOnRet mask) || f.alwaysHalts
  | .pcAt _ f => f.noMemWriteOnRet mask
  | .dest f => f.noMemWriteOnRet mask
  | .branch f g =>
    (f.noMemWriteOnRet mask || f.alwaysHalts) && (g.noMemWriteOnRet mask || g.alwaysHalts)
  | .branchTo f k => (f.noMemWriteOnRet mask || f.alwaysHalts) && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && (f.noMemWriteOnRet mask || f.alwaysHalts)
  | .last _ => true
  | .ret => true
  | .undefined => true

/-- Checks that `mask` marks entries closed under calls/jumps whose returning paths preserve memory. -/
def entriesNoMemWriteOnRet (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k =>
      !mask.getD k false || (fs[k]?.elim false (SFunc.noMemWriteOnRet mask))

private theorem entry_noMemWriteOnRet_of_mask {fs : List SFunc} {mask : List Bool} {k : Nat}
    {g : SFunc} (hent : entriesNoMemWriteOnRet fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.noMemWriteOnRet mask = true := by
  unfold entriesNoMemWriteOnRet at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

theorem SFunc.RunSpine.noMemWriteOnRet_of_tree {c : Cert} {mask : List Bool}
    {nd mid : Frame.Run.Node} {f : SFunc}
    (hent : entriesNoMemWriteOnRet c.prog mask = true)
    (hs : SFunc.RunSpine c nd f (some mid)) (hf : f.noMemWriteOnRet mask = true) :
    mid.start.state.memory.ByteEq nd.start.state.memory := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ _ pb hs' ih =>
    simp only [SFunc.noMemWriteOnRet, Bool.and_eq_true, Bool.or_eq_true] at hf
    have hf' : _ := hf.1
    rcases hf' with hok | hh
    · have hmid := ih hok hend
      exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
    · rw [← hend] at hs'
      exact False.elim (hs'.false_of_alwaysHalts hh)
  | succ _ _ _ _ _ pb hs' ih =>
    simp only [SFunc.noMemWriteOnRet, Bool.and_eq_true, Bool.or_eq_true] at hf
    rcases hf.2 with hok | hh
    · have hmid := ih hok hend
      exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
    · rw [← hend] at hs'
      exact False.elim (hs'.false_of_alwaysHalts hh)
  | toZero _ _ _ pb hs' ih =>
    simp only [SFunc.noMemWriteOnRet, Bool.and_eq_true, Bool.or_eq_true] at hf
    rcases hf.1 with hok | hh
    · have hmid := ih hok hend
      exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
    · rw [← hend] at hs'
      exact False.elim (hs'.false_of_alwaysHalts hh)
  | toSucc _ _ _ hg _ _ pb _ ih =>
    simp only [SFunc.noMemWriteOnRet, Bool.and_eq_true] at hf
    have hmid := ih (entry_noMemWriteOnRet_of_mask hent hf.2 hg) hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | last => cases hend
  | next _ hRun _ _ hs' ih =>
    simp only [SFunc.noMemWriteOnRet, Bool.or_eq_true, Bool.and_eq_true] at hf
    rcases hf with ⟨hpm, hok⟩ | hh
    · exact (ih hok hend).trans (NextOp.Run.byteEq_of_preservesMem hpm hRun)
    · rw [← hend] at hs'
      exact False.elim (hs'.false_of_alwaysHalts hh)
  | dest _ _ hb _ ih =>
    have hmid := ih hf hend
    exact fun j => (hmid j).trans (by rw [Burn.memory_eq hb])
  | jump _ hg _ _ pb _ ih =>
    simp only [SFunc.noMemWriteOnRet] at hf
    have hmid := ih (entry_noMemWriteOnRet_of_mask hent hf hg) hend
    exact fun j => (hmid j).trans (by rw [PopBurn.memory_eq pb])
  | ret _ _ _ pb =>
    cases hend
    intro j
    rw [PopBurn.memory_eq pb]
  | callHalt => cases hend
  | callRet _ _ hg _ _ pb _ _ hs2 ih1 ih2 =>
    simp only [SFunc.noMemWriteOnRet, Bool.and_eq_true, Bool.or_eq_true] at hf
    have h1 := ih1 (entry_noMemWriteOnRet_of_mask hent hf.1 hg) rfl
    rcases hf.2 with hok | hh
    · have h2 := ih2 hok hend
      exact (h2.trans h1).trans (fun j => by rw [PopBurn.memory_eq pb])
    · rw [← hend] at hs2
      exact False.elim (hs2.false_of_alwaysHalts hh)
  | pcAt _ hRun _ _ _ _ ih =>
    simp only [SFunc.noMemWriteOnRet] at hf
    have hpc : nextOpPreservesMem (.plain .pc) = true := rfl
    exact (ih hf hend).trans (NextOp.Run.byteEq_of_preservesMem hpc hRun)

theorem SFunc.RunSpine.noMemWriteOnRet_of_entry {c : Cert} {mask : List Bool} {k : Nat} {g : SFunc}
    {nd mid : Frame.Run.Node}
    (hent : entriesNoMemWriteOnRet c.prog mask = true) (hmk : mask.getD k false = true)
    (hg : c.prog[k]? = some g) (hs : SFunc.RunSpine c nd g (some mid)) :
    mid.start.state.memory.ByteEq nd.start.state.memory :=
  hs.noMemWriteOnRet_of_tree hent (entry_noMemWriteOnRet_of_mask hent hmk hg)

/-! ### World-preserving checker and `SpineSeg` world-carrying combinators -/

private theorem parentNext_ctx {nd nx : Frame.Run.Node} (hpn : nd.parentNext = some nx) :
    nx.start.context = nd.start.context :=
  (parentNext_context hpn).1

/-- Joint segment property along a `SFunc.RunSpine`: if every returned continuation node satisfies
`SpineSStoreP mid P`, then `nd` satisfies `SpineSStoreP nd P`; and any returned node satisfies `Q`. -/
def SpineSeg (P Q : Frame.Run.Node → Prop) (nd : Frame.Run.Node)
    (endN : Option Frame.Run.Node) : Prop :=
  ((∀ mid, endN = some mid → SpineSStoreP mid P) → SpineSStoreP nd P) ∧
    (∀ mid, endN = some mid → Q mid)

theorem SpineSeg.spineSStore {P Q : Frame.Run.Node → Prop} {nd : Frame.Run.Node}
    (h : SpineSeg P Q nd none) : SpineSStoreP nd P :=
  h.1 (fun _ hm => by cases hm)

theorem SpineSeg.of_noSStore {P Q : Frame.Run.Node → Prop} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} (hno : SpineSStoreP nd P)
    (hq : ∀ mid, endN = some mid → Q mid) : SpineSeg P Q nd endN :=
  ⟨fun _ => hno, hq⟩

theorem spineSeg_step_non_sstore {nd nx : Frame.Run.Node} {op : Op} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop}
    (hop : nd.start.context.code.getOp nd.start.pc = some op)
    (hne : op ≠ .next (.plain .sstore))
    (hpn : nd.parentNext = some nx)
    (hnext : SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  refine ⟨fun hend w hw hst => ?_, hnext.2⟩
  rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact False.elim (not_isSStore_of_code_ne (by rw [hop]; intro heq; exact hne (Option.some.inj heq)) hst)
  · exact (hnext.1 hend) w hw hst

/-- An optional frame-spine origin for continuation proofs that need to identify the
executed instructions. Walks without an origin keep the ordinary `SpineSeg` interface. -/
class SpineOrigin where
  root : Option Frame.Run.Node

instance : SpineOrigin := ⟨none⟩

/-- A located node's spine is a suffix of the selected frame spine. -/
def SpineOrigin.At (o : SpineOrigin) (nd : Frame.Run.Node) : Prop :=
  ∀ root, o.root = some root → Frame.Run.spine nd.run <:+ Frame.Run.spine root.run

theorem SpineOrigin.At.next {o : SpineOrigin} {nd nx : Frame.Run.Node} (h : o.At nd)
    (hn : nd.parentNext = some nx) : o.At nx := by
  intro root hr
  have hnd := h root hr
  rw [spine_of_parentNext_some hn] at hnd
  exact (List.suffix_cons _ _).trans hnd

/-- Returning from a lifted internal call preserves its place on the enclosing frame spine. -/
theorem SFunc.RunSpine.returnAt {o : SpineOrigin} {c : Cert} {nd mid : Frame.Run.Node}
    {f : SFunc} (hs : SFunc.RunSpine c nd f (some mid)) (ha : o.At nd) : o.At mid := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ hpn _ _ ih | succ _ _ _ _ hpn _ _ ih | toZero _ _ hpn _ _ ih
  | toSucc _ _ _ _ _ hpn _ _ ih | next _ _ hpn _ _ ih | dest _ hpn _ _ ih
  | jump _ _ _ hpn _ _ ih | pcAt _ _ hpn _ _ _ ih => exact ih (ha.next hpn) hend
  | ret _ _ hpn _ => cases hend; exact ha.next hpn
  | last | callHalt => cases hend
  | callRet _ _ _ _ hpn _ _ _ _ ih1 ih2 => exact ih2 (ih1 (ha.next hpn) rfl) hend

/-- A segment proof whose continuation can use the fact that its node is on the chosen spine. -/
@[reducible] def SpineSegAt [o : SpineOrigin] (P Q : Frame.Run.Node → Prop) (nd : Frame.Run.Node)
    (endN : Option Frame.Run.Node) : Prop :=
  match o.root with
  | none => SpineSeg P Q nd endN
  | some _ => o.At nd → SpineSeg P Q nd endN

theorem SpineSegAt.of_at [o : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} (h : o.At nd → SpineSeg P Q nd endN) :
    SpineSegAt P Q nd endN := by
  unfold SpineSegAt
  cases he : o.root with
  | none => exact h fun _ hr => by rw [he] at hr; cases hr
  | some => exact h

theorem SpineSegAt.run [o : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} (h : SpineSegAt P Q nd endN) (ha : o.At nd) :
    SpineSeg P Q nd endN := by
  unfold SpineSegAt at h
  cases he : o.root with
  | none => rw [he] at h; exact h
  | some => rw [he] at h; exact h ha

theorem SpineSegAt.step_non_sstore [o : SpineOrigin] {nd nx : Frame.Run.Node}
    {op : Op} {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop}
    (hop : nd.start.context.code.getOp nd.start.pc = some op) (hne : op ≠ .next (.plain .sstore))
    (hpn : nd.parentNext = some nx) (h : SpineSegAt P Q nx endN) : SpineSegAt P Q nd endN :=
  SpineSegAt.of_at fun ha => spineSeg_step_non_sstore hop hne hpn (SpineSegAt.run h (ha.next hpn))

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
    simp only [PlainOp.step, PlainOp.stepCore, Family.step] at h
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

/-- `SSTORE` with the world carried: the stored word is read back at its key, every other key of the
recipient, every other account and the transient storage keep their words. The store node itself
must satisfy `P`. -/
theorem cpsW_sstore [o : SpineOrigin] {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {slot val : U256} {rest : List U256}
    {mem : Memory} {W : Jaune.World}
    (hs : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = slot :: val :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hp : IsSStoreNode nd → P nd)
    (k : ∀ nx (W' : Jaune.World), SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W' →
      (Jaune.State.get W'.state ctx.recipient).storage.get slot = val →
      (∀ k', k' ≠ slot → (Jaune.State.get W'.state ctx.recipient).storage.get k' =
        (Jaune.State.get W.state ctx.recipient).storage.get k') →
      W'.transientStorage = W.transientStorage →
      (∀ a', a' ≠ ctx.recipient → Jaune.State.get W'.state a' = Jaune.State.get W.state a') →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', htr, hget, hother, hacc, -⟩ := step_sstore_world hst hrun
    have hc' := (parentNext_ctx hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    subst hctx hw
    apply SpineSegAt.of_at
    intro ha
    have hnext := SpineSegAt.run (k _ _ hs' hc' hst' hm' rfl hget hother htr hacc) (ha.next hpn)
    refine ⟨fun hend w hw' hwst => ?_, hnext.2⟩
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw'
    rcases hw' with rfl | hw'
    · exact hp hwst
    · exact (hnext.1 hend) w hw' hwst

/-- Jump-free stepping with the world: `cpsW_jump`. -/
theorem cpsW_jump [o : SpineOrigin] {c : Cert} {nd : Frame.Run.Node} {jIdx : Nat} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {d : U256} {rest : List U256} {mem : Memory}
    {W : Jaune.World}
    (hs : SFunc.RunSpine c nd (.jump jIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx g, c.prog[jIdx]? = some g → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | jump d' hg hop hpn pb hs' =>
    have hc' := (parentNext_ctx hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn
      (k _ _ hg hs' hc' hs1 hm1 ((PopBurn.world_eq pb).trans hw))

/-- `branchTo` (a conditional jump to an entry) with the world carried. -/
theorem cpsW_branchTo [o : SpineOrigin] {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {kIdx : Nat}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d w : U256} {rest : List U256} {mem : Memory} {W : Jaune.World}
    (hs : SFunc.RunSpine c nd (.branchTo f kIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN)
    (knz : ∀ nx g, w ≠ 0 → c.prog[kIdx]? = some g → SFunc.RunSpine c nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | toZero d' hop hpn pb hs' =>
    have hc' := (parentNext_ctx hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn
      (kz _ hw0 hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hc' := (parentNext_ctx hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (by intro h; cases h) hpn
      (knz _ _ (by rw [hweq]; exact hwnz) hg hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))

/-- A three-argument word operation (`addmod`, `mulmod`) with the world carried. -/
theorem cpsW_ternary [o : SpineOrigin] {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory} {W : Jaune.World}
    {op : PlainOp} {fn : U256 → U256 → U256 → U256} {cost : Nat} {x y z : U256}
    {rest : List U256} (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.ternary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: z :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y z :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_ternary hf hst hrun
    have hc' := (parentNext_ctx hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact SpineSegAt.step_non_sstore hop (fun h => hne (by cases h; rfl)) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

end Blanc.Lift
