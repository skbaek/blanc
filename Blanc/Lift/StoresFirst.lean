import Blanc.Lift.SpineHashes

/-!
# Persistent stores before the first external call

A kernel-checkable tree class whose runs make every `SSTORE` before every external call on the
spine: `SFunc.storesFirst` lets a tree store freely until it reaches a message instruction or an
internal callee that may make one, and asks the rest of the tree to store nothing
(`SFunc.noSStore`). Callees that store are admitted only when they make no external call
(`SFunc.internalOnly`).

* `StoresFirst nd`: on `nd`'s spine, no `SSTORE` lies at or after a call node.
* `SFunc.RunSpine.storesFirst_of_tree`: a run of a checked tree, ending where nothing stores
  afterwards, has `StoresFirst`.

Contract-neutral.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A node on the spine of a node on `y`'s spine lies on `y`'s spine. -/
theorem spine_mem_spine_trans {y x z : Frame.Run.Node} (hx : x ∈ Frame.Run.spine y.run)
    (hz : z ∈ Frame.Run.spine x.run) : z ∈ Frame.Run.spine y.run := by
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
  rw [Blanc.Chain.spine_drop y.run j x (by rw [List.getElem?_eq_getElem hj, hjx])] at hz
  exact List.mem_of_mem_drop hz

/-- **Stores before calls**: no `SSTORE` on `nd`'s spine lies at or after one of its call nodes. -/
def StoresFirst (nd : Frame.Run.Node) : Prop :=
  ∀ x ∈ Frame.Run.spine nd.run, IsCallNode x = true → SpineSStoreP x (fun _ => False)

/-- Decides conservatively that every run of the tree stores only before its first external
call: after a message instruction, and after an internal callee that may make one (an entry of
`post`, which stores nothing), the tree stores nothing; callees outside `post` must make no
external call (`msgFree`); jumps go to entries `pre` marks. -/
def SFunc.storesFirst (pre post : List Bool) (msgFree : Nat → Bool) : SFunc → Bool
  | .next (.message _) f => f.noSStore post
  | .next _ f => f.storesFirst pre post msgFree
  | .pcAt _ f => f.storesFirst pre post msgFree
  | .dest f => f.storesFirst pre post msgFree
  | .branch f g => f.storesFirst pre post msgFree && g.storesFirst pre post msgFree
  | .branchTo f k => f.storesFirst pre post msgFree && pre.getD k false
  | .jump k => pre.getD k false
  | .callNext k f =>
    (msgFree k && f.storesFirst pre post msgFree) || (post.getD k false && f.noSStore post)
  | .last _ => true
  | .ret => true
  | .undefined => true

/-- Checks that every entry `pre` marks is a `storesFirst` tree. -/
def entriesStoresFirst (fs : List SFunc) (pre post : List Bool) (msgFree : Nat → Bool) : Bool :=
  (List.range fs.length).all fun k =>
    !pre.getD k false || (fs[k]?.elim false (SFunc.storesFirst pre post msgFree))

theorem entry_storesFirst_of_check {fs : List SFunc} {pre post : List Bool} {msgFree : Nat → Bool}
    (hent : entriesStoresFirst fs pre post msgFree = true) {k : Nat} {g : SFunc}
    (hk : pre.getD k false = true) (hg : fs[k]? = some g) : g.storesFirst pre post msgFree = true := by
  unfold entriesStoresFirst at hent
  have pass := List.all_eq_true.mp hent k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hg).1)
  simpa only [hk, Bool.not_true, Bool.false_or, hg, Option.elim_some] using pass

/-- An entry a checked `noSStore` mask marks is a `noSStore` tree. -/
theorem entry_noSStore_of_mask' {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesNoSStore fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.noSStore mask = true := by
  unfold entriesNoSStore at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  rcases hent.2 k (List.getElem?_eq_some_iff.mp hg).1 with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simpa only [hg, Option.elim_some] using hok

private theorem not_call_of_op {nd : Frame.Run.Node}
    (h : ∀ x, nd.start.context.code.getOp nd.start.pc ≠ some (.next (.message x))) :
    IsCallNode nd = false := by
  cases hc : IsCallNode nd
  · rfl
  · obtain ⟨x, hx⟩ := isCallNode_getOp hc
    exact absurd hx (h x)

/-- A node that is neither a call nor a store, followed by a spine with stores first. -/
private theorem storesFirst_cons {nd nx : Frame.Run.Node} (hn : nd.parentNext = some nx)
    (notCall : IsCallNode nd = false) (rest : StoresFirst nx) : StoresFirst nd := by
  intro x hx call
  rw [spine_of_parentNext_some hn, List.mem_cons] at hx
  rcases hx with rfl | hx
  · rw [notCall] at call; cases call
  · exact rest x hx call

/-- A node that stores nothing, followed by a spine that stores nothing. -/
private theorem noStore_cons {nd nx : Frame.Run.Node} (hn : nd.parentNext = some nx)
    (notStore : ¬ IsSStoreNode nd) (rest : SpineSStoreP nx (fun _ => False)) :
    SpineSStoreP nd (fun _ => False) := by
  intro w hw store
  rw [spine_of_parentNext_some hn, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact notStore store
  · exact rest w hw store

/-- A spine that stores nothing has its stores first. -/
theorem StoresFirst.of_noStore {nd : Frame.Run.Node} (h : SpineSStoreP nd (fun _ => False)) :
    StoresFirst nd := fun _ hx _ w hw store => h w (spine_mem_spine_trans hx hw) store

/-- **A run of a `storesFirst` tree makes its stores before its calls**, given closures for the
three entry classes and a run end after which nothing stores. -/
theorem SFunc.RunSpine.storesFirst_of_tree {c : Cert} {pre post : List Bool} {msgFree : Nat → Bool}
    (hpost : entriesNoSStore c.prog post = true)
    (hpre : entriesStoresFirst c.prog pre post msgFree = true)
    (hfree : ∀ i g, msgFree i = true → c.prog[i]? = some g → g.internalOnly msgFree = true)
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine c nd f endN) (hf : f.storesFirst pre post msgFree = true)
    (hend : ∀ mid, endN = some mid → SpineSStoreP mid (fun _ => False)) :
    StoresFirst nd := by
  have jumpNotCall {nd : Frame.Run.Node} {j : JumpOp}
      (hop : nd.start.context.code.getOp nd.start.pc = some (.jump j)) : IsCallNode nd = false :=
    not_call_of_op fun x h => by rw [hop] at h; cases h
  have jumpNotStore {nd : Frame.Run.Node} {j : JumpOp}
      (hop : nd.start.context.code.getOp nd.start.pc = some (.jump j)) : ¬ IsSStoreNode nd :=
    not_isSStore_of_code_ne (by rw [hop]; intro h; cases h)
  induction hs with
  | zero _ hop hn _ _ ih =>
    simp only [SFunc.storesFirst, Bool.and_eq_true] at hf
    exact storesFirst_cons hn (jumpNotCall hop) (ih hf.1 hend)
  | succ _ _ _ hop hn _ _ ih =>
    simp only [SFunc.storesFirst, Bool.and_eq_true] at hf
    exact storesFirst_cons hn (jumpNotCall hop) (ih hf.2 hend)
  | toZero _ hop hn _ _ ih =>
    simp only [SFunc.storesFirst, Bool.and_eq_true] at hf
    exact storesFirst_cons hn (jumpNotCall hop) (ih hf.1 hend)
  | toSucc _ _ _ hg hop hn _ _ ih =>
    simp only [SFunc.storesFirst, Bool.and_eq_true] at hf
    exact storesFirst_cons hn (jumpNotCall hop) (ih (entry_storesFirst_of_check hpre hf.2 hg) hend)
  | @last nd _ _ hop _ hn _ =>
    intro x hx call
    rw [spine_of_parentNext_none hn, List.mem_singleton] at hx
    subst hx
    have hc : x.start.context.code.getOp x.start.pc = some (.halt _) := hop
    rw [not_call_of_op (fun y h => by rw [hc] at h; cases h)] at call
    cases call
  | @next nd nx op f endN hAt _ hn _ run ih =>
    have hc : nd.start.context.code.getOp nd.start.pc = some (.next op) := hAt
    cases op with
    | message x =>
      simp only [SFunc.storesFirst] at hf
      have rest := run.noSStore_of_tree hpost hf hend
      exact StoresFirst.of_noStore (noStore_cons hn (not_isSStore_of_code_ne (by rw [hc]; intro h; cases h)) rest)
    | plain | push | dupn | swapn | exchange =>
      simp only [SFunc.storesFirst] at hf
      exact storesFirst_cons hn (not_call_of_op fun y h => by rw [hc] at h; cases h) (ih hf hend)
  | dest hop hn _ _ ih =>
    simp only [SFunc.storesFirst] at hf
    exact storesFirst_cons hn (jumpNotCall hop) (ih hf hend)
  | jump _ hg hop hn _ _ ih =>
    simp only [SFunc.storesFirst] at hf
    exact storesFirst_cons hn (jumpNotCall hop) (ih (entry_storesFirst_of_check hpre hf hg) hend)
  | ret _ hop hn _ =>
    exact StoresFirst.of_noStore (noStore_cons hn (jumpNotStore hop) (hend _ rfl))
  | callHalt _ hg hop hn _ run _ =>
    simp only [SFunc.storesFirst, Bool.or_eq_true, Bool.and_eq_true] at hf
    rcases hf with ⟨free, _⟩ | ⟨quiet, _⟩
    · intro x hx call
      rw [spine_of_parentNext_some hn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [jumpNotCall hop] at call; cases call
      · obtain ⟨_, impossible, _⟩ := run.return_before_boundary hfree (hfree _ _ free hg) hx
          (by rw [call, Bool.true_or])
        cases impossible
    · have rest := run.noSStore_of_tree (P := fun _ => False) hpost (entry_noSStore_of_mask' hpost quiet hg)
        (fun _ h => by cases h)
      exact StoresFirst.of_noStore (noStore_cons hn (jumpNotStore hop) rest)
  | callRet _ _ hg hop hn _ callee _ cont _ ih2 =>
    simp only [SFunc.storesFirst, Bool.or_eq_true, Bool.and_eq_true] at hf
    rcases hf with ⟨free, after⟩ | ⟨quiet, after⟩
    · have rest := ih2 after hend
      intro x hx call
      rw [spine_of_parentNext_some hn, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [jumpNotCall hop] at call; cases call
      · obtain ⟨_, eq, atMid⟩ := callee.return_before_boundary hfree (hfree _ _ free hg) hx
          (by rw [call, Bool.true_or])
        cases Option.some.inj eq
        exact rest x atMid call
    · have tail := cont.noSStore_of_tree hpost after hend
      have rest := callee.noSStore_of_tree hpost (entry_noSStore_of_mask' hpost quiet hg)
        (fun _ h => by cases h; exact tail)
      exact StoresFirst.of_noStore (noStore_cons hn (jumpNotStore hop) rest)
  | pcAt hAt _ hn _ _ _ ih =>
    have hc : _ = some (Op.next (.plain .pc)) := hAt
    simp only [SFunc.storesFirst] at hf
    exact storesFirst_cons hn (not_call_of_op fun y h => by rw [hc] at h; cases h) (ih hf hend)

end Blanc.Lift
