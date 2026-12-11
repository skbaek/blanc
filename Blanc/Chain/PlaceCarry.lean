import Blanc.Chain.SpineCarry
import Blanc.Chain.DoneCallFacts
import Blanc.Chain.CodeKeeps
import Blanc.Chain.CodePersists
import Blanc.Chain.CodeHistoryTop
import Blanc.Chain.WordsHistoryMessage
import Blanc.Lift.SpineStorage
import Blanc.Lift.Store

/-!
# A property of one account's storage words at every point, from its stores

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC proxy's slots). For an account `a`
holding nonempty code and a property `Inv` of its storage words: if every `SSTORE` into `a`'s
storage keeps `Inv`, given `Inv` where it runs (and at every earlier node of its frame), and no
frame running as `a` self-destructs, then `Inv` holds at every node of every committed frame,
every frame start among them, and every finished exit; for a recorded root, also where it settles.

The obligations are per point, on the node's frame, and may use a frame predicate `Frm` (for
USDC: which code a frame running as `usdc` executes). `Frm` is carried into each committed child
by `descend`, which may use `Inv` at the call and where the child starts: so a frame predicate
that depends on the words (the code a proxy delegates to) is proved in the same induction.

The carry is `SpineCarry.frame` (`Blanc.Chain.CallView`) with `Inv` read on `a`'s words only:
a plain step of another account keeps `a` (J1, `step_keeps`); a plain step as `a` keeps every
word it does not store (`next_sload_eq`); entering a child, a child that finished at entry and a
committed child's return keep `a`'s storage; a call that does not commit is rolled back to the
call site's words (`RanAt.rollback_of_words`).
-/

namespace Blanc.Chain.PlaceCarry

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

/-! ## 1. Step facts -/

/-- A frame's last instruction keeps a protected account's storage, if the frame does not run as
it or the instruction is no `SELFDESTRUCT`. -/
theorem _root_.Blanc.Chain.CallView.HaltAt.storage_kept {F : Frame.Run.Node} {i : Nat} (c : HaltAt F i) {a : Address}
    (prot : c.r.state.world.state.Protected a)
    (safe : c.r.context.recipient ≠ a ∨ c.r.getOp ≠ some (.halt .selfdestruct)) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true →
      (e.state.world.state.get a).storage = (c.r.state.world.state.get a).storage := by
  intro e out finished
  have stepped : step c.r = .ok (.exit e) := by
    rw [c.stepped, out]
    rfl
  rcases safe with other | noDestruct
  · exact (step_keeps a c.r (.exit e) other prot stepped).storage
  · rcases e with ⟨o, s⟩ | ⟨o, s⟩ | ⟨o, s⟩
    · exact congrArg (fun st : State => (st.get a).storage) (finished_step_state noDestruct stepped).1
    · rw [out] at finished
      cases finished
    · rw [out] at finished
      cases finished

/-- A kept call returns its child's exit world to the caller, for every account holding code at
the call site. -/
theorem _root_.Blanc.Chain.CallView.RanAt.returned_kept {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) {a : Address}
    (coded : (c.r.state.world.state.get a).code.size ≠ 0) (kept : succeeded c.made.result = true) :
    ∃ e, c.raw = .ok e ∧ AccountKept a e.state.world c.state.world := by
  have commits : Frame.settlementCommits c.f c.raw = true :=
    (succeeded_bind_settle c.f c.raw).symm.trans kept
  obtain ⟨out', gas, sg, w, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
  obtain ⟨e, rawEq, settled⟩ := Except.bind_eq_ok success
  have settleKept : AccountKept a e.state.world w :=
    (settle_world settled).2 a (create_recipient_ne c.stepped coded)
  obtain ⟨res, resEq, world⟩ := resumeCaller_ok_world c.returned
  rw [success] at resEq
  cases resEq
  refine ⟨e, rawEq, ?_⟩
  rw [world]
  exact settleKept

/-- The successor of a storing node holds the stored value at the stored key of the recipient,
and every other key as before. -/
theorem sstore_post_world {ss ssNext : Frame.Run.Node} {a : Address}
    (hss : IsSStoreNode ss) (hpn : ss.parentNext = some ssNext)
    (hrec : ss.start.context.recipient = a) :
    (ssNext.start.state.world.state.get a).storage.get (SStoreKey ss) = SStoreVal ss ∧
      (∀ k', k' ≠ SStoreKey ss →
        (ssNext.start.state.world.state.get a).storage.get k' =
          (ss.start.state.world.state.get a).storage.get k') := by
  rcases ss with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd | callDone | callRan =>
    obtain ⟨_, _, _, hh⟩ := hss; simp only [Frame.Run.Node.head] at hh; cases hh
  | next hs rest =>
    have hnx : ssNext = ⟨_, out, rest⟩ := (Option.some.inj hpn).symm
    have hop := hss.1
    dsimp only at hrec
    have hs_next : NextOp.step r (.plain .sstore) = .next ssNext.start.pc ssNext.start.state := by
      rw [hnx]
      rw [step_of_next hop] at hs
      exact Except.ok.inj hs
    have hrun : NextOp.Run r.context r.state (.plain .sstore) ssNext.start.state :=
      ⟨r.pc, ssNext.start.pc, Or.inl hs_next⟩
    obtain ⟨_, h0⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
    simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h0
    split at h0
    · cases h0
    · rename_i m t hm
      obtain ⟨k, v, rst, -, hstk, -⟩ := SstoreRow.step_ok hm
      have hst : r.state.stack = k :: v :: rst := hstk
      obtain ⟨_, _, _, hst_self, hst_ne, _, _⟩ := step_sstore_world hst hrun
      have hk : SStoreKey ⟨r, out, .next hs rest⟩ = k := by unfold SStoreKey; rw [hst]; rfl
      have hv : SStoreVal ⟨r, out, .next hs rest⟩ = v := by unfold SStoreVal; rw [hst]; rfl
      rw [hk, hv, ← hrec]
      exact ⟨hst_self, hst_ne⟩

/-- **A plain step's word**: a plain step of a frame running as `a`, where `a` holds code, keeps
word `k` of `a`, or is an `SSTORE` to `k` that leaves there the value it stored. -/
theorem nextAt_word {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) {a : Address}
    (coded : (c.r.state.world.state.get a).code.size ≠ 0) (hrec : c.r.context.recipient = a)
    (k : U256) :
    (c.state.world.state.get a).storage.get k = (c.r.state.world.state.get a).storage.get k ∨
      (IsSStoreNode ⟨c.r, c.out, .next c.stepped c.rest⟩ ∧
        SStoreKey ⟨c.r, c.out, .next c.stepped c.rest⟩ = k ∧
        (c.state.world.state.get a).storage.get k = SStoreVal ⟨c.r, c.out, .next c.stepped c.rest⟩) := by
  by_cases hs : c.r.context.code.getOp c.r.pc = some (.next (.plain .sstore)) ∧
      c.r.state.stack.headD 0 = k
  · have isStore : IsSStoreNode ⟨c.r, c.out, .next c.stepped c.rest⟩ := ⟨hs.1, _, _, rfl⟩
    have post := (sstore_post_world isStore rfl hrec).1
    have key : SStoreKey ⟨c.r, c.out, .next c.stepped c.rest⟩ = k := hs.2
    refine .inr ⟨isStore, key, ?_⟩
    rw [← key]
    exact post
  · exact .inl (next_sload_eq (.inl coded) c.stepped fun hop _ heq => hs ⟨hop, heq⟩)

/-! ## 2. The words and the rules -/

/-- The storage words of `a` in a world. -/
def wordsOf (a : Address) (w : World) : U256 → U256 := fun k => (w.state.get a).storage.get k

/-- The node of a plain step. -/
abbrev nextNode {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) : Frame.Run.Node :=
  ⟨c.r, c.out, .next c.stepped c.rest⟩

/-- **The per-point obligations** for a property `Inv` of `a`'s words, along the frames `Frm`
admits. Each receives the frame, `Frm` of it, and `Inv` at every node of its spine so far.

* `sstore`: an `SSTORE` into `a`'s storage keeps `Inv`: the words with the stored key set to the
  stored value satisfy it.
* `noDestruct`: a frame running as `a` does not end at `SELFDESTRUCT`.
* `descend`: a committed child is admitted, given `Inv` where it starts. -/
structure PlaceRules (a : Address) (Inv : (U256 → U256) → Prop) (Frm : Frame.Run.Node → Prop) :
    Prop where
  sstore : ∀ {F : Frame.Run.Node} {i : Nat} (c : NextAt F i), Frm F →
    SpineUpTo (fun w => Inv (wordsOf a w)) F i → c.r.context.recipient = a → IsSStoreNode (nextNode c) →
    Inv (Function.update (wordsOf a c.r.state.world) (SStoreKey (nextNode c)) (SStoreVal (nextNode c)))
  noDestruct : ∀ {F : Frame.Run.Node} {i : Nat} (c : HaltAt F i), Frm F →
    SpineUpTo (fun w => Inv (wordsOf a w)) F i → c.r.context.recipient = a →
    c.r.getOp ≠ some (.halt .selfdestruct)
  descend : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), Frm F →
    SpineUpTo (fun w => Inv (wordsOf a w)) F i → Inv (wordsOf a c.cr.state.world) →
    succeeded c.made.result = true → Frm c.childNode

/-- What the carry observes: `Inv` before every instruction. -/
def StepSeen (a : Address) (Inv : (U256 → U256) → Prop) : Item → Prop
  | .step r => Inv (wordsOf a r.state.world)
  | .call _ _ _ => True

variable {a : Address} {Inv : (U256 → U256) → Prop} {Frm : Frame.Run.Node → Prop} {C : ByteArray}

private theorem words_eq_of_storage {w w' : World}
    (h : (w'.state.get a).storage = (w.state.get a).storage) : wordsOf a w' = wordsOf a w := by
  funext k
  unfold wordsOf
  rw [h]

/-- The frames the carry admits: `Frm`, with `a` holding `C` where the frame starts. -/
private def Admitted (a : Address) (C : ByteArray) (Frm : Frame.Run.Node → Prop)
    (F : Frame.Run.Node) : Prop :=
  Frm F ∧ F.start.state.world.state.getCode a = C

private theorem spine_coded (hC : C.size ≠ 0) {F n : Frame.Run.Node} (adm : Admitted a C Frm F)
    (hn : n ∈ Frame.Run.spine F.run) : (n.start.state.world.state.get a).code.size ≠ 0 := by
  change (n.start.state.world.state.getCode a).size ≠ 0
  rw [(spine_keep_code F.run hC adm.2).1 n hn]
  exact hC

/-- **The rules as a `SpineCarry`.** -/
theorem PlaceRules.spineCarry (rules : PlaceRules a Inv Frm) (hC : C.size ≠ 0) :
    SpineCarry (Admitted a C Frm) (fun _ => False) (fun w => Inv (wordsOf a w)) (StepSeen a Inv) where
  instruction := by
    intro F i n _ at_ upTo
    exact upTo i (Nat.le_refl i) n at_
  next := by
    intro F i c adm upTo
    have member : (nextNode c) ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have coded := spine_coded hC adm member
    have before := upTo i (Nat.le_refl i) (nextNode c) c.onSpine
    by_cases hrec : c.r.context.recipient = a
    · by_cases st : IsSStoreNode (nextNode c)
      · have post := sstore_post_world st rfl hrec
        have eq : wordsOf a c.state.world =
            Function.update (wordsOf a c.r.state.world) (SStoreKey (nextNode c)) (SStoreVal (nextNode c)) := by
          funext k
          by_cases hk : k = SStoreKey (nextNode c)
          · subst hk
            rw [Function.update_self]
            exact post.1
          · rw [Function.update_of_ne hk]
            exact post.2 k hk
        rw [eq]
        exact rules.sstore c adm.1 upTo hrec st
      · have eq : wordsOf a c.state.world = wordsOf a c.r.state.world := by
          funext k
          rcases nextAt_word c coded hrec k with same | ⟨isStore, -, -⟩
          · exact same
          · exact absurd isStore st
        rw [eq]
        exact before
    · have k := step_keeps a c.r (.next c.pc c.state) hrec (protected_of_code coded) c.stepped
      rw [words_eq_of_storage k.storage]
      exact before
  halt := by
    intro F i c adm upTo e out finished
    let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have coded := spine_coded hC adm member
    have before := upTo i (Nat.le_refl i) node c.onSpine
    have safe : c.r.context.recipient ≠ a ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
      by_cases hrec : c.r.context.recipient = a
      · exact .inr (rules.noDestruct c adm.1 upTo hrec)
      · exact .inl hrec
    rw [words_eq_of_storage (c.storage_kept (protected_of_code coded) safe e out finished)]
    exact before
  callDone := by
    intro F i c adm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have coded := spine_coded hC adm member
    have before := upTo i (Nat.le_refl i) node c.onSpine
    refine ⟨?_, trivial⟩
    rw [words_eq_of_storage (c.kept.2 a (protected_of_code coded)).storage]
    exact before
  enter := by
    intro F i c adm upTo
    have coded := spine_coded hC adm c.node_mem
    have before := upTo i (Nat.le_refl i) c.node c.onSpine
    obtain ⟨-, accounts⟩ := spawn_checkpoint_accounts c.stepped
    obtain ⟨hstorage, hcode, -⟩ := accounts a
    have hp := protected_of_code (hcode ▸ coded)
    have kept := (enter_keeps a _ hp (create_recipient_ne c.stepped coded)).1 _ c.entered
    rw [words_eq_of_storage (kept.storage.trans hstorage)]
    exact before
  rollback := by
    intro F i c _ upTo failed
    refine RanAt.rollback_of_words (Inv := fun w => Inv (wordsOf a w)) ?_ c failed
      (upTo i (Nat.le_refl i) c.node c.onSpine)
    intro w w' _ accounts hw
    rw [words_eq_of_storage (accounts a)]
    exact hw
  jumped := by
    intro F made inside after _ _ jump
    exact absurd jump id
  descend := by
    intro F i c adm upTo entry kept _
    have coded := spine_coded hC adm c.node_mem
    refine ⟨rules.descend c adm.1 upTo entry kept, ?_⟩
    change c.cr.state.world.state.getCode a = C
    unfold State.getCode
    rw [(enter_code c.stepped coded).1 c.cr c.entered]
    exact (spine_keep_code F.run hC adm.2).1 c.node c.node_mem
  returned := by
    intro F i c adm _ kept _ exits
    obtain ⟨e, raw, acc⟩ := c.returned_kept (spine_coded hC adm c.node_mem) kept
    rw [words_eq_of_storage acc.storage]
    exact exits e raw
  callSeen := by
    intro F i c _ _ _ _
    trivial

/-! ## 3. The carry -/

/-- **`Inv` of `a`'s words at every point of a frame.** In a frame `Frm` admits, entered where
`a` holds code `C` and `Inv` holds: `Inv` holds at every node of its spine, at a finished exit,
and before every instruction it or a committed descendant executes (so at every committed
descendant's start). -/
theorem place_carry_frame (rules : PlaceRules a Inv Frm) (hC : C.size ≠ 0) (F : Frame.Run.Node)
    (frm : Frm F) (code : F.start.state.world.state.getCode a = C)
    (start : Inv (wordsOf a F.start.state.world)) :
    (∀ n ∈ Frame.Run.spine F.run, Inv (wordsOf a n.start.state.world)) ∧
      (∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true → Inv (wordsOf a e.state.world)) ∧
      ∀ r, Item.step r ∈ everywhere (did F.run) → Inv (wordsOf a r.state.world) := by
  obtain ⟨spine, exits, seen⟩ := (rules.spineCarry hC).frame F ⟨frm, code⟩ start
  exact ⟨spine, exits, fun r h => seen _ h⟩

/-- **`Inv` of `a`'s words through a recorded root.** For a root where `a` holds code `C`
(`RootCodeAt`), whose frame `Frm` admits, with `Inv` at its checkpoint: `Inv` where it settles,
and before every committed instruction of its view (`executionDid`). -/
theorem place_carry_root (rules : PlaceRules a Inv Frm) (hC : C.size ≠ 0)
    (root : TopLevel.Execution) (hroot : RootCodeAt root a C) (frm : Frm (rootNode root))
    (atCheckpoint : Inv (wordsOf a root.frame.checkpoint.world)) :
    Inv (wordsOf a (settledWorld root)) ∧
      ∀ r, Item.step r ∈ everywhere [executionDid root] → Inv (wordsOf a r.state.world) := by
  have hcp : (root.frame.checkpoint.world.state.get a).code.size ≠ 0 := by
    change (root.frame.checkpoint.world.state.getCode a).size ≠ 0
    rw [hroot.checkpoint]
    exact hC
  have kent : AccountKept a root.frame.checkpoint.world root.running.state.world :=
    (enterWith_keeps_account a root.frame root.frame.checkpoint (Or.inr hcp)
      hroot.depositOther).1 root.running root.entered
  obtain ⟨settled, seen⟩ := (rules.spineCarry hC).root root ⟨frm, hroot.entry⟩ atCheckpoint
    (fun h => by rw [words_eq_of_storage kent.storage]; exact h)
    (fun _ exits => by
      unfold settledWorld
      split
      · rename_i hs
        obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hs
        rw [words_eq_of_storage ((settle_world hsettle).2 a hroot.depositOther).storage]
        exact exits e he
      · exact atCheckpoint)
    (fun _ _ => trivial)
  exact ⟨settled, fun r h => seen _ h⟩

end Blanc.Chain.PlaceCarry
