import Blanc.Composition.Uniswap.V4.Proof.MintCarry
import Blanc.Composition.Uniswap.V4.Proof.IntegrityBlockCarryFrame
import Blanc.Composition.Uniswap.V4.Proof.IntegrityFrameRules

/-!
# A key filed for good stays filed across a kept call

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintcarry5-20261212` (route (B)). The second case of
`MintInv` (`FiledOther`) is refuted where `MintInvCarried` is used: the request that mints `T`
records `P` with `P`'s id bits where it returns, while a key filed for good under those bits at the
request's start is still filed there. This file proves the persistence: `filedAs_call`, the
filed-key carry (`filedCarry`) with its base world free (`FiledAs ref w0 t`: the words filed under
`ref`'s id prefix are as at `w0`, and the tick spacing filed at `w0` is nonzero).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The words filed under `ref`'s id prefix for `t` are as at `w0`.** -/
def FiledAs (ref w0 : World) (t : U256) (w : World) : Prop :=
  ∀ j < 3, sload Posm.addr w (filedSlot ref t j) = sload Posm.addr w0 (filedSlot ref t j)

theorem FiledAs.of_posm {ref w0 : World} {t : U256} {w w' : World} (kept : FiledAs ref w0 t w)
    (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) : FiledAs ref w0 t w' :=
  fun j lt => (posm _).trans (kept j lt)

/-- Where the filed words are as at `w0`, and the spacing filed at `w0` is nonzero, the check
before a filing fails. -/
theorem FiledAs.not_unfiled {ref w0 : World} {t : U256} {w : World} (kept : FiledAs ref w0 t w)
    (filed : spacingBits w0 ref t ≠ 0) : ¬ Unfiled ref t w := by
  unfold Unfiled spacingBits
  rw [kept 1 (by decide)]
  exact filed

/-- What a call observes: the filed words are as at `w0` where its caller resumes. -/
def FiledAsSeen (ref w0 : World) (t : U256) : Item → Prop
  | .call _ _ after => FiledAs ref w0 t after
  | .step _ => True

/-- **What the carry assumes** of the items `L` lists. -/
structure FiledAsHyps (hist : History) (ref w0 : World) (t : U256) (L : List Item) : Prop where
  runs : PosmCodeRunsIn L
  spacing : spacingBits w0 ref t ≠ 0
  ownerApart : PosmSlotsApart hist ref t (Lp.owner ref t) []
  posmApart : ∀ F, Listed L F → PosmFrame F → ∀ a, PosmSlotsApart hist ref t a [] →
    PosmPreApart (ownHashes F ++ watchedPre ref t a)

/-- **The filed-key carry from any base world**: no frame stores to the three words filed under
`ref`'s id prefix while they are as at `w0`, whose filed spacing is nonzero. -/
theorem filedAsCarry {hist : History} {ref w0 : World} {t : U256} {L : List Item}
    (h : FiledAsHyps hist ref w0 t L) :
    SpineCarry (FiledFrm L) (fun _ => False) (FiledAs ref w0 t) (FiledAsSeen ref w0 t) where
  instruction := fun _ _ _ => trivial
  next := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
    have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
    have kept : FiledAs ref w0 t c.r.state.world := upTo i (Nat.le_refl i) node at_
    have ctx : c.r.context = F.start.context := spine_context F.run node member
    by_cases recipient : F.start.context.recipient = Posm.addr
    · have frame := frm.1.posmFrame recipient
      have stores := ((posmFrameRules F frame (allStaticProtectedKept F) frm.1.facts.frameSized_core).2
        ref t (Lp.owner ref t) (h.posmApart F frm.1.listed frame _ h.ownerApart))
      intro j lt
      rcases PosmFrame.next_word frame frm.1.posmCodedStart c (k := filedSlot ref t j)
          (Nat.mod_lt _ (by decide)) with same | ⟨st, -⟩
      · exact same.trans (kept j lt)
      · exact absurd (stores.filed node j lt st)
          (SpineUpTo.not_checkedBefore upTo at_ fun x kept' => kept'.not_unfiled h.spacing)
    · exact kept.of_posm (c.sload_other (frm.1.posmCoded member) (by rw [ctx]; exact recipient))
  halt := by
    intro F i c frm upTo e out finished
    let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have kept : FiledAs ref w0 t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have ctx : c.r.context = F.start.context := spine_context F.run node member
    have safe : c.r.context.recipient ≠ Posm.addr ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
      by_cases recipient : F.start.context.recipient = Posm.addr
      · exact .inr ((frm.1.posmFrame recipient).not_selfdestruct member)
      · exact .inl (by rw [ctx]; exact recipient)
    have storage := c.storage_kept (protected_of_code (frm.1.posmCoded member)) safe e out finished
    exact kept.of_posm fun k => by unfold sload; rw [storage]
  callDone := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have kept : FiledAs ref w0 t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have keptP := c.kept.2 Posm.addr (.inr (frm.1.posmCoded member))
    have after : FiledAs ref w0 t c.state.world := kept.of_posm keptP.sload_eq
    exact ⟨after, after⟩
  enter := by
    intro F i c frm upTo
    have kept : FiledAs ref w0 t c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    exact kept.of_posm (callRan_entry_words (n := c.node) rfl (frm.1.posmCoded c.node_mem)).1
  rollback := by
    intro F i c frm upTo failed
    have kept : FiledAs ref w0 t c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    obtain ⟨-, accounts⟩ := c.rollback_words failed
    exact kept.of_posm fun k => by unfold sload; rw [(accounts Posm.addr).1]
  jumped := fun _ _ jump => jump.elim
  descend := fun c frm _ _ kept _ =>
    ⟨frm.1.child h.runs c kept, Frame.finished_of_settlementCommits
      ((succeeded_bind_settle c.f c.raw).symm.trans kept)⟩
  returned := by
    intro F i c frm upTo kept _ exits
    obtain ⟨e, rawEq, keptA⟩ := c.returned_kept (frm.1.posmCoded c.node_mem) kept
    exact (exits e rawEq).of_posm keptA.sload_eq
  callSeen := fun _ _ _ _ after => after

/-- **A key filed for good stays filed across a kept call to the position manager** of a block
after the reading: if the tick spacing filed under `read`'s id prefix for `t` is nonzero where the
call starts, the three filed words where it returns are as where it starts. -/
theorem filedAs_call {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    {read : World} {t : U256} (apart : PositionSlotsApart hist read t (Lp.owner read t))
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (readAt + 1))
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (blockDid blk))
    (posm : made.message.context.recipient = Posm.addr) (kept : succeeded made.result = true)
    (spacing : spacingBits made.start read t ≠ 0) : FiledAs read made.start t after := by
  obtain ⟨runs, -, reach⟩ := call_reached forks placed member
  obtain ⟨G, reached⟩ := reach made inside after hm (.inr posm) kept
  have h : FiledAsHyps hist read made.start t (blockDid blk) :=
    ⟨runs, spacing, apart.2, posmApart_of_block (List.mem_of_mem_drop member)⟩
  have self : FiledAs read made.start t G.start.state.world := fun _ _ => by rw [reached.start]
  obtain ⟨-, exits, -⟩ := (filedAsCarry h).frame G ⟨reached.scope, reached.finished⟩ self
  obtain ⟨e, exitEq, same⟩ := reached.returns
  exact (exits e exitEq reached.finished).of_posm same.1

end Blanc.V4.Proof
