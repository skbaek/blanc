import Blanc.Composition.Uniswap.V4.Usdc.TraceRoute
import Blanc.Composition.Uniswap.V4.Usdc.TraceUsable

/-! # Crossing calls in frames that do not write USDC storage

For a proxy, the signature library, a rescue, or any other recipient,
only a committed child can affect the USDC words. This argument is
shared by the coverage and availability inductions.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline

variable {F x : Frame.Run.Node} {P : World → Prop} {hist : History} {run : List Item} {r : Address}

def ReadsUsdc (P : World → Prop) : Prop :=
  ∀ {w w' : World}, P w → wordsOf usdc w' = wordsOf usdc w → P w'

theorem readsCovered : ReadsUsdc (Covered hist run r) :=
  fun h words => h.of_keys fun k _ => congrArg U256.toNat (congrFun words k.toU256)

theorem readsUsable : ReadsUsdc (fun w => UsdcUsable w r) := by
  intro w w' h words
  have same (k : Nat) : sload usdc w' k = sload usdc w k :=
    congrArg U256.toNat (congrFun words k.toU256)
  exact Usable.kept h (same _) (same _) (fun _ _ => same _)

theorem Routed.coded (frm : Routed F) (mem : x ∈ Frame.Run.spine F.run) :
    (x.start.state.world.state.get usdc).code.size ≠ 0 := by
  change (x.start.state.world.state.getCode usdc).size ≠ 0
  rw [(frm.codes.spine mem).proxy]
  exact ProxyCarry.code_size_ne

theorem Routed.flat (frm : Routed F) (reads : ReadsUsdc P)
    (quiet : F.start.context.recipient = usdc → SpineSStoreP F (fun _ => False))
    (start : P F.start.state.world)
    (child : ∀ i (c : RanAt F i), succeeded c.made.result = true →
      P c.cr.state.world → ∀ e, c.raw = .ok e → P e.state.world) :
    (∀ n ∈ Frame.Run.spine F.run, P n.start.state.world) ∧
      (∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true → P e.state.world) := by
  refine ProxyCarry.spine_flat_carry F start ?_ ?_ ?_ ?_
  · intro i c upTo
    have mem : nextNode c ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    refine reads (upTo i le_rfl _ c.onSpine) ?_
    by_cases who : c.r.context.recipient = usdc
    · have recp : F.start.context.recipient = usdc := by
        rw [← spine_context F.run (nextNode c) mem]
        exact who
      funext k
      rcases nextAt_word c (frm.coded mem) who k with same | ⟨store, -⟩
      · exact same
      exact (quiet recp _ mem store).elim
    exact words_eq_of_storage (step_keeps usdc c.r (.next c.pc c.state) who
      (protected_of_code (frm.coded mem)) c.stepped).storage
  · intro i c upTo
    let n : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have mem : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    exact reads (upTo i le_rfl n c.onSpine)
      (words_eq_of_storage (c.kept.2 usdc (protected_of_code (frm.coded mem))).storage)
  · intro i c upTo
    have before := upTo i le_rfl c.node c.onSpine
    by_cases ok : succeeded c.made.result = true
    · obtain ⟨e, done, acc⟩ := c.returned_kept (frm.coded c.node_mem) ok
      have inputs := (child_start_words ProxyCarry.code_size_ne c.stepped c.entered
        (frm.codes.spine c.node_mem).proxy).1
      exact reads (child i c ok (reads before inputs) e done) (words_eq_of_storage acc.storage)
    obtain ⟨_, back⟩ := c.rollback_words (Bool.eq_false_iff.mpr ok)
    exact reads before (words_eq_of_storage (back usdc).1)
  · intro i c upTo e out finished
    let n : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have mem : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    refine reads (upTo i le_rfl n c.onSpine) (words_eq_of_storage
      (c.storage_kept (protected_of_code (frm.coded mem)) ?_ e out finished))
    by_cases who : c.r.context.recipient = usdc
    · exact .inr (frm.noDestruct (by rw [← spine_context F.run n mem]; exact who) mem)
    exact .inl who

end Blanc.V4.Usdc.Trace
