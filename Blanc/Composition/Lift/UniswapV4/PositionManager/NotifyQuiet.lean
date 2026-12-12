import Blanc.Composition.Lift.UniswapV4.PositionManager.GasUnsubscribeEnds
import Blanc.Lift.UniswapV4.PositionManager.FallbackDispatch
import Blanc.Lift.UniswapV4.PoolManager.UnknownSelectorQuiet
import Blanc.Chain.TriedCallSites

/-!
# A notification sent to one of the two contracts makes no call

`unsubscribe(t)` sends `notifyUnsubscribe(t)` to the subscriber, whatever account that is
(`Notifier.subscribe` rejects only a subscriber without code). Neither the position manager nor
the manager dispatches `notifyUnsubscribe`'s selector `0xaf45dd14`: a frame of either entered with
it runs no message operation, in any run (`FallbackDispatch.fallback_spine`,
`PoolManager.notifyUnsubscribe_quiet`). So when the notification runs either contract's code it
calls no one (`notifyMade_quiet`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe

open Jaune Blanc.Chain Blanc.Lift

variable {ctx : CallContext} {v : Vals}

/-- **A frame whose spine runs no message operation tried no call.** -/
theorem calls_tried_nil_of_noMessage {F : Frame.Run.Node}
    (quiet : ∀ w ∈ Frame.Run.spine F.run, ∀ x,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.message x))) :
    CallView.CallsAre (CallView.calls (CallView.tried F.run)) [] := by
  have none : ∀ made inside after,
      CallView.Item.call made inside after ∈ CallView.everywhere (CallView.tried F.run) → False := by
    intro made inside after mem
    obtain ⟨G, w, sp, hG, wMem, spawn, _, _⟩ := CallView.tried_call_site (P := fun G => G = F)
      (fun _ hP wMem hs _ => by
        subst hP
        obtain ⟨x, hx, -⟩ := step_spawn_pc hs
        exact absurd hx (quiet _ wMem x)) F rfl made inside after mem
    subst hG
    obtain ⟨x, hx⟩ := nodeSpawn_getOp spawn
    exact quiet w wMem x hx
  generalize CallView.tried F.run = L at none
  induction L with
  | nil => trivial
  | cons i L ih =>
    cases i with
    | step b =>
      exact ih fun made inside after mem => none made inside after (by
        rw [CallView.everywhere]
        exact List.mem_cons_of_mem _ mem)
    | call made inside after =>
      exact (none made inside after (by
        rw [CallView.everywhere]
        exact List.mem_cons_self)).elim

/-- `notifyUnsubscribe(t)`'s call data has the selector `0xaf45dd14`. -/
theorem notify_selector (t : U256) :
    Blanc.Chain.calldataSelector ([0xaf, 0x45, 0xdd, 0x14] ++ t.toBytes) = 0xaf45dd14 := by
  unfold Blanc.Chain.calldataSelector
  rw [List.append_assoc,
    List.take_append_of_le_length (by decide : 4 ≤ ([0xaf, 0x45, 0xdd, 0x14] : Bytes).length)]
  decide +kernel

/-- **A notification that runs either contract's code makes no call**: when the subscriber (not a
precompile) has the position manager's or the manager's code, or delegates to it, what the
notification's code tried has no call. -/
theorem notifyMade_quiet {made : CallView.Call} {inside : List CallView.Item}
    (n : NotifyMade ctx v made inside)
    (npre : ¬ ctx.block.rules.isPrecompile v.subWord.toAddress)
    (ours : made.message.context.code = code ∨ made.message.context.code = PoolManager.code) :
    CallView.CallsAre (CallView.calls inside) [] := by
  obtain ⟨s, m1, grant, access, _, msg, item⟩ := n
  rcases item with ⟨_, _, _, rfl⟩ | ⟨_, cr, raw, c, entered, _, _, rfl⟩
  · trivial
  obtain ⟨cr', ent', pc0, ctx0, sh⟩ := enter_notify_fresh (ctx := ctx) (s := s) (v := v)
    (m1 := m1) (grant := grant) (access := access) npre
  cases entered.symm.trans ent'
  let F : Frame.Run.Node := ⟨cr, raw, c⟩
  have hcd : F.start.context.calldata = [0xaf, 0x45, 0xdd, 0x14] ++ v.t.toBytes := by
    change cr.context.calldata = _
    rw [ctx0]
    exact notify_packet m1 v
  have hcode : F.start.context.code = made.message.context.code := by
    change cr.context.code = _
    rw [ctx0, msg]
  have hst : F.start.state.stack = [] := sh.stack
  have word := PoolManager.calldataWord_shr_of_selector (notify_selector v.t) (by decide)
  rw [← hcd] at word
  refine calls_tried_nil_of_noMessage (F := F) fun w wMem x hx => ?_
  rcases ours with posm | mgr
  · have q := FallbackDispatch.fallback_spine (F := F) (sel := 0xaf45dd14) (by decide +kernel)
      (by decide) (hcode.trans posm) pc0 hst word wMem
    rw [hx] at q
    exact Bool.false_ne_true q
  · have hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
        (Bytes.toU256 [0xe0]).toNat = PoolManager.notifyUnsubscribeSelector := by
      rw [show PoolManager.notifyUnsubscribeSelector = Nat.toU256 0xaf45dd14 by decide +kernel]
      exact word
    have q := PoolManager.notifyUnsubscribe_quiet (F := F) (hcode.trans mgr) pc0 hst hsel w wMem
    rw [spine_context_of_mem wMem, hcode.trans mgr] at hx
    unfold PoolManager.quietAt at q
    rw [hx] at q
    exact Bool.false_ne_true q

end Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe
