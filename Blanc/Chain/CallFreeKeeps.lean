import Blanc.Chain.TransientKept

/-!
# A callee that makes no call keeps every other account

Contract-neutral. A frame entered at `f` whose run makes no call at its own level (no item of
what it tried is a call: no `CALL`, `DELEGATECALL`, `CALLCODE`, `STATICCALL` or `CREATE` was
even started) and whose recipient is not `a` leaves `a`'s persistent storage, transient storage,
code and nonce, read where its settlement succeeds, as where its code started
(`callFree_frame_keeps_account`). Its balance is not claimed: a `SELFDESTRUCT` of the frame's own
account may pay `a`.

The pieces are `run_endKept` (no call that ran code as `a`, so the finished exit keeps `a`) and
`settle_world` (settling a successful exit keeps every account but a created one). The call-free
premise discharges `run_endKept`'s through `CallView.NoCallItems.noCodeRunsAs`; the general form,
for any run that runs no code as `a`, is `settled_frame_keeps_account`.
-/

namespace Blanc.Chain

open Jaune CallView

/-- **No item of the list is a call**, at its own level. -/
def CallView.NoCallItems (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∉ items

/-- A list with no call at its own level has none nested either. -/
theorem CallView.NoCallItems.everywhere {items : List Item} (quiet : CallView.NoCallItems items) :
    ∀ made inside after, Item.call made inside after ∉ CallView.everywhere items := by
  induction items with
  | nil => intro made inside after seen; simp only [CallView.everywhere, List.not_mem_nil] at seen
  | cons item rest ih =>
    cases item with
    | step before =>
      intro made inside after seen
      simp only [CallView.everywhere, List.mem_cons, reduceCtorEq, false_or] at seen
      exact ih (fun m i a mem => quiet m i a (List.mem_cons_of_mem _ mem)) made inside after seen
    | call made' inside' after' =>
      exact (quiet made' inside' after' List.mem_cons_self).elim

/-- A list with no call runs no code as any account. -/
theorem CallView.NoCallItems.noCodeRunsAs {items : List Item} (quiet : CallView.NoCallItems items)
    (a : Address) : NoCodeRunsAs a items :=
  fun made inside after seen => (quiet.everywhere made inside after seen).elim

/-- The code a call enters runs in the call's message context. -/
theorem enter_run_context {f : Frame} {cr : Frame.Running} (h : enter f = .run cr) :
    cr.context = f.message.context := by
  unfold enter enterWith at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h; rfl
    · cases h; rfl

/-- **A frame that runs no code as `a` keeps `a` where it settles**: entered at `f` (not at `a`),
its code started in `cr` where `a` is protected, its run `c` lists no call that ran code as `a`,
and its settlement succeeds in `w`. Then `a`'s storage, transient storage, code and nonce read at
`w` as at `cr`. -/
theorem settled_frame_keeps_account {a : Address} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {out : Bytes} {gas : Nat} {meters : StateGasMeter} {w : World}
    {sub : Substate} {trail : Trail}
    (entered : enter f = .run cr) (c : Frame.Run cr (.exit raw)) (quiet : NoCodeRunsAs a (tried c))
    (recipient : f.message.context.recipient ≠ a) (prot : cr.state.world.state.Protected a)
    (settled : (raw >>= settle f) = .ok (.success out gas meters w sub trail)) :
    AccountKept a cr.state.world w := by
  cases raw with
  | error err => cases settled
  | ok e =>
    have settledE : settle f e = .ok (.success out gas meters w sub trail) := settled
    have notA : cr.context.recipient ≠ a := by rw [enter_run_context entered]; exact recipient
    have exits := run_endKept c notA prot (NoCodeRunsAs.did_of_tried quiet)
    have toExit : AccountKept a cr.state.world e.state.world :=
      exits e rfl (settle_success_rawFinished settledE)
    exact toExit.trans ((settle_world settledE).2 a (.inr recipient))

/-- **A callee that makes no call keeps every other account** where it settles: entered at `f`
(not at `a`), its code started in `cr` where `a` is protected, no item of what its run `c` tried
is a call, and its settlement succeeds in `w`. Then `a`'s storage, transient storage, code and
nonce read at `w` as at `cr`. -/
theorem callFree_frame_keeps_account {a : Address} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {out : Bytes} {gas : Nat} {meters : StateGasMeter} {w : World}
    {sub : Substate} {trail : Trail}
    (entered : enter f = .run cr) (c : Frame.Run cr (.exit raw)) (quiet : CallView.NoCallItems (tried c))
    (recipient : f.message.context.recipient ≠ a) (prot : cr.state.world.state.Protected a)
    (settled : (raw >>= settle f) = .ok (.success out gas meters w sub trail)) :
    AccountKept a cr.state.world w :=
  settled_frame_keeps_account entered c (quiet.noCodeRunsAs a) recipient prot settled

end Blanc.Chain
