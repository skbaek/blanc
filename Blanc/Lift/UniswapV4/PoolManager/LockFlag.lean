import Blanc.Lift.UniswapV4.PoolManager.KeyAnn.CheckLock
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.UniswapV4.PoolManager.CodeBridge
import Blanc.Uniswap.V4.Proof.Interface

/-!
# The lock slot: a manager frame entered locked finishes locked

`Lock.IS_UNLOCKED_SLOT` (`unlockedSlotU256`) is the manager's lock flag: zero is locked
(`V4.Locked`), any other word unlocked (`V4.Unlocked`, `v4_unlocked_eq_tload`). The lock-flag
checker (`Keys.checkL`, `Blanc/Lift/StoreKeys.lean`) is decided over the whole manager from its
entry with the flag zero (`lockAnn_ok`, `lockStart_ok`, generated in `KeyAnn/CheckLock.lean`).
Every function guarded by "revert unless unlocked" is pruned by the guard's `TLOAD`; what is left
writes the flag only in `unlock` (`c218`, which writes `1` before its callback, and `c36`, which
writes `0` after it and before `RETURN`), and every `STOP` or `RETURN` is reached with the flag
known zero.

* `manager_frame_finishLocked`: a stopping manager frame whose start has the flag zero has it zero
  at every finishing node, provided every call of the frame that starts with the flag zero returns
  with it zero (`Keys.CallsKeep`: the children's side, which the history discharges by induction
  over the frames, a child manager frame being entered locked).
* `managerFrame_finishLocked`: the same in the interface's terms (`ManagerFrame`, `IsFinishNode`,
  `Locked`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.Keys SwapKeys Blanc.Chain

theorem lockSlot_eq : lockSlot = unlockedSlotU256 := by decide +kernel

/-- **The flag's two values**: the manager is locked iff its flag word is `0`. -/
theorem v4_locked_iff_flag (w : World) :
    V4.Locked w ↔ (w.transientStorage.getD V4.manager .empty).get unlockedSlotU256 = 0 := by
  have h := v4_unlocked_eq_tload w
  unfold V4.Unlocked at h
  unfold V4.Locked
  constructor
  · intro hl
    by_contra hne
    exact h.mpr hne hl
  · intro h0
    by_contra hne
    exact h.mp hne h0

/-- **FinishLocked (bytecode form).** A stopping PoolManager frame whose start has the flag zero
has the flag zero at every finishing node of its spine, if every call that starts with the flag
zero returns with it zero. -/
theorem manager_frame_finishLocked {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex)))
    (hlock : flagOf r.context.recipient unlockedSlotU256 r.state = 0)
    (hcalls : CallsKeep r.context.recipient unlockedSlotU256 ⟨r, .ok ex, t⟩) :
    FinLocked r.context.recipient unlockedSlotU256 ⟨r, .ok ex, t⟩ := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  rw [← lockSlot_eq] at hlock hcalls ⊢
  exact SFunc.RunSpine.lock_of_tree (f0 := flagOf r.context.recipient lockSlot r.state)
    lockAnn_ok hsp lockStart_ok rfl
    ⟨⟨[], ⟨[], r.state.stack, rfl, .nil⟩, trivial, trivial⟩, fun _ => hlock, fun _ => rfl⟩
    hcalls (fun _ h => by cases h)

/-- A finishing node ends its frame, finished. -/
theorem isFinishNode_end {w : Frame.Run.Node} (h : IsFinishNode w = true) :
    w.parentNext = none ∧ Frame.rawFinished w.exit = true := by
  rcases w with ⟨r, out, run⟩
  cases run <;> simp only [IsFinishNode, Frame.Run.Node.head, reduceCtorEq] at h
  rename_i hs
  revert h
  split
  · rename_i heq
    intro _
    obtain ⟨rfl⟩ := Frame.Run.Head.halt.inj heq
    exact ⟨rfl, rfl⟩
  · intro h; cases h

/-- A call node of the frame's spine (a message operation) that starts locked resumes locked. -/
def CallsKeepLocked (F : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine F.run,
    (∃ x, w.start.context.code.getOp w.start.pc = some (.next (.message x))) →
    V4.Locked (V4.Proof.nodeWorldN w) → ∀ n, w.parentNext = some n → V4.Locked (V4.Proof.nodeWorldN n)

/-- **FinishLocked (interface form).** A finished manager frame entered locked is locked at every
finishing node, if every call of its spine that starts locked resumes locked. -/
theorem managerFrame_finishLocked {F : Frame.Run.Node} (hF : V4.Proof.ManagerFrame F)
    (hfin : Frame.rawFinished F.exit = true) (hlocked : V4.Locked F.start.state.world)
    (hcalls : CallsKeepLocked F) :
    ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true → V4.Locked (V4.Proof.nodeWorldN m) := by
  rcases F with ⟨r, out, t⟩
  rcases out with fault | ⟨output, st⟩ | ⟨output, st⟩ | ⟨reason, st⟩
  · cases hfin
  · have hR : r.context.recipient = V4.manager := by
      have h := hF.runsAs
      simp only [RunsAs, beq_iff_eq] at h
      exact h
    have hcode : r.context.code = code := by rw [code_eq_managerCode]; exact hF.code
    have hk := manager_frame_finishLocked (ex := .finished output st) hcode hF.entered.pc trivial t
      (by rw [hR]; exact (v4_locked_iff_flag _).mp hlocked)
      (fun w hw hx h0 n hn => by
        unfold flagOf at h0 ⊢
        rw [hR] at h0 ⊢
        exact (v4_locked_iff_flag _).mp
          (hcalls w hw hx ((v4_locked_iff_flag _).mpr h0) n hn))
    intro m hm hfm
    obtain ⟨hnone, hrf⟩ := isFinishNode_end hfm
    have h := hk m hm hnone hrf
    unfold flagOf at h
    rw [hR] at h
    exact (v4_locked_iff_flag _).mpr h
  · cases hfin
  · cases hfin

end Blanc.Lift.UniswapV4.PoolManager
