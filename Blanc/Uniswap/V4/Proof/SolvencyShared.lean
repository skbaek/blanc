import Blanc.Chain.HistoryFrames
import Blanc.Uniswap.V4.Proof.SegmentStretch
import Blanc.Uniswap.V4.CreationCodeEq

/-!
# Small facts shared by the native solvency proofs

Frame-settlement and spine-segment lemmas, and the manager's code facts, used by the Ether,
token and by-rules call-view proofs.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

theorem managerCode_size_gt_designator : 23 < managerCode.size := by
  rw [managerCode_eq_returned]
  show 23 < returnedRuntime.length
  unfold returnedRuntime
  rw [List.length_append, List.length_append, show (addrWord manager).length = 32 from U256.length_toBytes _]
  exact Nat.lt_of_lt_of_le (by decide : 23 < 32) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

theorem sender_ne_of_code {s : State} {a sender : Address} {code : ByteArray}
    (hsize : 23 < code.size) (hcode : s.getCode a = code)
    (helig : (s.getCode sender).isEmpty ∨ isValidDelegation (s.getCode sender)) :
    sender ≠ a := by
  intro heq
  rw [heq, hcode] at helig
  rcases helig with hempty | hdel
  · have hz : code.size = 0 := beq_iff_eq.mp hempty
    omega
  · have h23 : code.size = 23 := hdel.1
    omega

theorem succeeded_settle (f : Frame) (raw : Except Fault Frame.Exit) :
    succeeded (raw >>= settle f) = Frame.settlementCommits f raw := by
  unfold Frame.settlementCommits succeeded
  cases raw >>= settle f with
  | error => rfl
  | ok r => cases r <;> rfl

theorem finished_form {out : Except Fault Frame.Exit} (h : Frame.rawFinished out = true) :
    ∃ bytes s, out = .ok (.finished bytes s) := by
  rcases out with f | ⟨o, s⟩ | ⟨o, s⟩ | ⟨rsn, s⟩
  · cases h
  · exact ⟨o, s, rfl⟩
  · cases h
  · cases h

theorem segEndN_step_ne {n n₁ m : Frame.Run.Node}
    (hse : SegEndN n m) (hne : n ≠ m) (hnext : n.parentNext = some n₁) (h1m : n₁ ≠ m) :
    SegEndN n₁ m := by
  have hsp : Frame.Run.spine n.run = n :: Frame.Run.spine n₁.run :=
    Blanc.Lift.spine_of_parentNext_some hnext
  have hm₁ : m ∈ Frame.Run.spine n₁.run := by
    have hm := hse.1
    rw [hsp, List.mem_cons] at hm
    exact hm.resolve_left (Ne.symm hne)
  have hn_not : n ∉ Frame.Run.spine n₁.run := not_mem_next hnext
  refine ⟨hm₁, hse.2.1, fun heq => absurd heq.symm h1m, fun x hx hmx hxm => ?_⟩
  have hxn : x ∈ Frame.Run.spine n.run := by rw [hsp]; exact List.mem_cons_of_mem _ hx
  rcases hse.2.2.2 x hxn hmx hxm with hq | ⟨rfl, _⟩
  · exact Or.inl hq
  · exact absurd hx hn_not

end Blanc.V4.Headline
