import Blanc.Uniswap.V4.Proof.F3SessionFunds

/-! # Resuming after an outside call

Only committed children need an induction hypothesis. A failed child restores
the manager's words. For an immediate result the next segment includes the call
instruction itself. In both cases the full protocol claim is unchanged.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Lift Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager

variable {F n m u : Frame.Run.Node} {S : List Bytes} {c : Address} {total next : Nat}

/-- The excess over the stored fee word cannot be collected or spent by
another operation. The quotient counts complete words of accrued fees. -/
theorem ProtocolMove.carry_le {prev : Option Frame.Run.Node}
    (move : ProtocolMove F S prev n m c total next) (prior : ProtocolCounter (nodeWorldN n) c total) :
    total / 2 ^ 256 ≤ next / 2 ^ 256 := by
  cases move with
  | other =>
    unfold carryProtocol
    have h := Nat.mod_add_div total (2 ^ 256)
    unfold ProtocolCounter at prior
    have excess : total - protocolFeesAccrued (nodeWorldN n) c = 2 ^ 256 * (total / 2 ^ 256) := by omega
    rw [excess, Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 256), Nat.mul_comm]
    exact Nat.le_add_right _ _
  | hook => exact le_rfl
  | swap => exact Nat.div_le_div_right (Nat.le_add_right _ _)

/-- Across a word-preserving step, the unused allowance may fall. A loss
of balance must fit the decrease, including when a transfer returns. -/
theorem SessionFunds.transport {w w' : World} {pending : Int} {a b k l : Nat}
    (funds : SessionFunds S c w pending k a total) (words : WordsEq w w')
    (remaining : l ≤ k) (paid : a + l ≤ b + k) :
    SessionFunds S c w' pending l b total := by
  obtain ⟨G, rel, bound, reserve⟩ := funds.books
  have same : protocolFeesAccrued w' c = protocolFeesAccrued w c := words.1 _
  refine ⟨funds.lock.of_words words, funds.listed, same.trans funds.counter, G, relOn_words words rel, ?_⟩
  have eq : bookWithProtocol S w' G c total = bookWithProtocol S w G c total := by
    unfold bookWithProtocol
    rw [book_words words, same]
  rw [eq]
  constructor
  · have pay : (a : ℚ) + l ≤ (b : ℚ) + k := by exact_mod_cast paid
    linarith only [bound, pay]
  · intro ne sync
    rw [syncedCurrency_words words] at sync
    rw [syncedReserve_words words]
    have le : (l : ℚ) ≤ k := by exact_mod_cast remaining
    linarith only [reserve ne sync, le]

/-- The balance reader and the remaining allowances on either side of
a manager segment. The two readings need not coincide at an immediate call. -/
structure SessionReading where
  currency : Address
  balance : World → Nat
  pending : Int
  incoming : Frame.Run.Node → Nat
  outgoing : Frame.Run.Node → Nat
  source : (currency = 0 ∧ balance = etherBalance) ∨
    ∃ token : Token, currency = token.addr ∧ balance = fun w => token.balance w manager

variable {v : SessionReading}

theorem SessionReading.small (v : SessionReading) (w : World) : v.balance w < 2 ^ 256 := by
  rcases v.source with ⟨_, eth⟩ | ⟨token, _, balance⟩
  · rw [eth]
    exact U256.toNat_lt _
  · rw [balance]
    exact token.balance_lt w manager

theorem SessionReading.restored (v : SessionReading) {w w' : World}
    (accounts : ∀ x, (w'.state.get x).storage = (w.state.get x).storage ∧
      (w'.state.get x).balance = (w.state.get x).balance) :
    v.balance w' = v.balance w := by
  rcases v.source with ⟨_, eth⟩ | ⟨token, _, balance⟩
  · rw [eth]
    unfold etherBalance State.balance
    rw [(accounts manager).2]
  · rw [balance]
    exact congrFun (token.balance_local w' w fun x _ k => by rw [(accounts x).1]) manager

def SessionReading.entry (v : SessionReading) (S : List Bytes) (F : Frame.Run.Node)
    (prev : Option Frame.Run.Node) (n : Frame.Run.Node) (total : Nat) : Prop :=
  SessionFunds S v.currency (nodeWorldN n)
    (v.pending + pendingOf v.currency F.start.context (startSpawnN prev))
    (v.incoming n) (v.balance (nodeWorldN n)) total

def SessionReading.boundary (v : SessionReading) (S : List Bytes) (F m : Frame.Run.Node)
    (total : Nat) : Prop :=
  SessionFunds S v.currency (nodeWorldN m)
    (v.pending + pendingOf v.currency F.start.context (nodeSpawn m))
    (v.outgoing m) (v.balance (nodeWorldN m)) total

/-- An immediate or discarded call returns the identical claim. A
committed child may add fees or collect from the low word. -/
inductive SessionReturn : Frame.Run.Node → Frame.Run.Node → Nat → Nat → Prop where
  | immediate {m : Frame.Run.Node} {total : Nat} (done : IsDoneCall m = true) : SessionReturn m m total total
  | rolledBack {m u : Frame.Run.Node} {total : Nat}
      {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {st : Frame.State}
      (resumes : m.parentNext = some u) (head : m.head = .callRan f cr raw pc st)
      (failed : Frame.settlementCommits f raw = false) : SessionReturn m u total total
  | committed {m u : Frame.Run.Node} {total next : Nat}
      {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {st : Frame.State}
      (resumes : m.parentNext = some u) (head : m.head = .callRan f cr raw pc st)
      (ok : Frame.settlementCommits f raw = true)
      (excess : total / 2 ^ 256 ≤ next / 2 ^ 256) : SessionReturn m u total next

/-- The recursive premise of one manager operation. Only children that
commit owe the balance and price rule. For a failed child, the scan drops
the call's allowance and restores the outer allowances. -/
structure SessionChildren (v : SessionReading) (S : List Bytes) (F : Frame.Run.Node) : Prop where
  immediate : ∀ m ∈ Frame.Run.spine F.run, IsDoneCall m = true → v.incoming m ≤ v.outgoing m
  failed : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u →
    ∀ f cr raw pc st, m.head = .callRan f cr raw pc st → Frame.settlementCommits f raw = false →
      v.incoming u ≤ v.outgoing m
  committed : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u →
    ∀ f cr raw pc st, m.head = .callRan f cr raw pc st → Frame.settlementCommits f raw = true →
      ∀ t, v.boundary S F m t → KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u) ∧
        ∃ t', t / 2 ^ 256 ≤ t' / 2 ^ 256 ∧ v.entry S F (some m) u t'

theorem SessionChildren.resume (children : SessionChildren v S F) (mem : m ∈ Frame.Run.spine F.run)
    (edge : (u = m ∧ IsDoneCall m = true) ∨ (m.parentNext = some u ∧ IsRanCall m = true))
    (funds : v.boundary S F m total) :
    KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u) ∧
      ∃ t, SessionReturn m u total t ∧ v.entry S F (some m) u t := by
  unfold SessionReading.boundary at funds
  rcases edge with ⟨rfl, done⟩ | ⟨resumes, ran⟩
  · have le := children.immediate _ mem done
    exact ⟨fun _ _ h => h, total, .immediate done, funds.transport (WordsEq.refl _) le (Nat.add_le_add_left le _)⟩
  obtain ⟨f, cr, raw, pc, st, head⟩ := isRanCall_head ran
  cases success : Frame.settlementCommits f raw with
  | true =>
    obtain ⟨prices, t, le, endFunds⟩ := children.committed m mem u resumes f cr raw pc st head success total funds
    exact ⟨prices, t, .committed resumes head success le, endFunds⟩
  | false =>
    have remaining := children.failed m mem u resumes f cr raw pc st head success
    obtain ⟨transient, accounts⟩ := undo_world_all m f cr raw pc st head success
    have words : WordsEq (nodeWorldN m) (nodeWorldN u) := by
      have same : WordsEq (nodeWorldN m) st.world := wordsEq_of_accounts transient (accounts manager).1
      rw [parentNext_callRan head resumes] at same
      exact same
    have same := v.restored accounts
    rw [parentNext_callRan head resumes] at same
    have paid : v.balance (nodeWorldN m) + v.incoming u ≤ v.balance (nodeWorldN u) + v.outgoing m := by
      unfold nodeWorldN
      rw [same]
      exact Nat.add_le_add_left remaining _
    exact ⟨keepsPoolPrices_of_sload words.1, total, .rolledBack resumes head success,
      funds.transport words remaining paid⟩

end Blanc.V4.Proof
