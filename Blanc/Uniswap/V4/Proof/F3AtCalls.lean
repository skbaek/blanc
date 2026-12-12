import Blanc.Uniswap.V4.Proof.SolvencyMidSession

/-! # Reading the manager's session accounting at call entry

The call path determines the signed pending amount, including nested
after-hooks. A call can be reached while the manager is unlocked.
A failed call is visible on entry. Its discarded interior is absent
from the block's committed list.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- The total that must be covered at this point. The position and claim
readings are those listed by the reader. The tracked deltas may be negative. -/
def sessionTotal (S : List Bytes) (c : Address) (w : World) (pending : Int) (margin : Nat)
    (holders : Finset Address) (positions : Finset Pos) : ℚ :=
  (obligations w c holders positions : ℚ) +
    ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum +
    (pending : ℚ) + (margin : ℚ)

/-- The stored count is exact, and the mathematical count fits the word. -/
def SessionCount (S : List Bytes) (w : World) : Prop :=
  deltaCount w = nonzeroDeltas S w ∧ nonzeroDeltas S w < 2 ^ 256

private theorem session_count {S : List Bytes} {w : World} (lock : LockFactsOn S w) :
    SessionCount S w :=
  ⟨lock.count, by rw [← lock.count]; exact tload_lt _ _ _⟩

/-- The token transfer's unused budget is protected in both readings.
The same bound applies when the manager saved a reserve by syncing this token. -/
theorem token_session_bounds {S : List Bytes} {c : Token} {w : World} {pending : Int} {margin : Nat}
    (state : TokenState S c pending w margin)
    {holders : Finset Address} {positions : Finset Pos}
    (listed : ∀ x ∈ listedPre c.addr holders positions, x ∈ S) :
    let total := sessionTotal S c.addr w pending margin holders positions
    SessionCount S w ∧ total ≤ (c.balance w manager : ℚ) ∧
      (syncedCurrency w = c.addr → total ≤ (syncedReserve w : ℚ)) := by
  refine ⟨session_count state.1, state.coveredAt.obligations_add_deltas_le listed, ?_⟩
  intro synced
  obtain ⟨lock, _, G, related, _, reserve⟩ := state
  have cover : CoveredAt S c.addr pending margin w (syncedReserve w) :=
    ⟨lock, G, related, reserve synced⟩
  exact cover.obligations_add_deltas_le listed

variable {hist : History} {freshAt later : Nat}
    {holders : Finset Address} {positions : Finset Pos}
    {made : Call} {inside : List Item} {pending : Int}

/-- At a reached token-side call the budget includes the full amount
of any new transfer sent by the manager. -/
theorem token_at_session_call (forks : UnderManagerForks hist) {c : Token}
    (fresh : FreshAtBlockEnd hist freshAt) (after : freshAt < later)
    (inHist : later < hist.runs.length) (honest : TokenHonest c hist (freshAt + 1) later)
    (apart : NoSlotCollision hist (listedPre c.addr holders positions))
    (reached : ReachedAt (callPending c.addr) 0 (blockDid hist.runs[later]) pending made inside)
    (ran : made.ranCode = true) :
    let S := managerHashed hist ++ (listedPre c.addr holders positions).toList
    ∃ margin, (transferBy? manager c.addr made).getD 0 ≤ margin ∧
      SessionCount S made.start ∧
      sessionTotal S c.addr made.start pending margin holders positions ≤ (c.balance made.start manager : ℚ) ∧
      (syncedCurrency made.start = c.addr →
        sessionTotal S c.addr made.start pending margin holders positions ≤ (syncedReserve made.start : ℚ)) := by
  let S := managerHashed hist ++ (listedPre c.addr holders positions).toList
  obtain ⟨margin, state, covers⟩ := (AlongCalls.of_reached
    (P := fun U m => ∃ K, TokenState S c U m.start K ∧ (transferBy? manager c.addr m).getD 0 ≤ K)
    reached (v4_token_along_calls forks fresh after inHist honest apart)).1 ran
  exact ⟨margin, covers, token_session_bounds state (fun _ h => List.mem_append_right _
    (Finset.mem_toList.mpr h))⟩

/-- The ether balance at entry already includes the value moved on entry.
The pending after-hook amounts and signed open deltas remain in the total. -/
theorem ether_at_session_call (forks : UnderManagerForks hist)
    (fresh : FreshAtBlockEnd hist freshAt) (after : freshAt < later)
    (inHist : later < hist.runs.length) (fits : EtherFitsFrom hist (freshAt + 1))
    (apart : NoSlotCollision hist (listedPre 0 holders positions))
    (reached : ReachedAt (callPending 0) 0 (blockDid hist.runs[later]) pending made inside)
    (ran : made.ranCode = true) :
    let S := managerHashed hist ++ (listedPre 0 holders positions).toList
    SessionCount S made.start ∧ ∃ margin,
      sessionTotal S 0 made.start pending margin holders positions ≤ (etherBalance made.start : ℚ) := by
  let S := managerHashed hist ++ (listedPre 0 holders positions).toList
  obtain ⟨margin, state⟩ := (AlongCalls.of_reached
    (P := fun U m => ∃ M, EtherState S U m.start M)
    reached (v4_ether_along_calls forks fresh after inHist fits apart)).1 ran
  exact ⟨session_count state.1, margin, state.coveredAt.obligations_add_deltas_le
    (fun _ h => List.mem_append_right _ (Finset.mem_toList.mpr h))⟩

end Blanc.V4.Proof
