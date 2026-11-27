import Blanc.Uniswap.V4.Ledger

/-!
# The accounting lemma (F3) and solvency (F4), as statements

Each is a `def … : Prop`, for the user to review and freeze; nothing here is proved.

**F3, the accounting lemma** (a lemma of F4, never a headline). It concludes at a place `q` of a
history, from premises over the stretch from a rooted place `p` up to `q` only, starting from the
ledger of `p`'s world (the balance as read; no transfer in progress, nothing posted or pending,
since at a rooted place the manager's transient storage is empty). At every named point `q`, for
the currency `c`:

  obligations + posted deltas + unposted amounts + what transfers in progress may still take
    ≤ the manager's balance,

in `ℚ`, and, while `c` is the synced currency, the same sum ≤ the saved reserve. For native ether
the transfer term is the value of the manager's paying call at its call step, and there is no
reserve bound (the reserve is not used for ether).

The obligations here are those of listed distinct holders and positions, read from storage
(claim tokens, the accrued protocol fees as stored, each position's floored claim). The inductive
invariant behind the lemma carries more (the claim total over all holders, the unwrapped fees,
the rational pool potential: `model-join.md`); those are ghosts of the proof and of C2's
relation, and are not in this statement (departure 1 on the sheet).

**F4, solvency** (`v4_solvent`, and `v4_solvent_ether` for native ether). At every observed place
at which the manager is locked, its balance of the currency is at least the claim tokens of any
distinct holders, plus the accrued protocol fees, plus the claims of any distinct positions.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- The manager's ether balance, as a natural number. -/
def etherBalance (w : World) : Nat := (w.state.balance manager).toNat

/-- **The backing inequality for a token** `c` at `q`, the ledger started at `p`. -/
def BackedToken (tr : History) {c : Address} (R : Token.Reader c) (p q : tr.Place)
    (holders : List Address) (positions : List Pos) : Prop :=
  let w := tr.world q
  let bal : World → Nat := fun w => R.bal w manager
  let lhs : ℚ := (obligations w c holders positions : ℚ) + (postedDeltas tr p q c : ℚ) +
    (unposted tr c bal p q c : ℚ) + (inProgress tr c bal p q : ℚ)
  lhs ≤ (bal w : ℚ) ∧ (syncedCurrency w = c → lhs ≤ (syncedReserve w : ℚ))

/-- **The backing inequality for native ether** at `q`, the ledger started at `p`: the transfer
term is the value of the manager's paying call at `q`, if `q` is its call step. -/
def BackedEther (tr : History) (p q : tr.Place) (holders : List Address) (positions : List Pos) : Prop :=
  let w := tr.world q
  ((obligations w 0 holders positions : ℚ) + (postedDeltas tr p q 0 : ℚ) +
      (unposted tr 0 etherBalance p q 0 : ℚ) + (etherInFlight tr q : ℚ)) ≤ (etherBalance w : ℚ)

/-- **F3 for a token** (`v4_ledger_token`). For every history, token currency `c ≠ 0` with reader
`R`, rooted place `p`, and named place `q` at or after `p`: if the token premise holds from `p` to
`q`, then for any distinct holders and distinct positions in the contract's widths whose words are
hash-separated from what the manager hashed from `p` to `q`, the backing inequality holds at `q`. -/
def v4_ledger_token : Prop :=
  ∀ (tr : History) (c : Address) (R : Token.Reader c), c ≠ 0 →
    ∀ p q : tr.Place, Rooted manager managerCode OwnerOnly tr p → p ≤ q → Named tr q →
      Token.HonestOn manager R tr p q →
      ∀ holders : List Address, holders.Nodup →
      ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
        SlotsApart manager constantPres plainSlots tr p q (listedPre c holders positions) →
        BackedToken tr R p q holders positions

/-- **F3 for native ether** (`v4_ledger_ether`): the same, for currency `0`, with the ether premise
in place of the token premise. -/
def v4_ledger_ether : Prop :=
  ∀ (tr : History) (p q : tr.Place), Rooted manager managerCode OwnerOnly tr p → p ≤ q →
    Named tr q → tr.EtherBelowFrom p →
    ∀ holders : List Address, holders.Nodup →
    ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
      SlotsApart manager constantPres plainSlots tr p q (listedPre 0 holders positions) →
      BackedEther tr p q holders positions

/-- **F4, v4 solvency under arbitrary hooks** (`v4_solvent`). For every history (Cancun through
BPO2), every token currency `c ≠ 0` and reader `R` of its storage, every place `p` at which the
manager is rooted ("the manager has just been deployed and nothing has used it yet": the deployed
runtime, a storage holding the owner alone, empty transient storage, at a point never undone, with
no manager frame open and the manager not scheduled for deletion), and every observed place `q` at
or after `p` at which the manager is locked: if the token premise holds from `p` to `q`, then for
any distinct holders and any distinct positions, in any pools, with every field in the contract's
widths, whose words are hash-separated from what the manager hashed from `p` to `q`,

  their claim tokens of `c` + the accrued protocol fees of `c` + their claims in `c`
    ≤ the manager's balance of `c` under `R`.

No premise is made about any hook, any caller, any other token, or the order of anything. -/
def v4_solvent : Prop :=
  ∀ (tr : History) (c : Address) (R : Token.Reader c), c ≠ 0 →
    ∀ p q : tr.Place, Rooted manager managerCode OwnerOnly tr p → p ≤ q → tr.Observed q →
      Locked (tr.world q) →
      Token.HonestOn manager R tr p q →
      ∀ holders : List Address, holders.Nodup →
      ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
        SlotsApart manager constantPres plainSlots tr p q (listedPre c holders positions) →
        obligations (tr.world q) c holders positions ≤ R.bal (tr.world q) manager

/-- **F4 for native ether** (`v4_solvent_ether`, the corollary): the same for currency `0`, the
balance the manager's ether, with the per-block ether premise from `p`'s block on in place of the
token premise. No token reader. -/
def v4_solvent_ether : Prop :=
  ∀ (tr : History) (p q : tr.Place), Rooted manager managerCode OwnerOnly tr p → p ≤ q →
    tr.Observed q → Locked (tr.world q) →
    tr.EtherBelowFrom p →
    ∀ holders : List Address, holders.Nodup →
    ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
      SlotsApart manager constantPres plainSlots tr p q (listedPre 0 holders positions) →
      obligations (tr.world q) 0 holders positions ≤ etherBalance (tr.world q)

/-! ### At the root, the obligations are zero

`History.totalEther_lt` does not reach an observed place equal to the root when the root is the
history's final tip (the hoist's report, `hoist.md` §4). That corner needs no ether bound: at a
rooted place every word the obligations read is zero (persistent storage holds only the owner's
slot 0, which the hash premise keeps apart from every listed word), so the obligations are zero and
both inequalities of F4 hold there whatever the balance. -/

/-- A position of liquidity `0` is credited no principal. (A candidate for
`Blanc/CL/Principal.lean`.) -/
theorem principalDown_zero_liquidity (i : Fin 2) (lo hi : Int) (sqrtP : Nat) (t : Int) :
    Blanc.CL.principalDown i 0 lo hi sqrtP t = 0 := by
  unfold Blanc.CL.principalDown Blanc.CL.amount0Down Blanc.CL.amount1Down
    Blanc.CL.SqrtPriceMath.amount0Floor Blanc.CL.SqrtPriceMath.amount1Floor
  dsimp only
  split_ifs <;> simp only [Nat.zero_mul, Nat.zero_div]

/-- A position of liquidity `0` is owed no fees. (A candidate for `Blanc/CL/FeeGrowth.lean`.) -/
theorem feesOwed_zero_liquidity (inside last : Nat) : Blanc.CL.feesOwed inside last 0 = 0 := by
  unfold Blanc.CL.feesOwed
  rw [Nat.mul_zero, Nat.zero_div]

/-- At a rooted place, the manager's word at offset `0` from any preimage the hash premise lists
is zero. -/
theorem rooted_listed_word_zero {tr : History} {p q : tr.Place} {L : List Bytes} {x : Bytes}
    (hr : Rooted manager managerCode OwnerOnly tr p)
    (hs : SlotsApart manager constantPres plainSlots tr p q L) (hx : x ∈ L) :
    sload manager (tr.world p) (hashSlot x 0) = 0 := by
  have h0 : (0 : Nat) ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by norm_num only))
  have hP : x ∈ spanPre manager tr p q ++ L ++ constantPres :=
    List.mem_append_left _ (List.mem_append_right _ hx)
  have hne : hashSlot x 0 ≠ 0 := hs.2 x hP 0 h0 0 (by unfold plainSlots; norm_num only)
  have hlt : hashSlot x 0 < 2 ^ 256 := Nat.mod_lt _ (by norm_num only)
  rcases hr.1.2.1 _ hlt with h | h
  · exact absurd h hne
  · exact h

/-- **The corner lemma**: at a rooted place, under the hash premise for the listed words (over any
span from it), the obligations of any listed holders and positions are zero. -/
theorem obligations_rooted_zero {tr : History} {p q : tr.Place} {c : Address}
    {holders : List Address} {positions : List Pos}
    (hr : Rooted manager managerCode OwnerOnly tr p)
    (hs : SlotsApart manager constantPres plainSlots tr p q (listedPre c holders positions)) :
    obligations (tr.world p) c holders positions = 0 := by
  have hz : ∀ x ∈ listedPre c holders positions, sload manager (tr.world p) (hashSlot x 0) = 0 :=
    fun x hx => rooted_listed_word_zero hr hs hx
  have h1 : (holders.map (claimBalance (tr.world p) c)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hy
    exact hz (claimOuterPre h c) (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨h, hh, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)))
  have h2 : protocolFeesAccrued (tr.world p) c = 0 := hz (feesPre c) (List.mem_cons_self ..)
  have h3 : (positions.map (claim (tr.world p) c)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hmem : positionPre x ∈ listedPre c holders positions :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))⟩))
    have hL : positionLiquidity (tr.world p) x = 0 := by
      unfold positionLiquidity bits
      rw [hz (positionPre x) hmem, Nat.zero_div, Nat.zero_mod]
    rcases hside : x.key.side c with _ | i
    · simp only [claim, hside]
    · simp only [claim, fees, hside, hL, principalDown_zero_liquidity, feesOwed_zero_liquidity,
        Nat.add_zero]
  unfold obligations
  rw [h1, h2, h3]

/-- At a rooted place the obligations are below any balance: the conclusion of `v4_solvent` and of
`v4_solvent_ether` holds at `q = p` whatever the balance there. -/
theorem obligations_rooted_le {tr : History} {p q : tr.Place} {c : Address}
    {holders : List Address} {positions : List Pos}
    (hr : Rooted manager managerCode OwnerOnly tr p)
    (hs : SlotsApart manager constantPres plainSlots tr p q (listedPre c holders positions))
    (b : Nat) :
    obligations (tr.world p) c holders positions ≤ b := by
  rw [obligations_rooted_zero hr hs]
  exact Nat.zero_le b

end Blanc.V4
