import Blanc.Uniswap.V4.Proof.SolvencyEtherProof
import Blanc.Uniswap.V4.Proof.SolvencyTokenProof
import Blanc.Uniswap.V4.Proof.SolvencyByRulesCallProof

/-!
# The solvency invariant inside a session

The solvency headlines are read where the manager is locked. Their proofs carry more: at the start
of every call that ran code and succeeded, at any depth, the manager's balance covers its book,
and the book counts the open deltas (`v4_ether_along_calls`, `v4_token_along_calls`). This file
reads that inside a session.

* `ReachedAt`, `ReachedUnderLock`: a call reached through the calls that enclose it, and one
  reached below a call that starts with the manager locked, none of the calls on the way being an
  after-hook the manager hands an amount.
* `CoveredAt`: what both invariants say at a world: the balance covers the book, the amount left
  unposted and a reserved margin. Its readings: `CoveredAt.obligations_add_deltas_le` (the balance
  covers the obligations plus the open deltas) and `CoveredAt.solvent_of_count_zero` (solvency
  wherever no delta is open, locked or not).
* `v4_ether_in_session`, `v4_token_in_session`, `v4_token_in_session_by_rules`: under the premises
  of the solvency headlines, the invariant at a call reached under lock.
* `v4_solvent_in_session_ether`, `v4_solvent_in_session_given_honesty`,
  `v4_solvent_in_session_by_rules`: solvency at such a call when the delta count is zero.

The calls are those of `blockDid`, as in the headlines' `ObservedIn`: calls of a block of the
history, each inside calls that succeeded.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

/-! ## 1. Reaching a call through the calls that enclose it -/

/-- **A call reached through the calls that enclose it.** `ReachedAt pend U items V made inside`:
starting among `items` with amount `U`, descending through calls, each adding its `pend`, reaches
the call `made`, whose own calls are `inside`, with amount `V` (which counts `made`'s own
`pend`). -/
inductive ReachedAt (pend : Call → Int) : Int → List Item → Int → Call → List Item → Prop
  /-- The call is one of the items. -/
  | here {U V : Int} {items : List Item} {made : Call} {inside : List Item} {closed : World}
      (mem : Item.call made inside closed ∈ items) (amount : U + pend made = V) :
      ReachedAt pend U items V made inside
  /-- The call is reached inside one of the items. -/
  | deeper {U U' V : Int} {items : List Item} {outer : Call} {mid : List Item} {closed : World}
      {made : Call} {inside : List Item}
      (mem : Item.call outer mid closed ∈ items) (amount : U + pend outer = U')
      (rest : ReachedAt pend U' mid V made inside) :
      ReachedAt pend U items V made inside

/-- A property along the calls holds at a call reached through them, for the amount reached. -/
theorem AlongCalls.of_reached {P : Int → Call → Prop} {pend : Call → Int} {U V : Int}
    {items : List Item} {made : Call} {inside : List Item}
    (reached : ReachedAt pend U items V made inside) :
    AlongCalls P pend U items →
      (made.ranCode = true → succeeded made.result = true → P V made) ∧
        AlongCalls P pend V inside := by
  induction reached with
  | here mem amount =>
    intro h
    subst amount
    exact h.of_mem mem
  | deeper mem amount _ ih =>
    intro h
    subst amount
    exact ih (h.of_mem mem).2

/-- **A call reached under lock**: `made` is a call among `items`, at any depth, that ran code,
succeeded and started with the manager locked, or is reached below such a call with nothing left
unposted on the way (`ReachedAt` from amount `0` to amount `0`). A session is this: the unlock
that opens it starts with the manager locked, and neither the callback nor a call the callback
makes to the manager is an after-hook. -/
inductive ReachedUnderLock (pend : Call → Int) (items : List Item) (made : Call) : Prop
  /-- The call itself starts with the manager locked. -/
  | start {inside : List Item} {closed : World}
      (mem : Item.call made inside closed ∈ everywhere items) (locked : Locked made.start)
  /-- The call is reached below one that starts with the manager locked. -/
  | under {outer : Call} {inside : List Item} {closed : World} {below : List Item}
      (mem : Item.call outer inside closed ∈ everywhere items) (ran : outer.ranCode = true)
      (done : succeeded outer.result = true) (locked : Locked outer.start)
      (reached : ReachedAt pend 0 inside 0 made below)

/-- **The amount restarts where the manager is locked.** A property along the calls that forces
the amount to zero at a locked start holds with amount zero at every call reached under lock. -/
theorem AlongCalls.of_reachedUnderLock {P : Int → Call → Prop} {pend : Call → Int}
    (zero : ∀ V made, P V made → Locked made.start → V = 0) {U : Int} {items : List Item}
    (h : AlongCalls P pend U items) {made : Call} (reached : ReachedUnderLock pend items made)
    (ran : made.ranCode = true) (done : succeeded made.result = true) : P 0 made := by
  cases reached with
  | start mem locked =>
    obtain ⟨V, hP, -⟩ := AlongCalls.of_mem_everywhere items U h made _ _ mem
    have hV : V = 0 := zero V made (hP ran done) locked
    subst hV
    exact hP ran done
  | under mem outerRan outerDone locked reached =>
    obtain ⟨V, hP, hin⟩ := AlongCalls.of_mem_everywhere items U h _ _ _ mem
    have hV : V = 0 := zero V _ (hP outerRan outerDone) locked
    subst hV
    exact (AlongCalls.of_reached reached hin).1 ran done

/-! ## 2. What the invariant covers at a world -/

/-- **The balance covers the book**, the part the ether and token invariants share
(`EtherState`, `TokenState`): the delta count is the number of nonzero tracked deltas, and for
some ghost the stored pools refine, the book in currency `c`, the amount `U` left unposted and the
reserved margin `K` fit in `balance`. -/
def CoveredAt (S : List Bytes) (c : Address) (U : Int) (K : Nat) (w : World) (balance : Nat) :
    Prop :=
  LockFactsOn S w ∧ ∃ G, RelOn S w G ∧ book S w G c + (U : ℚ) + (K : ℚ) ≤ (balance : ℚ)

theorem EtherState.coveredAt {S : List Bytes} {U : Int} {w : World} {M : Nat}
    (h : EtherState S U w M) : CoveredAt S 0 U M w (etherBalance w) :=
  ⟨h.1, h.2.2⟩

theorem TokenState.coveredAt {S : List Bytes} {c : Token} {U : Int} {w : World} {K : Nat}
    (h : TokenState S c U w K) : CoveredAt S c.addr U K w (c.balance w manager) := by
  obtain ⟨hlf, -, G, hrel, hle, -⟩ := h
  exact ⟨hlf, G, hrel, hle⟩

/-- **The balance covers the open deltas**, signed, with the amount left unposted and the margin. -/
theorem CoveredAt.deltas_le {S : List Bytes} {c : Address} {U : Int} {K : Nat} {w : World}
    {balance : Nat} (h : CoveredAt S c U K w balance) :
    ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum + (U : ℚ) + (K : ℚ) ≤
      (balance : ℚ) := by
  obtain ⟨-, G, hrel, hle⟩ := h
  have hd := deltas_le_book_on hrel c
  linarith

/-- **The balance covers the obligations plus the open deltas**: what the manager owes to the
listed holders and positions, the tracked deltas in the currency, signed, the amount left unposted
and the margin. -/
theorem CoveredAt.obligations_add_deltas_le {S : List Bytes} {c : Address} {U : Int} {K : Nat}
    {w : World} {balance : Nat} (h : CoveredAt S c U K w balance) {holders : Finset Address}
    {positions : Finset Pos} (listed : ∀ x ∈ listedPre c holders positions, x ∈ S) :
    (obligations w c holders positions : ℚ) +
        ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum + (U : ℚ) + (K : ℚ) ≤
      (balance : ℚ) := by
  obtain ⟨-, G, hrel, hle⟩ := h
  have hd := obligations_add_deltas_le_book_on listed hrel
  linarith

/-- **Solvent wherever no delta is open**: with the delta count zero and nothing left unposted, the
balance covers the obligations, whether the manager is locked or not. -/
theorem CoveredAt.solvent_of_count_zero {S : List Bytes} {c : Address} {U : Int} {K : Nat}
    {w : World} {balance : Nat} (h : CoveredAt S c U K w balance) (unposted : 0 ≤ U)
    (count : deltaCount w = 0) {holders : Finset Address} {positions : Finset Pos}
    (listed : ∀ x ∈ listedPre c holders positions, x ∈ S) :
    obligations w c holders positions ≤ balance := by
  obtain ⟨hlf, G, hrel, hle⟩ := h
  have hob := obligations_le_book_on listed hrel (deltas_zero_of_count (hlf.count.symm.trans count))
  have hU : (0 : ℚ) ≤ (U : ℚ) := by exact_mod_cast unposted
  have hK : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg _
  have hq : (obligations w c holders positions : ℚ) ≤ (balance : ℚ) := by linarith
  exact_mod_cast hq

/-! ## 3. The invariant at a call reached under lock -/

/-- **The ether invariant inside a session.** Under the history premises of
`v4_solvent_ether_headline` and its hash premise for any listed preimages: a call of a later block
reached under lock, that ran code and succeeded, starts in a world that satisfies `EtherState`
with nothing left unposted. -/
theorem v4_ether_in_session {hist : History} (forks : UnderManagerForks hist) {freshAt later : Nat}
    (fresh : FreshAtBlockEnd hist freshAt) (after : freshAt < later)
    (inHist : later < hist.runs.length) (fits : EtherFitsFrom hist (freshAt + 1))
    {listed : Finset Bytes} (apart : NoSlotCollision hist listed) {made : Call}
    (reached : ReachedUnderLock (callPending 0) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true) (done : succeeded made.result = true) :
    ∃ M, EtherState (managerHashed hist ++ listed.toList) 0 made.start M :=
  AlongCalls.of_reachedUnderLock
    (P := fun U made => ∃ M, EtherState (managerHashed hist ++ listed.toList) U made.start M)
    (fun _ _ h locked => h.elim fun _ hs => hs.2.1 locked)
    (v4_ether_along_calls forks fresh after inHist fits apart) reached ran done

/-- **The token invariant inside a session.** Under the history premises of
`v4_solvent_given_honesty` and its hash premise for any listed preimages: a call of a later block
reached under lock, that ran code and succeeded, starts in a world that satisfies `TokenState`
with nothing left unposted, and with its own amount still allowed when it is a `transfer` the
manager sends. -/
theorem v4_token_in_session {hist : History} (forks : UnderManagerForks hist) {token : Token}
    {freshAt later : Nat} (fresh : FreshAtBlockEnd hist freshAt) (after : freshAt < later)
    (inHist : later < hist.runs.length) (honest : TokenHonest token hist (freshAt + 1) later)
    {listed : Finset Bytes} (apart : NoSlotCollision hist listed) {made : Call}
    (reached : ReachedUnderLock (callPending token.addr) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true) (done : succeeded made.result = true) :
    ∃ K, TokenState (managerHashed hist ++ listed.toList) token 0 made.start K ∧
      (transferBy? manager token.addr made).getD 0 ≤ K :=
  AlongCalls.of_reachedUnderLock
    (P := fun U made => ∃ K, TokenState (managerHashed hist ++ listed.toList) token U made.start K ∧
      (transferBy? manager token.addr made).getD 0 ≤ K)
    (fun _ _ h locked => h.elim fun _ hs => hs.1.2.1 locked)
    (v4_token_along_calls forks fresh after inHist honest apart) reached ran done

/-- The same under the token rules of `v4_solvent_by_rules_headline`. -/
theorem v4_token_in_session_by_rules {hist : History} (forks : UnderManagerForks hist)
    {book : RuleBook} {freshAt later : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (after : freshAt < later) (inHist : later < hist.runs.length)
    (rules : ObeysRules book hist freshAt later) {listed : Finset Bytes}
    (apart : NoSlotCollision hist listed) {made : Call}
    (reached : ReachedUnderLock (callPending book.token.addr) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true) (done : succeeded made.result = true) :
    ∃ K, TokenState (managerHashed hist ++ listed.toList) book.token 0 made.start K ∧
      (transferBy? manager book.token.addr made).getD 0 ≤ K :=
  v4_token_in_session forks fresh after inHist
    (rulesGiveHonesty_native hist forks book freshAt later fresh rules) apart reached ran done

/-! ## 4. Solvency where no delta is open -/

/-- **Solvent in ether at a call inside a session, where no delta is open.** As
`v4_solvent_ether_headline`, at a call reached under lock at whose start the delta count is zero,
in place of a world at which the manager is locked. -/
theorem v4_solvent_in_session_ether {hist : History} (forks : UnderManagerForks hist)
    {freshAt later : Nat} (fresh : FreshAtBlockEnd hist freshAt) (after : freshAt < later)
    (inHist : later < hist.runs.length) (fits : EtherFitsFrom hist (freshAt + 1))
    {holders : Finset Address} {positions : Finset Pos}
    (apart : NoSlotCollision hist (listedPre 0 holders positions)) {made : Call}
    (reached : ReachedUnderLock (callPending 0) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true) (done : succeeded made.result = true)
    (count : deltaCount made.start = 0) :
    SolventInEther made.start holders positions := by
  obtain ⟨M, hs⟩ := v4_ether_in_session forks fresh after inHist fits apart reached ran done
  exact hs.coveredAt.solvent_of_count_zero (Int.le_refl 0) count
    fun x hx => List.mem_append_right _ (Finset.mem_toList.mpr hx)

/-- **Solvent in a token at a call inside a session, where no delta is open**, given that the
token was honest. As `v4_solvent_given_honesty`, at a call reached under lock at whose start the
delta count is zero. -/
theorem v4_solvent_in_session_given_honesty {hist : History} (forks : UnderManagerForks hist)
    {token : Token} {freshAt later : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (after : freshAt < later) (inHist : later < hist.runs.length)
    (honest : TokenHonest token hist (freshAt + 1) later) {holders : Finset Address}
    {positions : Finset Pos} (apart : NoSlotCollision hist (listedPre token.addr holders positions))
    {made : Call}
    (reached : ReachedUnderLock (callPending token.addr) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true) (done : succeeded made.result = true)
    (count : deltaCount made.start = 0) :
    Solvent token made.start holders positions := by
  obtain ⟨K, hs, -⟩ := v4_token_in_session forks fresh after inHist honest apart reached ran done
  exact hs.coveredAt.solvent_of_count_zero (Int.le_refl 0) count
    fun x hx => List.mem_append_right _ (Finset.mem_toList.mpr hx)

/-- The same under the token rules of `v4_solvent_by_rules_headline`. -/
theorem v4_solvent_in_session_by_rules {hist : History} (forks : UnderManagerForks hist)
    {book : RuleBook} {freshAt later : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (after : freshAt < later) (inHist : later < hist.runs.length)
    (rules : ObeysRules book hist freshAt later) {holders : Finset Address}
    {positions : Finset Pos}
    (apart : NoSlotCollision hist (listedPre book.token.addr holders positions)) {made : Call}
    (reached : ReachedUnderLock (callPending book.token.addr) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true) (done : succeeded made.result = true)
    (count : deltaCount made.start = 0) :
    Solvent book.token made.start holders positions :=
  v4_solvent_in_session_given_honesty forks fresh after inHist
    (rulesGiveHonesty_native hist forks book freshAt later fresh rules) apart reached ran done count

end Blanc.V4.Headline
