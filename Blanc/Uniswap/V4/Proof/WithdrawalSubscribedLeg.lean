import Blanc.Uniswap.V4.Proof.WithdrawalSubscribedKept
import Blanc.Uniswap.V4.Proof.WithdrawalJoinPayments
import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvencyCallback

/-!
# What the subscribed bundle's removal leg tried is among what the transaction tried

The subscribed request runs its removal as the second leg of a `multicall` (`Lp.SubscribedCalls`):
a call of the position manager's code made at the top level of the transaction's own frame. The
headline's conduct premises (`TokenPaysOut`, `EtherPaysOut`, `KeepsRulesInside`, `BelowLimit`,
`MinimaMet`) and the hash premise speak of what the transaction's call tried (`attempt execution`).
Here they are carried to what the leg tried (`CallMade.attempt` of the leg):

* the two contracts' calls in the leg are among those in the transaction's call
  (`Lp.leg_ownCalls_sub`), since what the transaction's call tried lists the leg, followed, at its
  top level;
* every instruction the leg ran is listed in what the transaction's call tried
  (`Lp.leg_everywhere_sub`), so what the manager hashed in the leg is among what it hashed there.

Each premise reads a property of every call among the two contracts' calls, so it carries along the
inclusion (`TokenPaysOut.of_sub` and its siblings).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

/-! ### Inclusions of lists of calls -/

/-- A call listed at the top level of a list, followed, is listed at the top level of what is kept
of the list following the two contracts. -/
theorem mem_keeping_ours_of_mem {made : Call} {inside : List Item} {after : World}
    (ours : Lp.Ours made.message.context) :
    ∀ {L : List Item}, Item.call made inside after ∈ L →
      Item.call made (keeping Lp.Ours inside) after ∈ keeping Lp.Ours L
  | [], h => (List.not_mem_nil h).elim
  | .step _ :: rest, h => by
    rw [keeping]
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact List.mem_cons_of_mem _ (mem_keeping_ours_of_mem ours h)
  | .call m i a :: rest, h => by
    classical
    rw [keeping]
    rcases List.mem_cons.mp h with h | h
    · cases h
      rw [ite_eq_left ours]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_keeping_ours_of_mem ours h)

/-- **The own calls of a call listed at a list's top level are among the list's own calls.** -/
theorem ownCalls_single_sub {made : Call} {inside : List Item} {after : World} :
    ∀ {L : List Item}, Item.call made inside after ∈ L →
      ∀ i ∈ ownCalls [Item.call made inside after], i ∈ ownCalls L
  | [], h, _, _ => (List.not_mem_nil h).elim
  | .step _ :: rest, h, i, hi => by
    rw [ownCalls]
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact ownCalls_single_sub h i hi
  | .call m inner a :: rest, h, i, hi => by
    rw [ownCalls]
    rcases List.mem_cons.mp h with h | h
    · cases h
      rw [ownCalls, ownCalls, List.append_nil] at hi
      rcases List.mem_cons.mp hi with hi | hi
      · exact hi ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hi)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ownCalls_single_sub h i hi))

/-- An item listed at a list's top level is listed in everything that happened in it. -/
theorem mem_everywhere_of_mem {item : Item} : ∀ {L : List Item}, item ∈ L → item ∈ everywhere L
  | [], h => (List.not_mem_nil h).elim
  | .step _ :: rest, h => by
    rw [everywhere]
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_everywhere_of_mem h)
  | .call _ _ _ :: rest, h => by
    rw [everywhere]
    rcases List.mem_cons.mp h with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_everywhere_of_mem h))

/-- **Everything that happened in a call listed in everything that happened in a list is listed
there too.** -/
theorem everywhere_single_sub {made : Call} {inside : List Item} {after : World} {L : List Item}
    (h : Item.call made inside after ∈ everywhere L) :
    ∀ i ∈ everywhere [Item.call made inside after], i ∈ everywhere L := by
  intro i hi
  rw [everywhere, everywhere, List.append_nil] at hi
  rcases List.mem_cons.mp hi with hi | hi
  · exact hi ▸ h
  · exact mem_everywhere_nested hi L h

/-- The calls among a list's items, for a list whose items are among another's. -/
theorem callsAmong_sub {A B : List Item} (sub : ∀ i ∈ A, i ∈ B) :
    ∀ c ∈ callsAmong A, c ∈ callsAmong B := by
  intro c hc
  obtain ⟨i, hi, e⟩ := List.mem_filterMap.mp hc
  exact List.mem_filterMap.mpr ⟨i, sub i hi, e⟩

/-! ### The leg, in the transaction's call -/

/-- **What the transaction's call tried lists the leg, followed**: a call of one of the two
contracts made at the top level of the transaction's frame is listed, with what its code tried
kept following the two contracts, at the top level of what the call tried. -/
theorem Lp.leg_mem_attempt {execution : TopLevel.Execution} {removal : Call} {inside : List Item}
    {after : World} (mem : Item.call removal inside after ∈ tried execution.run)
    (ours : Lp.Ours removal.message.context) :
    (⟨removal, inside, after⟩ : CallMade).attempt ∈ keeping Lp.Ours (tried execution.run) :=
  mem_keeping_ours_of_mem ours mem

/-- **The two contracts' calls in a leg are among those of the call it is listed in**, for a leg
running one of the two contracts at the top level of what a call `root` of the two contracts did. -/
theorem Lp.leg_ownCalls_sub_of {root : CallMade} {removal : Call} {inside : List Item}
    {after : World} (mem : Item.call removal inside after ∈ root.inside)
    (ours : Lp.Ours removal.message.context) (outer : Lp.Ours root.call.message.context) :
    ∀ c ∈ callsAmong (ownCalls [(⟨removal, inside, after⟩ : CallMade).attempt]),
      c ∈ callsAmong (ownCalls [root.attempt]) := by
  classical
  refine callsAmong_sub fun i hi => ?_
  change i ∈ ownCalls [Item.call root.call (keeping Lp.Ours root.inside) root.after]
  rw [ownCalls, ite_eq_left outer, ownCalls, List.append_nil]
  exact List.mem_cons_of_mem _ (ownCalls_single_sub (mem_keeping_ours_of_mem ours mem) i hi)

/-- **The two contracts' calls in the leg are among those in the transaction's call**, for a leg
running one of the two contracts at the top level of a frame running one of them. -/
theorem Lp.leg_ownCalls_sub {execution : TopLevel.Execution} {removal : Call} {inside : List Item}
    {after : World} (mem : Item.call removal inside after ∈ tried execution.run)
    (ours : Lp.Ours removal.message.context) (outer : Lp.Ours execution.frame.message.context) :
    ∀ c ∈ callsAmong (ownCalls [(⟨removal, inside, after⟩ : CallMade).attempt]),
      c ∈ callsAmong (ownCalls [attempt execution]) :=
  Lp.leg_ownCalls_sub_of (root := (ownCall execution).made) mem ours outer

/-- **Every instruction a leg ran is listed in what the call it is listed in tried.** -/
theorem Lp.leg_everywhere_sub_of {root : CallMade} {removal : Call} {inside : List Item}
    {after : World} (mem : Item.call removal inside after ∈ root.inside)
    (ours : Lp.Ours removal.message.context) :
    ∀ i ∈ everywhere [(⟨removal, inside, after⟩ : CallMade).attempt],
      i ∈ everywhere [root.attempt] := by
  refine everywhere_single_sub ?_
  change _ ∈ everywhere [Item.call root.call (keeping Lp.Ours root.inside) root.after]
  rw [everywhere, everywhere, List.append_nil]
  exact List.mem_cons_of_mem _ (mem_everywhere_of_mem (mem_keeping_ours_of_mem ours mem))

/-- **Every instruction the leg ran is listed in what the transaction's call tried.** -/
theorem Lp.leg_everywhere_sub {execution : TopLevel.Execution} {removal : Call} {inside : List Item}
    {after : World} (mem : Item.call removal inside after ∈ tried execution.run)
    (ours : Lp.Ours removal.message.context) :
    ∀ i ∈ everywhere [(⟨removal, inside, after⟩ : CallMade).attempt],
      i ∈ everywhere [attempt execution] :=
  Lp.leg_everywhere_sub_of (root := (ownCall execution).made) mem ours

/-- What an account hashed, for a list of items each listed in everything that happened in
another, is among what it hashed there. -/
theorem hashedBy_sub {acct : Address} {A B : List Item}
    (sub : ∀ i ∈ everywhere A, i ∈ everywhere B) : ∀ pre ∈ hashedBy acct A, pre ∈ hashedBy acct B := by
  intro pre hp
  obtain ⟨i, hi, e⟩ := List.mem_filterMap.mp hp
  exact List.mem_filterMap.mpr ⟨i, sub i hi, e⟩

/-! ### The conduct premises along the inclusion -/

section
variable {run run' : Item}

theorem TokenPaysOut.of_sub {B : RuleBook} {r : Address} {gas depth : Nat}
    (sub : ∀ c ∈ callsAmong (ownCalls [run']), c ∈ callsAmong (ownCalls [run]))
    (h : TokenPaysOut B r gas depth run) : TokenPaysOut B r gas depth run' :=
  fun c hc => h c (sub c hc)

theorem EtherPaysOut.of_sub {r : Address} {gas depth : Nat}
    (sub : ∀ c ∈ callsAmong (ownCalls [run']), c ∈ callsAmong (ownCalls [run]))
    (h : EtherPaysOut r gas depth run) : EtherPaysOut r gas depth run' :=
  fun c hc => h c (sub c hc)

theorem KeepsRulesInside.of_sub {B : RuleBook}
    (sub : ∀ c ∈ callsAmong (ownCalls [run']), c ∈ callsAmong (ownCalls [run]))
    (h : KeepsRulesInside B run) : KeepsRulesInside B run' :=
  fun c hc => h c (sub c hc)

theorem Lp.FirstPaysOut.of_sub {c0 : Address} {B0 B : RuleBook} {r : Address} {g d : Nat}
    (sub : ∀ c ∈ callsAmong (ownCalls [run']), c ∈ callsAmong (ownCalls [run]))
    (h : Lp.FirstPaysOut c0 B0 B r g d run) : Lp.FirstPaysOut c0 B0 B r g d run' := by
  unfold Lp.FirstPaysOut at h ⊢
  split
  · rw [ite_eq_left (by assumption)] at h
    exact h.of_sub sub
  · rw [ite_eq_right (by assumption)] at h
    exact ⟨h.1, h.2.1, h.2.2.1.of_sub sub, h.2.2.2⟩

/-- The removals among a call's own calls, for a call whose own calls are among another's. -/
theorem liquidityCallsIn_sub
    (sub : ∀ c ∈ callsAmong (ownCalls [run']), c ∈ callsAmong (ownCalls [run])) :
    ∀ c ∈ liquidityCallsIn run', c ∈ liquidityCallsIn run := by
  intro c hc
  unfold liquidityCallsIn at hc ⊢
  rw [List.mem_filter] at hc ⊢
  exact ⟨sub c hc.1, hc.2⟩

theorem BelowLimit.of_sub {B : RuleBook}
    (sub : ∀ c ∈ callsAmong (ownCalls [run']), c ∈ callsAmong (ownCalls [run]))
    (h : BelowLimit B run) : BelowLimit B run' :=
  fun c hc => h c (liquidityCallsIn_sub sub c hc)

theorem MinimaMet.of_sub {held : Holding} {ask : Ask}
    (sub : ∀ c ∈ callsAmong (ownCalls [run']), c ∈ callsAmong (ownCalls [run]))
    (h : MinimaMet held ask run) : MinimaMet held ask run' :=
  fun c hc => h c (liquidityCallsIn_sub sub c hc)

end

end Blanc.V4.Headline
