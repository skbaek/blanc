import Blanc.Uniswap.V4.Proof.SolvencyTransport

/-! Old parsed fields vanish at a segment's start for both of its history prefixes. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The actual prior manager hashes suffice for parse freshness. Seeds participate only in
the finite hash separation premise for this invocation. -/
theorem parseZero_span {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hab : a ≤ b) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (origins : PersistentOriginsKept hist p a) :
    ParseZero (spanPre manager hist p a) (spanPre manager hist p b) (hist.world a) := by
  refine parseZero_of_storeOrigin hs (fun _ hx => hx)
    (spanPre_mono manager hist hab) ?_ origins
  intro x hx
  exact List.mem_append_left _ (List.mem_append_left _ (spanPre_mono manager hist hbq x hx))

/-- The accounting law uses the seeded prefix for the book and the actual hash prefix for the
frame effects. Both instances have zero old fields at keys newly parsed by the target list. -/
theorem segment_parse_inputs {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hab : a ≤ b) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (origins : PersistentOriginsKept hist p a) :
    ParseZero (seeded hist p L a) (seeded hist p L b) (hist.world a) ∧
    ParseZero (spanPre manager hist p a) (spanPre manager hist p b) (hist.world a) :=
  ⟨parseZero_seeded hab hbq hs origins, parseZero_span hab hbq hs origins⟩

/-- A word-preserving segment can extend the parsed book and ghost to all its hashes and
preserve the book. The parse premise supplies old fields of records whose parser gains a key. -/
theorem extend_segment_book_of_words {S new : List Bytes} {w w' : World} {G : Ghost}
    (fresh : FreshZero S new w) (parse : ParseZero S (S ++ new) w) (related : RelOn S w G)
    (words : WordsEq w w') :
    RelOn (S ++ new) w' (extendGhost S G) ∧
      ∀ c, book (S ++ new) w' (extendGhost S G) c = book S w G c := by
  have incl : ∀ x ∈ S, x ∈ S ++ new := fun _ hx => List.mem_append_left _ hx
  have freshAll : FreshIn S (S ++ new) w := by
    intro x hx hold
    exact (List.mem_append.mp hx).elim (fun hs => False.elim (hold hs)) (fun hn => fresh x hn hold)
  refine ⟨relOn_words words (relOn_extend incl freshAll parse related), fun c => ?_⟩
  rw [book_words words, book_extend G incl freshAll parse c]

/-- A newly parsed holder with an old outer preimage needs its old claim checked.
The inner preimage changes visibility, while the balance is read at the outer hash. -/
theorem parseZero_claim_of_old_outer {S T : List Bytes} {w : World} {h c : Address}
    (parse : ParseZero S T w) (newInner : claimInnerPre h ∈ T) (oldInner : claimInnerPre h ∉ S)
    (oldOuter : claimOuterPre h c ∈ S) : claimBalance w c h = 0 :=
  parse.1 h (mem_claimHoldersOf_iff.mpr newInner) (fun hm => oldInner (mem_claimHoldersOf_iff.mp hm)) c oldOuter

end Blanc.V4.Proof
