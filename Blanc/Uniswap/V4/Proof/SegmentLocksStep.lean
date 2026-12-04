import Blanc.Uniswap.V4.Proof.SegmentLocksHistory

/-! The token and ether solvency steps across consecutive boundaries of one manager frame. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The segment rules give the endpoint stack locks using the actual incoming frame and scan. -/
theorem LocatedSegment.endpointStackLocks_of_rules {hist : History} (hcov : UnderManagerForks hist) {p q a b entry : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    {tok : Address} {bal : World → Nat} {L : Finset Bytes} {G : Ghost}
    (h : LocatedSegment hist p a b entry v prev n m) (rules : SegmentRulesDone) (walk : WalkOwedFacts)
    (keepPrice : PriorKeepsPrice v.node n (seeded hist p L a)) (starts : PriorStartsRelated v.node n)
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a < b) (hbq : b ≤ q) (hash : HashesApart hist p q L)
    (kept : UnattributedKept hist p a) (origins : PersistentOriginsKept hist p a)
    (rel : RelOn (seeded hist p L a) (hist.world a) G)
    (locks : StackLocks hist tok bal p a) (codeA : ManagerCoded hist a) (code : ManagerCoded hist b) : StackLocks hist tok bal p b := by
  obtain ⟨frame, finish, static, sized⟩ := h.frameFacts hcov hr walk.1
  obtain ⟨apart, fresh, _, _⟩ := h.link.antecedents hr hpa hbq hash kept
  have parse := (h.link.parseInputs hbq hash origins).1
  have atStart : RelOn (seeded hist p L a) (nodeWorldN n) G := h.link.worldA ▸ rel
  have codeN : ((nodeWorldN n).state.get manager).code.size ≠ 0 := h.link.worldA ▸ codeA.size_ne
  obtain ⟨_, _, effect⟩ := rules v.node _ prev n m G frame finish static sized h.start h.finish (h.priorSpineHashes_seeded L)
    (h.priorCallsKeepUnlocked hcov hr hash hbq) keepPrice starts (history_recipients hist entry v h.entryVisit) codeN apart fresh parse atStart
  exact h.endpointStackLocks hab effect locks (walk.2.1 _ frame) code

/-- Every same-frame manager token step, with the stored manager code supplied by the history. -/
theorem stepSame_token_of_segments (code : ManagerStoredCodeStatement) (price : PriorKeepsPriceStatement) : StepSegmentTokenStatement SegmentRulesDone := by
  intro rules owed hist hcov c p q a b L same
  cases restored : (hist.pt b).restored with
  | true => exact stepSameUndo_token same restored
  | false =>
    intro rooted hpa boundary next hbq honest hash inv
    obtain ⟨entry, v, prev, n, m, located⟩ := segLink_of_same_manager hcov rooted hpa boundary next restored same
      (Owed.manager_frames owed.1.1) owed.1.2.1 owed.1.2.2
    obtain ⟨keepPrice, starts⟩ := price hist hcov p q a b entry L v prev n m located rooted hash hbq boundary hpa
    have codeB := code hist hcov p b rooted (le_trans hpa (le_of_lt next.1))
    obtain ⟨G, related, _, _⟩ := inv.backed
    have locks := located.endpointStackLocks_of_rules hcov rules owed.1 keepPrice starts rooted hpa next.1 hbq hash inv.kept inv.origins
      related inv.locks inv.code codeB
    exact located.tokenStep hcov rules owed.1 keepPrice starts rooted hpa next.1 (boundary_kept rooted boundary) hbq
      honest hash inv locks codeB

/-- Every same-frame manager ether step, with the stored manager code supplied by the history. -/
theorem stepSame_ether_of_segments (code : ManagerStoredCodeStatement) (price : PriorKeepsPriceStatement) : StepSegmentEtherStatement SegmentRulesDone := by
  intro rules owed hist hcov p q a b L same
  cases restored : (hist.pt b).restored with
  | true => exact stepSameUndo_ether same restored
  | false =>
    intro rooted hpa boundary next hbq below hash inv
    obtain ⟨entry, v, prev, n, m, located⟩ := segLink_of_same_manager hcov rooted hpa boundary next restored same
      (Owed.manager_frames owed.1.1) owed.1.2.1 owed.1.2.2
    obtain ⟨keepPrice, starts⟩ := price hist hcov p q a b entry L v prev n m located rooted hash hbq boundary hpa
    have codeB := code hist hcov p b rooted (le_trans hpa (le_of_lt next.1))
    obtain ⟨G, related, _⟩ := inv.backed
    have locks := located.endpointStackLocks_of_rules hcov rules owed.1 keepPrice starts rooted hpa next.1 hbq hash inv.kept inv.origins
      related inv.locks inv.code codeB
    exact located.etherStep hcov rules owed.1 keepPrice starts rooted hpa next.1 (boundary_kept rooted boundary) hbq
      below hash inv locks codeB

/-- Same-frame token solvency under the full walk interface. -/
theorem stepSame_token_of_storedCode (code : ManagerStoredCodeStatement) (price : PriorKeepsPriceStatement) :
    StepSegmentTokenStatement :=
  fun interface => stepSame_token_of_segments code price interface.1

/-- Same-frame ether solvency under the full walk interface. -/
theorem stepSame_ether_of_storedCode (code : ManagerStoredCodeStatement) (price : PriorKeepsPriceStatement) :
    StepSegmentEtherStatement :=
  fun interface => stepSame_ether_of_segments code price interface.1

end Blanc.V4.Proof
