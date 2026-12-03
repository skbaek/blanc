import Blanc.Chain.SegmentScanBalance
import Blanc.Uniswap.V4.Proof.SegmentAssemblyPending

/-! The token and ether segment rules with their scan premises derived from the history. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- Only the start's call that completes at entry can lower the manager's ether within a segment. -/
theorem LocatedSegment.etherBalanceBound {hist : History} (hcov : UnderManagerForks hist) {p a b entry : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (h : LocatedSegment hist p a b entry v prev n m) (hpa : p ≤ a) (hbelow : hist.EtherBelowFrom p) :
    etherBalance (hist.world a) ≤ etherBalance (hist.world b) + etherInFlight hist a := by
  obtain ⟨i, k, d, place⟩ := h.spine
  rw [h.link.worldA, h.link.worldB]
  rcases eq_or_lt_of_le place.segEnd.1 with eq | hlt
  · subst k
    have equal := Option.some.inj (place.first.symm.trans place.last)
    rw [equal]
    omega
  have hn' : i + 1 < (Frame.Run.spine v.node.run).length :=
    Nat.lt_of_le_of_lt hlt (List.getElem?_eq_some_iff.mp place.last).1
  let n' := (Frame.Run.spine v.node.run)[i + 1]
  have hn : (Frame.Run.spine v.node.run)[i + 1]? = some n' := List.getElem?_eq_getElem hn'
  have successor := spine_next v.node.run i n n' place.first hn
  have rest := quiet_spine_balance v.node.run hlt hn place.last (by
    intro l node hil hlk hget
    rcases place.segEnd.2.2 l node (Nat.le_trans (Nat.le_succ _) hil) hlk hget with quiet | ⟨eq, _⟩
    · exact (Bool.or_eq_false_iff.mp quiet).1
    · omega) manager
  change (balOf n.start.state.world manager).toNat ≤
    (balOf m.start.state.world manager).toNat + etherInFlight hist a
  rw [rest]
  rcases place.segEnd.2.2 i n (le_refl _) hlt place.first with quiet | ⟨_, done⟩
  · rw [quiet_parentNext_balance (Bool.or_eq_false_iff.mp quiet).1 successor manager]
    omega
  · obtain ⟨_, _, d', hd', _, _, _, _, _, _, visits, _, _⟩ :=
      segment_bridge hist entry v h.entryVisit h.entryStart i k place.segStart place.segEnd
    have equal := Option.some.inj (hd'.symm.trans place.offset)
    subst d'
    obtain ⟨pt, hwhere, hv, _⟩ := visits i n (le_refl _) (le_of_lt hlt) place.first
    rw [Nat.sub_self, Nat.add_zero, ← place.doneAtStart done, getElem?_pt hist a, Option.some.injEq] at hwhere
    have hv' : (hist.pt a).visit = some (spineVisit n v.path v.kept true v.enclosing i) := hwhere ▸ hv
    have flight : etherInFlight hist a =
        ((nodeSpawn n).map fun sp => if sp.child.message.transfersValue then sp.child.message.context.value.toNat else 0).getD 0 := by
      have hctx := spine_context v.node.run n (List.mem_of_getElem? place.first)
      have hrun : RunsAs manager (spineVisit n v.path v.kept true v.enclosing i).node.start.context = true :=
        hctx ▸ h.runsAs
      have hspawn : spawnOf (spineVisit n v.path v.kept true v.enclosing i) = nodeSpawn n := rfl
      unfold etherInFlight
      rw [hv']
      dsimp only
      rw [ite_eq_left hrun, hspawn]
      cases nodeSpawn n <;> rfl
    have bounded : totalEther n.start.state.world.state < 2 ^ 256 := by
      have hh := hist.totalEther_lt_of_le hcov.rules hbelow hpa (Or.inl (visit_not_tip hv'))
      rw [h.link.worldA] at hh
      exact hh
    rw [flight]
    exact done_parentNext_balance done successor bounded manager

/-- At the end of a manager segment the scan retains a suffix of the initial stack below the
entry opened by the endpoint's spawn. -/
theorem LocatedSegment.coreSuffix {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m)
    (hab : a < b) (tok : Address) (bal : World → Nat) :
    ∃ d T, (scan hist tok bal p b).stack =
        (pushedOpen? manager tok p.val (scanBefore manager tok bal p.val hist.points b.val) (hist.pt b) T).toList ++ T ∧
      T.map Open.core = ((scan hist tok bal p a).stack.map Open.core).drop d := by
  obtain ⟨w, hv, _, _, _⟩ := h.endVisit hab
  exact scan_interval_core_suffix hab manager tok bal p.val (by
    intro j haj hjb
    rcases eq_or_lt_of_le hjb with rfl | hjb
    · exact visit_not_restored hv
    · obtain ⟨u, hu, _, _⟩ := h.quietInside haj hjb
      exact visit_not_restored hu) (by
    intro j haj hjb
    obtain ⟨u, hu, _, hspawn⟩ := h.quietInside haj hjb
    exact ⟨u, hu, hspawn⟩)

/-- Apply the token segment rule using the actual scan and static reply. -/
theorem LocatedSegment.tokenStep {hist : History} (hcov : UnderManagerForks hist) {p q a b entry : hist.Place}
    {v : Frame.Run.Visit} {c : Token} {L : Finset Bytes} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (h : LocatedSegment hist p a b entry v prev n m) (rules : SegmentRulesDone) (walk : WalkOwedFacts)
    (keepPrice : PriorKeepsPrice v.node n (seeded hist p L a)) (starts : PriorStartsRelated v.node n)
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a < b) (hka : (hist.pt a).kept = true) (hbq : b ≤ q)
    (honest : Token.HonestOn manager c hist p q) (hhash : HashesApart hist p q L)
    (inv : SolvInvToken hist c p L a) (hlocks : StackLocks hist c.addr (fun w => c.balance w manager) p b)
    (hcode : ManagerCoded hist b) : SolvInvToken hist c p L b := by
  obtain ⟨frame, finish, static, sized⟩ := h.frameFacts hcov hr walk.1
  exact segment_token rules frame finish static sized h.start h.finish hr hpa hbq hhash h.link h.priorSpineHashes
    (h.priorCallsKeepUnlocked hcov hr hhash hbq) keepPrice starts
    (history_recipients hist entry v h.entryVisit) inv
    (h.unposted hab hka (walk.2.1 _ frame) c.addr (fun w => c.balance w manager) c.addr)
    (h.tokenFall hpa hab hbq honest) (h.tokenReply hpa hab hbq hka honest) hlocks hcode

/-- Apply the ether segment rule using the actual ledger terms at its start and end. -/
theorem LocatedSegment.etherStep {hist : History} (hcov : UnderManagerForks hist) {p q a b entry : hist.Place}
    {v : Frame.Run.Visit} {L : Finset Bytes} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (h : LocatedSegment hist p a b entry v prev n m) (rules : SegmentRulesDone) (walk : WalkOwedFacts)
    (keepPrice : PriorKeepsPrice v.node n (seeded hist p L a)) (starts : PriorStartsRelated v.node n)
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a < b) (hka : (hist.pt a).kept = true) (hbq : b ≤ q)
    (hbelow : hist.EtherBelowFrom p) (hhash : HashesApart hist p q L)
    (inv : SolvInvEther hist p L a) (hlocks : StackLocks hist 0 etherBalance p b) (hcode : ManagerCoded hist b) :
    SolvInvEther hist p L b := by
  obtain ⟨frame, finish, static, sized⟩ := h.frameFacts hcov hr walk.1
  exact segment_ether rules frame finish static sized h.start h.finish hr hpa hbq hhash h.link h.priorSpineHashes
    (h.priorCallsKeepUnlocked hcov hr hhash hbq) keepPrice starts
    (history_recipients hist entry v h.entryVisit) inv
    (h.unposted hab hka (walk.2.1 _ frame) 0 etherBalance 0) (le_of_eq (h.etherEnd hab)) h.etherCredit
    (h.etherBalanceBound hcov hpa hbelow) hlocks hcode

end Blanc.V4.Proof
