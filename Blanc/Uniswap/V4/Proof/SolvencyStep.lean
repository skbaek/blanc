import Blanc.Uniswap.V4.Proof.SolvencyUndo
import Blanc.Chain.ScanAllow
import Blanc.Chain.SpineStep

/-!
# The step to the next place, for a token (history part D5, rows 2–4 reduced)

Goal `blanc-uniswap-line-v1`, unit hist-d5. The steps of other frames, frame entries and committing
returns (rows 2–4) go from a boundary `a` to the very next place `b` (`b = a + 1`, no undoing). This
module proves the token invariant at `b` from the invariant at `a` and **exactly the facts each row
must supply**:

* the manager's words kept (`WordsEq`: J1 at a step of another frame, the entry's set-up, the
  settlement of a committing return), its code kept (`ManagerCoded`: `Blanc.Chain.step_code`,
  `enter_code`), and the stack's lock facts at `b`;
* what the arrival at `b` opens is no manager transfer (`pushedAllow = 0`) and carries no pending
  after-hook amount, and the markers and non-marker closed entries the arrival drops carried none
  (`DropsQuiet`).

The token premise's first clause then covers the fall: the scan charges it to the innermost open
allowance (`Blanc.Chain.arrive_allowSum`), so what transfers in progress may take falls by at least
what the balance fell. That is `stepNext_token`. Its ghost analogue needs only the words and the
code (`stepNext_ghost`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-! ## A transport that lets the balance fall by what is charged -/

/-- **The token invariant carried with a charged fall**: the manager's words kept, fresh preimages
only, the unposted amounts not raised, what is in progress not raised, and what is in progress
lowered by at least what the balance fell. -/
theorem solvInvToken_transport_fall {hist : History} {c : Token} {p a b : hist.Place} {L : Finset Bytes}
    (hab : a ≤ b) (ha : SolvInvToken hist c p L a) (hw : WordsEq (hist.world a) (hist.world b))
    (hf : FreshIn (seeded hist p L a) (seeded hist p L b) (hist.world a))
    (hc : ParseZero (seeded hist p L a) (hist.world a))
    (hlocks : StackLocks hist c.addr (fun w => c.balance w manager) p b)
    (hu : effUnposted hist c.addr (fun w => c.balance w manager) p b c.addr ≤
      effUnposted hist c.addr (fun w => c.balance w manager) p a c.addr)
    (hip : inProgress hist c.addr (fun w => c.balance w manager) p b ≤
      inProgress hist c.addr (fun w => c.balance w manager) p a)
    (hfall : inProgress hist c.addr (fun w => c.balance w manager) p b + c.balance (hist.world a) manager ≤
      inProgress hist c.addr (fun w => c.balance w manager) p a + c.balance (hist.world b) manager)
    (hcode : ManagerCoded hist b) : SolvInvToken hist c p L b := by
  obtain ⟨G, hrel, hle, hsy⟩ := ha.backed
  have hsub := seeded_mono (p := p) L hab
  have hbook : book (seeded hist p L b) (hist.world b) (extendGhost (seeded hist p L a) G) c.addr =
      book (seeded hist p L a) (hist.world a) G c.addr := by
    rw [book_words hw, book_extend G hsub hf hc]
  have h1 : ((effUnposted hist c.addr (fun w => c.balance w manager) p b c.addr : Int) : ℚ) ≤
      ((effUnposted hist c.addr (fun w => c.balance w manager) p a c.addr : Int) : ℚ) := by exact_mod_cast hu
  have h2 : ((inProgress hist c.addr (fun w => c.balance w manager) p b : Nat) : ℚ) ≤
      ((inProgress hist c.addr (fun w => c.balance w manager) p a : Nat) : ℚ) := by exact_mod_cast hip
  have h3 : ((inProgress hist c.addr (fun w => c.balance w manager) p b : Nat) : ℚ) +
      (c.balance (hist.world a) manager : ℚ) ≤
      ((inProgress hist c.addr (fun w => c.balance w manager) p a : Nat) : ℚ) +
      (c.balance (hist.world b) manager : ℚ) := by exact_mod_cast hfall
  have hlhs : lhsToken hist c p L b (extendGhost (seeded hist p L a) G) ≤ lhsToken hist c p L a G := by
    unfold lhsToken
    rw [hbook]
    linarith
  refine ⟨hcode, unattributedKept_words hab ha.kept hw, ha.origins.transport hab hw.1, lockFacts_transport hab ha.lock hw hf, hlocks,
    extendGhost (seeded hist p L a) G, relOn_words hw (relOn_extend hsub hf hc hrel), ?_, fun hs => ?_⟩
  · unfold lhsToken at hle ⊢
    rw [hbook]
    linarith
  · rw [syncedCurrency_words hw] at hs
    rw [syncedReserve_words hw]
    exact le_trans hlhs (hsy hs)

/-! ## The scan from a place to the next -/

/-- The scan before `b` is the scan at the place before it. -/
theorem scanBefore_next {hist : History} {a b : hist.Place} (hnx : b.val = a.val + 1) (tok : Address)
    (bal : World → Nat) (p : hist.Place) :
    scanBefore manager tok bal p.val hist.points b.val = scan hist tok bal p a := by
  rw [hnx]; rfl

/-- The scan at `b` is the arrival at `b` from the scan at the place before. -/
theorem scan_next {hist : History} {a b : hist.Place} (hnx : b.val = a.val + 1) (tok : Address)
    (bal : World → Nat) (p : hist.Place) :
    scan hist tok bal p b = arrive manager tok bal p.val (scan hist tok bal p a) (hist.pt b) := by
  unfold scan
  rw [scanAt_succ _ _ _ _ _ _ _ (getElem?_pt hist b), scanBefore_next hnx]
  rfl

theorem inProgress_eq_allowSum (hist : History) (tok : Address) (bal : World → Nat) (p q : hist.Place) :
    inProgress hist tok bal p q = allowSum (scan hist tok bal p q).stack := rfl

theorem effUnposted_eq_gSum (hist : History) (tok : Address) (bal : World → Nat) (p q : hist.Place) (c : Address) :
    effUnposted hist tok bal p q c =
      gSum (pendingAmount c) (scan hist tok bal p q).stack +
        gSum (pendingAmount c) ((scan hist tok bal p q).closed.filter fun e => !e.sp.atEntry) := by
  unfold effUnposted counted
  rw [← gSum_append]
  rfl

/-- What the arrival at the next place drops and opens carries no pending after-hook amount in
`c`: the markers on top of the stack at `a`, the non-marker entries closed at `a`, and the entry
opened at `b`. -/
structure DropsQuiet (hist : History) (tok : Address) (bal : World → Nat) (p a b : hist.Place) (c : Address) :
    Prop where
  markers : gSum (pendingAmount c) ((scan hist tok bal p a).stack.takeWhile (·.sp.atEntry)) = 0
  closed : gSum (pendingAmount c) ((scan hist tok bal p a).closed.filter fun e => !e.sp.atEntry) = 0
  pushed : ∀ T, ((pushedOpen? manager tok p.val (scan hist tok bal p a) (hist.pt b) T).map
    (pendingAmount c)).getD 0 = 0

/-- **The unposted amounts across the arrival at the next place** do not rise. -/
theorem effUnposted_next {hist : History} {tok : Address} {bal : World → Nat} {p a b : hist.Place} {c : Address}
    (hnx : b.val = a.val + 1) (hres : (hist.pt b).restored = false) (hq : DropsQuiet hist tok bal p a b c) :
    effUnposted hist tok bal p b c ≤ effUnposted hist tok bal p a c := by
  obtain ⟨T, hT⟩ := arrive_gSum manager tok bal p.val (scan hist tok bal p a) (hist.pt b)
    (g := pendingAmount c) (fun e e' h => pendingAmount_core h c) hres
  rw [effUnposted_eq_gSum, effUnposted_eq_gSum, scan_next hnx]
  rw [hq.markers, hq.pushed T] at hT
  have := hq.closed
  omega

/-! ## The step to the next place -/

/-- **The token step to the next place** (rows 2–4, from what each row supplies): `b` follows `a`
directly and is not reached by an undoing; the manager's words and code are kept; the stack's lock
facts hold at `b`; the arrival at `b` opens no manager transfer and drops and opens no pending
amount. The fall, if any, is charged by the token premise. -/
theorem stepNext_token {hist : History} {c : Token} {p q a b : hist.Place} {L : Finset Bytes}
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hnx : b.val = a.val + 1) (hbq : b ≤ q)
    (hhon : Token.HonestOn manager c hist p q) (hs : HashesApart hist p q L)
    (hpair : ParseClosed (spanPre manager hist p a)) (inv : SolvInvToken hist c p L a)
    (hres : (hist.pt b).restored = false) (hw : WordsEq (hist.world a) (hist.world b))
    (hcode : ManagerCoded hist b)
    (hlocks : StackLocks hist c.addr (fun w => c.balance w manager) p b)
    (hpush : pushedAllow manager c.addr p.val (scan hist c.addr (fun w => c.balance w manager) p a) (hist.pt b) = 0)
    (hq : DropsQuiet hist c.addr (fun w => c.balance w manager) p a b c.addr) :
    SolvInvToken hist c p L b := by
  have hab : a ≤ b := by show a.val ≤ b.val; omega
  have hpb : p < b := by show p.val < b.val; have : p.val ≤ a.val := hpa; omega
  have hprev : (scan hist c.addr (fun w => c.balance w manager) p a).prev = some (hist.world a) := by
    rw [← scanBefore_next hnx, hnx]
    exact scanBefore_prev _ _ _ _ _ _ _ (getElem?_pt hist a)
  have hpos : p.val < (scan hist c.addr (fun w => c.balance w manager) p a).pos := by
    rw [← scanBefore_next hnx, scanBefore_pos _ _ _ _ _ _ (Nat.le_of_lt b.isLt)]
    exact hpb
  have hon := (hhon b hpb hbq).1
  rw [scanBefore_next hnx] at hon
  have hon' := hon (hist.world a) hprev hres
  have hA := arrive_allowSum manager c.addr (fun w => c.balance w manager) p.val _ (hist.pt b) (hist.world a)
    hprev hres hpos hon'
  have hB := arrive_allowSum_le manager c.addr (fun w => c.balance w manager) p.val
    (scan hist c.addr (fun w => c.balance w manager) p a) (hist.pt b) hres
  rw [hpush, Nat.add_zero] at hA hB
  rw [← scan_next hnx, ← inProgress_eq_allowSum, ← inProgress_eq_allowSum] at hA hB
  exact solvInvToken_transport_fall hab inv hw (freshIn_seeded hr hpa hab hbq hs inv.kept)
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept hpair) hlocks
    (effUnposted_next hnx hres hq) hB hA hcode

/-- **The ghost step to the next place**: the manager's words and code kept. -/
theorem stepNext_ghost {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (hpair : ParseClosed (spanPre manager hist p a)) (inv : GhostInv hist p L a)
    (hw : WordsEq (hist.world a) (hist.world b)) (hcode : ManagerCoded hist b) : GhostInv hist p L b :=
  ghostInv_transport hab inv hw (freshIn_seeded hr hpa hab hbq hs inv.kept)
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept hpair) hcode

/-- At a place that closes nothing, no non-marker entry was just closed (`DropsQuiet.closed`). -/
theorem closedQuiet_of_not_closes {hist : History} {tok : Address} {bal : World → Nat} {p a : hist.Place}
    (c : Address) (hc : (hist.pt a).closes = false) :
    gSum (pendingAmount c) ((scan hist tok bal p a).closed.filter fun e => !e.sp.atEntry) = 0 := by
  unfold scan
  rw [scanAt_succ _ _ _ _ _ _ _ (getElem?_pt hist a), arrive_closed_filter _ _ _ _ _ _ hc]
  rfl

/-- What a transfer amount needs: the site runs as the holder. Another frame's site opens no
allowance (`DropsQuiet`'s companion `pushedAllow = 0`). -/
theorem pushedAllow_of_not_manager {hist : History} {tok : Address} {p b : hist.Place} {s : Scan}
    {v : Frame.Run.Visit} (hv : (hist.pt b).visit = some v)
    (hne : RunsAs manager v.node.start.context = false) : pushedAllow manager tok p.val s (hist.pt b) = 0 := by
  unfold pushedAllow
  rw [hv]
  dsimp only
  rcases spawnOf v with _ | sp
  · rfl
  · dsimp only
    split
    · unfold transferAmount?
      dsimp only
      split
      · rfl
      · rw [ite_eq_right fun h => by rw [hne] at h; exact Bool.false_ne_true h.1]
        rfl
    · rfl

/-- Another frame's site opens no pending amount (`DropsQuiet.pushed`). -/
theorem pushedQuiet_of_not_manager {hist : History} {tok : Address} {p b : hist.Place} {s : Scan}
    {v : Frame.Run.Visit} (hv : (hist.pt b).visit = some v)
    (hne : RunsAs manager v.node.start.context = false) (c : Address) (T : List Open) :
    ((pushedOpen? manager tok p.val s (hist.pt b) T).map (pendingAmount c)).getD 0 = 0 := by
  unfold pushedOpen?
  rw [hv]
  dsimp only
  rcases spawnOf v with _ | sp
  · rfl
  · exact pendingAmount_of_not_manager (e := openedAt manager tok p.val s.pos v sp T) hne c

/-! ## Row 2's world facts: a step of another frame, at the places -/

theorem world_of_getElem? {hist : History} {a : hist.Place} {pt : Point} (h : hist.points[a.val]? = some pt) :
    hist.world a = pt.world := by
  unfold History.world
  rw [pt_of_getElem? h a.isLt]

/-- **A step of another frame keeps the manager's words and code** (row 2, J1 at the places): in a
frame entered at `q` that does not run as the manager, the places of two consecutive spine nodes
whose first is not a call whose child ran code are consecutive, and the manager's words and code
are kept from the first to the second. -/
theorem spine_next_words {hist : History} {q : Nat} {pt₀ : Point} {v : Frame.Run.Visit}
    (hq : hist.points[q]? = some pt₀) (hv : pt₀.visit = some v) (hfs : v.frameStart = true)
    (hne : RunsAs manager v.node.start.context = false) {m d d' : Nat} {n n' : Frame.Run.Node}
    (hn : (Frame.Run.spine v.node.run)[m]? = some n) (hn' : (Frame.Run.spine v.node.run)[m + 1]? = some n')
    (hd : (spinePos v.node.run)[m]? = some d) (hd' : (spinePos v.node.run)[m + 1]? = some d')
    (hran : IsRanCall n = false) {a b : hist.Place} (ha : a.val = q + d) (hb : b.val = q + d')
    (hcoded : ManagerCoded hist a) :
    b.val = a.val + 1 ∧ WordsEq (hist.world a) (hist.world b) ∧ ManagerCoded hist b := by
  obtain ⟨-, hpl, hsucc⟩ := spine_bridge hist q pt₀ v hq hv hfs
  have hdd : d' = d + 1 := (hsucc m n n' d d' hn hn' hd hd').1 hran
  obtain ⟨pa, hpa, -, hwa, -⟩ := hpl m n d hn hd
  obtain ⟨pb, hpb, -, hwb, -⟩ := hpl (m + 1) n' d' hn' hd'
  have hwa' : hist.world a = n.start.state.world := by
    rw [world_of_getElem? (by rw [ha]; exact hpa), hwa]
  have hwb' : hist.world b = n'.start.state.world := by
    rw [world_of_getElem? (by rw [hb]; exact hpb), hwb]
  have hr : v.node.start.context.recipient ≠ manager := fun h => by
    unfold RunsAs at hne; rw [h, beq_self_eq_true] at hne; cases hne
  have hp : n.start.state.world.state.Protected manager := by rw [← hwa']; exact hcoded.prot
  have hk := spine_step_kept manager v.node.run hn hn' hran hr hp
  rw [← hwa', ← hwb'] at hk
  exact ⟨by omega, WordsEq.of_kept hk, hcoded.of_code hk.code⟩

/-- **A frame's own step keeps the manager's code** (any frame, the manager's own included). -/
theorem spine_next_code {hist : History} {q : Nat} {pt₀ : Point} {v : Frame.Run.Visit}
    (hq : hist.points[q]? = some pt₀) (hv : pt₀.visit = some v) (hfs : v.frameStart = true)
    {m d d' : Nat} {n n' : Frame.Run.Node}
    (hn : (Frame.Run.spine v.node.run)[m]? = some n) (hn' : (Frame.Run.spine v.node.run)[m + 1]? = some n')
    (hd : (spinePos v.node.run)[m]? = some d) (hd' : (spinePos v.node.run)[m + 1]? = some d')
    (hran : IsRanCall n = false) {a b : hist.Place} (ha : a.val = q + d) (hb : b.val = q + d')
    (hcoded : ManagerCoded hist a) : ManagerCoded hist b := by
  obtain ⟨-, hpl, -⟩ := spine_bridge hist q pt₀ v hq hv hfs
  obtain ⟨pa, hpa, -, hwa, -⟩ := hpl m n d hn hd
  obtain ⟨pb, hpb, -, hwb, -⟩ := hpl (m + 1) n' d' hn' hd'
  have hwa' : hist.world a = n.start.state.world := by
    rw [world_of_getElem? (by rw [ha]; exact hpa), hwa]
  have hwb' : hist.world b = n'.start.state.world := by
    rw [world_of_getElem? (by rw [hb]; exact hpb), hwb]
  have hc : (n.start.state.world.state.get manager).code.size ≠ 0 := by rw [← hwa']; exact hcoded.size_ne
  refine hcoded.of_code ?_
  rw [hwa', hwb']
  exact spine_step_code v.node.run hn hn' hran hc

end Blanc.V4.Proof
