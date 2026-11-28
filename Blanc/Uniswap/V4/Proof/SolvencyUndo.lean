import Blanc.Uniswap.V4.Proof.SolvencyTransport
import Blanc.Chain.ScanUndoPlaces
import Blanc.Chain.Rollback

/-!
# The solvency step at an undone child (history part D4, row 5)

Goal `blanc-uniswap-line-v1`, unit hist-d4. From a boundary `a` to the next boundary `b`, where `b`
is a return boundary reached by an undoing (the child the call at its site ran did not commit):

* `a` is the call's site (`undo_site`): every place between is in the undone subtree, unkept, so no
  boundary;
* the scan at `b` holds the entries below the site's own, with their allowances as at the site,
  and has just closed an entry with the site's entry's core (`Blanc.Chain.undo_scan`); so what is
  counted as unposted is the same, what transfers in progress may take drops by the site's
  allowance, and the stack's lock facts carry over (`stackLocks_undo`, `effUnposted_undo`,
  `inProgress_undo`);
* the world at `b` has the site's transient storage and, but for an undone **creation**, every
  account's storage and balance as at the site (`Blanc.Chain.undo_world`); for a creation by an
  account without code, H7 says nothing about that account's storage. `CreatorCoded` asks that the
  accounts the invariant reads (the manager, and for a token the accounts holding its balances)
  hold code when they create; it is the one premise these steps add (see the report);
* the invariants are then carried by `solvInvToken_transport`, `solvInvEther_transport`,
  `ghostInv_transport` (`stepUndoChild_token`, `stepUndoChild_ether`, `stepUndoChild_ghost`).

The other undoing, a root's rollback (`b` not a return boundary): `b` is a top-level run's last
point and `a` its first, both outside every frame with the same world (`Blanc.Chain.rollback_fits`,
`rollback_site`), and `solvInvToken_outside` carries the invariant (`stepRollback_token`,
`stepRollback_ether`, `stepRollback_ghost`). The undo step whole: `stepUndo_token`, `stepUndo_ether`,
`stepUndo_ghost`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-- **Creators among the read accounts hold code**: at a kept call site whose spawn is a creation
by one of `accts`, that account holds code. (H7 keeps a creator's storage across an undone
creation only when it holds code: Jaune's nonce increment on a code-less account could in
principle erase it; Jaune's create guard `nonce ≠ UInt64.max` excludes the erasure, but the
closure H7 is proved by does not see the guard.) -/
def CreatorCoded (accts : Address → Prop) : Prop :=
  ∀ (hist : History) (j : hist.Place) (v : Frame.Run.Visit) (sp : Spawn), (hist.pt j).kept = true →
    (hist.pt j).visit = some v → spawnOf v = some sp → sp.child.message.kind = .create →
    accts v.node.start.context.recipient →
    ((hist.world j).state.get v.node.start.context.recipient).code.size ≠ 0

/-! ## The scan at an undone child -/

theorem counted_eq {s : Scan} {T M : List Open} {e : Open} (hs : s.stack = T) (hc : s.closed = M ++ [e])
    (hM : ∀ x ∈ M, x.sp.atEntry = true) (he : e.sp.atEntry = false) : counted s = T ++ [e] := by
  unfold counted
  rw [hs, hc, List.filter_append, List.filter_eq_nil_iff.mpr fun x hx => by rw [hM x hx]; decide,
    List.nil_append, List.filter_singleton, he]
  rfl

theorem counted_eq_stack {s : Scan} (hc : ∀ x ∈ s.closed, x.sp.atEntry = true) : counted s = s.stack := by
  unfold counted
  rw [List.filter_eq_nil_iff.mpr fun x hx => by rw [hc x hx]; decide, List.append_nil]

theorem pendingAmount_core {e e' : Open} (h : e'.core = e.core) (c : Address) :
    pendingAmount c e' = pendingAmount c e := by
  have h1 : e'.sp = e.sp := by rw [← Open.core_sp e', h]; rfl
  have h2 : e'.siteCtx = e.siteCtx := by rw [← Open.core_siteCtx e', h]; rfl
  unfold pendingAmount
  rw [h1, h2]

/-- What the scan does at an undone child's return boundary `b` from its site `a`. -/
structure ScanUndo (hist : History) (tok : Address) (bal : World → Nat) (p a b : hist.Place) : Prop where
  undo : ∃ (e : Open) (T1 M1 : List Open) (e1 : Open),
    (scan hist tok bal p a).stack = e :: T1 ∧
    (∀ x ∈ (scan hist tok bal p a).closed, x.sp.atEntry = true) ∧
    (scan hist tok bal p b).stack = T1 ∧ (scan hist tok bal p b).closed = M1 ++ [e1] ∧
    (∀ x ∈ M1, x.sp.atEntry = true) ∧ e1.core = e.core ∧ e.sp.atEntry = false

theorem effUnposted_undo {hist : History} {tok : Address} {bal : World → Nat} {p a b : hist.Place}
    (h : ScanUndo hist tok bal p a b) (c : Address) :
    effUnposted hist tok bal p b c = effUnposted hist tok bal p a c := by
  obtain ⟨e, T1, M1, e1, hsA, hclA, hsB, hclB, hM1, he1, heat⟩ := h.undo
  have he1a : e1.sp.atEntry = false := by rw [← Open.core_sp e1, he1]; exact heat
  unfold effUnposted
  rw [counted_eq hsB hclB hM1 he1a, counted_eq_stack hclA, hsA]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    add_zero, pendingAmount_core he1]
  exact add_comm _ _

theorem inProgress_undo {hist : History} {tok : Address} {bal : World → Nat} {p a b : hist.Place}
    (h : ScanUndo hist tok bal p a b) : inProgress hist tok bal p b ≤ inProgress hist tok bal p a := by
  obtain ⟨e, T1, M1, e1, hsA, -, hsB, -⟩ := h.undo
  unfold inProgress
  rw [hsA, hsB, List.map_cons, List.sum_cons]
  exact Nat.le_add_left _ _

theorem stackLocks_undo {hist : History} {tok : Address} {bal : World → Nat} {p a b : hist.Place}
    (h : ScanUndo hist tok bal p a b) (hL : StackLocks hist tok bal p a)
    (hlock : Locked (hist.world b) ↔ Locked (hist.world a))
    (hof : (hist.pt b).openFrames = (hist.pt a).openFrames) : StackLocks hist tok bal p b := by
  obtain ⟨e, T1, M1, e1, hsA, hclA, hsB, hclB, hM1, he1, heat⟩ := h.undo
  have he1a : e1.sp.atEntry = false := by rw [← Open.core_sp e1, he1]; exact heat
  have hcA : counted (scan hist tok bal p a) = e :: T1 := by rw [counted_eq_stack hclA, hsA]
  refine ⟨fun hl x hx c => ?_, fun i x hi hx x' hx' c => ?_, fun hn => ?_, fun i x hi hp hx hbelow => ?_⟩
  · rw [counted_eq hsB hclB hM1 he1a] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hL.lockedPending (hlock.mp hl) x (by rw [hcA]; exact List.mem_cons_of_mem _ hx) c
    · rw [List.mem_singleton] at hx
      subst hx
      rw [pendingAmount_core he1]
      exact hL.lockedPending (hlock.mp hl) e (by rw [hcA]; exact List.mem_cons_self ..) c
  · rw [hsB] at hi hx'
    exact hL.belowLocked (i + 1) x (by rw [hsA]; exact hi) hx x' (by rw [hsA]; exact hx') c
  · rw [hof] at hn
    exact hlock.mpr (hL.noFrameLocked hn)
  · rw [hsB] at hi hbelow
    exact hL.outermostLocked (i + 1) x (by rw [hsA]; exact hi) hp hx (by rw [hsA]; exact hbelow)

/-! ## The site of an undone child is the boundary before it -/

theorem kept_of_boundary_closes {hist : History} {p a b : hist.Place} (hpa : p ≤ a) (hab : a < b)
    (hb : Boundary hist p b) (hc : (hist.pt b).closes = true) : (hist.pt b).kept = true := by
  obtain ⟨htip, hvis⟩ := exit_point_shape hist b.val (hist.pt b) (getElem?_pt hist b) hc
  rcases hb with rfl | hb | hb
  · exact absurd (lt_of_le_of_lt hpa hab) (lt_irrefl _)
  · exact hb.1
  · rcases hb with hb | ⟨v, hv, -⟩
    · rw [htip] at hb; cases hb
    · rw [hvis] at hv; cases hv

/-- **The facts at an undone child**: the boundary before `b` is the call's site, with the scan's,
the frames' and the world's facts at the two ends. -/
theorem undo_site {hist : History} {p a b : hist.Place} (hr : ManagerRooted hist p) (hpa : p ≤ a)
    (ha : Boundary hist p a) (hnext : NextBoundary hist p a b) (hc : (hist.pt b).closes = true)
    (hres : (hist.pt b).restored = true) :
    ∃ (w : Frame.Run.Visit) (f : Frame) (cr : Frame.Running) (raw : Except Fault Frame.Exit) (pc : Nat)
      (st : Frame.State),
      (hist.pt a).visit = some w ∧ w.node.head = .callRan f cr raw pc st ∧
      Frame.settlementCommits f raw = false ∧ (hist.pt a).kept = true ∧
      hist.world a = w.node.start.state.world ∧ hist.world b = st.world ∧
      (hist.pt b).openFrames = (hist.pt a).openFrames ∧
      ∀ (tok : Address) (bal : World → Nat), ScanUndo hist tok bal p a b := by
  obtain ⟨hab, hbB, hnb⟩ := hnext
  have hbk := kept_of_boundary_closes hpa hab hbB hc
  obtain ⟨a', w, f, cr, raw, pc, st, ha'b, hva, hhead, hcom, hka, hwb, hof, hbetw, -⟩ :=
    undo_scan manager 0 etherBalance p.val hist b hc hres hbk
  have hsp : spawnOf w = some ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩ := by
    unfold spawnOf; rw [hhead]
  have hba' : Boundary hist p a' := by
    refine Or.inr (Or.inl ⟨hka, ?_⟩)
    unfold Named
    split
    · trivial
    · exact Or.inr (Or.inr ⟨w, hva, Or.inr (Or.inl (by rw [hsp]; rfl))⟩)
  have heq : a = a' := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      obtain ⟨hk1, ht1, hv1⟩ := hbetw a (not_le.mp hlt) hab
      rcases ha with rfl | ha | ha
      · rw [hr.2.1] at hk1; cases hk1
      · rw [ha.1] at hk1; cases hk1
      · rcases ha with ha | ⟨v, hv, -, hvk, -⟩
        · rw [ht1] at ha; cases ha
        · rw [hv1 v hv] at hvk; cases hvk
    · by_contra hlt
      exact hnb a' (not_le.mp hlt) ha'b hba'
  subst heq
  refine ⟨w, f, cr, raw, pc, st, hva, hhead, hcom, hka,
    visit_world hist a.val (hist.pt a) w (getElem?_pt hist a) hva, hwb, hof, fun tok bal => ⟨?_⟩⟩
  obtain ⟨a'', -, -, -, -, -, -, ha''b, -, -, -, hka'', -, -, hbetw', e, T1, M1, e1, h1, h2, h3, h4,
    h5, h6, h7⟩ := undo_scan manager tok bal p.val hist b hc hres hbk
  have heq : a = a'' := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      obtain ⟨hk1, -, -⟩ := hbetw' a (not_le.mp hlt) hab
      rw [hka] at hk1; cases hk1
    · by_contra hlt
      obtain ⟨hk1, -, -⟩ := hbetw a'' (not_le.mp hlt) ha''b
      rw [hka''] at hk1; cases hk1
  subst heq
  exact ⟨e, T1, M1, e1, h1, h2, h3, h4, h5, h6, h7⟩

/-! ## The world at an undone child -/

/-- The accounts the undoing keeps: every account but the site's own, and the site's own when the
child is a call or, for a creation, when the creator is among `accts` (then it holds code). -/
theorem undo_accounts {accts : Address → Prop} (hcc : CreatorCoded accts) {hist : History} {a b : hist.Place}
    {w : Frame.Run.Visit} {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat}
    {st : Frame.State} (hva : (hist.pt a).visit = some w) (hhead : w.node.head = .callRan f cr raw pc st)
    (hcom : Frame.settlementCommits f raw = false) (hka : (hist.pt a).kept = true)
    (hwa : hist.world a = w.node.start.state.world) (hwb : hist.world b = st.world) :
    (hist.world b).transientStorage = (hist.world a).transientStorage ∧
      ∀ x, accts x → ((hist.world b).state.get x).storage = ((hist.world a).state.get x).storage ∧
        ((hist.world b).state.get x).balance = ((hist.world a).state.get x).balance := by
  obtain ⟨h1, h2⟩ := undo_world hhead hcom
  have hsp : spawnOf w = some ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩ := by
    unfold spawnOf; rw [hhead]
  rw [hwa, hwb]
  refine ⟨h1, fun x hx => h2 x ?_⟩
  by_cases hxr : x = w.node.start.context.recipient
  · rcases hk : f.message.kind with _ | _
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ?_)
      have := hcc hist a w _ hka hva hsp hk (hxr ▸ hx)
      rw [hwa] at this
      exact this
  · exact Or.inr (Or.inl hxr)

/-- **An undone child keeps every nonempty code** of the call site (H7, `restore_skip`). -/
theorem undo_code {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit}
    {pc : Nat} {st : Frame.State} (hh : n.head = .callRan f cr raw pc st)
    (hc : Frame.settlementCommits f raw = false) {x : Address}
    (hx : (n.start.state.world.state.get x).code.size ≠ 0) :
    (st.world.state.get x).code = (n.start.state.world.state.get x).code := by
  obtain ⟨-, h2, h3⟩ := restore_skip n f cr raw pc st hh hc
  by_cases hr : x = n.start.context.recipient
  · subst hr; exact (h3 hx).2.1
  · rw [h2 x hr]

/-- The manager's code persists across an undone child. -/
theorem undo_coded {hist : History} {a b : hist.Place} {w : Frame.Run.Visit} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {pc : Nat} {st : Frame.State}
    (hhead : w.node.head = .callRan f cr raw pc st) (hcom : Frame.settlementCommits f raw = false)
    (hwa : hist.world a = w.node.start.state.world) (hwb : hist.world b = st.world)
    (ha : ManagerCoded hist a) : ManagerCoded hist b := by
  refine ha.of_code ?_
  have hs := ha.size_ne
  rw [hwa] at hs ⊢
  rw [hwb]
  exact undo_code hhead hcom hs

theorem wordsEq_of_accounts {w w' : World} (ht : w'.transientStorage = w.transientStorage)
    (hs : (w'.state.get manager).storage = (w.state.get manager).storage) : WordsEq w w' := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · unfold sload; rw [hs]
  · unfold tload; rw [ht]

/-! ## The steps -/

/-- **The token step at an undone child** (row 5, a return boundary). -/
theorem stepUndoChild_token {c : Token} (hcc : CreatorCoded fun x => x = manager ∨ x ∈ c.reads)
    (hO : OwedFacts) {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hc : (hist.pt b).closes = true) (hres : (hist.pt b).restored = true) : TokenStepFrom hist c p q a b L := by
  intro hr hpa ha hnext hbq _ hs inv
  obtain ⟨w, f, cr, raw, pc, st, hva, hhead, hcom, hka, hwa, hwb, hof, hsc⟩ := undo_site hr hpa ha hnext hc hres
  have hab := le_of_lt hnext.1
  obtain ⟨ht, hacc⟩ := undo_accounts hcc hva hhead hcom hka hwa hwb
  have hw : WordsEq (hist.world a) (hist.world b) := wordsEq_of_accounts ht (hacc manager (Or.inl rfl)).1
  have hbal : c.balance (hist.world b) manager = c.balance (hist.world a) manager := by
    rw [c.balance_local (hist.world b) (hist.world a) fun x hx k => by rw [(hacc x (Or.inr hx)).1]]
  have hU := hsc c.addr fun w => c.balance w manager
  exact solvInvToken_transport hab inv hw (freshIn_seeded hr hpa hab hbq hs inv.kept)
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept (hO.1.2.2.2 hist p a hr hpa))
    (stackLocks_undo hU inv.locks (locked_words hw) hof) (le_of_eq (effUnposted_undo hU c.addr))
    (inProgress_undo hU) (le_of_eq hbal.symm) (undo_coded hhead hcom hwa hwb inv.code)

/-- **The ether step at an undone child.** -/
theorem stepUndoChild_ether (hcc : CreatorCoded fun x => x = manager) (hO : OwedFacts) {hist : History}
    {p q a b : hist.Place} {L : Finset Bytes} (hc : (hist.pt b).closes = true)
    (hres : (hist.pt b).restored = true) : EtherStepFrom hist p q a b L := by
  intro hr hpa ha hnext hbq _ hs inv
  obtain ⟨w, f, cr, raw, pc, st, hva, hhead, hcom, hka, hwa, hwb, hof, hsc⟩ := undo_site hr hpa ha hnext hc hres
  have hab := le_of_lt hnext.1
  obtain ⟨ht, hacc⟩ := undo_accounts hcc hva hhead hcom hka hwa hwb
  have hw : WordsEq (hist.world a) (hist.world b) := wordsEq_of_accounts ht (hacc manager rfl).1
  have hbal : etherBalance (hist.world b) = etherBalance (hist.world a) := by
    unfold etherBalance State.balance; rw [(hacc manager rfl).2]
  have hU := hsc 0 etherBalance
  have hvb : (hist.pt b).visit = none :=
    (exit_point_shape hist b.val (hist.pt b) (getElem?_pt hist b) hc).2
  have hfl : etherInFlight hist b + etherSlack hist b = 0 := by
    unfold etherInFlight etherSlack; rw [hvb]; rfl
  exact solvInvEther_transport hab inv hw (freshIn_seeded hr hpa hab hbq hs inv.kept)
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept (hO.1.2.2.2 hist p a hr hpa))
    (stackLocks_undo hU inv.locks (locked_words hw) hof) (le_of_eq (effUnposted_undo hU 0))
    (by rw [hfl]; exact Nat.zero_le _) (le_of_eq hbal.symm) (undo_coded hhead hcom hwa hwb inv.code)

/-- **The ghost step at an undone child.** -/
theorem stepUndoChild_ghost (hcc : CreatorCoded fun x => x = manager) (hO : OwedFacts) {hist : History}
    {p q a b : hist.Place} {L : Finset Bytes} (hc : (hist.pt b).closes = true)
    (hres : (hist.pt b).restored = true) : GhostStepFrom hist p q a b L := by
  intro hr hpa ha hnext hbq hs inv
  obtain ⟨w, f, cr, raw, pc, st, hva, hhead, hcom, hka, hwa, hwb, -, -⟩ := undo_site hr hpa ha hnext hc hres
  have hab := le_of_lt hnext.1
  obtain ⟨ht, hacc⟩ := undo_accounts hcc hva hhead hcom hka hwa hwb
  exact ghostInv_transport hab inv (wordsEq_of_accounts ht (hacc manager rfl).1)
    (freshIn_seeded hr hpa hab hbq hs inv.kept)
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept (hO.1.2.2.2 hist p a hr hpa))
    (undo_coded hhead hcom hwa hwb inv.code)

/-! ## A root's rollback -/

/-- **The facts at a rollback**: the boundary before `b` is its top-level run's first point; both
lie outside every frame and hold the same world. -/
theorem rollback_site {hist : History} {p a b : hist.Place} (hr : ManagerRooted hist p) (hpa : p ≤ a)
    (ha : Boundary hist p a) (hnext : NextBoundary hist p a b) (hc : (hist.pt b).closes = false)
    (hres : (hist.pt b).restored = true) :
    Outside hist a ∧ Outside hist b ∧ hist.world a = hist.world b := by
  obtain ⟨hab, -, hnb⟩ := hnext
  obtain ⟨i, pa, hib, hpa', ⟨hv1, hf1, ho1, hk1, hw1, hv2, ho2, hk2⟩, hbet⟩ :=
    rollback_fits hist b.val (hist.pt b) (getElem?_pt hist b) hres hc
  have hilt : i < hist.points.length := (List.getElem?_eq_some_iff.mp hpa').1
  let a' : hist.Place := ⟨i, hilt⟩
  have hpa'' : hist.pt a' = pa := pt_of_getElem? hpa' hilt
  have hba' : Boundary hist p a' := by
    refine Or.inr (Or.inl ⟨by rw [hpa'']; exact hk1, ?_⟩)
    unfold Named
    rw [hpa'', hf1]
    trivial
  have heq : a = a' := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      obtain ⟨pk, hpk, hu1, hu2, hu3⟩ := hbet a.val (not_le.mp hlt) hab
      have hpk' : hist.pt a = pk := pt_of_getElem? hpk a.isLt
      rcases ha with rfl | ha | ha
      · have := hr.2.1; rw [hpk', hu1] at this; cases this
      · rw [hpk', hu1] at ha; cases ha.1
      · rcases ha with ha | ⟨v, hv, -, hvk, hrc⟩
        · rw [hpk', hu2] at ha; cases ha
        · rw [hpk'] at hv hrc
          have := hu3 v hv
          rw [hvk, hrc] at this; cases this
    · by_contra hlt
      exact hnb a' (not_le.mp hlt) hib hba'
  subst heq
  refine ⟨⟨by rw [hpa'']; exact hk1, by rw [hpa'']; exact hv1, by rw [hpa'']; exact ho1⟩,
    ⟨hk2, hv2, ho2⟩, ?_⟩
  unfold History.world
  rw [hpa'', hw1]

/-- **The token step at a rollback.** -/
theorem stepRollback_token (hO : OwedFacts) {hist : History} {c : Token} {p q a b : hist.Place}
    {L : Finset Bytes} (hc : (hist.pt b).closes = false) (hres : (hist.pt b).restored = true) :
    TokenStepFrom hist c p q a b L := by
  intro hr hpa ha hnext hbq _ hs inv
  obtain ⟨hoa, hob, hw⟩ := rollback_site hr hpa ha hnext hc hres
  have hab := le_of_lt hnext.1
  exact solvInvToken_outside hr hpa hab hbq hs
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept (hO.1.2.2.2 hist p a hr hpa)) inv hoa hob
    (by rw [hw]; exact WordsEq.refl _) (by rw [hw]) (inv.code.of_code (by rw [hw]))

/-- **The ether step at a rollback.** -/
theorem stepRollback_ether (hO : OwedFacts) {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hc : (hist.pt b).closes = false) (hres : (hist.pt b).restored = true) : EtherStepFrom hist p q a b L := by
  intro hr hpa ha hnext hbq _ hs inv
  obtain ⟨hoa, hob, hw⟩ := rollback_site hr hpa ha hnext hc hres
  have hab := le_of_lt hnext.1
  exact solvInvEther_outside hr hpa hab hbq hs
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept (hO.1.2.2.2 hist p a hr hpa)) inv hoa hob
    (by rw [hw]; exact WordsEq.refl _) (by rw [hw]) (inv.code.of_code (by rw [hw]))

/-- **The ghost step at a rollback.** -/
theorem stepRollback_ghost (hO : OwedFacts) {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hc : (hist.pt b).closes = false) (hres : (hist.pt b).restored = true) : GhostStepFrom hist p q a b L := by
  intro hr hpa ha hnext hbq hs inv
  obtain ⟨-, -, hw⟩ := rollback_site hr hpa ha hnext hc hres
  have hab := le_of_lt hnext.1
  exact ghostInv_outside hr hpa hab hbq hs
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept (hO.1.2.2.2 hist p a hr hpa)) inv
    (by rw [hw]; exact WordsEq.refl _) (inv.code.of_code (by rw [hw]))

/-! ## The undo step, whole -/

/-- **`StepUndoTokenStatement` from the creators' code**: an undoing is an undone child's return
boundary or a rollback. -/
theorem stepUndo_token (hcc : ∀ c : Token, CreatorCoded fun x => x = manager ∨ x ∈ c.reads) :
    StepUndoTokenStatement := by
  intro _ hO hist c p q a b L _ hres
  cases hc : (hist.pt b).closes
  · exact stepRollback_token hO hc hres
  · exact stepUndoChild_token (hcc c) hO hc hres

/-- **`StepUndoEtherStatement` from the manager's code at its creations.** -/
theorem stepUndo_ether (hcc : CreatorCoded fun x => x = manager) : StepUndoEtherStatement := by
  intro _ hO hist p q a b L _ hres
  cases hc : (hist.pt b).closes
  · exact stepRollback_ether hO hc hres
  · exact stepUndoChild_ether hcc hO hc hres

/-- The ghost's undo step. -/
theorem stepUndo_ghost (hcc : CreatorCoded fun x => x = manager) (hO : OwedFacts) {hist : History}
    {p q a b : hist.Place} {L : Finset Bytes} (hres : (hist.pt b).restored = true) : GhostStepFrom hist p q a b L := by
  cases hc : (hist.pt b).closes
  · exact stepRollback_ghost hO hc hres
  · exact stepUndoChild_ghost hcc hO hc hres

end Blanc.V4.Proof
