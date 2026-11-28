import Blanc.Chain.SegmentScanSites
import Blanc.Uniswap.V4.Proof.SegmentAssemblyScan

/-! The segment's initial pending amount is the scan entry closed at its actual call site. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The two locations of a kept returning call agree: both sites have the return's path, and
every intervening place is in a deeper frame. -/
private theorem returned_sites_eq {hist : History} {a j j' : hist.Place} {w w' : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some w) (hv' : (hist.pt j').visit = some w')
    (hj : j < a) (hj' : j' < a) (hp : w.path = w'.path)
    (hin : ∀ l : hist.Place, j < l → l < a → ∃ path, (hist.pt l).path = some path ∧ w.path.length < path.length)
    (hin' : ∀ l : hist.Place, j' < l → l < a → ∃ path, (hist.pt l).path = some path ∧ w'.path.length < path.length) :
    j = j' := by
  rcases lt_trichotomy j j' with lt | eq | lt
  · obtain ⟨path, hpath, deep⟩ := hin j' lt hj'
    have hpath' := (visit_frame hist j'.val (hist.pt j') w' (getElem?_pt hist j') hv').2.1
    rw [hpath', Option.some.injEq] at hpath
    exact False.elim (Nat.lt_irrefl _ (by rwa [hp, ← hpath] at deep))
  · exact eq
  · obtain ⟨path, hpath, deep⟩ := hin' j lt hj
    have hpath' := (visit_frame hist j.val (hist.pt j) w (getElem?_pt hist j) hv).2.1
    rw [hpath', Option.some.injEq] at hpath
    exact False.elim (Nat.lt_irrefl _ (by rwa [← hp, ← hpath] at deep))

/-- The call recorded by the segment start is the call whose entry the scan closes. -/
theorem segment_return_scan {hist : History} {a j : hist.Place} {w : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some w) (hj : j < a) (hc : (hist.pt a).closes = true)
    (hk : (hist.pt a).kept = true) (path : (hist.pt a).path = some w.path)
    (inside : ∀ l : hist.Place, j < l → l < a → ∃ path, (hist.pt l).path = some path ∧ w.path.length < path.length)
    (tok : Address) (bal : World → Nat) (p : hist.Place) :
    ∃ f cr raw pc st e M, w.node.head = .callRan f cr raw pc st ∧ hist.world a = st.world ∧
      (scan hist tok bal p a).closed = M ++ [e] ∧ (∀ x ∈ M, x.sp.atEntry = true) ∧ e.sp.atEntry = false ∧
      e.site = j.val ∧ e.siteCtx = w.node.start.context ∧ spawnOf w = some e.sp ∧
      ∀ x ∈ (scan hist tok bal p a).stack, x.sp.atEntry = false := by
  obtain ⟨j', w', f, cr, raw, pc, st, hj', hv', hhead, _, _, hw, _, path', inside', _,
    _, _, M, e, _, _, _, hclosed, hM, hcore, hbefore, hsite, hctx, hspawn, hstack⟩ :=
    kept_return_scan manager tok bal p.val hist a hc hk
  have heq := returned_sites_eq hv hv' hj hj' (Option.some.inj (path.symm.trans path')) inside inside'
  subst j'
  have h := Option.some.inj (hv'.symm.trans hv)
  subst w'
  refine ⟨f, cr, raw, pc, st, e, M, hhead, hw, hclosed, hM, ?_, hsite, hctx, hspawn, hstack⟩
  rw [← Open.core_sp e, hcore, Open.core_sp]
  exact hbefore

private theorem start_context {F : Frame.Run.Node} {n c : Frame.Run.Node}
    (h : SegStartDone F (some c) n) : c.start.context = F.start.context := by
  rcases h with ⟨h, _⟩ | ⟨w, hw, hm, _⟩ | ⟨hn, hm, _⟩
  · cases h
  · have eq := Option.some.inj hw
    subst w
    exact spine_context F.run c hm
  · have eq := Option.some.inj hn
    subst n
    exact spine_context F.run c hm

private theorem done_marker {w : Frame.Run.Visit} {sp : Spawn} (hd : IsDoneCall w.node = true)
    (hsp : spawnOf w = some sp) : sp.atEntry = true := by
  unfold IsDoneCall at hd
  unfold spawnOf at hsp
  cases hhead : w.node.head <;> rw [hhead] at hd <;> try cases hd
  rw [hhead, Option.some.injEq] at hsp
  rw [← hsp]

/-- The entries counted at the start that the segment removes weigh exactly the resumed call's
amount. A call completed at entry is still on the stack, whereas a running child is just closed. -/
theorem LocatedSegment.departingPending {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m)
    (ha : (hist.pt a).kept = true) (hentry : IsCallNode v.node = false)
    (tok : Address) (bal : World → Nat) (c : Address) :
    gSum (pendingAmount c) ((scan hist tok bal p a).stack.takeWhile (·.sp.atEntry)) +
      gSum (pendingAmount c) ((scan hist tok bal p a).closed.filter fun e => !e.sp.atEntry) =
        pendingOf c v.node.start.context (startSpawnN prev) := by
  have hloc := h.startSite
  cases hloc with
  | entry eq =>
    subst a
    have hspawn : spawnOf v = none := by
      unfold IsCallNode at hentry
      unfold spawnOf
      cases hhead : v.node.head <;> first | rfl | (rw [hhead] at hentry; cases hentry)
    obtain ⟨markers, closed⟩ := scan_quiet_entries h.entryVisit hspawn manager tok bal p.val
    unfold scan
    rw [markers, closed]
    rfl
  | @done w hv hd =>
    have ctx := start_context h.start
    have hclosed := closedQuiet_of_not_closes (p := p) (tok := tok) (bal := bal) c ((point_shape hist a).visitCloses w hv)
    change _ + _ = pendingOf c v.node.start.context (spawnOf w)
    rw [hclosed, Int.add_zero]
    cases hsp : spawnOf w with
    | none =>
      obtain ⟨markers, _⟩ := scan_quiet_entries hv hsp manager tok bal p.val
      unfold scan
      rw [markers]
      rfl
    | some sp =>
      have hat := done_marker hd hsp
      obtain ⟨e, T, hstack, _, hctx, heSp, hT⟩ := scan_visit_spawn hv hsp manager tok bal p.val
      have hM : ∀ x ∈ [e], x.sp.atEntry = true := by
        intro x hx
        rw [List.mem_singleton] at hx
        subst x
        rw [heSp]; exact hat
      have hm := (split_while_open [e] T hM hT).1
      unfold scan
      rw [hstack]
      change gSum (pendingAmount c) (([e] ++ T).takeWhile (·.sp.atEntry)) = _
      rw [hm, gSum_cons]
      rw [show gSum (pendingAmount c) [] = 0 from rfl, Int.add_zero]
      unfold pendingAmount pendingOf
      rw [hctx, ctx, heSp]
      rfl
  | @returned j w hp hj hv hc path inside =>
    obtain ⟨_, _, _, _, _, e, M, _, _, closed, markers, ran, _, ctx, spawn, stack⟩ :=
      segment_return_scan hv hj hc ha path inside tok bal p
    have ht := (split_while_open [] (scan hist tok bal p a).stack (nil_all_open _) stack).1
    rw [List.nil_append] at ht
    have hM : M.filter (fun x => !x.sp.atEntry) = [] := List.filter_eq_nil_iff.mpr fun x hx => by
      rw [markers x hx]
      exact Bool.false_ne_true
    rw [closed, List.filter_append, hM, List.nil_append, List.filter_singleton, ran,
      Bool.not_false, Bool.cond_true, ht, gSum_cons]
    rw [show gSum (pendingAmount c) [] = 0 from rfl, Int.add_zero, Int.zero_add]
    change _ = pendingOf c v.node.start.context (spawnOf w)
    rw [spawn]
    have aligned := start_context h.start
    unfold pendingOf pendingAmount
    rw [ctx, aligned]

/-- The segment removes its resumed pending amount and adds its terminal call's pending amount. -/
theorem LocatedSegment.unposted {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m)
    (hab : a < b) (ha : (hist.pt a).kept = true) (hentry : IsCallNode v.node = false)
    (tok : Address) (bal : World → Nat) (c : Address) :
    effUnposted hist tok bal p b c + pendingOf c v.node.start.context (startSpawnN prev) =
      effUnposted hist tok bal p a c + pendingOf c v.node.start.context (nodeSpawn m) := by
  obtain ⟨w, hv, _, hctx, hsp⟩ := h.endVisit hab
  have hdeparture := h.departingPending ha hentry tok bal c
  have hsum := scan_interval_weight hab manager tok bal p.val (pendingAmount c)
    (fun e e' he => pendingAmount_core he c) (by
      intro j hj hjb
      rcases eq_or_lt_of_le hjb with rfl | hjb
      · exact visit_not_restored hv
      · obtain ⟨v', hv', _, _⟩ := h.quietInside hj hjb
        exact visit_not_restored hv')
    (fun j haj hjb => by
      obtain ⟨v', hv', _, hspawn⟩ := h.quietInside haj hjb
      exact ⟨v', hv', hspawn⟩)
    (pendingOf c v.node.start.context (nodeSpawn m)) (by
      intro s T
      unfold pushedOpen?
      rw [hv]
      dsimp only
      rw [hsp]
      cases nodeSpawn m with
      | none => rfl
      | some sp =>
        dsimp only [Option.map_some, Option.getD_some]
        unfold openedAt pendingOf pendingAmount
        dsimp only
        rw [hctx])
  rw [effUnposted_eq_gSum, effUnposted_eq_gSum]
  change _ + _ = pendingOf c v.node.start.context (startSpawnN prev) at hdeparture
  dsimp only at hsum
  rw [← hdeparture]
  exact hsum

private theorem decoded_success {s : Spawn} {x : Nat} (hd : decodedWord? s.result = some x) :
    ∃ out gas meters w sub trail, s.result = .ok (.success out gas meters w sub trail) := by
  unfold decodedWord? at hd
  split at hd
  · exact ⟨_, _, _, _, _, _, by assumption⟩
  · cases hd

private theorem ran_success_resume {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {pc : Nat} {st : Frame.State} {out gas meters w sub trail}
    (hh : n.head = .callRan f cr raw pc st)
    (hr : (raw >>= settle f) = .ok (.success out gas meters w sub trail)) : st.world = w := by
  rcases n with ⟨start, exit, run⟩
  cases run with
  | callRan _ _ _ resume _ =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callRan.injEq] at hh
    obtain ⟨rfl, rfl, rfl, _, rfl⟩ := hh
    rw [hr] at resume
    obtain ⟨res, eq, hw⟩ := resumeCaller_ok_world resume
    rw [Except.ok.injEq] at eq
    subst res
    exact hw
  | halt | next | callDone | callDoneEnd | callRanEnd => cases hh

private theorem scanned_reply {hist : History} {p q j : hist.Place} {c : Token} {e : Open} {s : Spawn}
    {ctx : CallContext} (honest : Token.HonestOn manager c hist p q) (hp : p < j) (hq : j ≤ q)
    (hmem : e ∈ (scan hist c.addr (fun w => c.balance w manager) p j).closed)
    (hsite : p.val ≤ e.site) (hctx : e.siteCtx = ctx) (hsp : e.sp = s)
    (query : IsBalanceQuery manager c.addr ctx s) {x : Nat} (hd : decodedWord? s.result = some x) :
    x = c.balance s.child.enteredWorld manager := by
  unfold scan at hmem
  rw [scanAt_succ _ _ _ _ _ _ _ (getElem?_pt hist j)] at hmem
  have h := (honest j hp hq).2 e hmem hsite
  rw [hctx, hsp] at h
  exact h query x hd

/-- The decoded static reply read by the segment equals the manager's token balance at its start.
The premise is applied at the actual marker closure or at the actual returning child's entry. -/
theorem LocatedSegment.tokenReply {hist : History} {p q a b entry : hist.Place} {v : Frame.Run.Visit}
    {c : Token} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (h : LocatedSegment hist p a b entry v prev n m) (hpa : p ≤ a) (hab : a < b) (hbq : b ≤ q)
    (hka : (hist.pt a).kept = true) (honest : Token.HonestOn manager c hist p q) :
    ∀ s x, startSpawnN prev = some s → IsStaticBalanceQuery v.node.start.context c.addr s →
      decodedWord? s.result = some x → x = c.balance (hist.world a) manager := by
  intro s x hsp query hword
  have hs := h.startSite
  cases hs with
  | entry _ => cases hsp
  | @done w hv hd =>
    change spawnOf w = some s at hsp
    have mark := done_marker hd hsp
    let j : hist.Place := ⟨a.val + 1, Nat.lt_of_le_of_lt hab b.isLt⟩
    have haj : a < j := Nat.lt_succ_self _
    have hjb : j ≤ b := hab
    obtain ⟨w', hv'⟩ : ∃ w', (hist.pt j).visit = some w' := by
      rcases eq_or_lt_of_le hjb with eq | lt
      · rw [eq]
        obtain ⟨w', hv', _, _, _⟩ := h.endVisit hab
        exact ⟨w', hv'⟩
      · obtain ⟨w', hv', _, _⟩ := h.quietInside haj lt
        exact ⟨w', hv'⟩
    obtain ⟨e, hmem, hsite, hctx, heSp⟩ := scan_marker_closed_next rfl hv hsp mark hv'
      manager c.addr (fun w => c.balance w manager) p.val
    have hsite' : p.val ≤ e.site := hsite.symm ▸ hpa
    have hanswer := scanned_reply honest (lt_of_le_of_lt hpa haj) (le_trans hjb hbq)
      hmem hsite' (hctx.trans (start_context h.start)) heSp query.1 hword
    obtain ⟨pend, pc, hstep⟩ := (spawnOf_valid hsp).1
    have hkind := query.1.2.1
    have hbel : s.child.enteredWorld.state = (hist.world a).state := by
      have hw : hist.world a = w.node.start.state.world := visit_world hist a.val (hist.pt a) w (getElem?_pt hist a) hv
      unfold Frame.enteredWorld
      rw [hkind, hw]
      exact (checkpoint_call_world hstep hkind).1
    exact hanswer.trans (congrFun (c.balance_local _ _ (fun z _ k => by rw [hbel])) manager)
  | @returned j w hp hj hv hc path inside =>
    change spawnOf w = some s at hsp
    obtain ⟨f, cr, raw, pc, st, e, M, hhead, hw, hclosed, _, _, hsite, hctx, hspE, _⟩ :=
      segment_return_scan hv hj hc hka path inside c.addr (fun w => c.balance w manager) p
    have heSp := Option.some.inj (hspE.symm.trans hsp)
    have hmem : e ∈ (scan hist c.addr (fun w => c.balance w manager) p a).closed := by
      rw [hclosed]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have hsite' : p.val ≤ e.site := hsite.symm ▸ hp
    have hanswer := scanned_reply honest (lt_of_le_of_lt hp hj) (le_trans (le_of_lt hab) hbq)
      hmem hsite' (hctx.trans (start_context h.start)) heSp query.1 hword
    obtain ⟨out, gas, meters, w', sub, trail, hres⟩ := decoded_success hword
    have hres' : (raw >>= settle f) = .ok (.success out gas meters w' sub trail) := by
      unfold spawnOf at hsp
      rw [hhead, Option.some.injEq] at hsp
      rw [← hsp] at hres
      exact hres
    have hw' := hw.trans (ran_success_resume hhead hres')
    have hkeep := Owed.static_balance_kept hist c j w s hv hsp query.2 out gas meters w' sub trail hres
    rw [hw']
    exact hanswer.trans (congrFun (c.balance_local _ _ (fun z hz k => (hkeep z hz k).symm)) manager)

end Blanc.V4.Proof
