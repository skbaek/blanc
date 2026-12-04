import Blanc.Lift.UniswapV4.PoolManager.UnlockFlag
import Blanc.Uniswap.V4.Proof.OuterReturnLockCalls
import Blanc.Uniswap.V4.Proof.OwedSizes
import Blanc.Uniswap.V4.Proof.SegmentPriorHashes
import Blanc.Uniswap.V4.Proof.SolvencySegmentCore

/-!
# History discharge of `Unlocked`-preservation across prior calls (`CallsKeepUnlocked`)

Any kept visit entered `Unlocked` inside a rooted history window `[p, q]` (with `HashesApart hist p q L`)
preserves `Unlocked` across both immediate-exit calls (`callDone`/`callDoneEnd`, via
`enterWith_keeps_account` / `parentNext_done_keeps`) and running child calls (`callRan`, via strong
recursion on `Frame.Run.Node.lt` and `UnlockFlag.managerFrame_finishUnlocked` on manager frames).

For a located manager segment `LocatedSegment hist p a b entry v prev n m` (`b ≤ q`), every call
strictly before `n` on `v.node.run`'s spine (or `n` itself when `prev = some n` with `IsDoneCall n`)
finished its child execution at or before `a < b ≤ q`, discharging `PriorCallsKeepUnlocked v.node prev n`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

private theorem unlocked_of_transient_eq {w w' : World}
    (h : w'.transientStorage = w.transientStorage) (hunl : Unlocked w) : Unlocked w' := by
  unfold Unlocked tload at ⊢ hunl
  rw [h]
  exact hunl

private theorem halt_head_exit {n : Frame.Run.Node} {raw : Except Fault Frame.Exit}
    (h : n.head = .halt raw) : n.exit = raw := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt => exact Frame.Run.Head.halt.inj h
  | next | callDone | callRan | callDoneEnd | callRanEnd => cases h

private theorem finishing_exit_unlocked {hist : History} (hcov : UnderManagerForks hist) {p site : hist.Place}
    {v : Frame.Run.Visit} (rooted : ManagerRooted hist p) (hp : p ≤ site)
    (hv : (hist.pt site).visit = some v) (hfin : IsFinishNode v.node = true)
    (hunl : Unlocked (nodeWorldN v.node)) {e : Frame.Exit} (he : v.node.exit = .ok e) :
    Unlocked e.state.world := by
  have code := rooted_visit_code_size hcov rooted hp hv
  have safe : v.node.start.context.recipient = manager →
      v.node.start.getOp ≠ some (.halt .selfdestruct) :=
    fun eq => ((Owed.manager_code_at_or_after_root hist hcov p site rooted hp).2 v hv
      (beq_iff_eq.mpr eq)).2.1
  unfold IsFinishNode at hfin
  split at hfin
  · rename_i out s head
    have eq := Except.ok.inj (he.symm.trans (halt_head_exit head))
    rw [eq]
    have ht := (finished_node_keeps_account (protected_of_code code) safe head).tload_eq unlockedSlot
    unfold Unlocked at hunl ⊢
    dsimp only [Frame.Exit.state]
    rw [ht]
    exact hunl
  · cases hfin

private theorem unlocked_spine_of_edges {F : Frame.Run.Node}
    (hunl : Unlocked F.start.state.world)
    (edge : ∀ w ∈ Frame.Run.spine F.run,
      Unlocked (nodeWorldN w) → ∀ n, w.parentNext = some n → Unlocked (nodeWorldN n)) :
    ∀ m ∈ Frame.Run.spine F.run, Unlocked (nodeWorldN m) := by
  intro m hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  clear hm
  induction i generalizing m with
  | zero =>
    rcases F with ⟨r, raw, run⟩
    rw [spine_zero run, Option.some.injEq] at hi
    rw [← hi]
    exact hunl
  | succ i ih =>
    have hb : i < (Frame.Run.spine F.run).length :=
      Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp hi).1
    let w := (Frame.Run.spine F.run)[i]
    have hw : (Frame.Run.spine F.run)[i]? = some w := List.getElem?_eq_getElem hb
    exact edge w (List.mem_of_getElem? hw) (ih w hw) m (spine_next F.run i w m hw hi)

private theorem node_of_start_eq {x y : Frame.Run.Node} (h : x.start = y.start) : x = y := by
  rcases x with ⟨r, raw, run⟩
  rcases y with ⟨s, out, other⟩
  change r = s at h
  subst s
  have he : raw = out := Frame.Run.exit_unique run other
  subst out
  exact congrArg (fun t => Frame.Run.Node.mk r raw t) (Subsingleton.elim run other)

private theorem sub_lt_of_mem_spine {F w child : Frame.Run.Node}
    (hw : w ∈ Frame.Run.spine F.run) (hsub : Frame.Run.Node.Sub child w) :
    Frame.Run.Node.lt child F := by
  by_cases hEq : w = F
  · exact .single (hEq ▸ hsub)
  · have stays := (Frame.Run.Node.prefix_iff_mem_spine F w).mpr hw
    exact Relation.TransGen.trans (.single hsub) (stays.lt hEq)

private theorem kept_call_child_at {hist : History} {site : hist.Place} {v : Frame.Run.Visit}
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (hv : (hist.pt site).visit = some v) (hkept : (hist.pt site).kept = true)
    (head : v.node.head = .callRan f cr raw pc s) (commits : Frame.settlementCommits f raw = true) :
    ∃ (entry : hist.Place) (child : Frame.Run.Visit), entry.val = site.val + 1 ∧
      (hist.pt entry).visit = some child ∧ child.frameStart = true ∧
      (hist.pt entry).kept = true ∧ child.node.start = cr ∧ child.node.exit = raw ∧
      Frame.Run.Node.Sub child.node v.node := by
  obtain ⟨entry, child, hpos, hentry, _, _, start, observed⟩ :=
    history_child_entry_at hv head hkept
  have hchild : ∃ run : Frame.Run cr (.exit raw), Frame.Run.Node.Sub ⟨cr, raw, run⟩ v.node := by
    rcases v with ⟨⟨r, out, run⟩, p, k, fs, enc⟩
    cases run with
    | callRan _ _ childRun _ _ =>
      simp only [Frame.Run.Node.head, Frame.Run.Head.callRan.injEq] at head
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := head
      exact ⟨childRun, List.mem_cons_self⟩
    | halt | next | callDone | callDoneEnd | callRanEnd => cases head
  obtain ⟨run, sub⟩ := hchild
  have childNode : child.node = ⟨cr, raw, run⟩ := node_of_start_eq start
  rcases observed commits with tip | ⟨actual, ha, hfs, hk, hroot⟩
  · rw [visit_not_tip hentry] at tip
    cases tip
  · have heq := Option.some.inj (ha.symm.trans hentry)
    subst actual
    refine ⟨entry, child, hpos, hentry, hfs, ?_, start, ?_, ?_⟩
    · rw [(point_shape hist entry).visitKept child hentry, hk, hroot]
      rfl
    · rw [childNode]
    · rw [childNode]
      exact sub

private theorem spinePos_lt_evLen :
    ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out) (j d : Nat),
      (spinePos (he ▸ t))[j]? = some d → d < evLen (he ▸ t) := by
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt _ | callDoneEnd _ _ _ =>
    intro out he j d hd
    cases he
    cases j with
    | zero =>
      simp only [spinePos, List.getElem?_cons_zero, Option.some.injEq] at hd
      subst hd
      rw [evLen]
      omega
    | succ j =>
      simp only [spinePos, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hd
  | callRanEnd _ _ child _ =>
    intro out he j d hd
    cases he
    cases j with
    | zero =>
      simp only [spinePos, List.getElem?_cons_zero, Option.some.injEq] at hd
      subst hd
      rw [evLen]
      omega
    | succ j =>
      simp only [spinePos, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hd
  | next _ rest ih | callDone _ _ _ rest ih =>
    intro out he j d hd
    subst he
    cases j with
    | zero =>
      simp only [spinePos, List.getElem?_cons_zero, Option.some.injEq] at hd
      subst hd
      rw [evLen]
      omega
    | succ j =>
      rw [spinePos, List.getElem?_cons_succ, List.getElem?_map] at hd
      obtain ⟨d0, hd0, rfl⟩ := Option.map_eq_some_iff.mp hd
      have hlt : d0 < evLen rest := ih out rfl j d0 hd0
      rw [evLen]
      omega
  | callRan _ _ child _ rest _ ihr =>
    intro out he j d hd
    subst he
    cases j with
    | zero =>
      simp only [spinePos, List.getElem?_cons_zero, Option.some.injEq] at hd
      subst hd
      rw [evLen]
      omega
    | succ j =>
      rw [spinePos, List.getElem?_cons_succ, List.getElem?_map] at hd
      obtain ⟨d0, hd0, rfl⟩ := Option.map_eq_some_iff.mp hd
      have hlt : d0 < evLen rest := ihr out rfl j d0 hd0
      rw [evLen]
      omega

private theorem spinePos_callRan_bounds :
    ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out) (j d : Nat)
      {rw_ : Frame.Running} {raw_ : Except Fault Frame.Exit}
      {f_ : Frame} {pend_ : Pending} {pc_ : Nat} {cr_ : Frame.Running} {rawC_ : Except Fault Frame.Exit}
      {st_ : Frame.State}
      (hs_ : step rw_ = .ok (.spawn f_ pend_ pc_)) (he_ : enter f_ = .run cr_)
      (child_ : Frame.Run cr_ (.exit rawC_))
      (hres_ : resumeCaller rw_.context.block.rules f_ pend_ (rawC_ >>= settle f_) = .ok st_)
      (rest_ : Frame.Run ⟨pc_, rw_.context, st_⟩ (.exit raw_)),
      (Frame.Run.spine (he ▸ t))[j]? = some ⟨rw_, raw_, .callRan hs_ he_ child_ hres_ rest_⟩ →
      (spinePos (he ▸ t))[j]? = some d →
      (spinePos (he ▸ t))[j + 1]? = some (d + evLen child_ + 2) ∧
        d + evLen child_ + 2 ≤ evLen (he ▸ t) := by
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt _ | callDoneEnd _ _ _ | callRanEnd _ _ _ _ =>
    intro out he j d rw_ raw_ f_ pend_ pc_ cr_ rawC_ st_ hs_ he_ child_ hres_ rest_ hsp hd
    cases he
    cases j with
    | zero =>
      rw [Frame.Run.spine.eq_def] at hsp
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp
      cases hsp
    | succ j =>
      rw [Frame.Run.spine.eq_def] at hsp
      simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hsp
  | next _ rest ih | callDone _ _ _ rest ih =>
    intro out he j d rw_ raw_ f_ pend_ pc_ cr_ rawC_ st_ hs_ he_ child_ hres_ rest_ hsp hd
    subst he
    cases j with
    | zero =>
      simp only [Frame.Run.spine, List.getElem?_cons_zero, Option.some.injEq] at hsp
      cases hsp
    | succ j =>
      rw [Frame.Run.spine, List.getElem?_cons_succ] at hsp
      rw [spinePos, List.getElem?_cons_succ, List.getElem?_map] at hd
      obtain ⟨d0, hd0, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨hnext, (hle : d0 + evLen child_ + 2 ≤ evLen rest)⟩ :=
        ih out rfl j d0 hs_ he_ child_ hres_ rest_ hsp hd0
      rw [spinePos, List.getElem?_cons_succ, List.getElem?_map, hnext, Option.map_some, evLen]
      refine ⟨congrArg some (by omega), by omega⟩
  | callRan hs1 he1 child1 hres1 rest1 _ ihr =>
    intro out he j d rw_ raw_ f_ pend_ pc_ cr_ rawC_ st_ hs_ he_ child_ hres_ rest_ hsp hd
    subst he
    cases j with
    | zero =>
      simp only [Frame.Run.spine, List.getElem?_cons_zero, Option.some.injEq] at hsp
      cases hsp
      rw [spinePos, List.getElem?_cons_zero, Option.some.injEq] at hd
      subst hd
      rw [spinePos, List.getElem?_cons_succ, List.getElem?_map, spinePos_zero rest1,
        Option.map_some, evLen]
      refine ⟨congrArg some (by omega), by omega⟩
    | succ j =>
      rw [Frame.Run.spine, List.getElem?_cons_succ] at hsp
      rw [spinePos, List.getElem?_cons_succ, List.getElem?_map] at hd
      obtain ⟨d0, hd0, rfl⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨hnext, (hle : d0 + evLen child_ + 2 ≤ evLen rest1)⟩ :=
        ihr out rfl j d0 hs_ he_ child_ hres_ rest_ hsp hd0
      rw [spinePos, List.getElem?_cons_succ, List.getElem?_map, hnext, Option.map_some, evLen]
      refine ⟨congrArg some (by omega), by omega⟩

private theorem callDone_settled_unlocked {w : Frame.Run.Node}
    {r : Frame.Running} {raw : Except Fault Frame.Exit} {run : Frame.Run r (.exit raw)}
    {f : Frame} {p : Pending} {pc : Nat} {res : Except Fault Frame.Result}
    (hwEq : w = ⟨r, raw, run⟩)
    (hs : step r = .ok (.spawn f p pc)) (he : enter f = .done res)
    (code : (w.start.state.world.state.get manager).code.size ≠ 0)
    {out : Bytes} {gas : Nat} {sg : StateGasMeter} {w' : World} {sub : Substate} {trail : Trail}
    (hres : res = .ok (.success out gas sg w' sub trail))
    (hunl : Unlocked (nodeWorldN w)) : Unlocked w' := by
  subst hwEq
  subst res
  have hrec : f.message.kind = .call ∨ f.message.context.recipient ≠ manager :=
    create_recipient_ne hs code
  obtain ⟨ht, accounts⟩ := spawn_checkpoint_accounts hs
  have hp : f.checkpoint.world.state.Protected manager := by
    refine protected_of_code ?_
    rw [(accounts manager).2.1]
    exact code
  have heWith : enterWith f f.startState = .done (.ok (.success out gas sg w' sub trail)) := he
  have hent := (enterWith_keeps_account manager f f.startState hp hrec).2 out gas sg w' sub trail heWith
  unfold Unlocked at hunl ⊢
  rw [hent.tload_eq unlockedSlot]
  unfold tload at hunl ⊢
  rw [ht]
  exact hunl

private theorem callRan_uncommitted_unlocked {w nx : Frame.Run.Node}
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (head : w.head = .callRan f cr raw pc s)
    (hpn : w.parentNext = some nx)
    (hnc : Frame.settlementCommits f raw = false)
    (hunl : Unlocked (nodeWorldN w)) : Unlocked (nodeWorldN nx) := by
  rcases parentNext_head hpn with ⟨_, _, head', _⟩ | ⟨_, _, _, _, head', _⟩ |
      ⟨f', cr', raw', pc', s', head', hs⟩
  · rw [head] at head'; cases head'
  · rw [head] at head'; cases head'
  · rw [head] at head'
    cases head'
    have undo := (undo_world_all w f cr raw pc s head hnc).1
    rw [← hs] at undo
    exact unlocked_of_transient_eq undo hunl

private theorem kept_frame_unlock_induction {hist : History} (hcov : UnderManagerForks hist) {p q : hist.Place} {L : Finset Bytes}
    (rooted : ManagerRooted hist p) (hap : HashesApart hist p q L) :
    ∀ (F : Frame.Run.Node) (entry : hist.Place) (v : Frame.Run.Visit),
      p ≤ entry → (hist.pt entry).visit = some v → v.frameStart = true →
      (hist.pt entry).kept = true → v.node = F →
      (∀ (j : Nat) (w : Frame.Run.Node),
        (Frame.Run.spine F.run)[j]? = some w → IsCallNode w = true →
        (IsRanCall w = true → ∀ dNext, (spinePos F.run)[j + 1]? = some dNext →
          entry.val + dNext ≤ q.val + 2) →
        (∀ sp out gas sg w' sub trail,
          nodeSpawn w = some sp →
          sp.result = .ok (.success out gas sg w' sub trail) →
          Unlocked (nodeWorldN w) → Unlocked w') ∧
        (∀ nx, w.parentNext = some nx → Unlocked (nodeWorldN w) → Unlocked (nodeWorldN nx))) ∧
      (entry.val + evLen v.node.run ≤ q.val + 1 →
        Unlocked F.start.state.world → ∀ e, F.exit = .ok e → Unlocked e.state.world) := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
  intro entry v hp hv hstart hkept eqNode
  subst eqNode
  have hcalls :
      ∀ (j : Nat) (w : Frame.Run.Node),
        (Frame.Run.spine v.node.run)[j]? = some w → IsCallNode w = true →
        (IsRanCall w = true → ∀ dNext, (spinePos v.node.run)[j + 1]? = some dNext →
          entry.val + dNext ≤ q.val + 2) →
        (∀ sp out gas sg w' sub trail,
          nodeSpawn w = some sp →
          sp.result = .ok (.success out gas sg w' sub trail) →
          Unlocked (nodeWorldN w) → Unlocked w') ∧
        (∀ nx, w.parentNext = some nx → Unlocked (nodeWorldN w) → Unlocked (nodeWorldN nx)) := by
    intro j w hj hcall hchildBound
    have hw : w ∈ Frame.Run.spine v.node.run := List.mem_of_getElem? hj
    obtain ⟨hlen, placed, _⟩ :=
      spine_bridge hist entry.val (hist.pt entry) v (getElem?_pt hist entry) hv hstart
    have jPos : j < (spinePos v.node.run).length := by
      rw [hlen]
      exact (List.getElem?_eq_some_iff.mp hj).1
    let dj := (spinePos v.node.run)[j]
    have hdj : (spinePos v.node.run)[j]? = some dj := List.getElem?_eq_getElem jPos
    obtain ⟨pt, hpt, hv_w, _, _, _, hkept_w, _⟩ := placed j w dj hj hdj
    have hsiteLt : entry.val + dj < hist.points.length := (List.getElem?_eq_some_iff.mp hpt).1
    let site : hist.Place := ⟨entry.val + dj, hsiteLt⟩
    have hsitePt : hist.pt site = pt := pt_of_getElem? hpt hsiteLt
    have hvs : (hist.pt site).visit = some (spineVisit w v.path v.kept true v.enclosing j) :=
      hsitePt ▸ hv_w
    have hk_w : (hist.pt site).kept = true := (hsitePt ▸ hkept_w).trans hkept
    have hpsite : p ≤ site := le_trans hp (Nat.le_add_right _ _)
    have code_w := rooted_visit_code_size hcov rooted hpsite hvs
    rcases w with ⟨rw, raww, runw⟩
    cases runw with
    | halt | next =>
      simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_none,
        Bool.false_eq_true] at hcall
    | callDone hs_w he_w hres_w rest_w =>
      let wn : Frame.Run.Node := ⟨rw, raww, .callDone hs_w he_w hres_w rest_w⟩
      constructor
      · intro sp out gas sg w' sub trail hsp hsucc hunl
        unfold nodeSpawn spawnOf bare at hsp
        dsimp only [Frame.Run.Node.head] at hsp
        cases hsp
        exact callDone_settled_unlocked rfl hs_w he_w code_w hsucc hunl
      · intro nx hpn hunl
        have hkeep := parentNext_done_keeps (show IsDoneCall wn = true from rfl) hpn
          (protected_of_code code_w)
        change tload manager nx.start.state.world unlockedSlot ≠ 0
        unfold tload
        rw [hkeep.transient]
        exact hunl
    | callDoneEnd hs_w he_w hres_w =>
      constructor
      · intro sp out gas sg w' sub trail hsp hsucc hunl
        unfold nodeSpawn spawnOf bare at hsp
        dsimp only [Frame.Run.Node.head] at hsp
        cases hsp
        exact callDone_settled_unlocked rfl hs_w he_w code_w hsucc hunl
      · intro nx hpn
        simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
    | callRan hs_w he_w child_w hres_w rest_w =>
      rename_i f_w _ pc_w cr_w rawC_w st_w _
      let wn : Frame.Run.Node := ⟨rw, raww, .callRan hs_w he_w child_w hres_w rest_w⟩
      have head : (spineVisit wn v.path v.kept true v.enclosing j).node.head =
          .callRan f_w cr_w rawC_w pc_w st_w := rfl
      have childSettled :
          ∀ out gas sg w' sub trail exC,
            rawC_w = .ok exC →
            settle f_w exC = .ok (.success out gas sg w' sub trail) →
            Unlocked (nodeWorldN wn) → Unlocked w' := by
        intro out gas sg w' sub trail exC hrawC hsettle hunl
        have commits : Frame.settlementCommits f_w rawC_w = true :=
          Frame.settlementCommits_iff.mpr ⟨out, gas, sg, w', sub, trail, hrawC ▸ hsettle⟩
        obtain ⟨entryC, childV, hposC, hvC, hfsC, hkC, hstartC, hexitC, hsubC⟩ :=
          kept_call_child_at hvs hk_w head commits
        have hnodeLt : Frame.Run.Node.lt childV.node v.node := sub_lt_of_mem_spine hw hsubC
        have hboundC : entryC.val + evLen childV.node.run ≤ q.val + 1 := by
          have hchildRun : childV.node = ⟨cr_w, rawC_w, child_w⟩ := node_of_start_eq hstartC
          have hevEq : evLen childV.node.run = evLen child_w :=
            congrArg (fun nd : Frame.Run.Node => evLen nd.run) hchildRun
          obtain ⟨hnext, _⟩ :=
            spinePos_callRan_bounds v.node.run _ rfl j dj hs_w he_w child_w hres_w rest_w hj hdj
          have hcb := hchildBound rfl _ hnext
          rw [hposC, hevEq]
          change (entry.val + dj) + 1 + evLen child_w ≤ q.val + 1
          omega
        have hchildUnl : Unlocked childV.node.start.state.world := by
          have words := (callRan_entry_words head code_w).2.1 unlockedSlot
          rw [← hstartC] at words
          unfold Unlocked at hunl ⊢
          rw [words]
          exact hunl
        have childEx : Unlocked exC.state.world :=
          (ih childV.node hnodeLt entryC childV (le_trans hpsite (by show site.val ≤ entryC.val; omega))
            hvC hfsC hkC rfl).2 hboundC hchildUnl exC (hexitC.trans hrawC)
        obtain ⟨ret, hltRet, _, _, _, _, _, hretWorld, _⟩ :=
          history_ran_return_paths hvs head hk_w
        have hstored := Owed.manager_stored_code_statement hist hcov p ret rooted (le_trans hpsite hltRet.le)
        have hretWorldSt : (hist.pt ret).world = st_w.world :=
          hretWorld ⟨⟨pc_w, rw.context, st_w⟩, raww, rest_w⟩ rfl
        have hretCode : (st_w.world.state.get manager).code.size ≠ 0 := by
          rw [← hretWorldSt]
          exact hstored.size_ne
        obtain ⟨res, hresEq, hstWorld⟩ := resumeCaller_ok_world hres_w
        rw [hrawC] at hresEq
        change settle f_w exC = .ok res at hresEq
        rw [hsettle] at hresEq
        cases hresEq
        have hw'eq : st_w.world = w' := hstWorld
        have htr := (settled_storage hsettle (hw'eq ▸ hretCode)).2
        exact unlocked_of_transient_eq htr childEx
      constructor
      · intro sp out gas sg w' sub trail hsp hsucc hunl
        unfold nodeSpawn spawnOf bare at hsp
        dsimp only [Frame.Run.Node.head] at hsp
        cases hsp
        dsimp only at hsucc
        obtain ⟨exC, hrawC, hsettle⟩ := Except.bind_eq_ok hsucc
        exact childSettled out gas sg w' sub trail exC hrawC hsettle hunl
      · intro nx hpn hunl
        by_cases commits : Frame.settlementCommits f_w rawC_w = true
        · obtain ⟨out, gas, sg, w', sub, trail, hsucc⟩ := Frame.settlementCommits_iff.mp commits
          obtain ⟨exC, hrawC, hsettle⟩ := Except.bind_eq_ok hsucc
          have hunlW' := childSettled out gas sg w' sub trail exC hrawC hsettle hunl
          simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
          subst nx
          obtain ⟨res, hresEq, hstWorld⟩ := resumeCaller_ok_world hres_w
          rw [hrawC] at hresEq
          change settle f_w exC = .ok res at hresEq
          rw [hsettle] at hresEq
          cases hresEq
          change Unlocked st_w.world
          rw [hstWorld]
          exact hunlW'
        · have hnc : Frame.settlementCommits f_w rawC_w = false :=
            Bool.eq_false_iff.mpr commits
          exact callRan_uncommitted_unlocked head hpn hnc hunl
    | callRanEnd _ _ _ _ =>
      have he := kept_not_endsOnCall hist site hvs hk_w
      simp only [EndsOnCall, spineVisit, Frame.Run.Node.head, Bool.true_eq_false] at he
  refine ⟨hcalls, fun hbound hunl e he => ?_⟩
  have hcallsFull :
      ∀ w ∈ Frame.Run.spine v.node.run, IsCallNode w = true →
        (∀ sp out gas sg w' sub trail,
          nodeSpawn w = some sp →
          sp.result = .ok (.success out gas sg w' sub trail) →
          Unlocked (nodeWorldN w) → Unlocked w') ∧
        (∀ nx, w.parentNext = some nx → Unlocked (nodeWorldN w) → Unlocked (nodeWorldN nx)) := by
    intro w hw hcall
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
    refine hcalls j w hj hcall (fun _ dNext hdNext => ?_)
    have hlt : dNext < evLen v.node.run := spinePos_lt_evLen v.node.run _ rfl (j + 1) dNext hdNext
    omega
  have rawV := history_kept_visit_finishes hv hkept
  obtain ⟨last, hlast, hfin⟩ := spine_last_finish v.node.run rawV
  have lastMem := List.mem_of_getLast? hlast
  obtain ⟨siteL, currentL, hsiteL, hvL, hwL, _⟩ := kept_spine_visit hv hstart hkept lastMem
  have hlastUnl : Unlocked (nodeWorldN last) := by
    by_cases own : v.node.start.context.recipient = manager
    · have frame := Owed.manager_frames Owed.manager_code_statement hist hcov p entry v rooted hp hv hstart
        (beq_iff_eq.mpr own)
      have sized := (Owed.frame_sized hist hcov p entry v rooted hp hv hstart (beq_iff_eq.mpr own)).1
      have apart : PreApart ((Frame.Run.spine v.node.run).filterMap
          (fun w => hashedAt? (bare w)) ++ constantPres) := by
        refine preApart_sub (preApart_span hap (le_refl q)) (fun x hx => ?_)
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨w, hw, hxw⟩ := List.mem_filterMap.mp hx
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw
          obtain ⟨hlen, placed, _⟩ :=
            spine_bridge hist entry.val (hist.pt entry) v (getElem?_pt hist entry) hv hstart
          have jPos : j < (spinePos v.node.run).length := by
            rw [hlen]; exact (List.getElem?_eq_some_iff.mp hj).1
          let dj := (spinePos v.node.run)[j]
          have hdj : (spinePos v.node.run)[j]? = some dj := List.getElem?_eq_getElem jPos
          obtain ⟨pt, hpt, hv_w, _, _, _, _, _⟩ := placed j w dj hj hdj
          have hsiteLt : entry.val + dj < hist.points.length := (List.getElem?_eq_some_iff.mp hpt).1
          let site : hist.Place := ⟨entry.val + dj, hsiteLt⟩
          have hsitePt : hist.pt site = pt := pt_of_getElem? hpt hsiteLt
          have hpSite : p ≤ site := le_trans hp (Nat.le_add_right _ _)
          have hsiteQ : site ≤ q := by
            have hdlt : dj < evLen v.node.run := spinePos_lt_evLen v.node.run _ rfl j dj hdj
            show entry.val + dj ≤ q.val
            omega
          have hruns : RunsAs manager (spineVisit w v.path v.kept true v.enclosing j).node.start.context = true := by
            show (w.start.context.recipient == manager) = true
            rw [spine_context v.node.run w hw]
            exact beq_iff_eq.mpr own
          refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨(hist.pt site, site.val), ?_, ?_⟩)
          · exact List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr (getElem?_pt hist site),
              by simp only [decide_eq_true_eq]; exact ⟨hpSite, hsiteQ⟩⟩
          · dsimp only
            rw [hsitePt, hv_w]
            simp only [hruns, ite_true]
            exact hxw
        · exact List.mem_append_right _ hx
      refine managerFrame_finishUnlocked frame rawV sized apart hunl ?_ last lastMem hfin
      intro w hw ⟨op, hop⟩ hunlW nx hpn
      rcases parentNext_head hpn with ⟨pc, s, head, _⟩ | ⟨f, res, pc, s, head, _⟩ |
        ⟨f, cr, raw, pc, s, head, _⟩
      · exact unlocked_of_transient_eq (parentNext_message_next_transient hop head hpn) hunlW
      · have hcall : IsCallNode w = true := by
          simp only [IsCallNode, head, Frame.Run.Head.spawned?, Option.isSome_some]
        exact (hcallsFull w hw hcall).2 nx hpn hunlW
      · have hcall : IsCallNode w = true := by
          simp only [IsCallNode, head, Frame.Run.Head.spawned?, Option.isSome_some]
        exact (hcallsFull w hw hcall).2 nx hpn hunlW
    · refine unlocked_spine_of_edges hunl (fun w hw hunlW nx hpn => ?_) last lastMem
      rcases parentNext_head hpn with ⟨pc, s, head, hs⟩ | ⟨f, res, pc, s, head, _⟩ |
        ⟨f, cr, raw, pc, s, head, _⟩
      · obtain ⟨site, current, hsite, hcurrent, hwNode, _⟩ := kept_spine_visit hv hstart hkept hw
        have code := rooted_visit_code_size hcov rooted (le_trans hp hsite) hcurrent
        rw [hwNode] at code
        have otherAt : w.start.context.recipient ≠ manager := by
          rw [spine_context v.node.run w hw]
          exact own
        have kept := head_keeps manager w otherAt (protected_of_code code)
        unfold HeadKeeps at kept
        rw [head] at kept
        unfold nodeWorldN Unlocked
        rw [hs, kept.tload_eq unlockedSlot]
        exact hunlW
      · have hcall : IsCallNode w = true := by
          simp only [IsCallNode, head, Frame.Run.Head.spawned?, Option.isSome_some]
        exact (hcallsFull w hw hcall).2 nx hpn hunlW
      · have hcall : IsCallNode w = true := by
          simp only [IsCallNode, head, Frame.Run.Head.spawned?, Option.isSome_some]
        exact (hcallsFull w hw hcall).2 nx hpn hunlW
  have hpL : p ≤ siteL := le_trans hp hsiteL
  have hfinL : IsFinishNode currentL.node = true := by rw [hwL]; exact hfin
  have hunlL : Unlocked (nodeWorldN currentL.node) := by rw [hwL]; exact hlastUnl
  obtain ⟨_, hlastExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine v.node last).mpr lastMem
  have hcurExit : currentL.node.exit = .ok e := by
    rw [hwL, hlastExit, he]
  exact finishing_exit_unlocked hcov rooted hpL hvL hfinL hunlL hcurExit

private theorem spine_tail_length :
    ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out) (idx : Nat) (x : Frame.Run.Node),
      (Frame.Run.spine (he ▸ t))[idx]? = some x →
      (Frame.Run.spine x.run).length + idx = (Frame.Run.spine (he ▸ t)).length := by
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt _ | callDoneEnd _ _ _ | callRanEnd _ _ _ _ =>
    intro out he idx x hx
    cases he
    cases idx with
    | zero =>
      simp only [Frame.Run.spine, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      simp only [Frame.Run.spine, List.length_singleton, Nat.add_zero]
    | succ idx =>
      simp only [Frame.Run.spine, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hx
  | next _ rest ih | callDone _ _ _ rest ih | callRan _ _ _ _ rest _ ih =>
    intro out he idx x hx
    subst he
    cases idx with
    | zero =>
      simp only [Frame.Run.spine, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      simp only [Frame.Run.spine, List.length_cons, Nat.add_zero]
    | succ idx =>
      rw [Frame.Run.spine, List.getElem?_cons_succ] at hx
      have hsub : (Frame.Run.spine x.run).length + idx = (Frame.Run.spine rest).length :=
        ih out rfl idx x hx
      rw [Frame.Run.spine, List.length_cons]
      omega

private theorem spine_parentNext_lt {w nx : Frame.Run.Node} (h : w.parentNext = some nx) :
    (Frame.Run.spine nx.run).length < (Frame.Run.spine w.run).length := by
  rcases w with ⟨r, raw, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at h
  | next _ rest | callDone _ _ _ rest | callRan _ _ _ _ rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
    subst nx
    dsimp only
    rw [Frame.Run.spine, List.length_cons]
    omega

private theorem spinePos_mono :
    ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out) {a b da db : Nat},
      a ≤ b → (spinePos (he ▸ t))[a]? = some da → (spinePos (he ▸ t))[b]? = some db → da ≤ db := by
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt _ | callDoneEnd _ _ _ | callRanEnd _ _ _ _ =>
    intro out he a b da db hab ha hb
    cases he
    cases a with
    | zero =>
      simp only [spinePos, List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact Nat.zero_le _
    | succ a =>
      simp only [spinePos, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at ha
  | next _ rest ih | callDone _ _ _ rest ih =>
    intro out he a b da db hab ha hb
    subst he
    cases a with
    | zero =>
      simp only [spinePos, List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact Nat.zero_le _
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [spinePos, List.getElem?_cons_succ, List.getElem?_map] at ha hb
        obtain ⟨da0, hda0, rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨db0, hdb0, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hle := ih out rfl (Nat.le_of_succ_le_succ hab) hda0 hdb0
        omega
  | callRan _ _ _ _ rest _ ihr =>
    intro out he a b da db hab ha hb
    subst he
    cases a with
    | zero =>
      simp only [spinePos, List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact Nat.zero_le _
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [spinePos, List.getElem?_cons_succ, List.getElem?_map] at ha hb
        obtain ⟨da0, hda0, rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨db0, hdb0, rfl⟩ := Option.map_eq_some_iff.mp hb
        have hle := ihr out rfl (Nat.le_of_succ_le_succ hab) hda0 hdb0
        omega

/-- Every call on a located segment's frame strictly before `n` (or `n` itself when `prev = some n`)
preserves `Unlocked` across settled child calls and parent resumptions. -/
theorem LocatedSegment.priorCallsKeepUnlocked {hist : History} (hcov : UnderManagerForks hist) {p q a b entry : hist.Place}
    {L : Finset Bytes} {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (seg : LocatedSegment hist p a b entry v prev n m)
    (rooted : ManagerRooted hist p) (hap : HashesApart hist p q L) (hbq : b ≤ q) :
    PriorCallsKeepUnlocked v.node prev n := by
  have hcalls := (kept_frame_unlock_induction hcov rooted hap v.node entry v
    seg.fromRoot seg.entryVisit seg.entryStart seg.entryKept rfl).1
  obtain ⟨i, k, d, hs⟩ := seg.spine
  intro w hw hcall
  rcases hw with ⟨P, hP, hwP⟩ | ⟨hprev, rfl⟩
  · obtain ⟨j, hjP⟩ := List.mem_iff_getElem?.mp hwP
    have hjLt : j < P.length := (List.getElem?_eq_some_iff.mp hjP).1
    have hj : (Frame.Run.spine v.node.run)[j]? = some w := by
      rw [hP, List.getElem?_append_left hjLt, hjP]
    have hlenV : (Frame.Run.spine v.node.run).length = P.length + (Frame.Run.spine n.run).length := by
      rw [hP, List.length_append]
    have hlenN : (Frame.Run.spine n.run).length + i = (Frame.Run.spine v.node.run).length :=
      spine_tail_length v.node.run _ rfl i n hs.first
    have hPi : P.length = i := by omega
    refine hcalls j w hj hcall (fun hran dNext hdNext => ?_)
    have hmono := spinePos_mono v.node.run _ rfl (by omega : j + 1 ≤ i) hdNext hs.offset
    have hEnd := hs.atEnd
    have hleQ : b.val ≤ q.val := hbq
    omega
  · rcases seg.start with ⟨hnone, _⟩ | ⟨c, hpc, _, _, hcnext⟩ | ⟨_, _, hdone⟩
    · rw [hnone] at hprev; cases hprev
    · rw [hprev, Option.some.injEq] at hpc
      subst hpc
      exact absurd (spine_parentNext_lt hcnext) (Nat.lt_irrefl _)
    · refine hcalls i w hs.first hcall (fun hran _ _ => ?_)
      rcases w with ⟨rw, raww, runw⟩
      cases runw <;>
        simp only [IsDoneCall, IsRanCall, Frame.Run.Node.head] at hdone hran <;>
        contradiction

/-- **The frame's pool keeps a nonzero price up to every located segment's start**
(`PriorKeepsPrice`), for a segment that starts at a boundary. Unlike `PriorCallsKeepUnlocked`, which
follows from the manager's bytecode alone, this needs the clause `SegmentEffectStatic.priceKept` of
every manager segment between the frame's entry and the segment's start, nested frames included,
so it is proved by the boundary induction itself (`priorKeepsPrice_of_rules`,
`HistoryKeepsPrice.lean`). The statement also gives `PriorStartsRelated`, the ghost at every earlier
segment start of the frame, which the same induction carries. The step lemmas take it as a
hypothesis. -/
def PriorKeepsPriceStatement : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p q a b entry : hist.Place) (L : Finset Bytes) (v : Frame.Run.Visit)
    (prev : Option Frame.Run.Node) (n m : Frame.Run.Node),
    LocatedSegment hist p a b entry v prev n m → ManagerRooted hist p → HashesApart hist p q L →
    b ≤ q → Boundary hist p a → p ≤ a →
      PriorKeepsPrice v.node n (seeded hist p L a) ∧ PriorStartsRelated v.node n

end Blanc.V4.Proof
