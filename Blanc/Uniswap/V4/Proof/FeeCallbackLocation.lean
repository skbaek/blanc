import Blanc.Chain.FrameWindowFacts
import Blanc.Chain.SegmentBridgeCover
import Blanc.Uniswap.V4.Proof.FeeBoundary

/-! The frozen fee observer selects the actual return of its before-callback. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem ran_head_of_spawn {v : Frame.Run.Visit} {sp : Spawn}
    (hspawn : spawnOf v = some sp) (hat : sp.atEntry = false) (hends : EndsOnCall v.node = false) :
    ∃ f cr raw pc s, v.node.head = .callRan f cr raw pc s := by
  unfold spawnOf at hspawn
  rcases hh : v.node.head with o | ⟨pc, s⟩ | ⟨f, res, pc, s⟩ | ⟨f, cr, raw, pc, s⟩ | ⟨f, res, o⟩ |
      ⟨f, cr, raw, o⟩ <;> rw [hh] at hspawn
  · cases hspawn
  · cases hspawn
  · cases hspawn; cases hat
  · exact ⟨f, cr, raw, pc, s, rfl⟩
  · cases hspawn; cases hat
  · rw [EndsOnCall, hh] at hends
    cases hends

/-- The return search finds the closing place on the caller path before any later match. -/
theorem returnPlace_accepts {hist : History} {site ret : hist.Place} {j : Nat} {path : List Nat}
    {sp : Spawn} (hat : sp.atEntry = false) (hsite : site < ret)
    (hret : (hist.pt ret, ret.val) ∈ frameWindow hist.points j path)
    (hclose : (hist.pt ret).closes = true) (hpath : (hist.pt ret).path = some path)
    (hdeep : ∀ p : hist.Place, site < p → p < ret →
      ∃ π, (hist.pt p).path = some π ∧ path.length < π.length) :
    returnPlace hist.points j path site.val sp = ret.val := by
  let w := frameWindow hist.points j path
  let accepts : Point × Nat → Bool := fun (pt, k) => site.val < k ∧ (pt.closes && pt.path == some path)
  have found : w.find? accepts = some (hist.pt ret, ret.val) := by
    obtain ⟨i, ibound, atRet⟩ := List.getElem_of_mem hret
    have retIndex := (frameWindow_point ((List.getElem?_eq_getElem ibound).trans (congrArg some atRet))).2
    change ret.val = j + 1 + i at retIndex
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨?_, i, ibound, atRet, fun k hk => ?_⟩
    · simpa only [accepts, decide_eq_true_eq, Bool.and_eq_true_iff, beq_iff_eq] using
        And.intro (show site.val < ret.val from hsite) (And.intro hclose hpath)
    · let pair := w[k]'(Nat.lt_trans hk ibound)
      obtain ⟨atPt, index⟩ := frameWindow_point (List.getElem?_eq_getElem (Nat.lt_trans hk ibound) :
        w[k]? = some pair)
      change hist.points[j + 1 + k]? = some pair.1 at atPt
      change pair.2 = j + 1 + k at index
      change (!accepts pair) = true
      rw [Bool.not_eq_true']
      by_contra bad
      have good : accepts pair = true := Bool.eq_true_of_not_eq_false bad
      simp only [accepts, decide_eq_true_eq, Bool.and_eq_true_iff, beq_iff_eq] at good
      let p : hist.Place := ⟨pair.2, by rw [index]; exact (List.getElem?_eq_some_iff.mp atPt).1⟩
      have hp : p < ret := by
        change pair.2 < ret.val
        omega
      obtain ⟨π, hπ, hlen⟩ := hdeep p good.1 hp
      have eq : hist.pt p = pair.1 := by
        apply pt_of_getElem?
        rw [index]
        exact atPt
      rw [eq, good.2.2, Option.some.injEq] at hπ
      rw [← hπ] at hlen
      exact (Nat.lt_irrefl _) hlen
  unfold returnPlace
  rw [hat, List.find?_filter]
  change (match w.find? accepts with | some (_, k) => k | none => site.val + 1) = ret.val
  rw [found]

/-- A ran spawn in the window makes the observer select its own return, which is a closing place. -/
theorem ran_callback_return_located {hist : History} {site : hist.Place} {j : Nat}
    {v : Frame.Run.Visit} {sp : Spawn}
    (hsite : (hist.pt site, site.val) ∈ frameWindow hist.points j v.path)
    (hv : (hist.pt site).visit = some v) (hk : (hist.pt site).kept = true)
    (hspawn : spawnOf v = some sp) (hat : sp.atEntry = false) :
    ∃ ret : hist.Place, ret.val = returnPlace hist.points j v.path site.val sp ∧
      (hist.pt ret).closes = true ∧ (hist.pt ret).kept = true ∧
      (hist.pt ret).path = some v.path ∧ (hist.pt ret, ret.val) ∈ frameWindow hist.points j v.path ∧
      (∀ n, v.node.parentNext = some n → (hist.pt ret).world = n.start.state.world) := by
  obtain ⟨f, cr, raw, pc, s, hhead⟩ := ran_head_of_spawn hspawn hat (kept_not_endsOnCall hist site hv hk)
  obtain ⟨ret, later, closes, _, kept, _, atPath, hworld, between⟩ := history_ran_return_paths hv hhead hk
  have hret := frameWindow_extend hsite later fun p lo hi => by
    by_cases eq : p = ret
    · subst p
      exact ⟨v.path, atPath, List.prefix_rfl⟩
    · obtain ⟨π, hπ, _, hpre⟩ := between p lo (lt_of_le_of_ne hi eq)
      exact ⟨π, hπ, hpre⟩
  have atRet := returnPlace_accepts hat later hret closes atPath fun p lo hi => by
    obtain ⟨π, hπ, hlen, _⟩ := between p lo hi
    exact ⟨π, hπ, hlen⟩
  exact ⟨ret, atRet.symm, closes, kept, atPath, hret, hworld⟩

/-- The matching return of a kept caller is kept and has the resumed world. -/
theorem ran_callback_return_kept {hist : History} {site : hist.Place} {j : Nat}
    {v : Frame.Run.Visit} {sp : Spawn}
    (hsite : (hist.pt site, site.val) ∈ frameWindow hist.points j v.path)
    (hv : (hist.pt site).visit = some v) (hk : (hist.pt site).kept = true)
    (hspawn : spawnOf v = some sp) (hat : sp.atEntry = false) :
    ∃ ret : hist.Place, ret.val = returnPlace hist.points j v.path site.val sp ∧
      (hist.pt ret).closes = true ∧ (hist.pt ret).kept = true ∧
      (∀ n, v.node.parentNext = some n → (hist.pt ret).world = n.start.state.world) := by
  obtain ⟨ret, hret, hclose, hkeep, _, _, hworld⟩ := ran_callback_return_located hsite hv hk hspawn hat
  exact ⟨ret, hret, hclose, hkeep, hworld⟩

/-- The return chosen by the history reader is a closing place with the caller's resumed world. -/
theorem ran_callback_return {hist : History} {site : hist.Place} {j : Nat}
    {v : Frame.Run.Visit} {sp : Spawn}
    (hsite : (hist.pt site, site.val) ∈ frameWindow hist.points j v.path)
    (hv : (hist.pt site).visit = some v) (hk : (hist.pt site).kept = true)
    (hspawn : spawnOf v = some sp) (hat : sp.atEntry = false) :
    ∃ ret : hist.Place, ret.val = returnPlace hist.points j v.path site.val sp ∧
      (hist.pt ret).closes = true ∧
      (∀ n, v.node.parentNext = some n → (hist.pt ret).world = n.start.state.world) := by
  obtain ⟨ret, hret, hclose, _, hworld⟩ := ran_callback_return_kept hsite hv hk hspawn hat
  exact ⟨ret, hret, hclose, hworld⟩

/-- A before-callback reported for an entered manager frame is located at its real call and return. -/
theorem beforeCallback_located : BeforeCallbackLocated := by
  intro hist entry v hv hstart hk hroot _ sel sp u h
  unfold beforeCallback at h
  cases hfirst : firstCall hist.points entry.val v.path with
  | none => rw [hfirst] at h; cases h
  | some pair =>
    obtain ⟨site, caller, drawn, rfl, hvisit, hpath, hspawn, hkept, hsite⟩ :=
      firstCall_at_entry hv hstart hk hroot hfirst
    rw [hfirst] at h
    change (match (hist.pt site).visit.bind spawnOf with
      | some sp => if calldataSelector sp.child.message.context.calldata = sel then
          some (sp, returnPlace hist.points entry.val v.path site.val sp) else none
      | none => none) = some (sp, u) at h
    rw [hvisit] at h
    change (match spawnOf caller with
      | some sp => if calldataSelector sp.child.message.context.calldata = sel then
          some (sp, returnPlace hist.points entry.val v.path site.val sp) else none
      | none => none) = some (sp, u) at h
    rw [hspawn] at h
    change (if calldataSelector drawn.child.message.context.calldata = sel then
      some (drawn, returnPlace hist.points entry.val v.path site.val drawn) else none) = some (sp, u) at h
    split at h
    · rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hat : drawn.atEntry with
      | true =>
        exact .inl ⟨site, caller, by rw [returnPlace, hat, ite_eq_left rfl], hvisit, hspawn, rfl, hkept⟩
      | false =>
        rw [← hpath] at hsite ⊢
        obtain ⟨ret, heq, hcloses, _⟩ := ran_callback_return hsite hvisit hkept hspawn hat
        exact .inr ⟨ret, heq, hcloses⟩
    · cases h

end Blanc.V4.Proof
