import Blanc.Chain.ScanUndo

/-!
# One arrival of the token premise's scan: allowances and core sums

Contract-neutral (goal `blanc-uniswap-line-v1`, unit hist-d5, the common core of the step cases of
other frames, frame entries and committing returns). For one arrival `arrive m tok bal start s pt`
that is not an undoing:

* `arrive_allowSum`: the open allowances after it, plus the token's balance of the holder before,
  are at most the allowances before, plus the balance after, plus what the arrival opens: a fall
  is charged to the innermost open allowance (rule 2) when the premise's first clause holds, and
  dropping markers or closing an entry only lowers the sum;
* `arrive_coreSum`: for any weight `g` of an entry that reads its core only (not its allowance),
  the weights of the entries left open after the arrival and of the non-marker entries it closes,
  together with the weights of the markers it closes, are the weight of the entry it opens plus the
  weights of the entries open before;
* `scanBefore_pos`, `scanBefore_prev`, `scanAt_succ`: the scan before a point is at its position,
  remembers the previous point's world, and the scan at a point is the arrival at it.
-/

namespace Blanc.Chain

open Jaune

/-- The open allowances of a stack, summed. -/
def allowSum (st : List Open) : Nat := (st.map fun e => e.allow.getD 0).sum

theorem allowSum_cons (e : Open) (st : List Open) : allowSum (e :: st) = e.allow.getD 0 + allowSum st := by
  unfold allowSum
  rw [List.map_cons, List.sum_cons]

theorem allowSum_append (A B : List Open) : allowSum (A ++ B) = allowSum A + allowSum B := by
  unfold allowSum
  rw [List.map_append, List.sum_append]

/-- **A charge lowers the allowances by the fall**, when the innermost open allowance covers it. -/
theorem charge_allowSum (f : Nat) : ∀ (st : List Open) (x : Nat), innermostAllow st = some x → f ≤ x →
    allowSum (charge f st) + f = allowSum st
  | [], x, h, _ => by cases h
  | e :: es, x, h, hf => by
    cases ha : e.allow with
    | none =>
      have h' : innermostAllow es = some x := by
        unfold innermostAllow at h; rw [ha] at h; exact h
      have hc : charge f (e :: es) = e :: charge f es := by
        simp only [charge, ha]
      rw [hc, allowSum_cons, allowSum_cons, ha, Nat.add_assoc, charge_allowSum f es x h' hf]
    | some a =>
      have hx : a = x := by
        unfold innermostAllow at h; rw [ha] at h; exact Option.some.inj h
      subst hx
      have hc : charge f (e :: es) = { e with allow := some (a - f) } :: es := by
        simp only [charge, ha]
      rw [hc, allowSum_cons, allowSum_cons, ha]
      show a - f + allowSum es + f = a + allowSum es
      omega

theorem allowSum_dropWhile (p : Open → Bool) : ∀ st : List Open, allowSum (st.dropWhile p) ≤ allowSum st
  | [] => le_refl _
  | e :: es => by
    rw [List.dropWhile_cons]
    split
    · exact le_trans (allowSum_dropWhile p es) (by rw [allowSum_cons]; exact Nat.le_add_left _ _)
    · exact le_refl _

/-- What an arrival opens: the allowance of the entry its visit's spawn opens (zero when it opens
none or no transfer). -/
def pushedAllow (m tok : Address) (start : Nat) (s : Scan) (pt : Point) : Nat :=
  match pt.visit with
  | some v =>
    match spawnOf v with
    | some sp => (if start ≤ s.pos then transferAmount? m tok v.node.start.context sp else none).getD 0
    | none => 0
  | none => 0

/-- The charged stack, against the balances: a fall covered by the innermost allowance lowers the
allowances by the fall; otherwise the stack is the one before. -/
theorem chargedStack_allowSum (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point) (w : World)
    (hprev : s.prev = some w) (hres : pt.restored = false) (hpos : start < s.pos)
    (hon : bal pt.world < bal w → ∃ a, innermostAllow s.stack = some a ∧ bal w - bal pt.world ≤ a) :
    allowSum (chargedStack bal start s pt) + bal w ≤ allowSum s.stack + bal pt.world := by
  unfold chargedStack
  rw [hprev]
  dsimp only
  split
  · rename_i hc
    obtain ⟨a, ha, hf⟩ := hon hc.2.2
    have := charge_allowSum (bal w - bal pt.world) s.stack a ha hf
    omega
  · rename_i hc
    by_cases hlt : bal pt.world < bal w
    · exact absurd ⟨hres, hpos, hlt⟩ hc
    · omega

/-- An arrival that is not an undoing opens at most what it pushes on top of the charged stack. -/
theorem arrive_allowSum_charged (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point)
    (hres : pt.restored = false) :
    allowSum (arrive m tok bal start s pt).stack ≤
      allowSum (chargedStack bal start s pt) + pushedAllow m tok start s pt := by
  rw [arrive_eq]
  unfold arriveFrom pushedAllow
  dsimp only
  generalize chargedStack bal start s pt = st1
  have h2 := allowSum_dropWhile (fun x => x.sp.atEntry) st1
  generalize List.dropWhile (fun x => x.sp.atEntry) st1 = st2 at h2 ⊢
  have h3 : allowSum (if pt.closes = true then
      (match st2 with
        | e :: es => (([e] : List Open), if pt.restored = true then restoreAllows e.snapshot es else es)
        | [] => ([], [])) else ([], st2)).2 ≤ allowSum st2 := by
    split
    · rcases st2 with _ | ⟨e, es⟩
      · exact Nat.zero_le _
      · show allowSum (if pt.restored = true then restoreAllows e.snapshot es else es) ≤ _
        rw [hres, ite_eq_right Bool.false_ne_true, allowSum_cons]
        exact Nat.le_add_left _ _
    · exact le_refl _
  generalize (if pt.closes = true then
      (match st2 with
        | e :: es => (([e] : List Open), if pt.restored = true then restoreAllows e.snapshot es else es)
        | [] => ([], [])) else ([], st2)) = rs at h3 ⊢
  rcases pt.visit with _ | v
  · dsimp only; omega
  · dsimp only
    rcases spawnOf v with _ | sp
    · dsimp only; omega
    · dsimp only
      rw [allowSum_cons]
      dsimp only
      omega

/-- **An arrival that is not an undoing, against the balances** (rules 1, 2 and 4): the open
allowances after it plus the balance before are at most the allowances before, the balance after,
and what it opens. -/
theorem arrive_allowSum (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point)
    (w : World) (hprev : s.prev = some w) (hres : pt.restored = false) (hpos : start < s.pos)
    (hon : bal pt.world < bal w → ∃ a, innermostAllow s.stack = some a ∧ bal w - bal pt.world ≤ a) :
    allowSum (arrive m tok bal start s pt).stack + bal w ≤
      allowSum s.stack + bal pt.world + pushedAllow m tok start s pt := by
  have h1 := chargedStack_allowSum bal start s pt w hprev hres hpos hon
  have h2 := arrive_allowSum_charged m tok bal start s pt hres
  omega

theorem charge_allowSum_le (f : Nat) : ∀ st : List Open, allowSum (charge f st) ≤ allowSum st
  | [] => le_refl _
  | e :: es => by
    cases ha : e.allow with
    | none =>
      have hc : charge f (e :: es) = e :: charge f es := by simp only [charge, ha]
      rw [hc, allowSum_cons, allowSum_cons]
      exact Nat.add_le_add_left (charge_allowSum_le f es) _
    | some a =>
      have hc : charge f (e :: es) = { e with allow := some (a - f) } :: es := by simp only [charge, ha]
      rw [hc, allowSum_cons, allowSum_cons, ha]
      show a - f + allowSum es ≤ a + allowSum es
      omega

/-- **An arrival that is not an undoing raises the open allowances by at most what it opens.** -/
theorem arrive_allowSum_le (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point)
    (hres : pt.restored = false) :
    allowSum (arrive m tok bal start s pt).stack ≤ allowSum s.stack + pushedAllow m tok start s pt := by
  have h1 : allowSum (chargedStack bal start s pt) ≤ allowSum s.stack := by
    unfold chargedStack
    rcases s.prev with _ | w
    · exact le_refl _
    · dsimp only
      split
      · exact charge_allowSum_le _ _
      · exact le_refl _
  have h2 := arrive_allowSum_charged m tok bal start s pt hres
  omega

/-! ## Weights that read an entry's core -/

/-- The weight of a list of entries. -/
def gSum (g : Open → Int) (L : List Open) : Int := (L.map g).sum

theorem gSum_cons (g : Open → Int) (e : Open) (L : List Open) : gSum g (e :: L) = g e + gSum g L := by
  unfold gSum; rw [List.map_cons, List.sum_cons]

theorem gSum_append (g : Open → Int) (A B : List Open) : gSum g (A ++ B) = gSum g A + gSum g B := by
  unfold gSum; rw [List.map_append, List.sum_append]

/-- A weight that reads only an entry's core sums equally over lists with the same cores. -/
theorem gSum_core {g : Open → Int} (hg : ∀ e e' : Open, e'.core = e.core → g e' = g e) :
    ∀ L L' : List Open, L.map Open.core = L'.map Open.core → gSum g L = gSum g L'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [gSum_cons, gSum_cons, hg y x h.1, gSum_core hg xs ys h.2]

theorem takeWhile_core : ∀ L L' : List Open, L.map Open.core = L'.map Open.core →
    (L.takeWhile (·.sp.atEntry)).map Open.core = (L'.takeWhile (·.sp.atEntry)).map Open.core
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    have hsp : x.sp = y.sp := by rw [← Open.core_sp x, h.1]; rfl
    rw [List.takeWhile_cons, List.takeWhile_cons, hsp]
    split
    · rw [List.map_cons, List.map_cons, h.1, takeWhile_core xs ys h.2]
    · rfl

theorem head_dropWhile_atEntry : ∀ (L : List Open) (e : Open) (es : List Open),
    L.dropWhile (fun x => x.sp.atEntry) = e :: es → e.sp.atEntry = false
  | [], e, es, h => by cases h
  | x :: xs, e, es, h => by
    rw [List.dropWhile_cons] at h
    split at h
    · exact head_dropWhile_atEntry xs e es h
    · rename_i hx
      rw [List.cons.injEq] at h
      rw [← h.1]
      simpa only [Bool.not_eq_true] using hx

/-- The entry an arrival opens, if any. -/
def pushedOpen? (m tok : Address) (start : Nat) (s : Scan) (pt : Point) (T : List Open) : Option Open :=
  match pt.visit with
  | some v =>
    match spawnOf v with
    | some sp => some (openedAt m tok start s.pos v sp T)
    | none => none
  | none => none

/-- **The weights across an arrival that is not an undoing**: the entries left open, the non-marker
entries closed, and the markers closed weigh what the entries open before weighed, plus the entry
opened. -/
theorem arrive_gSum (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point)
    {g : Open → Int} (hg : ∀ e e' : Open, e'.core = e.core → g e' = g e) (hres : pt.restored = false) :
    ∃ T, gSum g (arrive m tok bal start s pt).stack +
        gSum g ((arrive m tok bal start s pt).closed.filter fun e => !e.sp.atEntry) +
        gSum g (s.stack.takeWhile (·.sp.atEntry)) =
      ((pushedOpen? m tok start s pt T).map g).getD 0 + gSum g s.stack := by
  have hc1 := chargedStack_core bal start s pt
  have hm := gSum_core hg _ _ (takeWhile_core _ _ hc1)
  have hs := gSum_core hg _ _ hc1
  rw [← hm, ← hs]
  rw [arrive_eq]
  unfold arriveFrom pushedOpen?
  dsimp only
  generalize chargedStack bal start s pt = st1
  have hsplit := List.takeWhile_append_dropWhile (p := fun x : Open => x.sp.atEntry) (l := st1)
  have hmk : (st1.takeWhile fun x => x.sp.atEntry).filter (fun e => !e.sp.atEntry) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by
      rw [List.mem_takeWhile_imp hx]; decide
  have hhead := head_dropWhile_atEntry st1
  generalize hst2 : List.dropWhile (fun x => x.sp.atEntry) st1 = st2 at hsplit hhead ⊢
  have hfm : List.filter (fun e => !e.sp.atEntry) (List.takeWhile (fun x => x.sp.atEntry) st1) = [] := hmk
  generalize List.takeWhile (fun x => x.sp.atEntry) st1 = M at hsplit hfm ⊢
  have key : ∀ ret st3 : List Open, ret ++ st3 = st2 → gSum g st1 = gSum g M + gSum g ret + gSum g st3 := by
    intro ret st3 h
    have := congrArg (gSum g) hsplit
    rw [← h, gSum_append, gSum_append] at this
    rw [← this, Int.add_assoc]
  have h0 : gSum g [] = 0 := rfl
  generalize pt.visit = ov
  cases hcl : pt.closes
  · have k := key [] st2 (List.nil_append _)
    simp only [Bool.false_eq_true, ite_false, List.append_nil, hfm]
    cases ov with
    | none => exact ⟨[], by dsimp only; rw [k, h0]; show _ = 0 + _; omega⟩
    | some v =>
      dsimp only
      generalize spawnOf v = osp
      cases osp with
      | none => exact ⟨[], by dsimp only; rw [k, h0]; show _ = 0 + _; omega⟩
      | some sp =>
        refine ⟨st2, ?_⟩
        dsimp only
        rw [gSum_cons, k, h0]
        unfold openedAt
        show _ = g _ + _
        omega
  · simp only [ite_true]
    rcases st2 with _ | ⟨e, es⟩
    · have k := key [] [] rfl
      simp only [List.append_nil, hfm]
      cases ov with
      | none => exact ⟨[], by dsimp only; rw [k, h0]; show _ = 0 + _; omega⟩
      | some v =>
        dsimp only
        generalize spawnOf v = osp
        cases osp with
        | none => exact ⟨[], by dsimp only; rw [k, h0]; show _ = 0 + _; omega⟩
        | some sp =>
          refine ⟨[], ?_⟩
          dsimp only
          rw [gSum_cons, k, h0]
          unfold openedAt
          show _ = g _ + _
          omega
    · have k := key [e] es rfl
      have he := hhead e es rfl
      simp only [hres, Bool.false_eq_true, ite_false, List.filter_append, hfm, List.nil_append,
        List.filter_singleton, he, Bool.not_false, Bool.cond_true]
      cases ov with
      | none => exact ⟨[], by dsimp only; rw [k]; show _ = 0 + _; omega⟩
      | some v =>
        dsimp only
        generalize spawnOf v = osp
        cases osp with
        | none => exact ⟨[], by dsimp only; rw [k]; show _ = 0 + _; omega⟩
        | some sp =>
          refine ⟨es, ?_⟩
          dsimp only
          rw [gSum_cons, k]
          unfold openedAt
          show _ = g _ + _
          omega

/-! ## The scan along the points -/

theorem foldl_take_succ {α β : Type} (f : β → α → β) (b : β) (L : List α) (j : Nat) (x : α)
    (h : L[j]? = some x) : (L.take (j + 1)).foldl f b = f ((L.take j).foldl f b) x := by
  rw [List.take_add_one, h, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The scan at a point is the arrival at it.** -/
theorem scanAt_succ (m tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat)
    (pt : Point) (h : pts[j]? = some pt) :
    scanAt m tok bal start pts j = arrive m tok bal start (scanBefore m tok bal start pts j) pt :=
  foldl_take_succ _ _ _ _ _ h

/-- The scan before the next point is the scan at this one. -/
theorem scanBefore_succ (m tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat) :
    scanBefore m tok bal start pts (j + 1) = scanAt m tok bal start pts j := rfl

/-- **The scan before a point is at its position.** -/
theorem scanBefore_pos (m tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) :
    ∀ j, j ≤ pts.length → (scanBefore m tok bal start pts j).pos = j
  | 0, _ => rfl
  | j + 1, hj => by
    obtain ⟨pt, hpt⟩ : ∃ pt, pts[j]? = some pt := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [scanBefore_succ, scanAt_succ _ _ _ _ _ _ _ hpt]
    show (scanBefore m tok bal start pts j).pos + 1 = j + 1
    rw [scanBefore_pos m tok bal start pts j (by omega)]

/-- **The scan before a point remembers the previous point's world.** -/
theorem scanBefore_prev (m tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat)
    (pt : Point) (h : pts[j]? = some pt) : (scanBefore m tok bal start pts (j + 1)).prev = some pt.world := by
  rw [scanBefore_succ, scanAt_succ _ _ _ _ _ _ _ h]
  rfl

/-- **An arrival at a point that closes nothing closes only markers.** -/
theorem arrive_closed_filter (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point)
    (hc : pt.closes = false) :
    (arrive m tok bal start s pt).closed.filter (fun e => !e.sp.atEntry) = [] := by
  rw [arrive_eq]
  unfold arriveFrom
  simp only [hc, Bool.false_eq_true, ite_false, List.append_nil]
  exact List.filter_eq_nil_iff.mpr fun x hx => by rw [List.mem_takeWhile_imp hx]; decide

end Blanc.Chain
