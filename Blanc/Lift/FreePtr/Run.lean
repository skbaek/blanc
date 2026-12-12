import Blanc.Lift.FreePtr.Step
import Blanc.Lift.SpineAll

/-!
# The free-pointer checker is sound over every prefix of a certified run

`fpCert c ann` (`Blanc/Lift/FreePtr.lean`) decides an annotation per certificate entry. This module
proves it sound over Jaune's frame runs, through the generic lift's prefix runs
(`SFunc.RunPrefix`, `Blanc/Lift/SpinePrefixRun.lean`): a frame that ends anywhere, in a halt, an
exceptional halt, a fault or a failed resumption, is a prefix run of its certificate.

* `FpNodeObs x`: the node `x`, if it runs `MLOAD` with offset `0x40` on top, reads a good free
  pointer (`fpLo ≤ p ≤ fpCap`);
* `NodeOk z`: the node runs on a fork without state gas and its memory potential is below
  `2 ^ 256` (a consumer gets both from `Frame.Run.visits_memoryPotential_le` and the history's
  fork coverage);
* `fpNode_prefix_sound`: **the run induction**. A tree position the checker accepts, entered in a
  state its abstract state describes, passes `FpNodeObs` to every node of the prefix, and, if the
  function returns, the return node lies on the spine, the abstract frame held the continuation
  `ret`, and the function's summary describes the returned state. Joins (`compat`) and call
  continuations (`resume`) are F-level lemmas of `FreePtrFacts`; faulted ends (`cut`) are covered
  by the pre-state half of `memEff_sound`.
* `fpCert_sound`: the whole-frame form from entry `0` and the empty initial state.

Contract-neutral.
-/

namespace Blanc.Lift.FreePtr

open Jaune Blanc.Lift

/-- A node that runs `MLOAD` with `0x40` on top reads a good free pointer. -/
def FpNodeObs (x : Frame.Run.Node) : Prop :=
  x.start.context.code.getOp x.start.pc = some (.next (.plain .mload)) →
    x.start.state.stack.head? = some 64 → FpGood (x.start.state.memory.wordAt 64)

/-- The node's fork has no state gas and its memory potential is below `2 ^ 256`. -/
def NodeOk (z : Frame.Run.Node) : Prop :=
  z.start.context.block.rules.stateGas = none ∧
    Machine.memoryPotential z.start.state.machine < 2 ^ 256

/-- `Φ` along a prefix: the whole spine when the prefix ends the frame, else the spine down to
the return node (`Φ` at the return node's spine gives it at `nd`'s). -/
def UpTo (Φ : Frame.Run.Node → Prop) (nd : Frame.Run.Node) : Option Frame.Run.Node → Prop
  | none => SpineAll Φ nd
  | some mid => SpineAll Φ mid → SpineAll Φ nd

theorem UpTo.cons {Φ : Frame.Run.Node → Prop} {nd nx : Frame.Run.Node} {e : Option Frame.Run.Node}
    (next : nd.parentNext = some nx) (here : Φ nd) (k : UpTo Φ nx e) : UpTo Φ nd e := by
  cases e with
  | none => exact SpineAll.cons next here k
  | some mid => exact fun hm => SpineAll.cons next here (k hm)

theorem obs_of_op {x : Frame.Run.Node} {op : Op}
    (hop : x.start.context.code.getOp x.start.pc = some op)
    (hne : op ≠ .next (.plain .mload)) : FpNodeObs x := fun h => by
  rw [hop, Option.some.injEq] at h
  exact absurd h hne

theorem mem_spine_next {nd nx : Frame.Run.Node} (h : nd.parentNext = some nx) :
    nx ∈ Frame.Run.spine nd.run := by
  rw [spine_of_parentNext_some h]
  exact List.mem_cons_of_mem _ (spine_self_mem nx)

/-- Obligations at each visited state, including bounds after any reentrant call. -/
def BoundedNode (bounds : StorageBounds) (z : Frame.Run.Node) : Prop :=
  NodeOk z ∧ StorageOk bounds z.start.context z.start.state

variable {bounds : StorageBounds}

theorem ok_tail {nd nx : Frame.Run.Node} (h : nd.parentNext = some nx)
    (hok : ∀ z ∈ Frame.Run.spine nd.run, BoundedNode bounds z) : ∀ z ∈ Frame.Run.spine nx.run, BoundedNode bounds z :=
  fun z hz => hok z (spine_mem_spine_trans (mem_spine_next h) hz)

/-! ## Abstract states across jumps, joins and returns -/

/-- A step that pops `ys`'s words and burns gas keeps the description, over facts `fs'` that hold
and carry no new return-data bound. -/
theorem Abstracts.popBurn {ν : Nat → U256} {σ : FSt} {s s' : Frame.State} {ys kv : List Nat}
    {xs : List U256} {fs' : List Fact} (h : Abstracts ν σ s) (hkv : σ.kv = ys ++ kv)
    (pb : PopBurn xs s s') (hxs : xs = ys.map ν) (hfs : AllHold ν fs')
    (hrd : ∀ h, Fact.rdsLe h ∈ fs' → Fact.rdsLe h ∈ σ.facts) :
    Abstracts ν ⟨kv, closeLive kv σ.fp fs', σ.fp⟩ s' := by
  obtain ⟨⟨rest, hst⟩, _, hfp, hrds⟩ := h
  have hs := pb.stack_eq
  rw [hst, hkv, hxs, List.map_append, List.append_assoc] at hs
  refine ⟨⟨rest, (List.append_cancel_left hs).symm⟩, AllHold.closeLive _ _ hfs, ?_, ?_⟩
  · intro x hx
    rw [pb.memory_eq]
    exact hfp x hx
  · intro h hm
    rw [← pb.machine.returnData]
    exact hrds h (hrd h (closeLive_sub hm))

theorem Abstracts.popped {ν : Nat → U256} {σ : FSt} {s s' : Frame.State} {kv : List Nat}
    {x : Nat} {d : U256} (h : Abstracts ν σ s) (hkv : σ.kv = x :: kv) (pb : PopBurn [d] s s') :
    Abstracts ν (popped σ kv) s' := by
  have hd : d = ν x := by
    obtain ⟨⟨rest, hst⟩, _⟩ := h
    have hs := pb.stack_eq
    rw [hst, hkv] at hs
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hs
    exact hs.1.symm
  exact h.popBurn (ys := [x]) hkv pb (by rw [hd]; rfl) h.2.1 (fun _ hm => hm)

theorem Abstracts.refined {ν : Nat → U256} {σ : FSt} {s s' : Frame.State} {kv : List Nat}
    {x c : Nat} {d w : U256} {zero : Bool} (h : Abstracts ν σ s) (hkv : σ.kv = x :: c :: kv)
    (pb : PopBurn [d, w] s s') (hz : zero = true → w = 0) (hnz : zero = false → w ≠ 0) :
    Abstracts ν (refine σ c kv zero) s' := by
  have hdw : d = ν x ∧ w = ν c := by
    obtain ⟨⟨rest, hst⟩, _⟩ := h
    have hs := pb.stack_eq
    rw [hst, hkv] at hs
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hs
    exact ⟨hs.1.symm, hs.2.1.symm⟩
  refine h.popBurn (ys := [x, c]) hkv pb (by rw [hdw.1, hdw.2]; rfl)
    (refineFacts_sound h.2.1 (fun hz' => hdw.2 ▸ hz hz') (fun hn' => hdw.2 ▸ hnz hn'))
    (fun _ hm => rdsLe_mem_refineFacts hm)

/-- **An accepted join keeps the description**, under the renamed valuation. -/
theorem Abstracts.join {ν : Nat → U256} {σ A : FSt} {s : Frame.State} (hc : compat σ A = true)
    (h : Abstracts ν σ s) : Abstracts (ν ∘ symMap A σ) A s := by
  obtain ⟨⟨rest, hst⟩, hfa, hfp, hrds⟩ := h
  obtain ⟨hS, hAf, hAfp⟩ := compat_sound hc (forall₂_iff_map.mpr rfl) hfa
  refine ⟨⟨rest, by rw [hst, ← forall₂_iff_map.mp hS]⟩, hAf, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, he⟩ := hAfp a ha
    rw [he]
    exact hfp x hx
  · intro h hm
    apply hrds h
    unfold compat at hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have := hc.2 _ hm
    simpa only [Fact.rename, entails, List.contains_iff_mem] using this

/-! ## Reading the checker's verdicts -/

theorem fpCert_entry {c : Cert} {ann : List Ann} {k : Nat} {e : Entry} {g : SFunc} {A : Ann}
    (hc : fpCert c ann bounds = true) (he : c.entries[k]? = some e) (hg : c.prog[k]? = some g)
    (hA : ann[k]? = some A) : fpNode bounds c.entries ann A.ret e.frame A.entry g = true := by
  unfold fpCert at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have hck : c[k]? = some (e, g) := by
    simp only [Cert.entries, Cert.prog, List.getElem?_map] at he hg
    cases hk : c[k]? with
    | none => rw [hk] at he; cases he
    | some p =>
      rw [hk] at he hg
      simp only [Option.map_some, Option.some.injEq] at he hg
      rw [← he, ← hg]
  have hz : (c.zip ann)[k]? = some ((e, g), A) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨hck, hA⟩
  exact hc.2 _ (List.mem_of_getElem? hz)

theorem gotoCompat_ret {a e : List AVal} (hg : gotoCompat a e = true) (h : .ret ∈ e) :
    .ret ∈ a := by
  induction e generalizing a with
  | nil => cases h
  | cons y e ih =>
    cases a with
    | nil => cases hg
    | cons x a =>
      rcases List.mem_cons.mp h with rfl | h
      · cases x <;> first | exact List.mem_cons_self | cases hg
      · have hg' : gotoCompat a e = true := by
          cases x <;> cases y <;> simp only [gotoCompat, Bool.and_eq_true,
            Bool.false_eq_true] at hg <;> first | exact hg | exact hg.2
        exact List.mem_cons_of_mem _ (ih hg' h)


theorem foldTop_ret {c : Option U256} {a : List AVal} (h : AVal.ret ∈ foldTop c a) :
    AVal.ret ∈ a := by
  cases c with
  | none => exact h
  | some v =>
    cases a with
    | nil => exact h
    | cons x a =>
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact List.mem_cons_of_mem _ h

theorem absShape_ret {sh : Shape} {a a' : List AVal} (h : absShape sh a = some a')
    (hr : AVal.ret ∈ a') : AVal.ret ∈ a := by
  cases sh with
  | pops n push =>
    simp only [absShape] at h
    split at h
    · cases h
      rcases List.mem_append.mp hr with hr | hr
      · cases push <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, reduceCtorEq, List.not_mem_nil] at hr
      · exact List.mem_of_mem_drop hr
    · cases h
  | shuffle sh =>
    cases sh with
    | dup i =>
      simp only [absShape] at h
      cases hx : a[i]? with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h
        cases h
        rcases List.mem_cons.mp hr with hr | hr
        · rw [hr]; exact List.mem_of_getElem? hx
        · exact hr
    | swap i =>
      simp only [absShape] at h
      cases a with
      | nil => cases h
      | cons x xs =>
        simp only [Jaune.List.swap, Option.bind_eq_bind] at h
        cases hy : xs[i]? with
        | none => simp only [hy, Option.bind_none, reduceCtorEq] at h
        | some y =>
          simp only [hy, Option.bind_some, Option.some.injEq] at h
          subst h
          rcases List.mem_cons.mp hr with hr | hr
          · rw [hr]; exact List.mem_cons_of_mem _ (List.mem_of_getElem? hy)
          · rcases List.mem_or_eq_of_mem_set hr with hr | hr
            · exact List.mem_cons_of_mem _ hr
            · rw [hr]; exact List.mem_cons_self
    | exchange i j => simp only [absShape, reduceCtorEq] at h

theorem absNext_ret {n : NextOp} {a a' : List AVal} (h : absNext n a = some a')
    (hr : AVal.ret ∈ a') : AVal.ret ∈ a := by
  cases n with
  | push bs fits =>
    simp only [absNext, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp hr with hr | hr
    · cases hr
    · exact hr
  | _ =>
    simp only [absNext, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨sh, _, a1, ha1, rfl⟩ := h
    exact absShape_ret ha1 (foldTop_ret hr)

/-! ## Taking the checker's node verdicts apart -/

section Inv

variable {es : List Entry} {ann : List Ann} {R σ : FSt} {a : List AVal}

theorem fpNode_branch_inv {f g : SFunc} (h : fpNode bounds es ann R a σ (.branch f g) = true) :
    ∃ a' x c kv, (∃ a0 a1, a = a0 :: a1 :: a') ∧ σ.kv = x :: c :: kv ∧
      fpNode bounds es ann R a' (refine σ c kv true) f = true ∧
      fpNode bounds es ann R a' (refine σ c kv false) g = true := by
  rcases a with _ | ⟨a0, _ | ⟨a1, a'⟩⟩ <;> rcases hk : σ.kv with _ | ⟨x, _ | ⟨c, kv⟩⟩ <;>
    simp only [fpNode, hk, Bool.and_eq_true, Bool.false_eq_true] at h
  exact ⟨a', x, c, kv, ⟨a0, a1, rfl⟩, rfl, h.1, h.2⟩

theorem fpNode_branchTo_inv {f : SFunc} {k : Nat}
    (h : fpNode bounds es ann R a σ (.branchTo f k) = true) :
    ∃ a' x c kv e A, (∃ a0 a1, a = a0 :: a1 :: a') ∧ σ.kv = x :: c :: kv ∧ es[k]? = some e ∧
      ann[k]? = some A ∧ gotoCompat a' e.frame = true ∧
      fpNode bounds es ann R a' (refine σ c kv true) f = true ∧
      compat (refine σ c kv false) A.entry = true ∧ A.ret = R := by
  rcases a with _ | ⟨a0, _ | ⟨a1, a'⟩⟩ <;> rcases hk : σ.kv with _ | ⟨x, _ | ⟨c, kv⟩⟩ <;>
    cases he : es[k]? <;> cases hA : ann[k]? <;>
    simp only [fpNode, hk, he, hA, Bool.and_eq_true, Bool.false_eq_true, beq_iff_eq] at h
  rename_i e A
  exact ⟨a', x, c, kv, e, A, ⟨a0, a1, rfl⟩, rfl, rfl, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem fpNode_jump_inv {k : Nat} (h : fpNode bounds es ann R a σ (.jump k) = true) :
    ∃ a' x kv e A, (∃ a0, a = a0 :: a') ∧ σ.kv = x :: kv ∧ es[k]? = some e ∧
      ann[k]? = some A ∧ gotoCompat a' e.frame = true ∧
      compat (popped σ kv) A.entry = true ∧ A.ret = R := by
  rcases a with _ | ⟨a0, a'⟩ <;> rcases hk : σ.kv with _ | ⟨x, kv⟩ <;>
    cases he : es[k]? <;> cases hA : ann[k]? <;>
    simp only [fpNode, hk, he, hA, Bool.and_eq_true, Bool.false_eq_true, beq_iff_eq] at h
  rename_i e A
  exact ⟨a', x, kv, e, A, ⟨a0, rfl⟩, rfl, rfl, rfl, h.1.1, h.1.2, h.2⟩

theorem fpNode_ret_inv (h : fpNode bounds es ann R a σ .ret = true) :
    ∃ x kv, AVal.ret ∈ a ∧ σ.kv = x :: kv ∧ compat (popped σ kv) R = true := by
  rcases a with _ | ⟨a0, a'⟩ <;> rcases hk : σ.kv with _ | ⟨x, kv⟩ <;>
    (try cases a0) <;> simp only [fpNode, hk, Bool.false_eq_true] at h
  exact ⟨x, kv, List.mem_cons_self, rfl, h⟩

theorem fpNode_next_inv {n : NextOp} {f : SFunc} (h : fpNode bounds es ann R a σ (.next n f) = true) :
    ∃ a' σ', absNext n a = some a' ∧ fstep n σ bounds = some σ' ∧ fpNode bounds es ann R a' σ' f = true := by
  simp only [fpNode] at h
  split at h
  · rename_i a' σ' ha hs
    exact ⟨a', σ', ha, hs, h⟩
  · cases h

theorem fpNode_callNext_inv {k : Nat} {f : SFunc} (h : fpNode bounds es ann R a σ (.callNext k f) = true) :
    ∃ t a' x kv e A, a = .const t :: a' ∧ σ.kv = x :: kv ∧ es[k]? = some e ∧ ann[k]? = some A ∧
      compat (popped σ (kv.take e.frame.length)) A.entry = true ∧ A.ret.kv.length = e.rets ∧
      (∀ i, e.frame.findIdx? (· == .ret) = some i →
        (∃ t', a'[i]? = some (.const t')) ∧
        fpNode bounds es ann R (List.replicate e.rets .unk ++ a'.drop e.frame.length)
          (resume σ (kv.drop e.frame.length) A.ret) f = true) := by
  rcases a with _ | ⟨a0, a'⟩ <;> rcases hk : σ.kv with _ | ⟨x, kv⟩ <;>
    cases he : es[k]? <;> cases hA : ann[k]? <;> (try cases a0) <;>
    simp only [fpNode, hk, he, hA, Bool.and_eq_true, Bool.false_eq_true, decide_eq_true_eq] at h
  rename_i e A t
  refine ⟨t, a', x, kv, e, A, rfl, rfl, rfl, rfl, h.1.1, h.1.2, ?_⟩
  intro i hi
  have h2 := h.2
  rw [hi] at h2
  simp only at h2
  split at h2
  · rename_i t' ht
    exact ⟨⟨t', ht⟩, h2⟩
  · cases h2

end Inv


/-- **A call continuation keeps the description**: the caller's words below the callee's frame
and the callee's returned words, under the glued valuation of `resume_sound`. -/
theorem Abstracts.resumed {ν μ : Nat → U256} {σ R : FSt} {x : Nat} {kv : List Nat} {ef : Nat}
    {rest : List U256} {s : Frame.State} (hkv : σ.kv = x :: kv) (hfa : AllHold ν σ.facts)
    (hR : Abstracts μ R s)
    (hst : ∃ S1, S1.length = R.kv.length ∧ s.stack = S1 ++ (kv.map ν ++ rest).drop ef) :
    ∃ ν', Abstracts ν' (resume σ (kv.drop ef) R) s := by
  obtain ⟨⟨restm, hsm⟩, hRf, hRfp, _⟩ := hR
  obtain ⟨S1, hS1, hs1⟩ := hst
  obtain ⟨ν', _, hhigh, hS, hfa', hfp'⟩ := resume_sound (σ := σ) (R := R) (below := kv.drop ef)
    (fun t ht => by rw [hkv]; exact List.mem_cons_of_mem _ (List.mem_of_mem_drop ht))
    (forall₂_iff_map.mpr rfl) hfa (forall₂_iff_map.mpr rfl) hRf
  have hS1' : S1 = R.kv.map μ := by
    rw [hsm] at hs1
    exact (List.append_inj hs1 (by rw [List.length_map, hS1])).1.symm
  refine ⟨ν', ⟨rest.drop (ef - kv.length), ?_⟩, hfa', ?_, ?_⟩
  · rw [hs1, hS1', List.drop_append, List.length_map, ← List.map_drop,
      ← List.append_assoc, ← forall₂_iff_map.mp hS]
  · intro y hy
    rw [hfp'] at hy
    obtain ⟨y0, hy0, rfl⟩ := Option.map_eq_some_iff.mp hy
    rw [hhigh y0]
    exact hRfp y0 hy0
  · intro h hm
    have hm := closeLive_sub hm
    have := (List.mem_filter.mp hm).2
    cases this

/-- An `MLOAD` the checker accepts with `0x40` on top reads a good pointer: the pre-state half
of `memEff_sound`, for a node whose step does not complete. -/
theorem memEff_mload_good {μ : Nat → U256} {fs : List Fact} {fp : Option Nat} {kv : List Nat}
    {rest : List U256} {s : Frame.State} {p : Option Nat × List Fact} (hfa : AllHold μ fs)
    (hst : s.stack = kv.map μ ++ rest) (hfp : ∀ x, fp = some x → s.memory.wordAt 64 = μ x)
    (he : memEff fs fp (.plain .mload) kv = some p) (h64 : s.stack.head? = some 64) :
    FpGood (s.memory.wordAt 64) := by
  cases kv with
  | nil => cases he
  | cons a kt =>
    rw [hst] at h64
    simp only [List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq] at h64
    simp only [memEff] at he
    by_cases hn64 : not64 fs a = true
    · exact absurd (by rw [h64]; rfl) (not64_sound hfa hn64)
    · simp only [hn64, Bool.false_eq_true, ↓reduceIte] at he
      cases hfx : fp with
      | none => simp only [hfx, reduceCtorEq] at he
      | some x =>
        simp only [hfx] at he
        split at he
        · rename_i hg
          rw [hfp x hfx]
          exact good_sound hfa hg
        · cases he

theorem obs_cut {es : List Entry} {ann : List Ann} {R σ : FSt} {a : List AVal} {ν : Nat → U256}
    {nd : Frame.Run.Node} {f : SFunc} (hop : nd.start.context.code.getOp nd.start.pc = f.headOp)
    (hfp : fpNode bounds es ann R a σ f = true) (habs : Abstracts ν σ nd.start.state) : FpNodeObs nd := by
  intro hm h64
  rw [hop] at hm
  cases f with
  | next n f =>
    simp only [SFunc.headOp, Option.some.injEq, Op.next.injEq] at hm
    subst hm
    obtain ⟨_, σ', _, hs, _⟩ := fpNode_next_inv hfp
    obtain ⟨_, fp', gas, _, _, _, he, _⟩ :=
      fstep_nonpush (fun bs fits h => by cases h) hs
    obtain ⟨⟨rest, hst⟩, hfa, hfpw, _⟩ := habs
    exact memEff_mload_good hfa hst hfpw he h64
  | _ => cases hm


/-! ## The run induction -/

theorem Abstracts.burn {ν : Nat → U256} {σ : FSt} {s s' : Frame.State} (h : Abstracts ν σ s)
    (b : Burn s s') : Abstracts ν σ s' := by
  obtain ⟨⟨rest, hst⟩, hfa, hfp, hrds⟩ := h
  refine ⟨⟨rest, by rw [b.stack_eq, hst]⟩, hfa, fun x hx => by rw [b.memory_eq]; exact hfp x hx, ?_⟩
  intro h hm
  rw [← b.machine.returnData]
  exact hrds h hm

theorem Abstracts.pop_take {ν : Nat → U256} {σ : FSt} {s s' : Frame.State} {x : Nat}
    {kv : List Nat} {d : U256} (h : Abstracts ν σ s) (hkv : σ.kv = x :: kv)
    (pb : PopBurn [d] s s') (m : Nat) :
    Abstracts ν (Blanc.Lift.FreePtr.popped σ (kv.take m)) s' := by
  obtain ⟨⟨rest, hst⟩, _, hfp, _⟩ := h.popped hkv pb
  refine ⟨⟨(kv.drop m).map ν ++ rest, ?_⟩, AllHold.closeLive _ _ h.2.1, hfp, ?_⟩
  · rw [hst]
    simp only [Blanc.Lift.FreePtr.popped]
    rw [← List.append_assoc, ← List.map_append, List.take_append_drop]
  · intro h' hm
    rw [← pb.machine.returnData]
    exact h.2.2.2 h' (closeLive_sub hm)

/-- What the run induction concludes at a tree position: every node of the prefix passes
`FpNodeObs`, and a returning function's return node lies on the spine, its abstract frame held
`ret`, and the summary `R` describes the returned state. -/
def Concl (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) (a : List AVal) (R : FSt) : Prop :=
  UpTo FpNodeObs nd endN ∧ ∀ mid, endN = some mid →
    mid ∈ Frame.Run.spine nd.run ∧ AVal.ret ∈ a ∧ ∃ μ, Abstracts μ R mid.start.state

theorem Concl.cons {nd nx : Frame.Run.Node} {endN : Option Frame.Run.Node} {a a' : List AVal}
    {R : FSt} (hpn : nd.parentNext = some nx) (here : FpNodeObs nd)
    (hra : AVal.ret ∈ a' → AVal.ret ∈ a) (k : Concl nx endN a' R) : Concl nd endN a R := by
  refine ⟨UpTo.cons hpn here k.1, fun mid hm => ?_⟩
  obtain ⟨hmem, hr, hμ⟩ := k.2 mid hm
  exact ⟨spine_mem_spine_trans (mem_spine_next hpn) hmem, hra hr, hμ⟩

theorem ret_cons2 {a0 a1 : AVal} {a' : List AVal} (h : AVal.ret ∈ a') :
    AVal.ret ∈ a0 :: a1 :: a' :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem jump_ne_mload {j : JumpOp} : Op.jump j ≠ .next (.plain .mload) := fun h => by cases h

/-- **The run induction.** -/
theorem fpNode_prefix_sound {c : Cert} {ann : List Ann} (hc : fpCert c ann bounds = true)
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix c nd f endN) :
    ∀ {R σ : FSt} {a : List AVal} {ν : Nat → U256}, fpNode bounds c.entries ann R a σ f = true →
      Abstracts ν σ nd.start.state → (∀ z ∈ Frame.Run.spine nd.run, BoundedNode bounds z) →
      Concl nd endN a R := by
  induction hs with
  | zero d hop hpn pb _ ih =>
    intro R σ a ν hf habs hok
    obtain ⟨a', x, cw, kv, ⟨a0, a1, rfl⟩, hkv, hf1, _⟩ := fpNode_branch_inv hf
    exact Concl.cons hpn (obs_of_op hop jump_ne_mload) ret_cons2
      (ih hf1 (habs.refined (zero := true) hkv pb (fun _ => rfl) (fun h => by cases h))
        (ok_tail hpn hok))
  | succ d w hw hop hpn pb _ ih =>
    intro R σ a ν hf habs hok
    obtain ⟨a', x, cw, kv, ⟨a0, a1, rfl⟩, hkv, _, hf2⟩ := fpNode_branch_inv hf
    exact Concl.cons hpn (obs_of_op hop jump_ne_mload) ret_cons2
      (ih hf2 (habs.refined (zero := false) hkv pb (fun h => by cases h) (fun _ => hw))
        (ok_tail hpn hok))
  | toZero d hop hpn pb _ ih =>
    intro R σ a ν hf habs hok
    obtain ⟨a', x, cw, kv, e, A, ⟨a0, a1, rfl⟩, hkv, _, _, _, hf1, _, _⟩ := fpNode_branchTo_inv hf
    exact Concl.cons hpn (obs_of_op hop jump_ne_mload) ret_cons2
      (ih hf1 (habs.refined (zero := true) hkv pb (fun _ => rfl) (fun h => by cases h))
        (ok_tail hpn hok))
  | toSucc d w hw hg hop hpn pb _ ih =>
    intro R σ a ν hf habs hok
    obtain ⟨a', x, cw, kv, e, A, ⟨a0, a1, rfl⟩, hkv, he, hA, hgc, _, hcomp, hAR⟩ :=
      fpNode_branchTo_inv hf
    have hgf := fpCert_entry hc he hg hA
    rw [hAR] at hgf
    exact Concl.cons hpn (obs_of_op hop jump_ne_mload) (fun h => ret_cons2 (gotoCompat_ret hgc h))
      (ih hgf ((habs.refined (zero := false) hkv pb (fun h => by cases h) (fun _ => hw)).join
        hcomp) (ok_tail hpn hok))
  | last hop _ hpn _ =>
    intro R σ a ν _ _ _
    exact ⟨SpineAll.last hpn (obs_of_op hop (fun h => by cases h)), fun _ hm => by cases hm⟩
  | next hop hrun hpn _ _ ih =>
    intro R σ a ν hf habs hok
    obtain ⟨a', σ', ha, hs', hf'⟩ := fpNode_next_inv hf
    have hokn := hok _ (spine_self_mem _)
    have hokx := hok _ (mem_spine_next hpn)
    obtain ⟨hobs, ν', habs'⟩ := fstep_sound hokn.1.1 hokn.1.2 hokx.1.2 hokn.2 habs hs' hrun
    refine Concl.cons hpn ?_ (absNext_ret ha) (ih hf' habs' (ok_tail hpn hok))
    intro hm h64
    have hop' := hop
    unfold NextOp.At at hop'
    rw [hop', Option.some.injEq, Op.next.injEq] at hm
    exact hobs hm h64
  | dest hop hpn hb _ ih =>
    intro R σ a ν hf habs hok
    simp only [fpNode] at hf
    exact Concl.cons hpn (obs_of_op hop jump_ne_mload) id
      (ih hf (habs.burn hb) (ok_tail hpn hok))
  | jump d hg hop hpn pb _ ih =>
    intro R σ a ν hf habs hok
    obtain ⟨a', x, kv, e, A, ⟨a0, rfl⟩, hkv, he, hA, hgc, hcomp, hAR⟩ := fpNode_jump_inv hf
    have hgf := fpCert_entry hc he hg hA
    rw [hAR] at hgf
    exact Concl.cons hpn (obs_of_op hop jump_ne_mload)
      (fun h => List.mem_cons_of_mem _ (gotoCompat_ret hgc h))
      (ih hgf ((habs.popped hkv pb).join hcomp) (ok_tail hpn hok))
  | ret d hop hpn pb =>
    intro R σ a ν hf habs hok
    obtain ⟨x, kv, hr, hkv, hcomp⟩ := fpNode_ret_inv hf
    refine ⟨fun h => SpineAll.cons hpn (obs_of_op hop jump_ne_mload) h, fun mid hm => ?_⟩
    cases hm
    exact ⟨mem_spine_next hpn, hr, _, (habs.popped hkv pb).join hcomp⟩
  | callHalt d hg hop hpn pb _ ih =>
    intro R σ a ν hf habs hok
    obtain ⟨t, a', x, kv, e, A, rfl, hkv, he, hA, hcomp, _, _⟩ := fpNode_callNext_inv hf
    have hgf := fpCert_entry hc he hg hA
    have hup := (ih hgf ((habs.pop_take hkv pb e.frame.length).join hcomp)
      (ok_tail hpn hok)).1
    exact ⟨SpineAll.cons hpn (obs_of_op hop jump_ne_mload) hup, fun _ hm => by cases hm⟩
  | @callRet nd nx mid k e f g endN d he hg hop hpn pb _ hstack _ ih1 ih2 =>
    intro R σ a ν hf habs hok
    obtain ⟨t, a', x, kv, e', A, rfl, hkv, he', hA, hcomp, hrets, hcont⟩ :=
      fpNode_callNext_inv hf
    rw [he] at he'
    cases he'
    have hgf := fpCert_entry hc he hg hA
    obtain ⟨hup1, hret1⟩ := ih1 hgf ((habs.pop_take hkv pb e.frame.length).join hcomp)
      (ok_tail hpn hok)
    obtain ⟨hmem1, hr1, μ, hμ⟩ := hret1 _ rfl
    obtain ⟨i, hi⟩ : ∃ i, e.frame.findIdx? (· == .ret) = some i :=
      Option.isSome_iff_exists.mp (List.findIdx?_isSome.trans (List.any_eq_true.mpr ⟨_, hr1, rfl⟩))
    obtain ⟨_, hf2⟩ := hcont i hi
    obtain ⟨⟨rest, hst0⟩, hfa, _⟩ := habs
    have hnx : nx.start.state.stack = kv.map ν ++ rest := by
      have hs := pb.stack_eq
      rw [hst0, hkv] at hs
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hs
      exact hs.2.symm
    obtain ⟨ν2, habs2⟩ := Abstracts.resumed (ef := e.frame.length) hkv hfa hμ
      (by rw [← hnx, hrets]; exact hstack)
    have hmid : mid ∈ Frame.Run.spine nd.run := spine_mem_spine_trans (mem_spine_next hpn) hmem1
    obtain ⟨hup2, hret2⟩ := ih2 hf2 habs2 (fun z hz => hok z (spine_mem_spine_trans hmid hz))
    have here := obs_of_op hop jump_ne_mload
    refine ⟨?_, fun mid' hm => ?_⟩
    · cases endN with
      | none => exact SpineAll.cons hpn here (hup1 hup2)
      | some m => exact fun h => SpineAll.cons hpn here (hup1 (hup2 h))
    · obtain ⟨hm2, hr2, hμ2⟩ := hret2 mid' hm
      refine ⟨spine_mem_spine_trans hmid hm2, ?_, hμ2⟩
      rcases List.mem_append.mp hr2 with hr2 | hr2
      · cases List.eq_of_mem_replicate hr2
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop hr2)
  | pcAt _ _ _ _ _ _ _ =>
    intro R σ a ν hf _ _
    cases hf
  | cut hop hpn =>
    intro R σ a ν hf habs _
    exact ⟨SpineAll.last hpn (obs_cut hop hf habs), fun _ hm => by cases hm⟩

/-- **The free-pointer checker is sound.** A frame running certified bytes from pc `0`, on a
fork without state gas and with memory potential below `2 ^ 256` and valid storage bounds at every node, reads a good
free pointer at every `MLOAD` of `0x40`, wherever and however the frame ends. -/
theorem fpCert_sound_of_bounds {c : Cert} {ann : List Ann} {nd : Frame.Run.Node}
    (hc : fpCert c ann bounds = true) (hs : SProg.RunPrefix c nd)
    (hok : ∀ z ∈ Frame.Run.spine nd.run, BoundedNode bounds z) : SpineAll FpNodeObs nd := by
  obtain ⟨f, hf, run⟩ := hs
  obtain ⟨p, hp, rfl⟩ : ∃ p, c[0]? = some p ∧ p.2 = f := by
    simpa only [Cert.prog, List.getElem?_map, Option.map_eq_some_iff] using hf
  have he : c.entries[0]? = some p.1 := by rw [Cert.entries, List.getElem?_map, hp]; rfl
  have hc' := hc
  unfold fpCert at hc'
  simp only [Bool.and_eq_true, beq_iff_eq] at hc'
  obtain ⟨A, hA, hAe⟩ := Option.map_eq_some_iff.mp hc'.1.2
  have hgf := fpCert_entry hc he hf hA
  rw [hAe] at hgf
  have habs : Abstracts (fun _ => 0) FSt.init nd.start.state :=
    ⟨⟨nd.start.state.stack, rfl⟩, (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h)⟩
  exact (fpNode_prefix_sound hc run hgf habs hok).1

/-- With no storage bounds, no information about storage is needed. -/
theorem fpCert_sound {c : Cert} {ann : List Ann} {nd : Frame.Run.Node}
    (hc : fpCert c ann = true) (hs : SProg.RunPrefix c nd)
    (hok : ∀ z ∈ Frame.Run.spine nd.run, NodeOk z) : SpineAll FpNodeObs nd :=
  fpCert_sound_of_bounds hc hs fun z hz => ⟨hok z hz, fun _ _ h => by cases h⟩

end Blanc.Lift.FreePtr
