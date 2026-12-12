import Blanc.Lift.MemoryWindows
import Blanc.Lift.FreePtrFacts
import Blanc.Lift.ReturnDataStep
import Blanc.Lift.FreePtr.StaticReturnData

/-!
# One step of the free-pointer walk is sound

The frame relation of the free-pointer checker (`Blanc/Lift/FreePtr.lean`) and the soundness of
its per-instruction transfer `fstep` over Jaune's `NextOp.Run`:

* `Abstracts ν σ s`: the checker state `σ` describes the frame state `s` under the symbol
  valuation `ν`: `σ.kv` names the top of the stack, the facts hold, `σ.fp` names the free-pointer
  word `wordAt 64`, and every `rdsLe h` fact bounds the return-data buffer;
* `FpObs s n`: a step of `n` from `s` that is an `MLOAD` of offset `0x40` reads a good pointer
  (`fpLo ≤ p ≤ fpCap`);
* `fstep_sound`: on a fork without state gas, with the memory potential below `2 ^ 256` before
  and after the step, an accepted step records `FpObs` and keeps `Abstracts` under a one-point
  update of `ν` at the fresh symbol.

Memory facts it reads: `quietMem`/`step_quiet_word64` (a plain instruction outside the memory
writers keeps `wordAt 64`), `step_codecopy`, `step_mload_size`, `memory_size_lt_memCap`,
`touched_holds`.

Contract-neutral.
-/

namespace Blanc.Lift.FreePtr

open Jaune Blanc.Lift

/-! ## Memory facts -/

theorem wordAt_of_byteEq {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) (i : Nat) :
    m₁.wordAt i = m₂.wordAt i :=
  Memory.wordAt_eq_of_agreeOn (fun j _ _ => h j)

/-- Memory whose price is below `2 ^ 256` is shorter than `memCap` bytes. -/
theorem memory_size_lt_memCap {m : Machine} (h : Machine.memoryPotential m < 2 ^ 256) :
    m.memory.size < memCap := by
  have hc : calculateMemoryGasCost m.memory.size < 2 ^ 256 := by
    unfold Machine.memoryPotential at h
    omega
  by_contra hn
  have hm := calculateMemoryGasCost_mono (Nat.le_of_not_gt hn)
  have hlarge : 2 ^ 256 ≤ calculateMemoryGasCost memCap := by decide
  omega

/-- **The `touched` facts hold** once the window `[ν a, ν a + len)` ends at or below `memCap`. -/
theorem touched_holds {ν : Nat → U256} {fs : List Fact} {a len : Nat} (hf : AllHold ν fs)
    (h : (ν a).toNat + len ≤ memCap) : AllHold ν (touched fs a len) := by
  intro f hm
  simp only [touched, List.map_cons, List.mem_cons, List.mem_map, List.mem_filterMap] at hm
  rcases hm with rfl | ⟨t, ⟨g, hg, ht⟩, rfl⟩
  · exact ⟨Nat.zero_le _, by omega⟩
  · cases g with
    | le t' a' =>
      by_cases ha : a' = a
      · simp only [ha, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        subst ha
        have hle : (ν t').toNat ≤ (ν a').toNat := hf _ hg
        exact ⟨Nat.zero_le _, by omega⟩
      · simp only [ha, ↓reduceIte, reduceCtorEq] at ht
    | _ => simp only [reduceCtorEq] at ht

theorem step_codecopy {ctx : CallContext} {s s' : Frame.State} {d o sz : U256}
    {rest : List U256} (hs : s.stack = d :: o :: sz :: rest)
    (run : NextOp.Run ctx s (.plain .codecopy) s') :
    s'.stack = rest ∧
      s'.memory = s.memory.write d.toNat (ctx.code.sliceD o.toNat sz.toNat (HaltOp.toUInt8 .stop)) := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest', pushed, hs', _, happ, hout, _⟩ := MemoryRow.step_ok hm
  rcases args with ⟨a, b, c⟩
  change s.stack = a :: b :: c :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, hbc⟩ := List.cons.inj hs'
  obtain ⟨rfl, hcr⟩ := List.cons.inj hbc
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcr
  simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨hmem, hp⟩ := happ
  subst hp
  exact ⟨by rw [withMachine_stack, hout]; rfl,
    by simp only [Frame.State.memory, Frame.State.withMachine_machine, ← hmem]⟩

/-- An `MLOAD` at `i` extends memory over `[i, i + 32)`. -/
theorem step_mload_size {ctx : CallContext} {s s' : Frame.State} {i : U256} {rest : List U256}
    (hs : s.stack = i :: rest) (run : NextOp.Run ctx s (.plain .mload) s') :
    i.toNat + 32 ≤ s'.memory.size := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest', pushed, hs', _, happ, hout, _⟩ := MemoryRow.step_ok hm
  dsimp only [Words.toList] at hs'
  change s.stack = args :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hs'
  simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨hmem, hp⟩ := happ
  subst hp
  simp only [Frame.State.memory, Frame.State.withMachine_machine, ← hmem]
  exact memorySizeAfterAccess_access_le _ _ _ (by decide)

/-- Plain instructions that keep every memory byte: outside the memory family only `EXTCODECOPY`
writes, and inside it only `MLOAD` and `KECCAK256` write nothing. -/
def quietMem (op : PlainOp) : Bool :=
  match PlainOp.family op with
  | .memory _ => decide (op = .keccak256) || decide (op = .mload)
  | .read { target := .account, result := .copyCode _, .. } => false
  | _ => true

/-- **A quiet plain instruction keeps the free-pointer word** (every byte, in fact). -/
theorem step_quiet_word64 {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    (hq : quietMem op = true) (hrun : NextOp.Run ctx s (.plain op) s') :
    s'.memory.wordAt 64 = s.memory.wordAt 64 := by
  by_cases hkec : op = .keccak256
  · subst op
    have hsh : nextShape (.plain .keccak256) = some (.pops 2 true) := rfl
    have hold := nodeRun_shape hsh (fun _ h => by cases h) (NodeRun.of_nextOpRun hrun)
    simp only [Shape.Holds] at hold
    obtain ⟨args, rest, hstk, hlen, _⟩ := hold
    obtain ⟨a, b, rfl⟩ : ∃ a b, args = [a, b] := by
      rcases args with _ | ⟨a, _ | ⟨b, tail⟩⟩
      · cases hlen
      · cases hlen
      · have hnil : tail = [] := List.length_eq_zero_iff.mp (by
          simp only [List.length_cons] at hlen
          omega)
        exact ⟨a, b, by rw [hnil]⟩
    exact wordAt_of_byteEq (step_keccak256 hstk hrun).2.1 64
  by_cases hml : op = .mload
  · subst op
    have hsh : nextShape (.plain .mload) = some (.pops 1 true) := rfl
    have hold := nodeRun_shape hsh (fun _ h => by cases h) (NodeRun.of_nextOpRun hrun)
    simp only [Shape.Holds] at hold
    obtain ⟨args, rest, hstk, hlen, _⟩ := hold
    obtain ⟨a, rfl⟩ : ∃ a, args = [a] := by
      rcases args with _ | ⟨a, _ | ⟨b, tail⟩⟩
      · cases hlen
      · exact ⟨a, rfl⟩
      · simp only [List.length_cons] at hlen; omega
    exact wordAt_of_byteEq (step_mload hstk hrun).2.1 64
  obtain ⟨_, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
  simp only [PlainOp.step, PlainOp.stepCore] at h
  cases hfam : PlainOp.family op with
  | word row =>
    rw [hfam] at h
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
    obtain ⟨_, _, _, _, _, _, hmem, _, _⟩ := WordRow.step_ok hm
    change m.memory.wordAt 64 = s.machine.memory.wordAt 64
    rw [hmem]
  | shuffle row =>
    rw [hfam] at h
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := ShuffleRow.step_ok hm
    rfl
  | memory row =>
    simp only [quietMem, hfam, Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with hq | hq <;> contradiction
  | log row =>
    rw [hfam] at h
    simp only [Family.step, Frame.State.liftLog] at h
    split at h
    · cases h
    · rename_i m log hstep
      cases h
      obtain ⟨_, offset, size, _, _, _, _, _, _, hmem⟩ := LogRow.step_ok hstep
      change m.memory.wordAt 64 = s.machine.memory.wordAt 64
      rw [hmem]
      exact wordAt_of_byteEq (Memory.byteAt_extend _ offset.toNat size.toNat) 64
  | read row =>
    rw [hfam] at h
    cases row with
    | mk available target price result =>
      cases result with
      | copyCode perWord =>
        simp only [quietMem, hfam, Bool.false_eq_true] at hq
      | push read =>
        simp only [Family.step, Frame.State.liftRead] at h
        split at h
        · cases h
        · rename_i m touch hstep
          cases h
          obtain ⟨_, key, popped, hpop, _, _, _, hdone⟩ := ReadRow.step_ok hstep
          simp only [ReadResult.Done] at hdone
          have hmem := congrArg Machine.memory (ReadTarget.pop_ok hpop)
          rw [Frame.State.memory, (Frame.State.applyReadTouch_keeps _ _ _).1,
            Frame.State.withMachine_machine, hdone.2.2]
          change popped.memory.wordAt 64 = s.machine.memory.wordAt 64
          rw [hmem]
  | store kind =>
    cases kind with
    | persistent =>
      rw [hfam] at h
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m touch hstep
        cases h
        obtain ⟨_, _, _, _, _, _, _, _, hmem, _, _, _⟩ := SstoreRow.step_ok hstep
        simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine,
          Frame.State.withMachine_machine, hmem]
    | transient =>
      rw [hfam] at h
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m touch hstep
        cases h
        obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := TstoreRow.step_ok hstep
        simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine,
          Frame.State.withMachine_machine]

/-- Every plain instruction other than the eight memory writers is quiet. -/
theorem quietMem_of_ne {op : PlainOp} (h1 : op ≠ .mstore) (h2 : op ≠ .mstore8)
    (h3 : op ≠ .calldatacopy) (h4 : op ≠ .codecopy) (h5 : op ≠ .returndatacopy)
    (h6 : op ≠ .mcopy) (h7 : op ≠ .extcodecopy) : quietMem op = true := by
  cases op <;> first | rfl | (exfalso; contradiction)

/-! ## The frame relation -/

/-- The checker state `σ` describes the frame state `s` under `ν`. -/
def Abstracts (ν : Nat → U256) (σ : FSt) (s : Frame.State) : Prop :=
  (∃ rest, s.stack = σ.kv.map ν ++ rest) ∧ AllHold ν σ.facts ∧
    (∀ x, σ.fp = some x → s.memory.wordAt 64 = ν x) ∧
    (∀ h, Fact.rdsLe h ∈ σ.facts → s.machine.returnData.length ≤ h)

/-- A good free-pointer value. -/
def FpGood (w : U256) : Prop := fpLo ≤ w.toNat ∧ w.toNat ≤ fpCap

/-- What a step observes: an `MLOAD` of offset `0x40` reads a good free pointer. -/
def FpObs (s : Frame.State) (n : NextOp) : Prop :=
  n = .plain .mload → s.stack.head? = some 64 → FpGood (s.memory.wordAt 64)

theorem forall₂_iff_map {ν : Nat → U256} :
    ∀ {l : List Nat} {S : List U256}, List.Forall₂ (fun x w => ν x = w) l S ↔ S = l.map ν
  | [], [] => ⟨fun _ => rfl, fun _ => .nil⟩
  | [], _ :: _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | x :: l, w :: S => by
    rw [List.forall₂_cons, forall₂_iff_map, List.map_cons, List.cons.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

theorem map_agree {ν ν' : Nat → U256} {l : List Nat} (h : ∀ x ∈ l, ν' x = ν x) :
    l.map ν' = l.map ν :=
  List.map_congr_left h

/-! ## Stack shapes -/

theorem kvShape_pops {ν : Nat → U256} {r k : Nat} {push : Bool} {kv kv' : List Nat}
    {rest args rest0 after : List U256}
    (hk : kvShape r (.pops k push) kv = some kv') (hb : kv.map ν ++ rest = args ++ rest0)
    (hlen : args.length = k) (hafter : if push then ∃ w, after = w :: rest0 else after = rest0)
    (hr : ∀ w, after.head? = some w → push = true → ν r = w) :
    ∃ rest', after = kv'.map ν ++ rest' := by
  simp only [kvShape] at hk
  split at hk
  · rename_i hle
    cases hk
    have hd := congrArg (List.drop k) hb
    rw [List.drop_append_of_le_length (by rw [List.length_map]; exact hle), ← hlen,
      List.drop_left] at hd
    refine ⟨rest, ?_⟩
    cases push with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hafter
      rw [hafter, ← hd, hlen, ← List.map_drop]
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    | true =>
      simp only [↓reduceIte] at hafter
      obtain ⟨w, rfl⟩ := hafter
      have := (hr w rfl rfl).symm
      rw [← hd, this, hlen, ← List.map_drop]
      simp only [↓reduceIte, List.map_cons, List.cons_append, List.nil_append]
  · cases hk

theorem kvShape_dup {ν : Nat → U256} {r i : Nat} {kv kv' : List Nat} {rest after : List U256}
    (hk : kvShape r (.shuffle (.dup i)) kv = some kv')
    (happ : Shuffle.apply (.dup i) (kv.map ν ++ rest) = some after) :
    ∃ rest', after = kv'.map ν ++ rest' := by
  simp only [kvShape] at hk
  cases hx : kv[i]? with
  | none => simp only [hx, Option.map_none, reduceCtorEq] at hk
  | some x =>
    simp only [hx, Option.map_some, Option.some.injEq] at hk
    subst hk
    obtain ⟨hi, hxe⟩ := List.getElem?_eq_some_iff.mp hx
    simp only [Shuffle.apply] at happ
    rw [List.getElem?_append_left (by rw [List.length_map]; exact hi), List.getElem?_map, hx,
      Option.map_some, Option.map_some, Option.some.injEq] at happ
    exact ⟨rest, by rw [← happ]; rfl⟩

theorem list_swap_map_append {α β : Type} (f : α → β) (rest : List β) :
    ∀ {l l' : List α} {i : Nat}, Jaune.List.swap l i = some l' →
      Jaune.List.swap (l.map f ++ rest) i = some (l'.map f ++ rest)
  | [], _, _, h => by cases h
  | x :: xs, l', i, h => by
    simp only [Jaune.List.swap, Option.bind_eq_bind] at h ⊢
    cases hy : xs[i]? with
    | none => simp only [hy, Option.bind_none, reduceCtorEq] at h
    | some y =>
      simp only [hy, Option.bind_some, Option.some.injEq] at h
      subst h
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hy
      simp only [List.map_cons, List.cons_append]
      rw [List.getElem?_append_left (by rw [List.length_map]; exact hi), List.getElem?_map, hy]
      simp only [Option.map_some, Option.bind_some, List.map_set, Option.some.injEq,
        List.cons.injEq, true_and]
      simp only [List.set_append_left, List.length_map, hi]

theorem kvShape_swap {ν : Nat → U256} {r i : Nat} {kv kv' : List Nat} {rest after : List U256}
    (hk : kvShape r (.shuffle (.swap i)) kv = some kv')
    (happ : Shuffle.apply (.swap i) (kv.map ν ++ rest) = some after) :
    ∃ rest', after = kv'.map ν ++ rest' := by
  simp only [kvShape] at hk
  simp only [Shuffle.apply, list_swap_map_append ν rest hk, Option.some.injEq] at happ
  exact ⟨rest, happ.symm⟩



/-- The checker's symbols name the stack after an accepted plain or message step. -/
theorem stack_after {ctx : CallContext} {s s' : Frame.State} {n : NextOp} {sh : Shape}
    {r' : Nat} {kv kv' : List Nat} {μ : Nat → U256} {rest : List U256}
    (hplain : (∃ op, n = .plain op) ∨ (∃ x, n = .message x))
    (hsh : nextShape n = some sh) (hk : kvShape r' sh kv = some kv')
    (hst : s.stack = kv.map μ ++ rest) (run : NextOp.Run ctx s n s')
    (htop : ∀ w, s'.stack.head? = some w → ∀ k, sh = .pops k true → μ r' = w) :
    ∃ rest', s'.stack = kv'.map μ ++ rest' := by
  rcases hplain with ⟨op, rfl⟩ | ⟨x, rfl⟩
  · have hh := nodeRun_shape hsh (fun _ h => by cases h) (NodeRun.of_nextOpRun run)
    cases sh with
    | pops k push =>
      obtain ⟨args, rest0, hb, hlen, hafter⟩ := hh
      exact kvShape_pops hk (hst ▸ hb) hlen hafter
        (fun w hw hp => htop w hw k (by rw [hp]))
    | shuffle sh =>
      cases sh with
      | dup i => exact kvShape_dup hk (hst ▸ hh)
      | swap i => exact kvShape_swap hk (hst ▸ hh)
      | exchange i j => simp only [kvShape, reduceCtorEq] at hk
  · simp only [nextShape, Option.some.injEq] at hsh
    subst hsh
    have hk' := hk
    simp only [kvShape] at hk'
    split at hk'
    · rename_i hle
      have hb : s.stack = (kv.map μ).take (MessageOp.arity x) ++
          ((kv.map μ).drop (MessageOp.arity x) ++ rest) := by
        rw [hst, ← List.append_assoc, List.take_append_drop]
      obtain ⟨w, hw⟩ := messageStackLaw_all ctx.block.rules x rfl hb
        (by rw [List.length_take, List.length_map]; omega) run
      exact kvShape_pops (args := (kv.map μ).take (MessageOp.arity x))
        (rest0 := (kv.map μ).drop (MessageOp.arity x) ++ rest) hk (hst ▸ hb)
        (by rw [List.length_take, List.length_map]; omega)
        (by simp only [↓reduceIte]; exact ⟨w, hw⟩)
        (fun w' hw' _ => htop w' hw' _ rfl)
    · cases hk'

/-! ## The memory effect -/

theorem byteEq_word64 {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) : m₁.wordAt 64 = m₂.wordAt 64 :=
  wordAt_of_byteEq h 64

/-- A write of `bs` at `d` that the checker places apart from the pointer word keeps it. -/
theorem write_keeps_word64 {μ : Nat → U256} {fs : List Fact} {m : Memory} {d : U256} {dsym : Nat}
    {lsym : Nat} {bs : Bytes} (hfa : AllHold μ fs) (hd : μ dsym = d)
    (hlen : bs.length ≤ (μ lsym).toNat)
    (hk : (hi fs lsym = 0 || apartW fs dsym (hi fs lsym)) = true) :
    (m.write d.toNat bs).wordAt 64 = m.wordAt 64 := by
  have hl := le_hi hfa lsym
  rcases Bool.or_eq_true_iff.mp hk with h0 | ha
  · have h0' : hi fs lsym = 0 := of_decide_eq_true h0
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  · have := apartW_sound hfa ha (Nat.le_trans hlen hl)
    rw [hd] at this
    exact Memory.wordAt_write_disjoint _ _ _ _ (by omega)

/-- A message write (`CALL`, `STATICCALL`) to `[oi, oi + os)` that the checker places apart from
the pointer word keeps it. -/
theorem window_keeps_word64 {μ : Nat → U256} {fs : List Fact} {m m' : Memory} {oi os : U256}
    {osym lsym : Nat} (hfa : AllHold μ fs) (ho : μ osym = oi) (hl : μ lsym = os)
    (hlo : m'.AgreeOn 0 oi.toNat m) (hhi : ∀ j, oi.toNat + os.toNat ≤ j → m'.byteAt j = m.byteAt j)
    (hk : (hi fs lsym = 0 || apartW fs osym (hi fs lsym)) = true) :
    m'.wordAt 64 = m.wordAt 64 := by
  have hle := le_hi hfa lsym
  apply Memory.wordAt_eq_of_agreeOn
  intro j hj1 hj2
  rcases Bool.or_eq_true_iff.mp hk with h0 | ha
  · have h0' : hi fs lsym = 0 := of_decide_eq_true h0
    by_cases hj : j < oi.toNat
    · exact hlo j (Nat.zero_le _) hj
    · exact hhi j (by rw [← hl]; omega)
  · have := apartW_sound hfa ha hle
    rw [ho, hl] at this
    rcases this with h | h
    · exact hhi j (by omega)
    · exact hlo j (Nat.zero_le _) (by omega)

/-- **Soundness of `memEff`**: the potential facts hold, the new pointer symbol names the word
after the step, no potential fact is a return-data fact, and an `MLOAD` of `0x40` reads a good
pointer. -/
theorem memEff_sound {ctx : CallContext} {s s' : Frame.State} {n : NextOp} {μ : Nat → U256}
    {fs gas : List Fact} {fp fp' : Option Nat} {kv : List Nat} {rest : List U256}
    (hfa : AllHold μ fs) (hst : s.stack = kv.map μ ++ rest)
    (hfp : ∀ x, fp = some x → s.memory.wordAt 64 = μ x)
    (hpot' : Machine.memoryPotential s'.machine < 2 ^ 256)
    (he : memEff fs fp n kv = some (fp', gas)) (run : NextOp.Run ctx s n s') :
    AllHold μ gas ∧ (∀ x, fp' = some x → s'.memory.wordAt 64 = μ x) ∧
      (∀ h, Fact.rdsLe h ∉ gas) ∧ FpObs s n := by
  have hcap := memory_size_lt_memCap hpot'
  change s'.memory.size < memCap at hcap
  have nottouched : ∀ {a len h}, Fact.rdsLe h ∉ touched fs a len := by
    intro a len h hm
    simp only [touched, List.map_cons, List.mem_cons, List.mem_map, reduceCtorEq, false_or] at hm
    obtain ⟨_, _, h⟩ := hm
    cases h
  unfold memEff at he
  split at he
  · -- MLOAD
    rename_i a kt
    simp only [List.map_cons, List.cons_append] at hst
    have hrun := step_mload hst run
    have hsz := step_mload_size hst run
    have hkeep : s'.memory.wordAt 64 = s.memory.wordAt 64 := byteEq_word64 hrun.2.1
    have hfp' : fp' = fp ∧ gas = touched fs a 32 := by
      split at he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he; exact ⟨he.1.symm, he.2.symm⟩
      · split at he
        · split at he
          · simp only [Option.some.injEq, Prod.mk.injEq] at he; exact ⟨he.1.symm, he.2.symm⟩
          · cases he
        · cases he
    obtain ⟨rfl, rfl⟩ := hfp'
    refine ⟨touched_holds hfa (by omega), fun x hx => by rw [hkeep]; exact hfp x hx,
      fun _ => nottouched, ?_⟩
    intro _ h64
    rw [hst] at h64
    simp only [List.head?_cons, Option.some.injEq] at h64
    by_cases hn64 : not64 fs a = true
    · exact absurd (by rw [h64]; rfl) (not64_sound hfa hn64)
    · simp only [hn64, Bool.false_eq_true, ↓reduceIte] at he
      cases hfx : fp' with
      | none => simp only [hfx, reduceCtorEq] at he
      | some x =>
        simp only [hfx] at he
        split at he
        · rename_i hg
          rw [hfp x hfx]
          exact good_sound hfa hg
        · cases he
  · -- MSTORE
    rename_i a v kt
    simp only [List.map_cons, List.cons_append] at hst
    obtain ⟨_, hmem, _⟩ := step_mstore hst run
    have hsz : (μ a).toNat + 32 ≤ s'.memory.size := by
      rw [hmem]
      exact memory_size_write_ge (bs := (μ v).toBytes) _ _ (List.ne_nil_of_length_pos (by rw [U256.length_toBytes]; decide))
    split at he
    · rename_i h64
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨touched_holds hfa (by omega), ?_, fun _ => nottouched, (fun h => by cases h)⟩
      intro x hx
      split at hx
      · cases hx
        have ha : (μ a).toNat = 64 := constOf_sound hfa h64
        rw [hmem, ha]
        exact Memory.wordAt_write_self _ _ _
      · cases hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨touched_holds hfa (by omega), ?_, fun _ => nottouched, (fun h => by cases h)⟩
      intro x hx
      split at hx
      · rename_i hap
        rw [hmem, Memory.wordAt_write_disjoint _ _ _ _ ?_]
        · exact hfp x hx
        · have := apartW_sound hfa hap (Nat.le_refl 32)
          rw [U256.length_toBytes]
          omega
      · cases hx
  · -- CODECOPY
    rename_i d o l kt
    simp only [List.map_cons, List.cons_append] at hst
    obtain ⟨_, hmem⟩ := step_codecopy hst run
    have hlen := Jaune.ByteArray.length_sliceD ctx.code (μ o).toNat (μ l).toNat (HaltOp.toUInt8 .stop)
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨?_, ?_, ?_, (fun h => by cases h)⟩
    · split
      · rename_i h1
        have := lo_le hfa l
        have hsz : (μ d).toNat + (μ l).toNat ≤ s'.memory.size := by
          rw [hmem]
          have hw := memory_size_write_ge s.memory (μ d).toNat
            (List.ne_nil_of_length_pos (by rw [hlen]; omega))
          rwa [hlen] at hw
        exact touched_holds hfa (by omega)
      · intro f hf; cases hf
    · intro x hx
      split at hx
      · rename_i hk
        rw [hmem, write_keeps_word64 hfa rfl (by rw [hlen]) hk]
        exact hfp x hx
      · cases hx
    · intro h hm
      split at hm
      · exact nottouched hm
      · cases hm
  · -- RETURNDATACOPY
    rename_i d o l kt
    simp only [List.map_cons, List.cons_append] at hst
    obtain ⟨_, hmem, _⟩ := step_returndatacopy hst run
    have hlen : (s.machine.returnData.sliceD (μ o).toNat (μ l).toNat 0).length = (μ l).toNat :=
      List.takeD_length _ _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨?_, ?_, ?_, (fun h => by cases h)⟩
    · split
      · rename_i h1
        have := lo_le hfa l
        have hsz : (μ d).toNat + (μ l).toNat ≤ s'.memory.size := by
          rw [hmem]
          have hw := memory_size_write_ge s.memory (μ d).toNat
            (List.ne_nil_of_length_pos (by rw [hlen]; omega))
          rwa [hlen] at hw
        exact touched_holds hfa (by omega)
      · intro f hf; cases hf
    · intro x hx
      split at hx
      · rename_i hk
        rw [hmem, write_keeps_word64 hfa rfl (by rw [hlen]) hk]
        exact hfp x hx
      · cases hx
    · intro h hm
      split at hm
      · exact nottouched hm
      · cases hm
  · -- CALL
    rename_i g t v ii isz o l kt
    simp only [List.map_cons, List.cons_append] at hst
    obtain ⟨_, hlo, hhi⟩ := step_call hst run
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨fun _ hf => absurd hf List.not_mem_nil, ?_, fun _ => List.not_mem_nil, (fun h => by cases h)⟩
    intro x hx
    split at hx
    · rename_i hk
      rw [window_keeps_word64 hfa rfl rfl hlo hhi hk]
      exact hfp x hx
    · cases hx
  · -- STATICCALL
    rename_i g t ii isz o l kt
    simp only [List.map_cons, List.cons_append] at hst
    obtain ⟨_, hlo, hhi⟩ := step_staticcall_memory hst run
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨fun _ hf => absurd hf List.not_mem_nil, ?_, fun _ => List.not_mem_nil, (fun h => by cases h)⟩
    intro x hx
    split at hx
    · rename_i hk
      rw [window_keeps_word64 hfa rfl rfl hlo hhi hk]
      exact hfp x hx
    · cases hx
  all_goals try simp only [reduceCtorEq] at he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rename_i h1 h2 h3 h4 h5 h6 h7 h8 hmsg hdn hsw hex _ _ _ _ _ _
  refine ⟨fun _ hf => absurd hf List.not_mem_nil, ?_, fun _ => List.not_mem_nil,
    fun h => absurd h h1⟩
  intro x hx
  cases n with
  | plain op =>
    have hq := quietMem_of_ne (op := op) (fun h => h2 (by rw [h])) (fun h => h5 (by rw [h]))
      (fun h => h6 (by rw [h])) (fun h => h3 (by rw [h])) (fun h => h4 (by rw [h]))
      (fun h => h7 (by rw [h])) (fun h => h8 (by rw [h]))
    rw [step_quiet_word64 hq run]
    exact hfp x hx
  | message a => exact absurd rfl (hmsg a)
  | push bs hb =>
    rw [(step_push run).2.1]
    exact hfp x hx
  | dupn a => exact absurd rfl (hdn a)
  | swapn a => exact absurd rfl (hsw a)
  | exchange a => exact absurd rfl (hex a)


/-! ## Unfolding `fstep` -/

/-- The non-push arm of `fstep`, unfolded: the result symbol `r'` is the fresh symbol, except at
the free-pointer `MLOAD`, where it is the pointer's own symbol. -/
theorem fstep_nonpush {bounds : StorageBounds} {n : NextOp} {σ σ' : FSt}
    (hn : ∀ (bs : Bytes) (fits : bs.length ≤ 32), n ≠ .push bs fits)
    (h : fstep n σ bounds = some σ') :
    ∃ sh fp' gas kv' r', nextShape n = some sh ∧ memEff σ.facts σ.fp n σ.kv = some (fp', gas) ∧
      kvShape r' sh σ.kv = some kv' ∧
      (r' = freshSym σ.kv σ.facts σ.fp ∨
        (n = .plain .mload ∧ ∃ x kt, σ.kv = x :: kt ∧ constOf σ.facts x = some 64 ∧
          r' = fp'.getD (freshSym σ.kv σ.facts σ.fp))) ∧
      σ' = ⟨kv', closeLive kv' fp' (opFacts σ.facts n σ.kv (freshSym σ.kv σ.facts σ.fp) ++
        rdsEff σ.facts n (freshSym σ.kv σ.facts σ.fp) ++
        storageEff bounds σ.facts n σ.kv (freshSym σ.kv σ.facts σ.fp) ++ gas ++ rdsKeep n σ.facts), fp'⟩ := by
  have e : fstep n σ bounds = (do
      let sh ← nextShape n
      let r := freshSym σ.kv σ.facts σ.fp
      let (fp', gas) ← memEff σ.facts σ.fp n σ.kv
      let r' := match (generalizing := false) n, σ.kv with
        | .plain .mload, a :: _ => if constOf σ.facts a = some 64 then fp'.getD r else r
        | _, _ => r
      let kv' ← kvShape r' sh σ.kv
      some (⟨kv', closeLive kv' fp'
        (opFacts σ.facts n σ.kv r ++ rdsEff σ.facts n r ++
          storageEff bounds σ.facts n σ.kv r ++ gas ++ rdsKeep n σ.facts), fp'⟩ : FSt)) := by
    cases n with
    | push bs fits => exact (hn bs fits rfl).elim
    | _ => rfl
  rw [e] at h
  cases hs : nextShape n with
  | none => simp only [hs, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
  | some sh =>
    cases he : memEff σ.facts σ.fp n σ.kv with
    | none => simp only [hs, he, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
        reduceCtorEq] at h
    | some p =>
      obtain ⟨fp', gas⟩ := p
      simp only [hs, he, Option.bind_eq_bind, Option.bind_some] at h
      generalize hr' : (match (generalizing := false) n, σ.kv with
        | .plain .mload, a :: _ =>
          if constOf σ.facts a = some 64 then fp'.getD (freshSym σ.kv σ.facts σ.fp)
          else freshSym σ.kv σ.facts σ.fp
        | _, _ => freshSym σ.kv σ.facts σ.fp) = r' at h
      cases hk : kvShape r' sh σ.kv with
      | none => simp only [hk, Option.bind_none, reduceCtorEq] at h
      | some kv' =>
        simp only [hk, Option.bind_some, Option.some.injEq] at h
        refine ⟨sh, fp', gas, kv', r', rfl, rfl, hk, ?_, h.symm⟩
        subst hr'
        split
        · rename_i x kt hkv
          split
          · exact Or.inr ⟨rfl, x, kt, hkv, ‹_›, rfl⟩
          · exact Or.inl rfl
        · exact Or.inl rfl


/-! ## Return-data facts -/

theorem rdsLe_not_mem_opFacts {fs : List Fact} {n : NextOp} {kv : List Nat} {r h : Nat} :
    Fact.rdsLe h ∉ opFacts fs n kv r := by
  unfold opFacts
  split <;> (try split) <;> simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, not_false_eq_true]

theorem rdsLe_not_mem_rdsEff {fs : List Fact} {n : NextOp} {r h : Nat} :
    Fact.rdsLe h ∉ rdsEff fs n r := by
  unfold rdsEff
  split <;> simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, not_false_eq_true]

/-- The table describes the recipient's storage at the current step, even after a call. -/
def StorageOk (bounds : StorageBounds) (ctx : CallContext) (s : Frame.State) : Prop :=
  ∀ (k : U256) h, bounds.lookup k.toNat = some h →
    ((Jaune.State.get s.world.state ctx.recipient).storage.get k).toNat ≤ h

theorem storageEff_holds {ctx : CallContext} {s s' : Frame.State} {n : NextOp} {fs : List Fact}
    {ν : Nat → U256} {r : Nat} {kv : List Nat} {rest : List U256} {bounds : StorageBounds}
    (hb : StorageOk bounds ctx s) (hfa : AllHold ν fs) (hst : s.stack = kv.map ν ++ rest)
    (run : NextOp.Run ctx s n s') (hν : ν r = s'.stack.headD 0) :
    AllHold ν (storageEff bounds fs n kv r) := by
  intro f hf
  unfold storageEff at hf
  split at hf
  · rename_i x xs
    split at hf
    · rename_i k hk
      split at hf
      · rename_i h hh
        simp only [List.mem_singleton] at hf
        subst hf
        simp only [List.map_cons, List.cons_append] at hst
        refine ⟨Nat.zero_le _, ?_⟩
        rw [hν, (step_sload hst run).1, List.headD_cons]
        exact hb (ν x) h (by rw [constOf_sound hfa hk]; exact hh)
      · cases hf
    · cases hf
  · cases hf

theorem rdsLe_not_mem_storageEff {fs : List Fact} {n : NextOp} {kv : List Nat} {r h : Nat}
    {bounds : StorageBounds} : Fact.rdsLe h ∉ storageEff bounds fs n kv r := by
  unfold storageEff
  split <;> (try split) <;> (try split) <;> simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, not_false_eq_true]

theorem rdsOf_mem {fs : List Fact} {h : Nat} (hs : rdsOf fs = some h) : Fact.rdsLe h ∈ fs := by
  unfold rdsOf at hs
  obtain ⟨f, hf, hfh⟩ := List.exists_of_findSome?_eq_some hs
  cases f <;> simp only [reduceCtorEq, Option.some.injEq] at hfh
  subst hfh
  exact hf

/-- What `RETURNDATASIZE` learns holds once `r` names its result. -/
theorem rdsEff_holds {ctx : CallContext} {s s' : Frame.State} {n : NextOp} {fs : List Fact}
    {ν : Nat → U256} {r : Nat}
    (hrd : ∀ h, Fact.rdsLe h ∈ fs → s.machine.returnData.length ≤ h)
    (run : NextOp.Run ctx s n s') (hν : ν r = s'.stack.headD 0) :
    AllHold ν (rdsEff fs n r) := by
  unfold rdsEff
  split
  · rename_i h hs
    intro f hf
    simp only [List.mem_singleton] at hf
    subst hf
    have hst := (step_returndatasize run).1
    refine ⟨Nat.zero_le _, ?_⟩
    rw [hν, hst, List.headD_cons, U256.toNat_toU256]
    exact Nat.le_trans (Nat.mod_le _ _) (hrd h (rdsOf_mem hs))
  · intro f hf
    cases hf


theorem rdsKeep_holds {μ : Nat → U256} {fs : List Fact} {n : NextOp} (h : AllHold μ fs) :
    AllHold μ (rdsKeep n fs) := by
  unfold rdsKeep
  split
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · trivial
    · exact h f (List.mem_of_mem_filter hf)
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · trivial
    · exact h f (List.mem_of_mem_filter hf)
  · exact AllHold.filter _ h
  · exact h

/-- Every return-data fact after the step bounds the buffer: `CALL` and `STATICCALL` leave fewer
than `memCap` bytes, other message operations forget the bound, and other instructions keep the
buffer. -/
theorem rdsKeep_rds {ctx : CallContext} {s s' : Frame.State} {n : NextOp} {fs : List Fact}
    {h : Nat} (hn : ctx.block.rules.stateGas = none)
    (hpot : Machine.memoryPotential s.machine < 2 ^ 256)
    (hrd : ∀ h, Fact.rdsLe h ∈ fs → s.machine.returnData.length ≤ h)
    (run : NextOp.Run ctx s n s') (hm : Fact.rdsLe h ∈ rdsKeep n fs) :
    s'.machine.returnData.length ≤ h := by
  unfold rdsKeep at hm
  split at hm
  · rcases List.mem_cons.mp hm with he | hm
    · cases he
      have : s'.machine.returnData.length < 2 ^ 160 :=
        step_call_returnData_lt_of_potential hn hpot run
      unfold memCap
      omega
    · exact Bool.noConfusion (List.mem_filter.mp hm).2
  · rcases List.mem_cons.mp hm with he | hm
    · cases he
      have : s'.machine.returnData.length < 2 ^ 160 :=
        step_staticcall_returnData_lt hn hpot run
      unfold memCap
      omega
    · exact Bool.noConfusion (List.mem_filter.mp hm).2
  · exact Bool.noConfusion (List.mem_filter.mp hm).2
  · rename_i hnm
    rw [NextOp.Run.returnData_eq (fun x hx => hnm x hx) run]
    exact hrd h hm

/-! ## One step -/

/-- **One accepted step of the free-pointer walk is sound.** -/
theorem fstep_sound {bounds : StorageBounds} {ctx : CallContext} {s s' : Frame.State} {n : NextOp} {σ σ' : FSt}
    {ν : Nat → U256} (hn : ctx.block.rules.stateGas = none)
    (hpot : Machine.memoryPotential s.machine < 2 ^ 256)
    (hpot' : Machine.memoryPotential s'.machine < 2 ^ 256)
    (hb : StorageOk bounds ctx s) (habs : Abstracts ν σ s)
    (hf : fstep n σ bounds = some σ') (run : NextOp.Run ctx s n s') :
    FpObs s n ∧ ∃ ν', Abstracts ν' σ' s' := by
  obtain ⟨⟨rest, hst⟩, hfa, hfp, hrd⟩ := habs
  have hkv : ∀ x ∈ σ.kv, x ≠ freshSym σ.kv σ.facts σ.fp :=
    fun x hx => Nat.ne_of_lt (lt_freshSym_kv hx)
  have hfpr : ∀ x, σ.fp = some x → x ≠ freshSym σ.kv σ.facts σ.fp :=
    fun x hx => Nat.ne_of_lt (lt_freshSym_fp hx)
  have hmsg : ∀ x, n = .message x → x = .call ∨ x = .staticcall := by
    intro x hx
    subst hx
    cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hf
  by_cases hpush : ∃ bs fits, n = .push bs fits
  · obtain ⟨bs, fits, rfl⟩ := hpush
    simp only [fstep, Option.some.injEq] at hf
    subst hf
    obtain ⟨hst', hmem, -⟩ := step_push run
    have hrd' := NextOp.Run.returnData_eq (fun _ h => by cases h) run
    refine ⟨(fun h => by cases h), Function.update ν (freshSym σ.kv σ.facts σ.fp) bs.toU256,
      ⟨rest, ?_⟩, ?_, ?_, ?_⟩
    · rw [hst', hst, List.map_cons, Function.update_self, List.cons_append,
        map_agree (ν := ν) (ν' := Function.update ν (freshSym σ.kv σ.facts σ.fp) bs.toU256)
          (fun x hx => Function.update_of_ne (hkv x hx) _ _)]
    · intro f hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp only [Fact.Holds, Function.update_self]
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · exact AllHold.update freshSym_not_mem_syms hfa f hm
    · intro x hx
      rw [Function.update_of_ne (hfpr x hx), hmem]
      exact hfp x hx
    · intro h hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm
      · rw [hrd']
        exact hrd h hm
  · have hn' : ∀ (bs : Bytes) (fits : bs.length ≤ 32), n ≠ .push bs fits :=
      fun bs fits h => hpush ⟨bs, fits, h⟩
    obtain ⟨sh, fp', gas, kv', r', hsh, he, hk, hr', rfl⟩ := fstep_nonpush hn' hf
    have hplain : (∃ op, n = .plain op) ∨ (∃ x, n = .message x) := by
      cases n with
      | plain op => exact Or.inl ⟨op, rfl⟩
      | message x => exact Or.inr ⟨x, rfl⟩
      | push bs fits => exact absurd rfl (hn' bs fits)
      | dupn _ => cases he
      | swapn _ => cases he
      | exchange _ => cases he
    let r := freshSym σ.kv σ.facts σ.fp
    let w := s'.stack.headD 0
    let ν' := Function.update ν r w
    have hag : ∀ x, x ≠ r → ν' x = ν x := fun x hx => Function.update_of_ne hx _ _
    have hst₁ : s.stack = σ.kv.map ν' ++ rest := by
      rw [hst, map_agree (fun x hx => hag x (hkv x hx))]
    have hfa₁ : AllHold ν' σ.facts := AllHold.update freshSym_not_mem_syms hfa
    have hfp₁ : ∀ x, σ.fp = some x → s.memory.wordAt 64 = ν' x := fun x hx => by
      rw [hag x (hfpr x hx)]; exact hfp x hx
    obtain ⟨hgas, hfp', hgasrd, hobs⟩ := memEff_sound hfa₁ hst₁ hfp₁ hpot' he run
    have hw : ∀ w0, s'.stack.head? = some w0 → ν' r = w0 := by
      intro w0 h0
      simp only [ν', Function.update_self, w]
      cases hs' : s'.stack with
      | nil => rw [hs'] at h0; cases h0
      | cons a t => rw [hs'] at h0; simp only [List.head?_cons, Option.some.injEq] at h0; exact h0
    have hstk : ∃ rest', s'.stack = kv'.map ν' ++ rest' := by
      apply stack_after hplain hsh hk hst₁ run
      intro w0 h0 _ _
      rcases hr' with rfl | ⟨rfl, x, kt, hkx, h64, rfl⟩
      · exact hw w0 h0
      · cases hfx : fp' with
        | none => exact hw w0 h0
        | some y =>
          simp only [Option.getD_some]
          rw [← hfp' y hfx]
          have hst2 : s.stack = ν' x :: (kt.map ν' ++ rest) := by rw [hst₁, hkx]; rfl
          obtain ⟨hs2, hbe, _⟩ := step_mload hst2 run
          rw [hs2, List.head?_cons, Option.some.injEq, constOf_sound hfa₁ h64] at h0
          rw [← h0]
          exact byteEq_word64 hbe
    refine ⟨hobs, ν', hstk, ?_, hfp', ?_⟩
    · apply AllHold.closeLive
      refine AllHold.append (AllHold.append (AllHold.append (AllHold.append ?_ ?_) ?_) hgas) (rdsKeep_holds hfa₁)
      · by_cases hne : opFacts σ.facts n σ.kv r = []
        · rw [hne]
          intro f hf
          cases hf
        · obtain ⟨w0, h0⟩ : ∃ w0, s'.stack.head? = some w0 := by
            obtain ⟨k, rfl⟩ : ∃ k, sh = .pops k true := by
              unfold opFacts at hne
              split at hne <;> first
                | exact absurd rfl hne
                | exact ⟨_, Option.some.inj (hsh.symm.trans rfl)⟩
            simp only [kvShape] at hk
            split at hk
            · cases hk
              obtain ⟨rest', h'⟩ := hstk
              exact ⟨ν' r', by rw [h']; rfl⟩
            · cases hk
          have hw0 : w = w0 := by
            have := hw w0 h0
            simpa only [ν', Function.update_self] using this
          have := opFacts_sound hfa (fun h => hkv r h rfl) (forall₂_iff_map.mpr rfl) hst run h0
          rw [← hw0] at this
          exact this
      · exact rdsEff_holds hrd run (Function.update_self _ _ _)
      · exact storageEff_holds hb hfa₁ hst₁ run (Function.update_self _ _ _)
    · intro h hm
      have hm := closeLive_sub hm
      simp only [List.mem_append] at hm
      rcases hm with (((hm | hm) | hm) | hm) | hm
      · exact absurd hm rdsLe_not_mem_opFacts
      · exact absurd hm rdsLe_not_mem_rdsEff
      · exact absurd hm rdsLe_not_mem_storageEff
      · exact absurd hm (hgasrd h)
      · exact rdsKeep_rds hn hpot hrd run hm

end Blanc.Lift.FreePtr
