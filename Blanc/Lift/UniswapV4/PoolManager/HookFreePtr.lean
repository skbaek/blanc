import Blanc.Lift.UniswapV4.PoolManager.HookFreePtrData3
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRead
import Blanc.Lift.Transfer

/-!
# Free-pointer and stack-pointer invariants on the manager spine

Certifies, on every run of a manager frame (no `Stops` / `Frame.rawFinished` premise) with
spine memory potentials below `2 ^ 63`:

- `memWatch_of_reachesHook`: every spine node `x` that can still reach `0x3f25` satisfies
  `MemWatchNode x`.
- `memWatch_ge140`: at every watched hook/builder PC (`0x3f25`, hook dispatchers, and packet
  builders), `0x140 ≤ (x.start.state.memory.wordAt 64).toNat < 2 ^ 64`.
- `memWatch_const_at`: recovers pinned `keyPtr = 0xa0` and `hookPtr = 0x120` stack constants.
- `memWatch_data_ge140`: at `0x3f25`, `0x140 ≤ data.toNat < 2 ^ 64`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-! ### Concrete semantics of `PtrMode`, `VBound`, `FCond`, and `FVal` -/

def PtrMode.Matches : PtrMode → Memory → Prop
  | .any, _ => True
  | .eqA0, M => M.wordAt 64 = Nat.toU256 0xa0
  | .geA0, M => 0xa0 ≤ (M.wordAt 64).toNat ∧ (M.wordAt 64).toNat < pow2_64
  | .ge140, M => 0x140 ≤ (M.wordAt 64).toNat ∧ (M.wordAt 64).toNat < pow2_64

def VBound.Matches : VBound → U256 → Prop
  | .bot, _ => False
  | .const n, w => w.toNat = n
  | .ge140 s, w => 0x140 ≤ w.toNat ∧ w.toNat < pow2_64 + s
  | .geA0 s, w => 0xa0 ≤ w.toNat ∧ w.toNat < pow2_64 + s
  | .ge96 s, w => 96 ≤ w.toNat ∧ w.toNat < pow2_64 + s
  | .unk, _ => True

def FCond.Matches (env : Nat → U256) : FCond → U256 → Prop
  | .none, _ => True
  | .ltOld i is140, w => w = 0 → i ≠ 0 ∧ (if is140 then 0x140 else 0xa0) ≤ (env i).toNat
  | .gt64 i, w => w = 0 → i ≠ 0 ∧ (env i).toNat < pow2_64
  | .both i is140, w => w = 0 →
      i ≠ 0 ∧ (if is140 then 0x140 else 0xa0) ≤ (env i).toNat ∧ (env i).toNat < pow2_64

def FVal.Matches (env : Nat → U256) (v : FVal) (w : U256) : Prop :=
  v.bound.Matches w ∧ (v.id = 0 ∨ w = env v.id) ∧ FCond.Matches env v.cond w

def FCond.IdBelow (bound : Nat) : FCond → Prop
  | .none => True
  | .ltOld i _ => i < bound
  | .gt64 i => i < bound
  | .both i _ => i < bound

def IdsBelow (bound : Nat) (st : List FVal) : Prop :=
  ∀ v ∈ st, v.id < bound ∧ v.cond.IdBelow bound

abbrev StackMatches (env : Nat → U256) (st : List FVal) (S : List U256) : Prop :=
  List.Forall₂ (FVal.Matches env) st S

/-- Concrete memory and stack watch invariant established at every live node reaching `0x3f25`. -/
def MemWatchNode (x : Frame.Run.Node) : Prop :=
  ∃ ptr env st S base,
    ptr.Matches x.start.state.memory ∧
    x.start.state.stack = S ++ base ∧
    StackMatches env st S ∧
    watchPcOk x.start.pc ptr st = true

/-- A spine node `x` can still reach a hook helper call entry at `0x3f25`. -/
def ReachesHookCall (x : Frame.Run.Node) : Prop :=
  ∃ target ∈ Frame.Run.spine x.run, target.start.pc = 0x3f25

private theorem ptrMode_eq_of_le {m1 m2 : PtrMode} {M : Memory}
    (h : PtrMode.le m1 m2 = true) (hm : m1.Matches M) : m2.Matches M := by
  cases m1 <;> cases m2 <;> simp only [PtrMode.le, Bool.false_eq_true] at h
  · exact hm
  · trivial
  · exact hm
  · rw [PtrMode.Matches] at hm
    rw [hm, U256.toNat_toU256_of_lt (by decide)]
    exact ⟨by decide, by decide⟩
  · trivial
  · exact hm
  · trivial
  · exact ⟨Nat.le_trans (by decide) hm.1, hm.2⟩
  · exact hm

private theorem ptrMode_wordAt_geA0 {ptr : PtrMode} {M : Memory}
    (hne : ptr ≠ .any) (h : ptr.Matches M) :
    0xa0 ≤ (M.wordAt 64).toNat ∧ (M.wordAt 64).toNat < pow2_64 := by
  cases ptr with
  | any => exact absurd rfl hne
  | eqA0 =>
    rw [PtrMode.Matches] at h
    rw [h, U256.toNat_toU256_of_lt (by decide)]
    exact ⟨by decide, by decide⟩
  | geA0 => exact h
  | ge140 => exact ⟨Nat.le_trans (by decide) h.1, h.2⟩

private theorem vbound_le_sound {b1 b2 : VBound} {w : U256}
    (hle : VBound.le b1 b2 = true) (hw : b1.Matches w) : b2.Matches w := by
  cases b1 <;> cases b2 <;> simp only [VBound.le, VBound.Matches, beq_iff_eq, decide_eq_true_eq,
    Bool.false_eq_true] at hle hw ⊢
  all_goals first | exact False.elim hw | trivial | subst hw; exact hle | exact ⟨by omega, by omega⟩

private theorem vbound_jumps_sound {b : VBound} {w : U256} (hw : b.Matches w) :
    (b.jumps? = some true → w ≠ 0) ∧ (b.jumps? = some false → w = 0) := by
  cases b with
  | const c =>
    simp only [VBound.jumps?, Option.some.injEq, bne_iff_ne, ne_eq, Bool.false_eq_true]
    rw [VBound.Matches] at hw
    constructor
    · intro hnz h0; rw [h0, show (0 : U256).toNat = 0 from rfl] at hw; exact hnz hw.symm
    · intro h0
      have h0' : c = 0 := Classical.byContradiction h0
      rw [h0'] at hw
      exact WordBits.toNat_eq_zero.mp hw
  | bot | ge140 _ | geA0 _ | ge96 _ | unk =>
    simp only [VBound.jumps?, reduceCtorEq, false_implies, and_self]

private theorem stackBoundLe_sound {bs1 bs2 : List VBound} {S : List U256}
    (hle : stackBoundLe bs1 bs2 = true) (hm : List.Forall₂ VBound.Matches bs1 S) :
    List.Forall₂ VBound.Matches bs2 S := by
  simp only [stackBoundLe, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hle
  obtain ⟨hlen, hall⟩ := hle
  rw [List.forall₂_iff_get] at hm ⊢
  refine ⟨by rw [← hlen, hm.1], fun i h1 h2 => ?_⟩
  have h1' : i < bs1.length := by omega
  have hp := hall (bs1[i], bs2[i]) (List.mem_iff_getElem?.mpr ⟨i, by
    rw [List.getElem?_zip, List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h1]; rfl⟩)
  exact vbound_le_sound hp (hm.2 i h1' h2)

private theorem forall₂_fval_to_vbound {env : Nat → U256} {st : List FVal} {S : List U256}
    (hm : StackMatches env st S) :
    List.Forall₂ VBound.Matches (st.map FVal.bound) S := by
  induction hm with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.1 ih

private theorem forall₂_vbound_to_fval (env : Nat → U256) {bs : List VBound} {S : List U256}
    (hm : List.Forall₂ VBound.Matches bs S) :
    StackMatches env (bs.map fun b => ⟨b, 0, .none⟩) S := by
  induction hm with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h, .inl rfl, trivial⟩ ih

private theorem forall₂_init_fval {bs : List VBound} {S : List U256}
    (hm : List.Forall₂ VBound.Matches bs S) :
    ∃ env : Nat → U256,
      StackMatches env ((List.zip bs (List.range bs.length)).map fun p => ⟨p.1, p.2 + 1, .none⟩) S := by
  refine ⟨fun i => S.getD (i - 1) 0, ?_⟩
  rw [List.forall₂_iff_get] at hm ⊢
  have hlen : ((List.zip bs (List.range bs.length)).map fun p => (⟨p.1, p.2 + 1, .none⟩ : FVal)).length =
      bs.length := by
    rw [List.length_map, List.length_zip, List.length_range, Nat.min_self]
  refine ⟨by rw [hlen, hm.1], fun i h1 h2 => ?_⟩
  have hi : i < bs.length := by omega
  have hget : ((List.zip bs (List.range bs.length)).map fun p => (⟨p.1, p.2 + 1, .none⟩ : FVal))[i] =
      ⟨bs[i], i + 1, .none⟩ := by
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
  rw [hget]
  refine ⟨hm.2 i hi h2, .inr ?_, trivial⟩
  simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem idsBelow_init (bs : List VBound) :
    IdsBelow (bs.length + 1) ((List.zip bs (List.range bs.length)).map fun p => ⟨p.1, p.2 + 1, .none⟩) := by
  intro v hv
  simp only [List.mem_map, List.mem_zip, List.mem_range] at hv
  obtain ⟨⟨b, idx⟩, hmem, rfl⟩ := hv
  obtain ⟨i, hi, hpair⟩ := List.mem_iff_getElem?.mp hmem
  rw [List.getElem?_zip, List.getElem?_range] at hpair
  cases hbi : bs[i]? with
  | none => rw [hbi] at hpair; cases hpair
  | some b0 =>
    rw [hbi] at hpair
    split at hpair
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at hpair
      have hi_len : i < bs.length := (List.getElem?_eq_some_iff.mp hbi).1
      rw [← hpair.2]
      exact ⟨by omega, trivial⟩
    · cases hpair

private theorem idsBelow_mono {m n : Nat} (hmn : m ≤ n) {st : List FVal} (h : IdsBelow m st) :
    IdsBelow n st := by
  intro v hv
  obtain ⟨h1, h2⟩ := h v hv
  refine ⟨by omega, ?_⟩
  cases hc : v.cond <;> rw [hc] at h2 <;> simp only [FCond.IdBelow] at h2 ⊢
  all_goals first | trivial | omega

private theorem fcond_update {env : Nat → U256} {bound : Nat} {c : FCond} {w wnew : U256}
    (hc : FCond.IdBelow bound c) (hm : FCond.Matches env c w) :
    FCond.Matches (fun j => if j = bound then wnew else env j) c w := by
  cases c with
  | none => trivial
  | ltOld i is140 =>
    intro hw
    have hne : i ≠ bound := Nat.ne_of_lt hc
    simpa only [FCond.Matches, if_neg hne] using hm hw
  | gt64 i =>
    intro hw
    have hne : i ≠ bound := Nat.ne_of_lt hc
    simpa only [FCond.Matches, if_neg hne] using hm hw
  | both i is140 =>
    intro hw
    have hne : i ≠ bound := Nat.ne_of_lt hc
    simpa only [FCond.Matches, if_neg hne] using hm hw

private theorem stackMatches_update {env : Nat → U256} {bound : Nat} {st : List FVal} {S : List U256}
    (wnew : U256) (hids : IdsBelow bound st) (hm : StackMatches env st S) :
    StackMatches (fun j => if j = bound then wnew else env j) st S := by
  induction hm with
  | nil => exact .nil
  | @cons v w vs ws hvw hrest ih =>
    have hv := hids v (List.mem_cons_self)
    have hvs : IdsBelow bound vs := fun u hu => hids u (List.mem_cons_of_mem _ hu)
    refine .cons ⟨hvw.1, ?_, fcond_update hv.2 hvw.2.2⟩ (ih hvs)
    rcases hvw.2.1 with h0 | hw
    · exact .inl h0
    · exact .inr (by rw [if_neg (Nat.ne_of_lt hv.1)]; exact hw)

private theorem addBound_sound {b1 b2 : VBound} {w1 w2 : U256}
    (h1 : b1.Matches w1) (h2 : b2.Matches w2) : (addBound b1 b2).Matches (w1 + w2) := by
  have hpow : pow2_64 = 2 ^ 64 := by decide
  cases b1 <;> cases b2 <;> simp only [addBound, VBound.Matches] at h1 h2 ⊢
  all_goals first
    | trivial
    | (split
       · rename_i hc
         rw [decide_eq_true_eq] at hc
         rw [WordBits.toNat_add_lt w1 w2 (by rw [h1, h2]; have : pow2_64 < 2 ^ 256 := by decide; omega), h1, h2]
       · trivial)
    | (split
       · rename_i hc
         rw [decide_eq_true_eq] at hc
         have hlt : w1.toNat + w2.toNat < 2 ^ 256 := by
           have : pow2_64 + 4096 + 4096 < 2 ^ 256 := by decide
           omega
         rw [WordBits.toNat_add_lt w1 w2 hlt]
         exact ⟨by omega, by omega⟩
       · trivial)

private theorem upgradeFVal_sound {env : Nat → U256} {cid : Nat} {is140 : Bool}
    (hcid : cid ≠ 0 ∧ (if is140 then 0x140 else 0xa0) ≤ (env cid).toNat ∧ (env cid).toNat < pow2_64)
    {v : FVal} {w : U256} (hv : FVal.Matches env v w) :
    FVal.Matches env (upgradeFVal cid is140 v) w := by
  simp only [upgradeFVal]
  split
  · rename_i heq
    have hid : v.id = cid := beq_iff_eq.mp heq
    have hw : w = env cid := by
      rcases hv.2.1 with h0 | hw
      · exact absurd (hid ▸ h0) hcid.1
      · exact hw
    refine ⟨?_, hv.2.1, hv.2.2⟩
    split
    · rename_i hle
      simp only [Bool.or_eq_true, beq_iff_eq] at hle
      rcases hle with rfl | h140
      · rw [hw]; exact ⟨hcid.2.1, hcid.2.2⟩
      · have hbound := vbound_le_sound h140 hv.1
        rw [VBound.Matches] at hbound ⊢
        rw [hw]
        exact ⟨hbound.1, hcid.2.2⟩
    · rename_i hnot
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnot
      have hf : is140 = false := Bool.eq_false_iff.mpr hnot.1
      rw [hf] at hcid
      rw [hw]
      exact ⟨hcid.2.1, hcid.2.2⟩
  · exact hv

private theorem stackMatches_upgrade {env : Nat → U256} {cid : Nat} {is140 : Bool}
    (hcid : cid ≠ 0 ∧ (if is140 then 0x140 else 0xa0) ≤ (env cid).toNat ∧ (env cid).toNat < pow2_64)
    {st : List FVal} {S : List U256} (hm : StackMatches env st S) :
    StackMatches env (st.map (upgradeFVal cid is140)) S := by
  induction hm with
  | nil => exact .nil
  | cons h _ ih => exact .cons (upgradeFVal_sound hcid h) ih

private theorem stackMatches_ids_upgrade {bound cid : Nat} {is140 : Bool} {st : List FVal}
    (h : IdsBelow bound st) : IdsBelow bound (st.map (upgradeFVal cid is140)) := by
  intro v hv
  rw [List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨h1, h2⟩ := h u hu
  simp only [upgradeFVal]
  split <;> exact ⟨h1, h2⟩

/-! ### Memory-word `64` preservation and `stepFVal` soundness -/

private theorem wordAt64_eq_of_agreeOn {M N : Memory} (h : M.AgreeOn 64 96 N) :
    M.wordAt 64 = N.wordAt 64 :=
  Memory.wordAt_eq_of_agreeOn h

private theorem step_safeNoMemWrite_memory {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    (hsafe : isSafeNoMemWrite (.plain op) = true) (hrun : NextOp.Run ctx s (.plain op) s') :
    s'.memory.wordAt 64 = s.memory.wordAt 64 := by
  by_cases hkec : op = .keccak256
  · subst hkec
    obtain ⟨sh, hsh⟩ := show ∃ sh, nextShape (.plain .keccak256) = some sh from ⟨.pops 2 true, rfl⟩
    have hold := nodeRun_shape hsh (fun _ h => by cases h) (NodeRun.of_nextOpRun hrun)
    obtain ⟨args, rest, hstk, hlen, -⟩ := hold
    rcases args with _ | ⟨a, _ | ⟨b, _ | c⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen
    · cases hlen
    · cases hlen
    · exact Memory.wordAt_eq_of_byteEq (step_keccak256 hstk hrun).2.1 64
  · obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
    simp only [PlainOp.run, PlainOp.runCore] at h
    have hnotMem : ∀ row, PlainOp.family op ≠ .memory row := by
      intro row hfam
      simp only [isSafeNoMemWrite, hkec] at hsafe
      cases op <;> simp only [PlainOp.family, reduceCtorEq] at hfam
      all_goals simp only [PlainOp.family] at hsafe
      all_goals try cases hsafe
      all_goals exact hkec rfl
    cases hfam : PlainOp.family op with
    | word row =>
      rw [hfam] at h; obtain ⟨m, -, rfl⟩ := liftMachine_ok h; rfl
    | shuffle row =>
      rw [hfam] at h; obtain ⟨m, -, rfl⟩ := liftMachine_ok h; rfl
    | memory row => exact absurd hfam (hnotMem row)
    | log row =>
      rw [hfam] at h
      have hk := Frame.State.liftLog_keeps s (row.step ctx s.machine)
      change s.liftLog (row.step ctx s.machine) = .ok s' at h
      rw [h] at hk; rw [hk.1]
    | read row =>
      rw [hfam] at h
      have hk := Frame.State.liftRead_keeps ctx.block.rules
        (row.step ctx.block.rules ctx s.readView) s
      change s.liftRead ctx.block.rules (row.step ctx.block.rules ctx s.readView) = .ok s' at h
      rw [h] at hk; rw [hk.1]
    | store kind =>
      cases kind with
      | persistent =>
        rw [hfam] at h
        simp only [Family.run, Frame.State.liftStore] at h
        split at h
        · cases h
        · rename_i m touch ht
          cases h
          have hmem : (s.withMachine m).memory = s.memory := by
            have := SstoreRow.step_ok ht
            exact this.2.2.2.2.2.2.1
          simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine, hmem]
      | transient =>
        rw [hfam] at h
        simp only [Family.run, Frame.State.liftStore] at h
        split at h
        · cases h
        · rename_i m touch ht
          cases h
          have hmem : (s.withMachine m).memory = s.memory := (TstoreRow.step_ok ht).2.2.2.2.2.1
          simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine, hmem]

private theorem step_staticcall_memory {ctx : CallContext} {s s' : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hrun : NextOp.Run ctx s (.message .staticcall) s') :
    (∃ flag, s'.stack = flag :: rest) ∧
      s'.memory.AgreeOn 0 oi.toNat s.memory ∧
      (∀ j, oi.toNat + os.toNat ≤ j → s'.memory.byteAt j = s.memory.byteAt j) := by
  obtain ⟨hstack, bytes, hlen, hmem⟩ := NextOp.staticcall_run_effects hs hrun
  refine ⟨hstack, ?_, ?_⟩
  · intro j _ hj2
    rw [hmem, Memory.byteAt_write_of_lt hj2, Memory.byteAt_extends]
  · intro j hj
    rw [hmem, Memory.byteAt_write_of_ge (by omega), Memory.byteAt_extends]

private theorem stepFVal_sound {curIdx pc : Nat} {n : NextOp} {st st' : List FVal}
    {ptr ptr' : PtrMode} {nextId nextId' : Nat} {env : Nat → U256}
    {nd nx : Frame.Run.Node} {S base : List U256}
    (h139 : curIdx = 139 → n ≠ .plain .mstore) (h139rd : curIdx = 139 → n ≠ .plain .returndatacopy)
    (h44 : curIdx ≠ 44)
    (hstep : stepFVal curIdx pc n st ptr nextId = some (st', ptr', nextId'))
    (hids : IdsBelow nextId st) (hm : StackMatches env st S) (hst : nd.start.state.stack = S ++ base)
    (hptr : ptr.Matches nd.start.state.memory)
    (hrun : NextOp.Run nd.start.context nd.start.state n nx.start.state)
    (hpot : Machine.memoryPotential nx.start.state.machine < 2 ^ 63) :
    ∃ env' S', nx.start.state.stack = S' ++ base ∧
      IdsBelow nextId' st' ∧ StackMatches env' st' S' ∧ ptr'.Matches nx.start.state.memory := by
  cases n with
  | push bs hb =>
    simp only [stepFVal, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl, rfl⟩ := hstep
    obtain ⟨hst', hmem', -⟩ := step_push hrun
    refine ⟨fun j => if j = nextId then bs.toU256 else env j, bs.toU256 :: S,
      by rw [hst', hst]; rfl, ?_, ?_, by rw [hmem']; exact hptr⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨Nat.lt_succ_self _, trivial⟩
      · obtain ⟨h1, h2⟩ := hids v hv
        exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · refine .cons ⟨rfl, .inr (by rw [if_pos rfl]), trivial⟩ (stackMatches_update _ hids hm)
  | message m =>
    cases m with
    | call =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨g, _ | ⟨t, _ | ⟨v, _ | ⟨ii, _ | ⟨sz, _ | ⟨ro, _ | ⟨rl, r⟩⟩⟩⟩⟩⟩⟩ <;>
        simp only [reduceCtorEq] at hstep
      split at hstep
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        rcases hm with _ | ⟨hg, _ | ⟨ht, _ | ⟨hv, _ | ⟨hii, _ | ⟨hsz, _ | ⟨hro, _ | ⟨hrl, hrest⟩⟩⟩⟩⟩⟩⟩
        rename_i wg wt wv wii wsz wro wrl ws
        have hstk : nd.start.state.stack = wg :: wt :: wv :: wii :: wsz :: wro :: wrl :: (ws ++ base) := by
          rw [hst]; rfl
        obtain ⟨⟨flag, hflag⟩, hag1, hag2⟩ := step_call hstk hrun
        have hmem64 : nx.start.state.memory.wordAt 64 = nd.start.state.memory.wordAt 64 := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
          rcases hok with (hr0 | h96) | ⟨hro0, hrl32⟩
          · have hrl' := hrl.1
            rw [VBound.Matches, hr0] at hrl'
            have hz : wrl = 0 := WordBits.toNat_eq_zero.mp hrl'
            rw [hz] at hstk
            exact Memory.wordAt_eq_of_byteEq (step_call_zero_os hstk hrun).2 64
          · have hro' := vbound_le_sound h96 hro.1
            rw [VBound.Matches] at hro'
            exact wordAt64_eq_of_agreeOn (hag1.mono (Nat.zero_le _) (by omega))
          · have hro' := hro.1; have hrl' := hrl.1
            rw [VBound.Matches, hro0] at hro'
            rw [VBound.Matches, hrl32] at hrl'
            exact wordAt64_eq_of_agreeOn (fun j hj1 _ => hag2 j (by omega))
        refine ⟨fun j => if j = nextId then flag else env j, flag :: ws, hflag, ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨Nat.lt_succ_self _, trivial⟩
          · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
              simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))) u hu
        · refine .cons ⟨trivial, .inr (by rw [if_pos rfl]), trivial⟩
            (stackMatches_update _ (fun x hx => hids x (by
              simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))) hrest)
        · cases ptr with
          | any => trivial
          | eqA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64, hptr]
          | geA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64]; exact hptr
          | ge140 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64]; exact hptr
      · cases hstep
    | staticcall =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨g, _ | ⟨t, _ | ⟨ii, _ | ⟨sz, _ | ⟨ro, _ | ⟨rl, r⟩⟩⟩⟩⟩⟩ <;>
        simp only [reduceCtorEq] at hstep
      split at hstep
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        rcases hm with _ | ⟨hg, _ | ⟨ht, _ | ⟨hii, _ | ⟨hsz, _ | ⟨hro, _ | ⟨hrl, hrest⟩⟩⟩⟩⟩⟩
        rename_i wg wt wii wsz wro wrl ws
        have hstk : nd.start.state.stack = wg :: wt :: wii :: wsz :: wro :: wrl :: (ws ++ base) := by
          rw [hst]; rfl
        obtain ⟨⟨flag, hflag⟩, hag1, hag2⟩ := step_staticcall_memory hstk hrun
        have hmem64 : nx.start.state.memory.wordAt 64 = nd.start.state.memory.wordAt 64 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hok
          rcases hok with hr0 | h96
          · have hrl' := hrl.1
            rw [VBound.Matches, hr0] at hrl'
            exact wordAt64_eq_of_agreeOn (fun j hj1 _ => by
              by_cases hj : j < wro.toNat
              · exact hag1 j (Nat.zero_le _) hj
              · exact hag2 j (by omega))
          · have hro' := vbound_le_sound h96 hro.1
            rw [VBound.Matches] at hro'
            exact wordAt64_eq_of_agreeOn (hag1.mono (Nat.zero_le _) (by omega))
        refine ⟨fun j => if j = nextId then flag else env j, flag :: ws, hflag, ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨Nat.lt_succ_self _, trivial⟩
          · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
              simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr hx))))))) u hu
        · refine .cons ⟨trivial, .inr (by rw [if_pos rfl]), trivial⟩
            (stackMatches_update _ (fun x hx => hids x (by
              simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr hx))))))) hrest)
        · cases ptr with
          | any => trivial
          | eqA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64, hptr]
          | geA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64]; exact hptr
          | ge140 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64]; exact hptr
      · cases hstep
    | callcode | delegatecall | create | create2 =>
      simp only [stepFVal, isSafeNoMemWrite, reduceCtorEq] at hstep
  | plain op =>
    cases op with
    | dup i =>
      simp only [stepFVal] at hstep
      cases hget : st[i.val]? with
      | none => rw [hget] at hstep; cases hstep
      | some v =>
        rw [hget] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        obtain ⟨w, hw, hvw⟩ := forall₂_getElem? hm hget
        have hi : i.val < S.length := (List.getElem?_eq_some_iff.mp hw).1
        have hstk : nd.start.state.stack[i.val]? = some w := by
          rw [hst, List.getElem?_append_left hi, hw]
        obtain ⟨hst', hmem', -⟩ := step_dup hstk hrun
        refine ⟨env, w :: S, by rw [hst', hst]; rfl, ?_, .cons hvw hm, by rw [hmem']; exact hptr⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hids u (List.mem_of_getElem? hget)
        · exact hids u hu
    | swap i =>
      simp only [stepFVal] at hstep
      cases hsw : Jaune.List.swap st i.val with
      | none => rw [hsw] at hstep; cases hstep
      | some st'' =>
        rw [hsw] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        cases hm with
        | nil => simp only [Jaune.List.swap, reduceCtorEq] at hsw
        | @cons v0 w0 vs ws h0 hrest =>
          simp only [Jaune.List.swap] at hsw
          cases hget : vs[i.val]? with
          | none => rw [hget] at hsw; cases hsw
          | some vi =>
            rw [hget] at hsw
            simp only [Option.bind_some, Option.some.injEq] at hsw
            subst hsw
            obtain ⟨wi, hwi, hvi⟩ := forall₂_getElem? hrest hget
            have hi : i.val < ws.length := (List.getElem?_eq_some_iff.mp hwi).1
            obtain ⟨hst', hmem', -⟩ := step_swap (by rw [hst]; rfl)
              (by rw [List.getElem?_append_left hi]; exact hwi) hrun
            refine ⟨env, wi :: ws.set i.val w0, ?_, ?_, .cons hvi (forall₂_set h0 i.val hrest),
              by rw [hmem']; exact hptr⟩
            · rw [hst', List.set_append_left _ _ hi]; rfl
            · intro u hu
              rcases List.mem_cons.mp hu with rfl | hu
              · exact hids u (List.mem_cons_of_mem _ (List.mem_of_getElem? hget))
              · rcases List.mem_set.mp hu with rfl | hu
                · exact hids u List.mem_cons_self
                · exact hids u (List.mem_cons_of_mem _ hu)
    | mload =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨addr, r⟩ <;> simp only [reduceCtorEq] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      rcases hm with _ | ⟨haddr, hrest⟩
      rename_i wa ws
      obtain ⟨hst', hmem', -⟩ := step_mload (by rw [hst]; rfl) hrun
      have hb : (if addr.bound == .const 64 then ptrBound ptr else .unk).Matches (nd.start.state.memory.wordAt wa.toNat) := by
        split
        · rename_i heq
          have ha64 := haddr.1
          rw [beq_iff_eq.mp heq, VBound.Matches] at ha64
          rw [ha64]
          cases ptr with
          | any => trivial
          | eqA0 =>
            simp only [PtrMode.Matches, ptrBound, VBound.Matches] at hptr ⊢
            rw [hptr, U256.toNat_toU256_of_lt (by decide)]
          | geA0 => exact hptr
          | ge140 => exact hptr
        · trivial
      refine ⟨fun j => if j = nextId then nd.start.state.memory.wordAt wa.toNat else env j,
        nd.start.state.memory.wordAt wa.toNat :: ws, hst', ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, trivial⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (List.mem_cons_of_mem _ hx)) u hu
      · exact .cons ⟨hb, .inr (by rw [if_pos rfl]), trivial⟩
          (stackMatches_update _ (fun x hx => hids x (List.mem_cons_of_mem _ hx)) hrest)
      · have hword := Memory.wordAt_eq_of_byteEq hmem' 64
        cases ptr with
        | any => trivial
        | eqA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hword, hptr]
        | geA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hword]; exact hptr
        | ge140 => simp only [PtrMode.Matches] at hptr ⊢; rw [hword]; exact hptr
    | mstore =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨addr, _ | ⟨val, r⟩⟩ <;> simp only [reduceCtorEq] at hstep
      rcases hm with _ | ⟨haddr, _ | ⟨hval, hrest⟩⟩
      rename_i wa wv ws
      have hstk : nd.start.state.stack = wa :: wv :: (ws ++ base) := by rw [hst]; rfl
      obtain ⟨hst', hmem', -⟩ := step_mstore hstk hrun
      have hwlt := mstore_addr_lt_of_potential hrun hstk hpot
      split at hstep
      · rename_i ha64
        have hwa64 : wa.toNat = 64 := by
          have := haddr.1; rw [beq_iff_eq.mp ha64, VBound.Matches] at this; exact this
        rw [hwa64] at hmem'
        split at hstep
        · rename_i hva0
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl, rfl⟩ := hstep
          simp only [Bool.and_eq_true, beq_iff_eq] at hva0
          have hwva0 : wv.toNat = 0xa0 := by
            have := hval.1; rw [hva0.1, VBound.Matches] at this; exact this
          have hwv : wv = Nat.toU256 0xa0 := by
            apply U256.toNat_inj
            rw [hwva0, U256.toNat_toU256_of_lt (by decide)]
          refine ⟨env, ws, hst', idsBelow_mono (Nat.le_refl _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))), hrest, ?_⟩
          rw [PtrMode.Matches, hmem', hwv]
          exact Memory.wordAt_write_self _ 64 _
        · split at hstep
          · rename_i hv140
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            obtain ⟨rfl, rfl, rfl⟩ := hstep
            have hwv := vbound_le_sound hv140 hval.1
            rw [VBound.Matches] at hwv
            refine ⟨env, ws, hst', idsBelow_mono (Nat.le_refl _) (fun x hx => hids x (by
              simp only [List.mem_cons]; exact .inr (.inr hx))), hrest, ?_⟩
            rw [PtrMode.Matches, hmem', Memory.wordAt_write_self]
            exact hwv
          · split at hstep
            · rename_i hvA0
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl, rfl⟩ := hstep
              have hwv := vbound_le_sound hvA0 hval.1
              rw [VBound.Matches] at hwv
              refine ⟨env, ws, hst', idsBelow_mono (Nat.le_refl _) (fun x hx => hids x (by
                simp only [List.mem_cons]; exact .inr (.inr hx))), hrest, ?_⟩
              rw [PtrMode.Matches, hmem', Memory.wordAt_write_self]
              exact hwv
            · split at hstep
              · rename_i hsp
                simp only [Bool.and_eq_true, beq_iff_eq] at hsp
                exact absurd rfl (h139 hsp.1.1)
              · cases hstep
      · split at hstep
        · rename_i hdisj
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl, rfl⟩ := hstep
          have hmem64 : nx.start.state.memory.wordAt 64 = nd.start.state.memory.wordAt 64 := by
            rw [hmem']
            simp only [Bool.or_eq_true, beq_iff_eq] at hdisj
            rcases hdisj with (hlo | h96) | h44'
            · split at hlo
              · rename_i c hc
                rw [decide_eq_true_eq] at hlo
                have hwa := haddr.1; rw [hc, VBound.Matches] at hwa
                exact Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; omega))
              · cases hlo
            · have hwa := vbound_le_sound h96 haddr.1
              rw [VBound.Matches] at hwa
              exact Memory.wordAt_write_disjoint _ _ _ _ (.inr hwa.1)
            · exact absurd h44' h44
          refine ⟨env, ws, hst', fun x hx => hids x (by simp only [List.mem_cons]; exact .inr (.inr hx)),
            hrest, ?_⟩
          cases ptr with
          | any => trivial
          | eqA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64, hptr]
          | geA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64]; exact hptr
          | ge140 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64]; exact hptr
        · cases hstep
    | calldatacopy =>
      simp only [stepFVal, Bool.and_eq_true, beq_iff_eq] at hstep
      split at hstep
      · rename_i hc; exact absurd hc.1 h44
      · cases hstep
    | returndatacopy =>
      exact absurd rfl (h139rd (by
        simp only [stepFVal, Bool.and_eq_true, beq_iff_eq] at hstep
        split at hstep
        · exact ‹_›.1
        · cases hstep))
    | add =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [reduceCtorEq] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      rcases hm with _ | ⟨ha, _ | ⟨hb, hrest⟩⟩
      rename_i wa wb ws
      obtain ⟨hst', hmem', -⟩ := step_binary (op := .add) rfl (by rw [hst]; rfl) hrun
      refine ⟨fun j => if j = nextId then wa + wb else env j, (wa + wb) :: ws, hst', ?_, ?_,
        by rw [hmem']; exact hptr⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, trivial⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))) u hu
      · exact .cons ⟨addBound_sound ha.1 hb.1, .inr (by rw [if_pos rfl]), trivial⟩
          (stackMatches_update _ (fun x hx => hids x (by simp only [List.mem_cons]; exact .inr (.inr hx))) hrest)
    | and =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [reduceCtorEq] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      rcases hm with _ | ⟨ha, _ | ⟨hb, hrest⟩⟩
      rename_i wa wb ws
      obtain ⟨hst', hmem', -⟩ := step_binary (op := .and) rfl (by rw [hst]; rfl) hrun
      have hband : (match a.bound, b.bound with | .const x, .const y => .const (Nat.land x y) | _, _ => .unk).Matches (U256.and wa wb) := by
        cases hba : a.bound <;> cases hbb : b.bound <;> try trivial
        rename_i x y
        have hwa := ha.1; have hwb := hb.1
        rw [hba, VBound.Matches] at hwa; rw [hbb, VBound.Matches] at hwb
        rw [VBound.Matches, U256.toNat_and, hwa, hwb]; rfl
      refine ⟨fun j => if j = nextId then U256.and wa wb else env j, U256.and wa wb :: ws, hst', ?_, ?_,
        by rw [hmem']; exact hptr⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, trivial⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))) u hu
      · exact .cons ⟨hband, .inr (by rw [if_pos rfl]), trivial⟩
          (stackMatches_update _ (fun x hx => hids x (by simp only [List.mem_cons]; exact .inr (.inr hx))) hrest)
    | sub =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [reduceCtorEq] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      rcases hm with _ | ⟨ha, _ | ⟨hb, hrest⟩⟩
      rename_i wa wb ws
      obtain ⟨hst', hmem', -⟩ := step_binary (op := .sub) rfl (by rw [hst]; rfl) hrun
      have hbsub : (match a.bound, b.bound with | .const x, .const y => if decide (y ≤ x) then .const (x - y) else .unk | _, _ => .unk).Matches (wa - wb) := by
        cases hba : a.bound <;> cases hbb : b.bound <;> try trivial
        rename_i x y
        split
        · rename_i hle
          rw [decide_eq_true_eq] at hle
          have hwa := ha.1; have hwb := hb.1
          rw [hba, VBound.Matches] at hwa; rw [hbb, VBound.Matches] at hwb
          rw [VBound.Matches, U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by omega)), hwa, hwb]
        · trivial
      refine ⟨fun j => if j = nextId then wa - wb else env j, (wa - wb) :: ws, hst', ?_, ?_,
        by rw [hmem']; exact hptr⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, trivial⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))) u hu
      · exact .cons ⟨hbsub, .inr (by rw [if_pos rfl]), trivial⟩
          (stackMatches_update _ (fun x hx => hids x (by simp only [List.mem_cons]; exact .inr (.inr hx))) hrest)
    | lt =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [reduceCtorEq] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      rcases hm with _ | ⟨ha, _ | ⟨hb, hrest⟩⟩
      rename_i wa wb ws
      obtain ⟨hst', hmem', -⟩ := step_binary (op := .lt) rfl (by rw [hst]; rfl) hrun
      have haid := hids a List.mem_cons_self
      have hcid : FCond.IdBelow (nextId + 1) (if a.id != 0 && VBound.le b.bound (.ge140 0) then .ltOld a.id true
          else if a.id != 0 && VBound.le b.bound (.geA0 0) then .ltOld a.id false else .none) := by
        split
        · exact Nat.lt_succ_of_lt haid.1
        · split
          · exact Nat.lt_succ_of_lt haid.1
          · trivial
      have hcm : FCond.Matches (fun j => if j = nextId then U256.ltCheck wa wb else env j)
          (if a.id != 0 && VBound.le b.bound (.ge140 0) then .ltOld a.id true
          else if a.id != 0 && VBound.le b.bound (.geA0 0) then .ltOld a.id false else .none)
          (U256.ltCheck wa wb) := by
        split
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
          intro h0
          rw [WordBits.ltCheck_eq] at h0
          split at h0
          · cases h0
          · rename_i hnlt
            have hwb := vbound_le_sound hc.2 hb.1
            rw [VBound.Matches] at hwb
            rcases ha.2.1 with h0' | heq
            · exact absurd h0' hc.1
            · rw [if_neg (Nat.ne_of_lt haid.1), ← heq]
              exact ⟨hc.1, by simp only [ite_true]; omega⟩
        · split
          · rename_i hc
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
            intro h0
            rw [WordBits.ltCheck_eq] at h0
            split at h0
            · cases h0
            · rename_i hnlt
              have hwb := vbound_le_sound hc.2 hb.1
              rw [VBound.Matches] at hwb
              rcases ha.2.1 with h0' | heq
              · exact absurd h0' hc.1
              · rw [if_neg (Nat.ne_of_lt haid.1), ← heq]
                exact ⟨hc.1, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
          · trivial
      refine ⟨fun j => if j = nextId then U256.ltCheck wa wb else env j, U256.ltCheck wa wb :: ws,
        hst', ?_, ?_, by rw [hmem']; exact hptr⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, hcid⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))) u hu
      · exact .cons ⟨trivial, .inr (by rw [if_pos rfl]), hcm⟩
          (stackMatches_update _ (fun x hx => hids x (by simp only [List.mem_cons]; exact .inr (.inr hx))) hrest)
    | gt =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [reduceCtorEq] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      rcases hm with _ | ⟨ha, _ | ⟨hb, hrest⟩⟩
      rename_i wa wb ws
      obtain ⟨hst', hmem', -⟩ := step_binary (op := .gt) rfl (by rw [hst]; rfl) hrun
      have haid := hids a List.mem_cons_self
      have hcid : FCond.IdBelow (nextId + 1)
          (if a.id != 0 && b.bound == .const 18446744073709551615 then .gt64 a.id else .none) := by
        split <;> [exact Nat.lt_succ_of_lt haid.1; trivial]
      have hcm : FCond.Matches (fun j => if j = nextId then U256.gtCheck wa wb else env j)
          (if a.id != 0 && b.bound == .const 18446744073709551615 then .gt64 a.id else .none)
          (U256.gtCheck wa wb) := by
        split
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
          intro h0
          rw [FullMathWord.gtCheck_eq] at h0
          split at h0
          · cases h0
          · rename_i hngt
            have hwb := hb.1; rw [hc.2, VBound.Matches] at hwb
            rcases ha.2.1 with h0' | heq
            · exact absurd h0' hc.1
            · rw [if_neg (Nat.ne_of_lt haid.1), ← heq]
              exact ⟨hc.1, by rw [show pow2_64 = 18446744073709551616 by decide]; omega⟩
        · trivial
      refine ⟨fun j => if j = nextId then U256.gtCheck wa wb else env j, U256.gtCheck wa wb :: ws,
        hst', ?_, ?_, by rw [hmem']; exact hptr⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, hcid⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))) u hu
      · exact .cons ⟨trivial, .inr (by rw [if_pos rfl]), hcm⟩
          (stackMatches_update _ (fun x hx => hids x (by simp only [List.mem_cons]; exact .inr (.inr hx))) hrest)
    | or =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [reduceCtorEq] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      rcases hm with _ | ⟨ha, _ | ⟨hb, hrest⟩⟩
      rename_i wa wb ws
      obtain ⟨hst', hmem', -⟩ := step_binary (op := .or) rfl (by rw [hst]; rfl) hrun
      have haid := hids a List.mem_cons_self
      have hbid := hids b (List.mem_cons_of_mem _ List.mem_cons_self)
      have hor_zero : U256.or wa wb = 0 → wa = 0 ∧ wb = 0 := by
        intro h0
        have hnat : Nat.lor wa.toNat wb.toNat = 0 := by
          rw [← U256.toNat_or, h0]; rfl
        have h12 := Nat.lor_eq_zero.mp hnat
        exact ⟨WordBits.toNat_eq_zero.mp h12.1, WordBits.toNat_eq_zero.mp h12.2⟩
      have hcid : FCond.IdBelow (nextId + 1) (match a.cond, b.cond with
          | .gt64 i1, .ltOld i2 is140 => if i1 == i2 then .both i1 is140 else .none
          | .ltOld i2 is140, .gt64 i1 => if i1 == i2 then .both i1 is140 else .none
          | _, _ => .none) := by
        cases hca : a.cond <;> cases hcb : b.cond <;> try trivial
        · split
          · have := haid.2; rw [hca] at this; exact Nat.lt_succ_of_lt this
          · trivial
        · split
          · have := hbid.2; rw [hcb] at this; exact Nat.lt_succ_of_lt this
          · trivial
      have hcm : FCond.Matches (fun j => if j = nextId then U256.or wa wb else env j)
          (match a.cond, b.cond with
          | .gt64 i1, .ltOld i2 is140 => if i1 == i2 then .both i1 is140 else .none
          | .ltOld i2 is140, .gt64 i1 => if i1 == i2 then .both i1 is140 else .none
          | _, _ => .none) (U256.or wa wb) := by
        cases hca : a.cond <;> cases hcb : b.cond <;> try trivial
        · rename_i i1 i2 is140
          split
          · rename_i heq
            have hi := beq_iff_eq.mp heq
            subst hi
            intro h0
            obtain ⟨hwa0, hwb0⟩ := hor_zero h0
            have h1 := ha.2.2; rw [hca] at h1
            have h2 := hb.2.2; rw [hcb] at h2
            have hne1 : i1 ≠ nextId := Nat.ne_of_lt (by have := haid.2; rw [hca] at this; exact this)
            rw [if_neg hne1]
            exact ⟨(h1 hwa0).1, (h2 hwb0).2, (h1 hwa0).2⟩
          · trivial
        · rename_i i2 is140 i1
          split
          · rename_i heq
            have hi := beq_iff_eq.mp heq
            subst hi
            intro h0
            obtain ⟨hwa0, hwb0⟩ := hor_zero h0
            have h1 := ha.2.2; rw [hca] at h1
            have h2 := hb.2.2; rw [hcb] at h2
            have hne1 : i1 ≠ nextId := Nat.ne_of_lt (by have := hbid.2; rw [hcb] at this; exact this)
            rw [if_neg hne1]
            exact ⟨(h2 hwb0).1, (h1 hwa0).2, (h2 hwb0).2⟩
          · trivial
      refine ⟨fun j => if j = nextId then U256.or wa wb else env j, U256.or wa wb :: ws, hst', ?_, ?_,
        by rw [hmem']; exact hptr⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, hcid⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))) u hu
      · exact .cons ⟨trivial, .inr (by rw [if_pos rfl]), hcm⟩
          (stackMatches_update _ (fun x hx => hids x (by simp only [List.mem_cons]; exact .inr (.inr hx))) hrest)
    | _ =>
      all_goals
        simp only [stepFVal] at hstep
        by_cases hsafe : isSafeNoMemWrite (.plain _) = true
        · simp only [hsafe, ↓reduceIte] at hstep
          cases hsh : nextShape (.plain _) with
          | none => rw [hsh] at hstep; cases hstep
          | some sh =>
            rw [hsh] at hstep
            cases sh with
            | shuffle _ => cases hstep
            | pops k push =>
              by_cases hle : k ≤ st.length
              · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
                obtain ⟨rfl, rfl, rfl⟩ := hstep
                have hmem64 := step_safeNoMemWrite_memory hsafe hrun
                have hold := nodeRun_shape hsh (fun _ h => by cases h) (NodeRun.of_nextOpRun hrun)
                rw [hst] at hold
                obtain ⟨args, rest, hsb, hlen, hpushed⟩ := hold
                have hrest_eq : rest = S.drop k ++ base := by
                  have := congrArg (List.drop k) hsb
                  rw [List.drop_append_of_le_length (by rw [← hm.length]; exact hle),
                    ← hlen, List.drop_left] at this
                  rw [hlen] at this
                  exact this.symm
                have hdrop_ids : IdsBelow (nextId + 1) (st.drop k) :=
                  idsBelow_mono (Nat.le_succ _) (fun u hu => hids u (List.mem_of_mem_drop hu))
                have hdrop_m : StackMatches env (st.drop k) (S.drop k) := List.forall₂_drop k hm
                have hptr' : ptr.Matches nx.start.state.memory := by
                  cases ptr with
                  | any => trivial
                  | eqA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64, hptr]
                  | geA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64]; exact hptr
                  | ge140 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64]; exact hptr
                cases push with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hpushed ⊢
                  exact ⟨env, S.drop k, by rw [hpushed, hrest_eq], hdrop_ids, hdrop_m, hptr'⟩
                | true =>
                  simp only [↓reduceIte] at hpushed
                  obtain ⟨w, hw⟩ := hpushed
                  refine ⟨fun j => if j = nextId then w else env j, w :: S.drop k,
                    by rw [hw, hrest_eq]; rfl, ?_, ?_, hptr'⟩
                  · intro u hu
                    rcases List.mem_cons.mp hu with rfl | hu
                    · exact ⟨Nat.lt_succ_self _, trivial⟩
                    · exact hdrop_ids u hu
                  · exact .cons ⟨trivial, .inr (by rw [if_pos rfl]), trivial⟩
                      (stackMatches_update _ (fun u hu => hids u (List.mem_of_mem_drop hu)) hdrop_m)
              · simp only [hle, ↓reduceIte] at hstep; cases hstep
        · simp only [hsafe, ↓reduceIte] at hstep; cases hstep

/-! ### Dead-entry and `0x3f25`-exclusion helpers -/

private def subHook (hook : List Bool) : SFunc → Bool
  | .ret => false
  | .last _ => false
  | .undefined => false
  | .dest f => subHook hook f
  | .next _ f => subHook hook f
  | .pcAt _ f => subHook hook f
  | .branch f g => subHook hook f || subHook hook g
  | .branchTo f k => subHook hook f || hook.getD k false
  | .jump k => hook.getD k false
  | .callNext k f => hook.getD k false || (liveEntries.getD k false && subHook hook f)

private def stackGe140BoundAt (bs : List VBound) (idx : Nat) : Bool :=
  match bs[idx]? with
  | some b => VBound.le b (.ge140 0)
  | none => false

private theorem list_swap_map {α β} (f : α → β) :
    ∀ (l : List α) (n : Nat),
      (Jaune.List.swap l n).map (List.map f) = Jaune.List.swap (l.map f) n
  | [], _ => rfl
  | a :: as, n => by
    simp only [Jaune.List.swap, List.map_cons, List.getElem?_map]
    cases as[n]? with
    | none => rfl
    | some b => simp only [Option.map_some, Option.bind_some, List.map_cons, List.map_set]; rfl

private theorem stepFVal_map_bound {pc : Nat} {n : NextOp} {st st' : List FVal}
    {ptr ptr' : PtrMode} {nextId nextId' : Nat}
    (h1 : n ≠ .plain .mstore) (h2 : n ≠ .plain .returndatacopy)
    (h3 : n ≠ .plain .lt) (h4 : n ≠ .plain .gt) (h5 : n ≠ .plain .or)
    (hstep : stepFVal 139 pc n st ptr nextId = some (st', ptr', nextId')) :
    ∃ st0 nextId0,
      stepFVal 139 0 n ((st.map FVal.bound).map fun b => ⟨b, 0, .none⟩) ptr 0 =
        some (st0, ptr', nextId0) ∧ st0.map FVal.bound = st'.map FVal.bound := by
  cases n with
  | push bs hb =>
    simp only [stepFVal, Option.some.injEq, Prod.mk.injEq] at hstep ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hstep
    exact ⟨_, _, rfl, by simp only [List.map_cons, List.map_map]; rfl⟩
  | message m =>
    cases m with
    | call =>
      simp only [stepFVal] at hstep ⊢
      rcases st with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨ro, _ | ⟨rl, r⟩⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.map_cons, List.map_nil, reduceCtorEq] at hstep ⊢
      split at hstep
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        simp only [hok, ↓reduceIte, List.map_cons, List.map_map]
        exact ⟨_, _, rfl, rfl⟩
      · cases hstep
    | staticcall =>
      simp only [stepFVal] at hstep ⊢
      rcases st with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨ro, _ | ⟨rl, r⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.map_cons, List.map_nil, reduceCtorEq] at hstep ⊢
      split at hstep
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        simp only [hok, ↓reduceIte, List.map_cons, List.map_map]
        exact ⟨_, _, rfl, rfl⟩
      · cases hstep
    | callcode | delegatecall | create | create2 =>
      simp only [stepFVal, isSafeNoMemWrite, reduceCtorEq] at hstep
  | plain op =>
    cases op with
    | dup i =>
      simp only [stepFVal, List.getElem?_map, Option.map_map] at hstep ⊢
      cases hget : st[i.val]? with
      | none => rw [hget] at hstep; cases hstep
      | some v =>
        rw [hget] at hstep
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        exact ⟨_, _, rfl, by simp only [List.map_cons, List.map_map]; rfl⟩
    | swap i =>
      simp only [stepFVal] at hstep ⊢
      have hswm := list_swap_map FVal.bound st i.val
      cases hsw : Jaune.List.swap st i.val with
      | none => rw [hsw] at hstep; cases hstep
      | some st'' =>
        rw [hsw] at hstep hswm
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        have hsw2 : Jaune.List.swap (st.map FVal.bound) i.val = some (st''.map FVal.bound) := hswm.symm
        have hsw3 := list_swap_map (fun b : VBound => (⟨b, 0, .none⟩ : FVal)) (st.map FVal.bound) i.val
        rw [hsw2, Option.map_some] at hsw3
        rw [← hsw3]
        exact ⟨_, _, rfl, by simp only [List.map_map]; rfl⟩
    | mload =>
      simp only [stepFVal] at hstep ⊢
      rcases st with _ | ⟨addr, r⟩ <;> simp only [List.map_cons, List.map_nil, reduceCtorEq] at hstep ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      exact ⟨_, _, rfl, by simp only [List.map_cons, List.map_map]; rfl⟩
    | mstore => exact absurd rfl h1
    | returndatacopy => exact absurd rfl h2
    | lt => exact absurd rfl h3
    | gt => exact absurd rfl h4
    | or => exact absurd rfl h5
    | calldatacopy => simp only [stepFVal, reduceCtorEq] at hstep
    | add =>
      simp only [stepFVal] at hstep ⊢
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [List.map_cons, List.map_nil, reduceCtorEq] at hstep ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      exact ⟨_, _, rfl, by simp only [List.map_cons, List.map_map]; rfl⟩
    | and =>
      simp only [stepFVal] at hstep ⊢
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [List.map_cons, List.map_nil, reduceCtorEq] at hstep ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      exact ⟨_, _, rfl, by simp only [List.map_cons, List.map_map]; rfl⟩
    | sub =>
      simp only [stepFVal] at hstep ⊢
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [List.map_cons, List.map_nil, reduceCtorEq] at hstep ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      exact ⟨_, _, rfl, by simp only [List.map_cons, List.map_map]; rfl⟩
    | _ =>
      all_goals
        simp only [stepFVal] at hstep ⊢
        by_cases hsafe : isSafeNoMemWrite (.plain _) = true
        · simp only [hsafe, ↓reduceIte] at hstep ⊢
          cases hsh : nextShape (.plain _) with
          | none => rw [hsh] at hstep; cases hstep
          | some sh =>
            rw [hsh] at hstep ⊢
            cases sh with
            | shuffle _ => cases hstep
            | pops k push =>
              by_cases hle : k ≤ st.length
              · have hle' : k ≤ ((st.map FVal.bound).map fun b => (⟨b, 0, .none⟩ : FVal)).length := by
                  simpa only [List.length_map] using hle
                simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
                obtain ⟨rfl, rfl, rfl⟩ := hstep
                simp only [hle', ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
                refine ⟨_, _, rfl, ?_⟩
                cases push <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append,
                  List.singleton_append, List.map_cons, List.map_drop, List.map_map] <;> rfl
              · simp only [hle, ↓reduceIte] at hstep; cases hstep
        · simp only [hsafe, ↓reduceIte] at hstep; cases hstep

private def safe139Plain : SFunc → Bool
  | .ret | .last _ | .undefined | .jump _ => true
  | .dest f => safe139Plain f
  | .pcAt _ _ | .callNext _ _ => false
  | .next n f =>
    (n != .plain .mstore) && (n != .plain .returndatacopy) && safe139Plain f
  | .branch f g =>
    (!(subLive liveEntries f) || safe139Plain f) &&
    (!(subLive liveEntries g) || safe139Plain g)
  | .branchTo f k =>
    k != 139 && (!(subLive liveEntries f) || safe139Plain f)

private def safe139Head (rets : Nat) (outs : List (PtrMode × List VBound))
    (pc : Nat) (a : List AVal) (bs : List VBound) (ptr : PtrMode) : SFunc → Bool
  | .dest f => safe139Head rets outs (pc + 1) a bs ptr f
  | .next n f =>
    (n != .plain .mstore) && (n != .plain .returndatacopy) &&
    (n != .plain .lt) && (n != .plain .gt) && (n != .plain .or) &&
    match absNext n a, stepFVal 139 0 n (bs.map fun b => ⟨b, 0, .none⟩) ptr 0 with
    | some a', some (st', ptr', _) => safe139Head rets outs (pc + n.size) a' (st'.map FVal.bound) ptr' f
    | _, _ => false
  | .branch f g =>
    match a, bs with
    | _ :: _ :: a', _ :: _ :: bs' =>
      pc == 0x3f3c && f == t_3f3d_c139 && !(subLive liveEntries g) &&
      bs'.length == 4 && stackGe140BoundAt bs' 2 && (a'[2]? == some .ret) &&
      (ptr == .ge140) && rets == 1 && outs == [(.ge140, [.ge140 0])]
    | _, _ => false
  | _ => false

private def safe139 (rets : Nat) (outs : List (PtrMode × List VBound))
    (pc : Nat) (a : List AVal) (bs : List VBound) (ptr : PtrMode) (f : SFunc) : Bool :=
  safe139Plain f || safe139Head rets outs pc a bs ptr f

private theorem safe139_t_3f25_c139 :
    safe139 1 [(.ge140, [.ge140 0])] 0x3f25 [.unk, .unk, .ret] [.unk, .ge140 0, .ge140 0]
      .ge140 t_3f25_c139 = true := by
  decide +kernel

private theorem safe139_3f86 :
    safe139Plain (.branch t_3f87_c62 t_3f8f_c139) = true := by decide +kernel

private def deadEntryOk (k : Nat) : Bool :=
  match cert.entries[k]?, cert.prog[k]? with
  | some e, some g =>
    let s := treeScan cert.entries e.pc e.frame g
    (liveEntries.getD k false || !(subLive liveEntries g)) &&
    (hookEntries.getD k false || scanInB (fun p _ => p != 0x3f25)
      (allEntries.filter (fun j => !(hookEntries.getD j false))) s) &&
    (if k == 139 then s.1.tail.all (fun pa => pa.1 != 0x3f25)
     else s.1.all (fun pa => pa.1 != 0x3f25)) &&
    s.2.all (fun j => decide (j ∈ allEntries))
  | _, _ => true

private theorem deadEntry_b0 : (List.range' 0 19).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b1 : (List.range' 19 48).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b2 : (List.range' 67 18).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b3 : (List.range' 85 2).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b4 : (List.range' 87 2).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b5 : (List.range' 89 3).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b6 : (List.range' 92 7).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b7 : (List.range' 99 55).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b8 : (List.range' 154 21).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b9 : (List.range' 175 15).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b10 : (List.range' 190 32).all deadEntryOk = true := by decide +kernel
private theorem deadEntry_b11 : (List.range' 222 16).all deadEntryOk = true := by decide +kernel

private theorem deadEntry_all : ∀ k ∈ allEntries, deadEntryOk k = true := by
  intro k hk
  obtain ⟨Ks, hKs, hkKs⟩ := allEntries_batches k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hKs
  rcases hKs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.all_eq_true.mp deadEntry_b0 k hkKs
  · exact List.all_eq_true.mp deadEntry_b1 k hkKs
  · exact List.all_eq_true.mp deadEntry_b2 k hkKs
  · exact List.all_eq_true.mp deadEntry_b3 k hkKs
  · exact List.all_eq_true.mp deadEntry_b4 k hkKs
  · exact List.all_eq_true.mp deadEntry_b5 k hkKs
  · exact List.all_eq_true.mp deadEntry_b6 k hkKs
  · exact List.all_eq_true.mp deadEntry_b7 k hkKs
  · exact List.all_eq_true.mp deadEntry_b8 k hkKs
  · exact List.all_eq_true.mp deadEntry_b9 k hkKs
  · exact List.all_eq_true.mp deadEntry_b10 k hkKs
  · exact List.all_eq_true.mp deadEntry_b11 k hkKs

private theorem hookEntries_sub_live :
    (List.range 238).all (fun k => !(hookEntries.getD k false) || liveEntries.getD k false) = true := by
  decide +kernel

private theorem hookEntries_139 : hookEntries.getD 139 false = true := by decide +kernel

private theorem hook_false_of_live_false {k : Nat} (hk : k ∈ allEntries)
    (hl : liveEntries.getD k false = false) : hookEntries.getD k false = false := by
  have h := List.all_eq_true.mp hookEntries_sub_live k (by simpa only [allEntries] using hk)
  simp only [hl, Bool.or_false, Bool.not_eq_true'] at h
  exact h

private theorem subHook_false_of_subLive_false {f : SFunc}
    (h : subLive liveEntries f = false) : subHook hookEntries f = false := by
  induction f with
  | ret => simp only [subLive, Bool.true_eq_false] at h
  | last _ | undefined => rfl
  | dest f ih | next _ f ih | pcAt _ f ih =>
    simp only [subLive] at h; exact ih h
  | branch f g ihf ihg =>
    simp only [subLive, Bool.or_eq_false_iff] at h
    simp only [subHook, ihf h.1, ihg h.2, Bool.or_self]
  | branchTo f k ih =>
    simp only [subLive, Bool.or_eq_false_iff] at h
    have hk : k < 238 ∨ ¬ (k < 238) := Nat.lt_or_ge k 238
    have hhk : hookEntries.getD k false = false := by
      rcases hk with hlt | hge
      · exact hook_false_of_live_false (by simpa only [allEntries, List.mem_range] using hlt) h.2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
          have : hookEntries.length = 238 := by decide; omega), Option.getD_none]
    simp only [subHook, ihf h.1, hhk, Bool.or_self]
  | jump k =>
    simp only [subLive] at h
    have hhk : hookEntries.getD k false = false := by
      by_cases hlt : k < 238
      · exact hook_false_of_live_false (by simpa only [allEntries, List.mem_range] using hlt) h
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
          have : hookEntries.length = 238 := by decide; omega), Option.getD_none]
    simp only [subHook, hhk]
  | callNext k f ih =>
    simp only [subLive, Bool.and_eq_false_iff] at h
    rcases h with hl | h
    · have hhk : hookEntries.getD k false = false := by
        by_cases hlt : k < 238
        · exact hook_false_of_live_false (by simpa only [allEntries, List.mem_range] using hlt) hl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
            have : hookEntries.length = 238 := by decide; omega), Option.getD_none]
      simp only [subHook, hhk, hl, Bool.false_and, Bool.or_self]
    · simp only [Bool.or_eq_false_iff] at h
      simp only [subHook, h.1, ih h.2, Bool.and_false, Bool.or_self]

private def noHookEntries : List Nat :=
  allEntries.filter (fun j => !(hookEntries.getD j false))

private theorem mem_noHookEntries {k : Nat} (hk : k ∈ allEntries) (hh : hookEntries.getD k false = false) :
    k ∈ noHookEntries := by
  simp only [noHookEntries, List.mem_filter, hh, Bool.not_false, and_true]
  exact hk

private theorem not_hook_of_mem_noHookEntries {k : Nat} (hk : k ∈ noHookEntries) :
    hookEntries.getD k false = false := by
  simp only [noHookEntries, List.mem_filter, Bool.not_eq_true'] at hk
  exact hk.2

private theorem all_of_mem_noHookEntries {k : Nat} (hk : k ∈ noHookEntries) : k ∈ allEntries := by
  simp only [noHookEntries, List.mem_filter] at hk
  exact hk.1

private theorem noHook_closed : ScanClosed cert (fun p _ => p ≠ 0x3f25) noHookEntries := by
  intro k hk e g he hg
  have hok := deadEntry_all k (all_of_mem_noHookEntries hk)
  have hh := not_hook_of_mem_noHookEntries hk
  simp only [deadEntryOk, he, hg, hh, Bool.false_or, Bool.and_eq_true] at hok
  have hs := scanIn_of_scanInB hok.1.1.2
  exact ⟨fun pa hpa => by simpa only [bne_iff_ne, ne_eq] using hs.1 pa hpa, hs.2⟩

private theorem scan_ne_3f25_of_ne139 {k : Nat} (hk : k ∈ allEntries) (hne : k ≠ 139)
    {e : Entry} {g : SFunc} (he : cert.entries[k]? = some e) (hg : cert.prog[k]? = some g) :
    ScanIn (fun p _ => p ≠ 0x3f25) allEntries (treeScan cert.entries e.pc e.frame g) := by
  have hok := deadEntry_all k hk
  simp only [deadEntryOk, he, hg, Bool.and_eq_true] at hok
  have hneB : (k == 139) = false := beq_false_of_ne hne
  rw [hneB, Bool.false_eq_true, ↓reduceIte] at hok
  simp only [List.all_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
  exact ⟨hok.1.2, hok.2⟩

private theorem scan_ne_3f25_139_tail {e : Entry} {g : SFunc}
    (he : cert.entries[139]? = some e) (hg : cert.prog[139]? = some g) :
    ∀ pa ∈ (treeScan cert.entries e.pc e.frame g).1.tail, pa.1 ≠ 0x3f25 := by
  have hok := deadEntry_all 139 (by decide)
  simp only [deadEntryOk, he, hg, Bool.and_eq_true, beq_self_eq_true, ↓reduceIte,
    List.all_eq_true, bne_iff_ne, ne_eq] at hok
  exact hok.1.2

private theorem scan_entries_139 {e : Entry} {g : SFunc}
    (he : cert.entries[139]? = some e) (hg : cert.prog[139]? = some g) :
    ∀ j ∈ (treeScan cert.entries e.pc e.frame g).2, j ∈ allEntries := by
  have hok := deadEntry_all 139 (by decide)
  simp only [deadEntryOk, he, hg, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  exact hok.2

private theorem ne139_of_hook_false {k : Nat} (hh : hookEntries.getD k false = false) : k ≠ 139 := by
  intro rfl
  rw [hookEntries_139] at hh
  cases hh

private theorem hook_false_of_subLive_false_branchTo {f1 : SFunc} {k : Nat}
    (h : subLive liveEntries (.branchTo f1 k) = false) :
    hookEntries.getD k false = false := by
  simp only [subLive, Bool.or_eq_false_iff] at h
  by_cases hlt : k < 238
  · exact hook_false_of_live_false (by simpa only [allEntries, List.mem_range] using hlt) h.2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      have : hookEntries.length = 238 := by decide; omega), Option.getD_none]

private theorem hook_false_of_subLive_false_jump {k : Nat}
    (h : subLive liveEntries (.jump k) = false) :
    hookEntries.getD k false = false := by
  simp only [subLive] at h
  by_cases hlt : k < 238
  · exact hook_false_of_live_false (by simpa only [allEntries, List.mem_range] using hlt) h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      have : hookEntries.length = 238 := by decide; omega), Option.getD_none]

private theorem live_false_entry {k : Nat} (hk : k ∈ allEntries) (hl : liveEntries.getD k false = false)
    {e : Entry} {g : SFunc} (he : cert.entries[k]? = some e) (hg : cert.prog[k]? = some g) :
    subLive liveEntries g = false := by
  have hok := deadEntry_all k hk
  simp only [deadEntryOk, he, hg, hl, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hok
  exact hok.1.1.1

private theorem tail_stack {d : U256} {S0 base : List U256} {s s' : Frame.State}
    (hs : s.stack = d :: S0 ++ base) (pb : PopBurn [d] s s') : s'.stack = S0 ++ base := by
  have hst : s.stack = [d] ++ s'.stack := pb.machine.stack
  rw [hs] at hst
  simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using hst.symm

private theorem tail2_stack {d w : U256} {S0 base : List U256} {s s' : Frame.State}
    (hs : s.stack = d :: w :: S0 ++ base) (pb : PopBurn [d, w] s s') : s'.stack = S0 ++ base := by
  have hst : s.stack = [d, w] ++ s'.stack := pb.machine.stack
  rw [hs] at hst
  simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using hst.symm

private theorem taken_zero_a {ρ : U256} {v : AVal} {b : Bool} (hw : AVal.Matches ρ v 0)
    (h : v.jumps? = some true ∨ b = true) : b = true := by
  rcases h with h | h
  · cases v with
    | const w =>
      simp only [AVal.Matches] at hw; subst hw
      simp only [AVal.jumps?, bne_self_eq_false, Option.some.injEq, Bool.false_eq_true] at h
    | ret => simp only [AVal.jumps?, reduceCtorEq] at h
    | unk => simp only [AVal.jumps?, reduceCtorEq] at h
  · exact h

private theorem taken_succ_a {ρ w : U256} {v : AVal} {b : Bool} (hw : AVal.Matches ρ v w) (hnz : w ≠ 0)
    (h : v.jumps? = some false ∨ b = true) : b = true := by
  rcases h with h | h
  · cases v with
    | const w' =>
      simp only [AVal.Matches] at hw; subst hw
      simp only [AVal.jumps?, Option.some.injEq, bne_eq_false_iff_eq] at h
      exact absurd h hnz
    | ret => simp only [AVal.jumps?, reduceCtorEq] at h
    | unk => simp only [AVal.jumps?, reduceCtorEq] at h
  · exact h

private theorem ret_mem_of_return_a {n k : Nat} {a' : List AVal} {tv : U256}
    (h : AVal.ret ∈ List.replicate n AVal.unk ++ a'.drop k) : AVal.ret ∈ AVal.const tv :: a' := by
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_replicate, ne_eq, reduceCtorEq, and_false] at h
  · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop h)

private def DeadSubClaim (nd : Frame.Run.Node) : Prop :=
  nd.start.context.code = code →
  ∀ (m : Nat) (a : List AVal) (f : SFunc) (ρ : U256) (S base : List U256),
    checkNode code cert.entries m nd.start.pc a f = true →
    nd.start.state.stack = S ++ base → FrameMatches ρ a S →
    subLive liveEntries f = false →
    ScanIn (fun p _ => p ≠ 0x3f25) allEntries (treeScan cert.entries nd.start.pc a f) →
    (∀ x ∈ Frame.Run.spine nd.run, x.start.pc ≠ 0x3f25) ∧
    (∀ mid, ¬ SFunc.RunSpine cert nd f (some mid))

private theorem deadSub_cons {nd nx : Frame.Run.Node} {f g : SFunc}
    (hsp : Frame.Run.spine nd.run = nd :: Frame.Run.spine nx.run)
    (hne : nd.start.pc ≠ 0x3f25)
    (hstep : ∀ mid, SFunc.RunSpine cert nd f (some mid) → SFunc.RunSpine cert nx g (some mid))
    (ih : (∀ x ∈ Frame.Run.spine nx.run, x.start.pc ≠ 0x3f25) ∧
      (∀ mid, ¬ SFunc.RunSpine cert nx g (some mid))) :
    (∀ x ∈ Frame.Run.spine nd.run, x.start.pc ≠ 0x3f25) ∧
    (∀ mid, ¬ SFunc.RunSpine cert nd f (some mid)) := by
  refine ⟨fun x hx => ?_, fun mid hm => ih.2 mid (hstep mid hm)⟩
  rw [hsp] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hne
  · exact ih.1 x hx

private theorem runSpine_end_mem {c : Cert} {nd mid : Frame.Run.Node} {f : SFunc}
    (h : SFunc.RunSpine c nd f (some mid)) : mid ∈ Frame.Run.spine nd.run := by
  induction h with
  | zero _ _ hpn _ ih => rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ ih
  | succ _ _ _ _ hpn _ ih => rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ ih
  | toZero _ _ hpn _ ih => rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ ih
  | toSucc _ _ _ _ _ hpn _ ih => rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ ih
  | last => cases ‹_›
  | next _ _ hpn _ _ ih => rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ ih
  | dest _ hpn _ _ ih => rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ ih
  | jump _ _ _ hpn _ _ ih => rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ ih
  | ret _ _ hpn _ => rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ (spine_self_mem _)
  | callHalt => cases ‹_›
  | callRet _ _ _ _ hpn _ _ _ _ _ ih2 =>
    rw [spine_of_parentNext_some hpn]
    exact List.mem_cons_of_mem _ (spine_mem_spine_trans (runSpine_end_mem ‹_›) ih2)
  | pcAt _ _ hpn _ _ _ ih => rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ ih

private theorem runSpine_ret_pc {c : Cert} {code : ByteArray} {nd mid : Frame.Run.Node}
    (hc : Cert.Checked code c) :
    ∀ {m : Nat} {a : List AVal} {f : SFunc} {ρ : U256} {S base : List U256},
      nd.start.context.code = code → checkNode code c.entries m nd.start.pc a f = true →
      nd.start.state.stack = S ++ base → FrameMatches ρ a S →
      SFunc.RunSpine c nd f (some mid) → mid.start.pc = ρ.toNat := by
  intro m a f ρ S base hcode hcheck hs hm hr
  induction hr generalizing m a ρ S base with
  | zero d hop hpn pb tail ih =>
    simp only [checkNode] at hcheck
    match a, hm, hcheck with
    | .const tv :: v :: a', hm, hcheck =>
      simp only [Bool.and_eq_true] at hcheck
      cases hm with
      | @cons _ w1 _ S1 hw1 hm1 =>
        simp only [AVal.Matches] at hw1; subst w1
        cases hm1 with
        | @cons _ w2 _ S0 hw2 hm0 =>
          have hst1 := pb.machine.stack
          change _ = [d, 0] ++ _ at hst1
          rw [hs] at hst1
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst1
          have hw20 : w2 = 0 := hst1.2.1.symm
          subst hw20
          obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
          obtain ⟨hpc, -, _⟩ := jumpi_run (by rw [hs]; rfl) hj
          have hpc0 : _ = nd.start.pc + 1 := by rw [← hpc', hpc]; simp only [↓reduceIte]
          have hs' : _ = S0 ++ base := by rw [← hst']; exact tail2_stack hs pb
          have hc1 := taken_zero_a hw2 (Bool.or_eq_true _ _ |>.mp hcheck.1.2)
          rw [← hpc0] at hc1
          exact ih (parentNext_context hpn).1.trans hcode hc1 hs' hm0
  | succ d w hnz hop hpn pb tail ih =>
    simp only [checkNode] at hcheck
    match a, hm, hcheck with
    | .const tv :: v :: a', hm, hcheck =>
      simp only [Bool.and_eq_true] at hcheck
      cases hm with
      | @cons _ w1 _ S1 hw1 hm1 =>
        simp only [AVal.Matches] at hw1; subst w1
        cases hm1 with
        | @cons _ w2 _ S0 hw2 hm0 =>
          have hst1 := pb.machine.stack
          change _ = [d, w] ++ _ at hst1
          rw [hs] at hst1
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst1
          have hw2eq : w2 = w := hst1.2.1.symm
          subst hw2eq
          obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
          obtain ⟨hpc, -, _⟩ := jumpi_run (by rw [hs]; rfl) hj
          have hpc0 : _ = tv.toNat := by rw [← hpc', hpc]; simp only [hnz, ↓reduceIte]
          have hs' : _ = S0 ++ base := by rw [← hst']; exact tail2_stack hs pb
          have hc2 := taken_succ_a hw2 hnz (Bool.or_eq_true _ _ |>.mp hcheck.2)
          rw [← hpc0] at hc2
          exact ih (parentNext_context hpn).1.trans hcode hc2 hs' hm0
  | toZero d hop hpn pb tail ih =>
    simp only [checkNode] at hcheck
    cases hes : c.entries[_]? with
    | none =>
      rw [hes] at hcheck
      rcases a with _ | ⟨_ | _ | _, _ | ⟨_, _⟩⟩ <;> simp only [Bool.false_eq_true] at hcheck
    | some e =>
      rw [hes] at hcheck
      match a, hm, hcheck with
      | .const tv :: v :: a', hm, hcheck =>
        simp only [Bool.and_eq_true] at hcheck
        cases hm with
        | @cons _ w1 _ S1 hw1 hm1 =>
          simp only [AVal.Matches] at hw1; subst w1
          cases hm1 with
          | @cons _ w2 _ S0 hw2 hm0 =>
            have hst1 := pb.machine.stack
            change _ = [d, 0] ++ _ at hst1
            rw [hs] at hst1
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst1
            have hw20 : w2 = 0 := hst1.2.1.symm
            subst hw20
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, _⟩ := jumpi_run (by rw [hs]; rfl) hj
            have hpc0 : _ = nd.start.pc + 1 := by rw [← hpc', hpc]; simp only [↓reduceIte]
            have hs' : _ = S0 ++ base := by rw [← hst']; exact tail2_stack hs pb
            have hc1 := taken_zero_a hw2 (Bool.or_eq_true _ _ |>.mp hcheck.2)
            rw [← hpc0] at hc1
            exact ih (parentNext_context hpn).1.trans hcode hc1 hs' hm0
  | toSucc d w hnz hg hop hpn pb tail ih =>
    simp only [checkNode] at hcheck
    cases hes : c.entries[_]? with
    | none =>
      rw [hes] at hcheck
      rcases a with _ | ⟨_ | _ | _, _ | ⟨_, _⟩⟩ <;> simp only [Bool.false_eq_true] at hcheck
    | some e =>
      rw [hes] at hcheck
      match a, hm, hcheck with
      | .const tv :: v :: a', hm, hcheck =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
        obtain ⟨⟨⟨⟨_, hepc⟩, _⟩, hgoto⟩, _⟩ := hcheck
        cases hm with
        | @cons _ w1 _ S1 hw1 hm1 =>
          simp only [AVal.Matches] at hw1; subst w1
          cases hm1 with
          | @cons _ w2 _ S0 hw2 hm0 =>
            have hst1 := pb.machine.stack
            change _ = [d, w] ++ _ at hst1
            rw [hs] at hst1
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst1
            have hw2eq : w2 = w := hst1.2.1.symm
            subst hw2eq
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, _⟩ := jumpi_run (by rw [hs]; rfl) hj
            have hpc0 : _ = e.pc := by rw [← hpc', hpc, hepc]; simp only [hnz, ↓reduceIte]
            have hs' : _ = S0 ++ base := by rw [← hst']; exact tail2_stack hs pb
            have hcg := hc _ e _ hes hg
            rw [← hpc0] at hcg
            exact ih (parentNext_context hpn).1.trans hcode hcg hs' (frameMatches_gotoCompat hgoto hm0)
  | last => cases ‹_›
  | next _ hrun hpn _ tail ih =>
    simp only [checkNode, Bool.and_eq_true] at hcheck
    cases ha : absNext _ a with
    | none => rw [ha] at hcheck; cases hcheck
    | some a' =>
      rw [ha] at hcheck
      have hpc := (parentNext_nextOp (by rw [hcode]; exact getOp_of_nextAt hcheck.1) hpn).2.1
      obtain ⟨S', hs', hm'⟩ := absNext_sound ha (by rw [hs]) hm hrun
      rw [← hpc] at hcheck
      exact ih (parentNext_context hpn).1.trans hcode hcheck.2 hs' hm'
  | dest hop hpn _ tail ih =>
    simp only [checkNode, Bool.and_eq_true] at hcheck
    obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
    obtain ⟨hpc, -, hb⟩ := jumpdest_run hj
    have hs' : _ = S ++ base := by rw [← hst', ← hb.machine.stack]; exact hs
    have hpc0 : _ = nd.start.pc + 1 := by rw [← hpc', hpc]
    rw [← hpc0] at hcheck
    exact ih (parentNext_context hpn).1.trans hcode hcheck.2 hs' hm
  | jump d hg hop hpn pb tail ih =>
    simp only [checkNode] at hcheck
    cases hes : c.entries[_]? with
    | none =>
      rw [hes] at hcheck
      rcases a with _ | ⟨_ | _ | _, _⟩ <;> simp only [Bool.false_eq_true] at hcheck
    | some e =>
      rw [hes] at hcheck
      match a, hm, hcheck with
      | .const tv :: a', hm, hcheck =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
        obtain ⟨⟨⟨_, hepc⟩, _⟩, hgoto⟩ := hcheck
        cases hm with
        | @cons _ w1 _ S0 hw1 hm0 =>
          simp only [AVal.Matches] at hw1; subst w1
          obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
          obtain ⟨hpc, -, _⟩ := jump_run (by rw [hs]; rfl) hj
          have hs' : _ = S0 ++ base := by rw [← hst']; exact tail_stack hs pb
          have hpc0 : _ = e.pc := by rw [← hpc', hpc, hepc]
          have hcg := hc _ e _ hes hg
          rw [← hpc0] at hcg
          exact ih (parentNext_context hpn).1.trans hcode hcg hs' (frameMatches_gotoCompat hgoto hm0)
  | ret d hop hpn pb =>
    simp only [checkNode] at hcheck
    match a, hm, hcheck with
    | .ret :: a', hm, _ =>
      cases hm with
      | @cons _ w _ S0 hw hm0 =>
        simp only [AVal.Matches] at hw; subst w
        obtain ⟨r', hj, hpc', _⟩ := parentNext_jumpOp hop hpn
        obtain ⟨hpc, -, pb'⟩ := jump_run (by rw [hs]; rfl) hj
        have hst1 := pb'.machine.stack
        change _ = [_] ++ _ at hst1
        rw [hs] at hst1
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst1
        rw [← hpc', hpc, hst1.1]
  | callHalt => cases ‹_›
  | @callRet _ nx' mid' k' e' f0' g' _ d he hg hop hpn pb body retTail cont ih1 ih2 =>
    simp only [checkNode] at hcheck
    rw [he] at hcheck
    match a, hm, hcheck with
    | .const tv :: a', hm, hcheck =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨_, hepc⟩, -⟩, hcall⟩ := hcheck
      cases hm with
      | @cons _ w1 _ S0 hw1 hm0 =>
        simp only [AVal.Matches] at hw1; subst w1
        obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
        obtain ⟨hpc, -, _⟩ := jump_run (by rw [hs]; rfl) hj
        have hs' : _ = S0 ++ base := by rw [← hst']; exact tail_stack hs pb
        have hpc0 : _ = e'.pc := by rw [← hpc', hpc, hepc]
        cases hidx : e'.frame.findIdx? (· == .ret) with
        | none =>
          rw [hidx] at hcall
          obtain ⟨_, _, _, _, hmem, _⟩ := retTail
          exact absurd (List.mem_of_getElem? hmem) (ret_not_mem_of_findIdx_none hidx)
        | some i =>
          rw [hidx] at hcall
          cases hai : a'[i]? with
          | none => rw [hai] at hcall; cases hcall
          | some v =>
            cases v with
            | ret | unk => rw [hai] at hcall; cases hcall
            | const rr =>
              rw [hai] at hcall
              simp only [Bool.and_eq_true] at hcall
              obtain ⟨hcc, hcont⟩ := hcall
              obtain ⟨sf, sr, hsfsr, hmf, hmr⟩ := frameMatches_callCompat hcc hm0
              have hcg := hc k' e' g' he hg
              rw [← hpc0] at hcg
              have hmidpc := ih1 ((parentNext_context hpn).1.trans hcode) hcg
                (by rw [hs', hsfsr]; simp only [List.append_assoc]) hmf
              rw [← hmidpc] at hcont
              have hm2 : FrameMatches ρ
                  (List.replicate e'.rets .unk ++ a'.drop e'.frame.length) (retTail.1 ++ sr) := by
                rw [← retTail.2.1]
                exact List.rel_append (frameMatches_unk_length retTail.1) hmr
              exact ih2 ((spine_context_of_mem (runSpine_end_mem body)).trans
                ((parentNext_context hpn).1.trans hcode)) hcont
                (by rw [retTail.2.2]; simp only [List.append_assoc]) hm2

private theorem deadSub_prefix :
    ∀ (N : Nat) (nd : Frame.Run.Node), (Frame.Run.spine nd.run).length < N → DeadSubClaim nd
  | 0, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, nd, hN => by
    intro hcode m a f ρ S base hcheck hs hm hdead hscan
    have hc := Cert.checked_of_check cert_check
    have hndpc : nd.start.pc ≠ 0x3f25 := hscan.head
    rcases hpn : nd.parentNext with _ | nx
    · have hsp := spine_of_parentNext_none hpn
      refine ⟨fun x hx => ?_, fun mid hrun => ?_⟩
      · rw [hsp, List.mem_singleton] at hx; subst hx; exact hndpc
      · cases hrun with
        | dest _ hpn' => rw [hpn] at hpn'; cases hpn'
        | next _ _ hpn' => rw [hpn] at hpn'; cases hpn'
        | zero _ _ hpn' => rw [hpn] at hpn'; cases hpn'
        | succ _ _ _ _ hpn' => rw [hpn] at hpn'; cases hpn'
        | toZero _ _ hpn' => rw [hpn] at hpn'; cases hpn'
        | toSucc _ _ _ _ _ hpn' => rw [hpn] at hpn'; cases hpn'
        | jump _ _ _ hpn' => rw [hpn] at hpn'; cases hpn'
        | callRet _ _ _ _ _ hpn' => rw [hpn] at hpn'; cases hpn'
        | ret _ _ hpn' => rw [hpn] at hpn'; cases hpn'
        | pcAt _ _ hpn' => rw [hpn] at hpn'; cases hpn'
    have hsp := spine_of_parentNext_some hpn
    have hlen : (Frame.Run.spine nx.run).length < N := by
      rw [hsp, List.length_cons] at hN; omega
    have IH := deadSub_prefix N nx hlen
    have hcode' : nx.start.context.code = code := (parentNext_context hpn).1.trans hcode
    cases f with
    | ret => simp only [subLive, Bool.true_eq_false] at hdead
    | last l =>
      simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = some (.last l) := by
        rw [hcode]; exact getOp_of_haltAt hcheck
      rw [parentNext_halt hop] at hpn; cases hpn
    | undefined =>
      simp only [checkNode, Option.isNone_iff_eq_none] at hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = none := by rw [hcode]; exact hcheck
      rw [parentNext_undefined hop] at hpn; cases hpn
    | dest f0 =>
      simp only [checkNode, Bool.and_eq_true] at hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpdest) := by
        rw [hcode]; exact getOp_of_jumpAt hcheck.1
      obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
      obtain ⟨hpc, -, hb⟩ := jumpdest_run hj
      have hs' : nx.start.state.stack = S ++ base := by rw [← hst', ← hb.machine.stack]; exact hs
      have hpc0 : nx.start.pc = nd.start.pc + 1 := by rw [← hpc', hpc]
      rw [← hpc0] at hcheck
      have hscan' := hscan.cons
      rw [← hpc0] at hscan'
      exact deadSub_cons hsp hndpc (fun mid hr => by cases hr with | dest _ hpn' _ tail =>
        rw [hpn] at hpn'; cases Option.some.inj hpn'; exact tail)
        (IH hcode' m a f0 ρ S base hcheck.2 hs' hm hdead hscan')
    | pcAt p f0 =>
      simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨hat, rfl⟩, hrest⟩ := hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .pc)) := by
        rw [hcode]; exact getOp_of_nextAt hat
      obtain ⟨hrun, hpc, hstep⟩ := parentNext_nextOp hop hpn
      have hstep' : NextOp.step ⟨nd.start.pc, nd.start.context, nd.start.state⟩ (.plain .pc) =
          .next nx.start.pc nx.start.state := by
        rcases hstep with h | ⟨_, _, h⟩; exact h; exact absurd h ofHalt_ne_spawn
      have hs' : nx.start.state.stack = nd.start.pc.toU256 :: S ++ base := by
        rw [pc_step_stack hstep', hs]; rfl
      rw [← hpc] at hrest
      have hscan' := hscan.cons
      rw [← hpc] at hscan'
      exact deadSub_cons hsp hndpc (fun mid hr => by cases hr with | pcAt _ _ hpn' _ _ tail =>
        rw [hpn] at hpn'; cases Option.some.inj hpn'; exact tail)
        (IH hcode' m _ f0 ρ (nd.start.pc.toU256 :: S) base hrest hs' (List.Forall₂.cons rfl hm) hdead hscan')
    | next n f0 =>
      simp only [checkNode, Bool.and_eq_true] at hcheck
      obtain ⟨hat, hcheck⟩ := hcheck
      cases ha : absNext n a with
      | none => rw [ha] at hcheck; cases hcheck
      | some a' =>
        rw [ha] at hcheck
        have hop : nd.start.context.code.getOp nd.start.pc = some (.next n) := by
          rw [hcode]; exact getOp_of_nextAt hat
        obtain ⟨hrun, hpc, _⟩ := parentNext_nextOp hop hpn
        obtain ⟨S', hs', hm'⟩ := absNext_sound ha (by rw [hs]) hm hrun.toNextOpRun
        have hscan' : ScanIn (fun p _ => p ≠ 0x3f25) allEntries (treeScan cert.entries nx.start.pc a' f0) := by
          have he : treeScan cert.entries nd.start.pc a (.next n f0) =
              scanCons nd.start.pc a (treeScan cert.entries (nd.start.pc + n.size) a' f0) := by
            simp only [treeScan, ha]
          rw [he] at hscan; rw [hpc]; exact hscan.cons
        rw [← hpc] at hcheck
        exact deadSub_cons hsp hndpc (fun mid hr => by cases hr with | next _ _ hpn' _ tail =>
          rw [hpn] at hpn'; cases Option.some.inj hpn'; exact tail)
          (IH hcode' m a' f0 ρ S' base hcheck hs' hm' hdead hscan')
    | branch f1 f2 =>
      simp only [subLive, Bool.or_eq_false_iff] at hdead
      simp only [checkNode] at hcheck
      match a, hm, hcheck, hscan with
      | .const tv :: v :: a', hm, hcheck, hscan =>
        simp only [Bool.and_eq_true] at hcheck
        obtain ⟨⟨hat, h1⟩, h2⟩ := hcheck
        cases hm with
        | @cons _ w1 _ S1 hw1 hm1 =>
          simp only [AVal.Matches] at hw1; subst w1
          cases hm1 with
          | @cons _ w2 _ S0 hw2 hm0 =>
            have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
            have hs' : nx.start.state.stack = S0 ++ base := by
              rw [← hst']; exact tail2_stack hs pb
            have hscan' := hscan
            simp only [treeScan] at hscan'
            by_cases hw : w2 = 0
            · subst hw
              have hc1 := taken_zero_a hw2 (Bool.or_eq_true _ _ |>.mp h1)
              have hsc1 := hscan'.branch_zero hw2
              have hpc0 : nx.start.pc = nd.start.pc + 1 := by rw [← hpc', hpc]; simp only [↓reduceIte]
              rw [← hpc0] at hc1 hsc1
              exact deadSub_cons hsp hndpc (fun mid hr => by
                cases hr with
                | zero _ _ hpn' _ tail => rw [hpn] at hpn'; cases Option.some.inj hpn'; exact tail
                | succ d w hnz _ hpn' pb' _ =>
                  have hst1 := pb'.machine.stack
                  change nd.start.state.stack = [d, w] ++ _ at hst1
                  rw [hs] at hst1
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst1
                  exact absurd hst1.2.1.symm hnz)
                (IH hcode' m a' f1 ρ S0 base hc1 hs' hm0 hdead.1 hsc1)
            · have hc2 := taken_succ_a hw2 hw (Bool.or_eq_true _ _ |>.mp h2)
              have hsc2 := hscan'.branch_succ hw2 hw
              have hpc0 : nx.start.pc = tv.toNat := by rw [← hpc', hpc]; simp only [hw, ↓reduceIte]
              rw [← hpc0] at hc2 hsc2
              exact deadSub_cons hsp hndpc (fun mid hr => by
                cases hr with
                | zero d _ hpn' pb' _ =>
                  have hst1 := pb'.machine.stack
                  change nd.start.state.stack = [d, 0] ++ _ at hst1
                  rw [hs] at hst1
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst1
                  exact absurd hst1.2.1 hw
                | succ _ _ _ _ hpn' _ tail => rw [hpn] at hpn'; cases Option.some.inj hpn'; exact tail)
                (IH hcode' m a' f2 ρ S0 base hc2 hs' hm0 hdead.2 hsc2)
      | [], _, hcheck, _ | .ret :: _, _, hcheck, _ | .unk :: _, _, hcheck, _ |
        .const _ :: [], _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
    | branchTo f1 k =>
      have hhk := hook_false_of_subLive_false_branchTo hdead
      simp only [subLive, Bool.or_eq_false_iff] at hdead
      simp only [checkNode] at hcheck
      cases hes : cert.entries[k]? with
      | none =>
        rw [hes] at hcheck
        rcases a with _ | ⟨_ | _ | _, _ | ⟨_, _⟩⟩ <;> simp only [Bool.false_eq_true] at hcheck
      | some e =>
        rw [hes] at hcheck
        match a, hm, hcheck, hscan with
        | .const tv :: v :: a', hm, hcheck, hscan =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
          obtain ⟨⟨⟨⟨hat, hepc⟩, herets⟩, hgoto⟩, h1⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S1 hw1 hm1 =>
            simp only [AVal.Matches] at hw1; subst w1
            cases hm1 with
            | @cons _ w2 _ S0 hw2 hm0 =>
              have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) := by
                rw [hcode]; exact getOp_of_jumpAt hat
              obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
              obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
              have hs' : nx.start.state.stack = S0 ++ base := by
                rw [← hst']; exact tail2_stack hs pb
              have hscan' := hscan
              simp only [treeScan] at hscan'
              by_cases hw : w2 = 0
              · subst hw
                have hc1 := taken_zero_a hw2 h1
                have hsc1 := hscan'.branchTo_zero hw2
                have hpc0 : nx.start.pc = nd.start.pc + 1 := by rw [← hpc', hpc]; simp only [↓reduceIte]
                rw [← hpc0] at hc1 hsc1
                exact deadSub_cons hsp hndpc (fun mid hr => by
                  cases hr with
                  | toZero _ _ hpn' _ tail => rw [hpn] at hpn'; cases Option.some.inj hpn'; exact tail
                  | toSucc d w hnz _ _ hpn' pb' _ =>
                    have hst1 := pb'.machine.stack
                    change nd.start.state.stack = [d, w] ++ _ at hst1
                    rw [hs] at hst1
                    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst1
                    exact absurd hst1.2.1.symm hnz)
                  (IH hcode' m a' f1 ρ S0 base hc1 hs' hm0 hdead.1 hsc1)
              · have hkAll : k ∈ allEntries := hscan'.branchTo_succ hw2 hw
                obtain ⟨g, hg⟩ := cert_prog_of_entry cert k e hes
                have hcg := hc k e g hes hg
                have hsg := scan_ne_3f25_of_ne139 hkAll (ne139_of_hook_false hhk) hes hg
                have hdg := live_false_entry hkAll hdead.2 hes hg
                have hpc0 : nx.start.pc = e.pc := by rw [← hpc', hpc, hepc]; simp only [hw, ↓reduceIte]
                rw [← hpc0] at hcg hsg
                exact deadSub_cons hsp hndpc (fun mid hr => by
                  cases hr with
                  | toZero d _ hpn' pb' _ =>
                    have hst1 := pb'.machine.stack
                    change nd.start.state.stack = [d, 0] ++ _ at hst1
                    rw [hs] at hst1
                    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst1
                    exact absurd hst1.2.1 hw
                  | toSucc _ _ _ hg' _ hpn' _ tail =>
                    rw [hpn] at hpn'; cases Option.some.inj hpn'
                    rw [hg] at hg'; cases Option.some.inj hg'; exact tail)
                  (IH hcode' e.rets e.frame g ρ S0 base hcg hs' (frameMatches_gotoCompat hgoto hm0) hdg hsg)
        | [], _, hcheck, _ | [_], _, hcheck, _ | .ret :: _ :: _, _, hcheck, _ |
          .unk :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
    | jump k =>
      have hhk := hook_false_of_subLive_false_jump hdead
      simp only [subLive] at hdead
      simp only [checkNode] at hcheck
      cases hes : cert.entries[k]? with
      | none =>
        rw [hes] at hcheck
        rcases a with _ | ⟨_ | _ | _, _⟩ <;> simp only [Bool.false_eq_true] at hcheck
      | some e =>
        rw [hes] at hcheck
        match a, hm, hcheck, hscan with
        | .const tv :: a', hm, hcheck, hscan =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
          obtain ⟨⟨⟨hat, hepc⟩, herets⟩, hgoto⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S0 hw1 hm0 =>
            simp only [AVal.Matches] at hw1; subst w1
            have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
            have hs' : nx.start.state.stack = S0 ++ base := by
              rw [← hst']; exact tail_stack hs pb
            have hkAll : k ∈ allEntries := by
              have hsc := hscan; simp only [treeScan] at hsc; exact hsc.2 k List.mem_cons_self
            obtain ⟨g, hg⟩ := cert_prog_of_entry cert k e hes
            have hcg := hc k e g hes hg
            have hsg := scan_ne_3f25_of_ne139 hkAll (ne139_of_hook_false hhk) hes hg
            have hdg := live_false_entry hkAll hdead hes hg
            have hpc0 : nx.start.pc = e.pc := by rw [← hpc', hpc, hepc]
            rw [← hpc0] at hcg hsg
            exact deadSub_cons hsp hndpc (fun mid hr => by
              cases hr with
              | jump _ hg' _ hpn' _ tail =>
                rw [hpn] at hpn'; cases Option.some.inj hpn'
                rw [hg] at hg'; cases Option.some.inj hg'; exact tail)
              (IH hcode' e.rets e.frame g ρ S0 base hcg hs' (frameMatches_gotoCompat hgoto hm0) hdg hsg)
        | [], _, hcheck, _ | .ret :: _, _, hcheck, _ | .unk :: _, _, hcheck, _ =>
          simp only [Bool.false_eq_true] at hcheck
    | callNext k f0 =>
      simp only [checkNode] at hcheck
      cases hes : cert.entries[k]? with
      | none =>
        rw [hes] at hcheck
        rcases a with _ | ⟨_ | _ | _, _⟩ <;> cases f0 <;> simp only [Bool.false_eq_true] at hcheck
      | some e =>
        rw [hes] at hcheck
        match a, f0, hm, hcheck, hscan with
        | .const tv :: a', .dest f0', hm, hcheck, hscan =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
          obtain ⟨⟨⟨hat, hepc⟩, -⟩, hcall⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S0 hw1 hm0 =>
            simp only [AVal.Matches] at hw1; subst w1
            have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
            have hs' : nx.start.state.stack = S0 ++ base := by
              rw [← hst']; exact tail_stack hs pb
            have hpc0 : nx.start.pc = e.pc := by rw [← hpc', hpc, hepc]
            obtain ⟨g, hg⟩ := cert_prog_of_entry cert k e hes
            have hcg := hc k e g hes hg
            rw [← hpc0] at hcg
            cases hidx : e.frame.findIdx? (· == .ret) with
            | none =>
              rw [hidx] at hcall
              have hnr := ret_not_mem_of_findIdx_none hidx
              have hkAll : k ∈ allEntries := by
                have hsc := hscan; simp only [treeScan, hes, hidx] at hsc; exact hsc.2 k List.mem_cons_self
              have hhk : hookEntries.getD k false = false := by
                simp only [subLive, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hdead
                rcases hdead with hl | ⟨hh, _⟩
                · exact hook_false_of_live_false hkAll hl
                · exact hh
              have hnhk := mem_noHookEntries hkAll hhk
              obtain ⟨sf, sr, rfl, hmf, -⟩ := frameMatches_callCompat hcall hm0
              have hsub := prefix_scan_mode_withReturn (M := Unit) (Q := fun _ p _ => p ≠ 0x3f25)
                (μ := fun _ => ()) (R := fun _ => True) (K := fun _ => noHookEntries)
                hc (fun _ => noHook_closed) (fun _ _ _ _ _ _ _ _ => trivial)
                (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk => hk)
                N nx hlen hcode' e.rets e.frame g ρ sf (sr ++ base) hcg
                (by rw [hs']; simp only [List.append_assoc]) (frameMatches_of_ret_not_mem hmf hnr)
                (fun h => absurd h hnr) (noHook_closed k hnhk e g hes hg)
              refine ⟨fun x hx => ?_, fun mid hr => ?_⟩
              · rw [hsp] at hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hndpc
                · rcases hsub with hcov | ⟨hret, -⟩
                  · exact (hcov x hx).1.nodeIn.pc
                  · exact absurd hret hnr
              · cases hr with
                | callRet _ he' _ _ _ _ _ hret' _ =>
                  rw [hes] at he'; cases Option.some.inj he'
                  obtain ⟨_, _, _, _, hmem, _⟩ := hret'
                  exact absurd (List.mem_of_getElem? hmem) hnr
            | some i =>
              rw [hidx] at hcall
              cases hai : a'[i]? with
              | none => simp only [hai, Bool.false_eq_true] at hcall
              | some v =>
                cases v with
                | ret | unk => simp only [hai, Bool.false_eq_true] at hcall
                | const rr =>
                  simp only [hai, Bool.and_eq_true] at hcall
                  obtain ⟨hcc, hcont⟩ := hcall
                  have hscan' := hscan
                  simp only [treeScan, hes, hidx, hai] at hscan'
                  obtain ⟨hkAll, hscont⟩ := hscan'.enter
                  obtain ⟨sf, sr, hsfsr, hmf, hmr⟩ := frameMatches_callCompat hcc hm0
                  have hhk : hookEntries.getD k false = false := by
                    simp only [subLive, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hdead
                    rcases hdead with hl | ⟨hh, _⟩
                    · exact hook_false_of_live_false hkAll hl
                    · exact hh
                  by_cases hl : liveEntries.getD k false = false
                  · have hdg := live_false_entry hkAll hl hes hg
                    have hsg := scan_ne_3f25_of_ne139 hkAll (ne139_of_hook_false hhk) hes hg
                    have hIH := IH hcode' e.rets e.frame g rr sf (sr ++ base) hcg
                      (by rw [hs', hsfsr]; simp only [List.append_assoc]) hmf hdg hsg
                    refine ⟨fun x hx => ?_, fun mid hr => ?_⟩
                    · rw [hsp] at hx
                      rcases List.mem_cons.mp hx with rfl | hx
                      · exact hndpc
                      · exact hIH.1 x hx
                    · cases hr with
                      | callRet _ _ hg' _ hpn' _ body _ _ =>
                        rw [hpn] at hpn'; cases Option.some.inj hpn'
                        rw [hg] at hg'; cases Option.some.inj hg'
                        exact hIH.2 _ body
                  · have hlive : liveEntries.getD k false = true := Bool.eq_true_of_not_eq_false hl
                    have hf0 : subLive liveEntries (.dest f0') = false := by
                      simp only [subLive, hlive, hhk, Bool.false_or, Bool.true_and] at hdead
                      exact hdead
                    have hnhk := mem_noHookEntries hkAll hhk
                    have hsub := prefix_scan_mode_withReturn (M := Unit) (Q := fun _ p _ => p ≠ 0x3f25)
                      (μ := fun _ => ()) (R := fun _ => True) (K := fun _ => noHookEntries)
                      hc (fun _ => noHook_closed) (fun _ _ _ _ _ _ _ _ => trivial)
                      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk => hk)
                      N nx hlen hcode' e.rets e.frame g rr sf (sr ++ base) hcg
                      (by rw [hs', hsfsr]; simp only [List.append_assoc]) hmf (fun _ => trivial)
                      (noHook_closed k hnhk e g hes hg)
                    refine ⟨fun x hx => ?_, fun mid_out hr => ?_⟩
                    · rw [hsp] at hx
                      rcases List.mem_cons.mp hx with rfl | hx
                      · exact hndpc
                      · rcases hsub with hcov | ⟨-, mid, hmid, hmidpc, ⟨S1, hS1, hlen1⟩, _, hcov⟩
                        · exact (hcov x hx).1.nodeIn.pc
                        · rcases hcov x hx with h | h
                          · exact h.1.nodeIn.pc
                          · have hlen2 : (Frame.Run.spine mid.run).length < N :=
                              Nat.lt_of_le_of_lt (spine_length_le_of_mem hmid) hlen
                            have hcodem : mid.start.context.code = code := by
                              rw [spine_context_of_mem (by rw [hsp]; exact List.mem_cons_of_mem _ hmid)]
                              exact hcode
                            have hm2 : FrameMatches ρ
                                (List.replicate e.rets .unk ++ a'.drop e.frame.length) (S1 ++ sr) := by
                              rw [← hlen1]
                              exact List.rel_append (frameMatches_unk_length S1) hmr
                            rw [← hmidpc] at hcont hscont
                            exact (deadSub_prefix N mid hlen2 hcodem m _ (.dest f0') ρ (S1 ++ sr) base
                              hcont (by rw [hS1]; simp only [List.append_assoc]) hm2 hf0 hscont).1 x h
                    · cases hr with
                      | callRet _ he' hg' _ hpn' pb body retTail cont =>
                        rw [hpn] at hpn'; cases Option.some.inj hpn'
                        rw [hes] at he'; cases Option.some.inj he'
                        rw [hg] at hg'; cases Option.some.inj hg'
                        rename_i mid'
                        have hmid : mid' ∈ Frame.Run.spine nx.run := runSpine_end_mem body
                        have hmidpc := runSpine_ret_pc hc hcode' hcg
                          (by rw [hs', hsfsr]; simp only [List.append_assoc]) hmf body
                        have hlen2 : (Frame.Run.spine mid'.run).length < N :=
                          Nat.lt_of_le_of_lt (spine_length_le_of_mem hmid) hlen
                        have hcodem : mid'.start.context.code = code := by
                          rw [spine_context_of_mem (by rw [hsp]; exact List.mem_cons_of_mem _ hmid)]
                          exact hcode
                        have hm2 : FrameMatches ρ
                            (List.replicate e.rets .unk ++ a'.drop e.frame.length) (retTail.1 ++ sr) := by
                          rw [← retTail.2.1]
                          exact List.rel_append (frameMatches_unk_length retTail.1) hmr
                        rw [← hmidpc] at hcont hscont
                        exact (deadSub_prefix N mid' hlen2 hcodem m _ (.dest f0') ρ (retTail.1 ++ sr) base
                          hcont (by rw [retTail.2.2]; simp only [List.append_assoc]) hm2 hf0 hscont).2 _ cont
        | [], _, _, hcheck, _ | .ret :: _, _, _, hcheck, _ | .unk :: _, _, _, hcheck, _ |
          .const _ :: _, .next _ _, _, hcheck, _ | .const _ :: _, .last _, _, hcheck, _ |
          .const _ :: _, .branch _ _, _, hcheck, _ | .const _ :: _, .branchTo _ _, _, hcheck, _ |
          .const _ :: _, .jump _, _, hcheck, _ | .const _ :: _, .callNext _ _, _, hcheck, _ |
          .const _ :: _, .ret, _, hcheck, _ | .const _ :: _, .pcAt _ _, _, hcheck, _ |
          .const _ :: _, .undefined, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck

/-! ### Straight-line memory soundness for `c44` (`t_306c_c44`) and `t_3f3d_c139` -/

private theorem watchPcOk_306c_range :
    (List.range' 0x306c 64).all (fun pc => watchPcOk pc .ge140 []) = true := by decide +kernel

private theorem watchPcOk_3f3d_range :
    (List.range' 0x3f3d 75).all (fun pc => watchPcOk pc .ge140 []) = true := by decide +kernel

private theorem memWatchNode_of_ge140 {x : Frame.Run.Node}
    (hm : PtrMode.ge140.Matches x.start.state.memory)
    (hok : watchPcOk x.start.pc .ge140 [] = true) : MemWatchNode x :=
  ⟨.ge140, fun _ => 0, [], [], x.start.state.stack, hm, rfl, .nil, hok⟩

private theorem watchPcOk_of_306c {pc : Nat} (h1 : 0x306c ≤ pc) (h2 : pc < 0x306c + 64) :
    watchPcOk pc .ge140 [] = true :=
  List.all_eq_true.mp watchPcOk_306c_range pc (List.mem_range'.mpr ⟨pc - 0x306c, by omega, by omega⟩)

private theorem watchPcOk_of_3f3d {pc : Nat} (h1 : 0x3f3d ≤ pc) (h2 : pc < 0x3f3d + 75) :
    watchPcOk pc .ge140 [] = true :=
  List.all_eq_true.mp watchPcOk_3f3d_range pc (List.mem_range'.mpr ⟨pc - 0x3f3d, by omega, by omega⟩)

private theorem no_hook_of_none {nd : Frame.Run.Node} (hpn : nd.parentNext = none)
    (hne : nd.start.pc ≠ 0x3f25) : ∀ x ∈ Frame.Run.spine nd.run, ¬ ReachesHookCall x := by
  intro x hx ⟨t, ht, htp⟩
  rw [spine_of_parentNext_none hpn, List.mem_singleton] at hx
  subst hx
  rw [spine_of_parentNext_none hpn, List.mem_singleton] at ht
  subst ht
  exact hne htp

private theorem straight_wrap {Q : Frame.Run.Node → Prop} {R : Frame.Run.Node → Prop} {nd nx : Frame.Run.Node}
    (hpn : nd.parentNext = some nx) (hne : nd.start.pc ≠ 0x3f25) (hnd : Q nd)
    (h : (∀ x ∈ Frame.Run.spine nx.run, ReachesHookCall x → Q x) ∨
      (∃ mid ∈ Frame.Run.spine nx.run, R mid ∧
        ∀ x ∈ Frame.Run.spine nx.run, (ReachesHookCall x → Q x) ∨ x ∈ Frame.Run.spine mid.run)) :
    (∀ x ∈ Frame.Run.spine nd.run, ReachesHookCall x → Q x) ∨
      (∃ mid ∈ Frame.Run.spine nd.run, R mid ∧
        ∀ x ∈ Frame.Run.spine nd.run, (ReachesHookCall x → Q x) ∨ x ∈ Frame.Run.spine mid.run) := by
  have hsp := spine_of_parentNext_some hpn
  rcases h with h | ⟨mid, hmid, hr, hcov⟩
  · left
    intro x hx hrx
    rw [hsp] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hnd
    · exact h x hx hrx
  · right
    refine ⟨mid, by rw [hsp]; exact List.mem_cons_of_mem _ hmid, hr, fun x hx => ?_⟩
    rw [hsp] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl fun _ => hnd
    · exact hcov x hx

private theorem straight_step_next {nd : Frame.Run.Node} {p : Nat} {op : NextOp}
    (hc : nd.start.context.code = code) (hp : nd.start.pc = p) (hne : p ≠ 0x3f25)
    (hop : nextAtD decT p op = true)
    (hpot : ∀ z ∈ Frame.Run.spine nd.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    {R : Frame.Run.Node → Prop} (hnd : MemWatchNode nd)
    (k : ∀ nx, nd.parentNext = some nx → nx.start.context.code = code → nx.start.pc = p + op.size →
      NextOp.Run nd.start.context nd.start.state op nx.start.state →
      (∀ z ∈ Frame.Run.spine nx.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) →
      (∀ x ∈ Frame.Run.spine nx.run, ReachesHookCall x → MemWatchNode x) ∨
        (∃ mid ∈ Frame.Run.spine nx.run, R mid ∧
          ∀ x ∈ Frame.Run.spine nx.run, (ReachesHookCall x → MemWatchNode x) ∨ x ∈ Frame.Run.spine mid.run)) :
    (∀ x ∈ Frame.Run.spine nd.run, ReachesHookCall x → MemWatchNode x) ∨
      (∃ mid ∈ Frame.Run.spine nd.run, R mid ∧
        ∀ x ∈ Frame.Run.spine nd.run, (ReachesHookCall x → MemWatchNode x) ∨ x ∈ Frame.Run.spine mid.run) := by
  rcases hpn : nd.parentNext with _ | nx
  · left; exact fun x hx hr => absurd hr (no_hook_of_none hpn (by rw [hp]; exact hne) x hx)
  · have hop' : nd.start.context.code.getOp nd.start.pc = some (.next op) := by
      rw [hc, hp]; exact nextAt_of_nextAtD decT_apply hop
    obtain ⟨hrun, hpc', _⟩ := parentNext_nextOp hop' hpn
    have hpot' : ∀ z ∈ Frame.Run.spine nx.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63 :=
      fun z hz => hpot z (by rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ hz)
    exact straight_wrap hpn (by rw [hp]; exact hne) hnd
      (k nx hpn ((parentNext_context hpn).1.trans hc) (by rw [hpc', hp]) hrun.toNextOpRun hpot')

private theorem c44_mem_sound {sub : Frame.Run.Node} {off len dst ret : U256} {rest : List U256}
    (hcode : sub.start.context.code = code) (hpc : sub.start.pc = 0x306c)
    (hst : sub.start.state.stack = off :: len :: dst :: ret :: rest)
    (hdst : 0x140 ≤ dst.toNat) (hptr : PtrMode.ge140.Matches sub.start.state.memory)
    (hpot : ∀ z ∈ Frame.Run.spine sub.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    (∀ x ∈ Frame.Run.spine sub.run, ReachesHookCall x → MemWatchNode x) ∨
      (∃ mid ∈ Frame.Run.spine sub.run, mid.start.pc = ret.toNat ∧
        (∃ endPtr : U256, mid.start.state.stack = endPtr :: rest) ∧
        PtrMode.ge140.Matches mid.start.state.memory ∧
        ∀ x ∈ Frame.Run.spine sub.run, (ReachesHookCall x → MemWatchNode x) ∨ x ∈ Frame.Run.spine mid.run) := by
  rcases hpn0 : sub.parentNext with _ | nd
  · left; exact fun x hx hr => absurd hr (no_hook_of_none hpn0 (by rw [hpc]; decide) x hx)
  have hop0 : sub.start.context.code.getOp sub.start.pc = some (.jump .jumpdest) := by
    rw [hcode, hpc]; exact op_jump (j := .jumpdest) (by decide +kernel)
  obtain ⟨r0, hj0, hpc1, hst1⟩ := parentNext_jumpOp hop0 hpn0
  obtain ⟨hpc1', -, hb0⟩ := jumpdest_run hj0
  have hpot1 : ∀ z ∈ Frame.Run.spine nd.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63 :=
    fun z hz => hpot z (by rw [spine_of_parentNext_some hpn0]; exact List.mem_cons_of_mem _ hz)
  have hc : nd.start.context.code = code := (parentNext_context hpn0).1.trans hcode
  have hp : nd.start.pc = 0x306d := by rw [← hpc1, hpc1', hpc]
  have hs : nd.start.state.stack = off :: len :: dst :: ret :: rest := by
    rw [← hst1, ← hb0.machine.stack, hst]
  have hm : PtrMode.ge140.Matches nd.start.state.memory := by
    rw [← hst1, ← hb0.machine.memory]; exact hptr
  have hsubW : MemWatchNode sub := memWatchNode_of_ge140 hptr (by rw [hpc]; exact watchPcOk_of_306c (by decide) (by decide))
  refine straight_wrap hpn0 (by rw [hpc]; decide) hsubW ?_
  -- Step 1..26 via straight_step_next
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot1
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_push hr; rw [hs] at hs; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_dup (by rw [hs]; rfl) hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_push hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_swap hs rfl hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_swap hs rfl hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_push hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_swap hs rfl hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_dup (by rw [hs]; rfl) hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_dup (by rw [hs]; rfl) hr; rw [hmem] at hm
  -- 0x3098: mstore at dst
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_
  have hdst32 : dst.toNat + 32 < 2 ^ 63 :=
    mstore_addr_lt_of_potential hr hs (hpot nd (spine_self_mem nd))
  obtain ⟨hs, hmem, _⟩ := step_mstore hs hr
  have hm : PtrMode.ge140.Matches nd.start.state.memory := by
    have h64 : nd.start.state.memory.wordAt 64 = _ := by
      rw [hmem]; exact Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))
    simpa only [PtrMode.Matches, h64] using hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_dup (by rw [hs]; rfl) hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_dup (by rw [hs]; rfl) hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_binary (op := .add) rfl hs hr; rw [hmem] at hm
  -- 0x309c: calldatacopy at dst + 0x20, size len
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_
  have h20 : (Bytes.toU256 [0x20] : U256).toNat = 32 := by decide
  have hdstAdd : (dst + Bytes.toU256 [0x20]).toNat = dst.toNat + 32 := by
    rw [WordBits.toNat_add_lt, h20, Nat.mod_eq_of_lt (by have : 2 ^ 63 < 2 ^ 256 := by decide; omega)]
  have hlen63 : len.toNat < 2 ^ 63 := by
    by_cases h0 : len.toNat = 0
    · rw [h0]; decide
    · have hc := calldatacopy_bounds_of_potential hr hs h0 (hpot nd (spine_self_mem nd))
      omega
  obtain ⟨hs, hmem, _⟩ := step_calldatacopy hs hr
  have hm : PtrMode.ge140.Matches nd.start.state.memory := by
    have h64 : nd.start.state.memory.wordAt 64 = _ := by
      rw [hmem]; exact Memory.wordAt_write_disjoint _ _ _ _ (.inr (by rw [hdstAdd]; omega))
    simpa only [PtrMode.Matches, h64] using hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_push hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_dup (by rw [hs]; rfl) hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_dup (by rw [hs]; rfl) hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_dup (by rw [hs]; rfl) hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_binary (op := .add) rfl hs hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_binary (op := .add) rfl hs hr; rw [hmem] at hm
  -- 0x30a3: mstore at (dst + len) + 0x20
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_
  have haddr2 : (dst + len + Bytes.toU256 [0x20]).toNat = dst.toNat + len.toNat + 32 := by
    have hpow : 2 ^ 63 + 2 ^ 63 + 32 < 2 ^ 256 := by decide
    rw [WordBits.toNat_add_lt, WordBits.toNat_add_lt, h20, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hs, hmem, _⟩ := step_mstore hs hr
  have hm : PtrMode.ge140.Matches nd.start.state.memory := by
    have h64 : nd.start.state.memory.wordAt 64 = _ := by
      rw [hmem]; exact Memory.wordAt_write_disjoint _ _ _ _ (.inr (by rw [haddr2]; omega))
    simpa only [PtrMode.Matches, h64] using hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_binary (op := .add) rfl hs hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_binary (op := .and) rfl hs hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_binary (op := .add) rfl hs hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_binary (op := .add) rfl hs hr; rw [hmem] at hm
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    fun nd _ hc hp hr hpot => ?_; obtain ⟨hs, hmem, _⟩ := step_swap hs rfl hr; rw [hmem] at hm
  -- 0x30a9: JUMP (.ret)
  rcases hpnRet : nd.parentNext with _ | mid
  · left; exact fun x hx hr => absurd hr (no_hook_of_none hpnRet (by rw [hp]; decide) x hx)
  have hopRet : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
    rw [hc, hp]; exact op_jump (by decide +kernel)
  obtain ⟨rRet, hjRet, hpcRet, hstRet⟩ := parentNext_jumpOp hopRet hpnRet
  obtain ⟨hpcRet', -, pbRet⟩ := jump_run (by rw [hs]; rfl) hjRet
  have hmidStack : mid.start.state.stack = _ :: rest := by
    have hst1 := pbRet.machine.stack
    change nd.start.state.stack = [ret] ++ _ at hst1
    rw [hs, List.singleton_append, List.cons.injEq] at hst1
    rw [← hstRet, ← hst1.2]
  have hmidMem : PtrMode.ge140.Matches mid.start.state.memory := by
    rw [← hstRet, ← pbRet.machine.memory]; exact hm
  have hmidPc : mid.start.pc = ret.toNat := by rw [← hpcRet, hpcRet']
  exact straight_wrap hpnRet (by rw [hp]; decide)
    (memWatchNode_of_ge140 hm (by rw [hp]; exact watchPcOk_of_306c (by decide) (by decide)))
    (.inr ⟨mid, spine_self_mem mid, ⟨hmidPc, ⟨_, hmidStack⟩, hmidMem⟩,
      fun x hx => .inr hx⟩)

private theorem step_word_returnData {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {row : WordRow} (hf : PlainOp.family op = .word row)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  obtain ⟨_, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.run, PlainOp.runCore, hf, Family.run] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  exact (WordRow.step_ok hm).2.choose_spec.choose_spec.choose_spec.2.2.2.2.1

private theorem step_shuffle_returnData {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {row : ShuffleRow} (hf : PlainOp.family op = .shuffle row)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  obtain ⟨_, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.run, PlainOp.runCore, hf, Family.run] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  exact (ShuffleRow.step_ok hm).2.2.2.2.2

private theorem step_mem_returnData {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {row : MemoryRow} (hf : PlainOp.family op = .memory row)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  obtain ⟨_, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.run, PlainOp.runCore, hf, Family.run] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  exact (MemoryRow.step_ok hm).2.choose_spec.choose_spec.choose_spec.2.2.2.2.2

private theorem step_push_returnData {ctx : CallContext} {s s' : Frame.State} {bs : Bytes}
    {hb : bs.length ≤ 32} (run : NextOp.Run ctx s (.push bs hb) s') :
    s'.machine.returnData = s.machine.returnData := by
  cases nr : NodeRun.of_nextOpRun run with
  | next _ h =>
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok (ofHalt_next h).1
    exact (WordRow.step_ok hm).2.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  | callDone _ h => exact absurd h ofHalt_ne_spawn
  | callRan _ h => exact absurd h ofHalt_ne_spawn

private theorem newPtr_ge140_bounds {oldPtr rds : U256}
    (hlo : 0x140 ≤ oldPtr.toNat) (h63 : oldPtr.toNat + 32 < 2 ^ 63)
    (hrd : rds.toNat ≠ 0 → oldPtr.toNat + 32 + rds.toNat < 2 ^ 63) :
    let rounded := (rds + Bytes.toU256 [0x3f]) &&& Bytes.toU256 (List.replicate 31 0xff ++ [0xe0])
    let newPtr := oldPtr + rounded
    0x140 ≤ newPtr.toNat ∧ newPtr.toNat < pow2_64 := by
  intro rounded newPtr
  have hmask : Bytes.toU256 (List.replicate 31 0xff ++ [0xe0]) = Nat.toU256 (2 ^ 256 - 32) := by
    decide +kernel
  have h3f : (Bytes.toU256 [0x3f] : U256) = Nat.toU256 0x3f := by decide
  have hrds63 : rds.toNat < 2 ^ 63 := by
    by_cases h0 : rds.toNat = 0
    · rw [h0]; decide
    · have := hrd h0; omega
  have hsum : (rds + Bytes.toU256 [0x3f]).toNat = rds.toNat + 63 := by
    rw [h3f, U256.toNat_add_toU256_of_lt (by have : 2 ^ 63 + 0x3f < 2 ^ 256 := by decide; omega)]
  have hround_eq : rounded.toNat = (rds.toNat + 63) - (rds.toNat + 63) % 32 := by
    show ((rds + Bytes.toU256 [0x3f]) &&& Bytes.toU256 (List.replicate 31 0xff ++ [0xe0])).toNat = _
    rw [hmask, u256_and_alignMask_toNat, hsum]
  have hpow : pow2_64 = 2 ^ 64 := by decide
  have hlt : oldPtr.toNat + rounded.toNat < 2 ^ 256 := by
    have : 2 ^ 63 + 2 ^ 63 + 64 < 2 ^ 256 := by decide
    omega
  rw [show newPtr.toNat = oldPtr.toNat + rounded.toNat from WordBits.toNat_add_lt _ _ hlt, hpow]
  omega

private theorem t_3f3d_tail_wrap {nd nx : Frame.Run.Node} {newPtr : U256}
    (hpn : nd.parentNext = some nx) (hne : nd.start.pc ≠ 0x3f25)
    (h64 : nd.start.state.memory.wordAt 64 = newPtr)
    (hok : watchPcOk nd.start.pc .ge140 [] = true)
    (h : (∀ x ∈ Frame.Run.spine nx.run, ReachesHookCall x → MemWatchNode x) ∧
      ((∀ x ∈ Frame.Run.spine nx.run, ¬ ReachesHookCall x) ∨
        (0x140 ≤ newPtr.toNat ∧ newPtr.toNat < pow2_64))) :
    (∀ x ∈ Frame.Run.spine nd.run, ReachesHookCall x → MemWatchNode x) ∧
      ((∀ x ∈ Frame.Run.spine nd.run, ¬ ReachesHookCall x) ∨
        (0x140 ≤ newPtr.toNat ∧ newPtr.toNat < pow2_64)) := by
  have hsp := spine_of_parentNext_some hpn
  refine ⟨fun x hx hrx => ?_, ?_⟩
  · rw [hsp] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases h.2 with hno | hge
      · exact absurd (reachesHook_of_cons hpn hne hrx) (hno nx (spine_self_mem nx))
      · exact memWatchNode_of_ge140 (by rw [PtrMode.Matches, h64]; exact hge) hok
    · exact h.1 x hx hrx
  · rcases h.2 with hno | hge
    · left
      intro x hx hrx
      rw [hsp] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hno nx (spine_self_mem nx) (reachesHook_of_cons hpn hne hrx)
      · exact hno x hx hrx
    · exact .inr hge

private theorem t_3f3d_tail_step {nd : Frame.Run.Node} {p : Nat} {op : NextOp} {newPtr : U256}
    (hc : nd.start.context.code = code) (hp : nd.start.pc = p) (hne : p ≠ 0x3f25)
    (hop : nextAtD decT p op = true)
    (hpot : ∀ z ∈ Frame.Run.spine nd.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (h64 : nd.start.state.memory.wordAt 64 = newPtr)
    (hok : watchPcOk p .ge140 [] = true)
    (k : ∀ nx, nd.parentNext = some nx → nx.start.context.code = code → nx.start.pc = p + op.size →
      NextOp.Run nd.start.context nd.start.state op nx.start.state →
      (∀ z ∈ Frame.Run.spine nx.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) →
      (∀ x ∈ Frame.Run.spine nx.run, ReachesHookCall x → MemWatchNode x) ∧
        ((∀ x ∈ Frame.Run.spine nx.run, ¬ ReachesHookCall x) ∨
          (0x140 ≤ newPtr.toNat ∧ newPtr.toNat < pow2_64))) :
    (∀ x ∈ Frame.Run.spine nd.run, ReachesHookCall x → MemWatchNode x) ∧
      ((∀ x ∈ Frame.Run.spine nd.run, ¬ ReachesHookCall x) ∨
        (0x140 ≤ newPtr.toNat ∧ newPtr.toNat < pow2_64)) := by
  rcases hpn : nd.parentNext with _ | nx
  · exact ⟨fun x hx hr => absurd hr (no_hook_of_none hpn (by rw [hp]; exact hne) x hx),
      .inl (no_hook_of_none hpn (by rw [hp]; exact hne))⟩
  · have hop' : nd.start.context.code.getOp nd.start.pc = some (.next op) := by
      rw [hc, hp]; exact nextAt_of_nextAtD decT_apply hop
    obtain ⟨hrun, hpc', _⟩ := parentNext_nextOp hop' hpn
    have hpot' : ∀ z ∈ Frame.Run.spine nx.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63 :=
      fun z hz => hpot z (by rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ hz)
    exact t_3f3d_tail_wrap hpn (by rw [hp]; exact hne) h64 (by rw [hp]; exact hok)
      (k nx hpn ((parentNext_context hpn).1.trans hc) (by rw [hpc', hp]) hrun.toNextOpRun hpot')

private theorem checkNode_3f86 :
    checkNode code cert.entries 1 0x3f86
      [.const (Nat.toU256 0x3f8f), .unk, .unk, .unk, .unk, .ret, .unk]
      (.branch t_3f87_c62 t_3f8f_c139) = true :=
  checkNode_of_fast codeTrie (by decide +kernel)

private theorem checkMem64_3f86 :
    checkMem64Node 139 1 [(.ge140, [.ge140 0])] 0x3f86
      [⟨.const 0x3f8f, 0, .none⟩, ⟨.unk, 0, .none⟩, ⟨.unk, 0, .none⟩,
       ⟨.unk, 0, .none⟩, ⟨.unk, 0, .none⟩, ⟨.ge140 0, 0, .none⟩, ⟨.ge140 0, 0, .none⟩]
      .ge140 1 (.branch t_3f87_c62 t_3f8f_c139) = true := by decide +kernel

private theorem scan_3f86_tail :
    (treeScan cert.entries 0x3f86
      [.const (Nat.toU256 0x3f8f), .unk, .unk, .unk, .unk, .ret, .unk]
      (.branch t_3f87_c62 t_3f8f_c139)).1.all (fun pa => pa.1 != 0x3f25) = true ∧
    (treeScan cert.entries 0x3f86
      [.const (Nat.toU256 0x3f8f), .unk, .unk, .unk, .unk, .ret, .unk]
      (.branch t_3f87_c62 t_3f8f_c139)).2.all (fun j => decide (j ∈ allEntries)) = true := by
  decide +kernel

private theorem watchPcOk_3f3d_any_range :
    (List.range' 0x3f6e 15).all (fun pc => watchPcOk pc .any []) = true := by decide +kernel

private theorem watchPcOk_of_3f3d_any {pc : Nat} (h1 : 0x3f6e ≤ pc) (h2 : pc < 0x3f6e + 15) :
    watchPcOk pc .any [] = true :=
  List.all_eq_true.mp watchPcOk_3f3d_any_range pc (List.mem_range'.mpr ⟨pc - 0x3f6e, by omega, by omega⟩)

private theorem memWatchNode_of_any {x : Frame.Run.Node}
    (hok : watchPcOk x.start.pc .any [] = true) : MemWatchNode x :=
  ⟨.any, fun _ => 0, [], [], x.start.state.stack, trivial, rfl, .nil, hok⟩

private theorem len_lt_of_parentNext {nd nx : Frame.Run.Node} {N : Nat}
    (hpn : nd.parentNext = some nx) (hlen : (Frame.Run.spine nd.run).length < N) :
    (Frame.Run.spine nx.run).length < N := by
  have hle := spine_length_le_of_mem (by rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ (spine_self_mem nx))
  omega

private def MemWatchClaim (nd : Frame.Run.Node) : Prop :=
  nd.start.context.code = code →
  (∀ z ∈ Frame.Run.spine nd.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) →
  ∀ (curIdx rets : Nat) (outs : List (PtrMode × List VBound))
    (a : List AVal) (f : SFunc) (ρ : U256) (S base : List U256)
    (st : List FVal) (ptr : PtrMode) (nextId : Nat) (env : Nat → U256),
    checkNode code cert.entries rets nd.start.pc a f = true →
    checkMem64Node curIdx rets outs nd.start.pc st ptr nextId f = true →
    nd.start.state.stack = S ++ base → FrameMatches ρ a S →
    0 < nextId → IdsBelow nextId st → StackMatches env st S → ptr.Matches nd.start.state.memory →
    (curIdx = 139 → safe139 rets outs nd.start.pc a (st.map FVal.bound) ptr f = true) → curIdx ≠ 44 →
    (nd.start.pc = 0x3f25 → curIdx = 139 ∧ f = t_3f25_c139) →
    (∀ pa ∈ (treeScan cert.entries nd.start.pc a f).1.tail, pa.1 ≠ 0x3f25) →
    (∀ k ∈ (treeScan cert.entries nd.start.pc a f).2, k ∈ allEntries) →
    (∀ x ∈ Frame.Run.spine nd.run, ReachesHookCall x → MemWatchNode x) ∨
      (AVal.ret ∈ a ∧ ∃ mid ∈ Frame.Run.spine nd.run, mid.start.pc = ρ.toNat ∧
        (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = rets) ∧
        (∃ outp ∈ outs, outp.1.Matches mid.start.state.memory ∧
          List.Forall₂ VBound.Matches outp.2 (mid.start.state.stack.take rets)) ∧
        ∀ x ∈ Frame.Run.spine nd.run,
          (ReachesHookCall x → MemWatchNode x) ∨ x ∈ Frame.Run.spine mid.run)

private theorem memWatch_cons {nd nx : Frame.Run.Node} {rets : Nat}
    {outs : List (PtrMode × List VBound)} {ρ : U256} {base : List U256} {a a' : List AVal}
    (hsp : Frame.Run.spine nd.run = nd :: Frame.Run.spine nx.run)
    (hnd : MemWatchNode nd) (hret : AVal.ret ∈ a' → AVal.ret ∈ a)
    (h : (∀ x ∈ Frame.Run.spine nx.run, ReachesHookCall x → MemWatchNode x) ∨
      (AVal.ret ∈ a' ∧ ∃ mid ∈ Frame.Run.spine nx.run, mid.start.pc = ρ.toNat ∧
        (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = rets) ∧
        (∃ outp ∈ outs, outp.1.Matches mid.start.state.memory ∧
          List.Forall₂ VBound.Matches outp.2 (mid.start.state.stack.take rets)) ∧
        ∀ x ∈ Frame.Run.spine nx.run,
          (ReachesHookCall x → MemWatchNode x) ∨ x ∈ Frame.Run.spine mid.run)) :
    (∀ x ∈ Frame.Run.spine nd.run, ReachesHookCall x → MemWatchNode x) ∨
      (AVal.ret ∈ a ∧ ∃ mid ∈ Frame.Run.spine nd.run, mid.start.pc = ρ.toNat ∧
        (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = rets) ∧
        (∃ outp ∈ outs, outp.1.Matches mid.start.state.memory ∧
          List.Forall₂ VBound.Matches outp.2 (mid.start.state.stack.take rets)) ∧
        ∀ x ∈ Frame.Run.spine nd.run,
          (ReachesHookCall x → MemWatchNode x) ∨ x ∈ Frame.Run.spine mid.run) := by
  rcases h with h | ⟨hr, mid, hmid, hpc, hstk, hout, hcov⟩
  · left
    intro x hx hrx
    rw [hsp] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hnd
    · exact h x hx hrx
  · right
    refine ⟨hret hr, mid, by rw [hsp]; exact List.mem_cons_of_mem _ hmid, hpc, hstk, hout, fun x hx => ?_⟩
    rw [hsp] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl fun _ => hnd
    · exact hcov x hx

private theorem memWatch_of_deadSub {nd : Frame.Run.Node}
    (h : ∀ x ∈ Frame.Run.spine nd.run, x.start.pc ≠ 0x3f25) :
    ∀ x ∈ Frame.Run.spine nd.run, ReachesHookCall x → MemWatchNode x := by
  intro x hx ⟨t, ht, htp⟩
  exact absurd htp (h t (spine_mem_spine_trans hx ht))

private theorem treeScan_tail_of_cons {pc : Nat} {a : List AVal} {s : Scan}
    (h1 : ∀ pa ∈ (scanCons pc a s).1.tail, pa.1 ≠ 0x3f25)
    (h2 : ∀ k ∈ (scanCons pc a s).2, k ∈ allEntries) :
    ScanIn (fun p _ => p ≠ 0x3f25) allEntries s :=
  ⟨by simpa only [scanCons, List.tail_cons] using h1, h2⟩

private theorem treeScan_tail_of_enter {pc k : Nat} {a : List AVal} {s : Scan}
    (h1 : ∀ pa ∈ (scanEnter pc a k s).1.tail, pa.1 ≠ 0x3f25)
    (h2 : ∀ j ∈ (scanEnter pc a k s).2, j ∈ allEntries) :
    k ∈ allEntries ∧ ScanIn (fun p _ => p ≠ 0x3f25) allEntries s := by
  simp only [scanEnter, List.tail_cons, List.mem_cons] at h1 h2
  exact ⟨h2 k (.inl rfl), ⟨h1, fun j hj => h2 j (.inr hj)⟩⟩

private theorem scanBranch_tail_zero {pc : Nat} {a : List AVal} {ρ : U256} {v : AVal} {s t : Scan}
    (hw : AVal.Matches ρ v 0)
    (h1 : ∀ pa ∈ (scanBranch pc a v s t).1.tail, pa.1 ≠ 0x3f25)
    (h2 : ∀ k ∈ (scanBranch pc a v s t).2, k ∈ allEntries) :
    ScanIn (fun p _ => p ≠ 0x3f25) allEntries s := by
  cases v with
  | const w =>
    simp only [AVal.Matches] at hw; subst hw
    simp only [scanBranch, ↓reduceIte, scanCons, List.tail_cons] at h1 h2
    exact ⟨h1, h2⟩
  | ret | unk =>
    simp only [scanBranch, scanJoin, List.tail_cons] at h1 h2
    exact ⟨fun p hp => h1 p (List.mem_append_left _ hp), fun j hj => h2 j (List.mem_append_left _ hj)⟩

private theorem scanBranch_tail_succ {pc : Nat} {a : List AVal} {ρ w : U256} {v : AVal} {s t : Scan}
    (hw : AVal.Matches ρ v w) (hnz : w ≠ 0)
    (h1 : ∀ pa ∈ (scanBranch pc a v s t).1.tail, pa.1 ≠ 0x3f25)
    (h2 : ∀ k ∈ (scanBranch pc a v s t).2, k ∈ allEntries) :
    ScanIn (fun p _ => p ≠ 0x3f25) allEntries t := by
  cases v with
  | const w' =>
    simp only [AVal.Matches] at hw; subst hw
    simp only [scanBranch, hnz, ↓reduceIte, scanCons, List.tail_cons] at h1 h2
    exact ⟨h1, h2⟩
  | ret | unk =>
    simp only [scanBranch, scanJoin, List.tail_cons] at h1 h2
    exact ⟨fun p hp => h1 p (List.mem_append_right _ hp), fun j hj => h2 j (List.mem_append_right _ hj)⟩

private theorem scanBranchTo_tail_zero {pc k : Nat} {a : List AVal} {ρ : U256} {v : AVal} {s : Scan}
    (hw : AVal.Matches ρ v 0)
    (h1 : ∀ pa ∈ (scanBranchTo pc a k v s).1.tail, pa.1 ≠ 0x3f25)
    (h2 : ∀ j ∈ (scanBranchTo pc a k v s).2, j ∈ allEntries) :
    ScanIn (fun p _ => p ≠ 0x3f25) allEntries s := by
  cases v with
  | const w =>
    simp only [AVal.Matches] at hw; subst hw
    simp only [scanBranchTo, ↓reduceIte, scanCons, List.tail_cons] at h1 h2
    exact ⟨h1, h2⟩
  | ret | unk =>
    simp only [scanBranchTo, scanEnter, List.tail_cons, List.mem_cons] at h1 h2
    exact ⟨h1, fun j hj => h2 j (.inr hj)⟩

private theorem scanBranchTo_tail_succ {pc k : Nat} {a : List AVal} {ρ w : U256} {v : AVal} {s : Scan}
    (hw : AVal.Matches ρ v w) (hnz : w ≠ 0)
    (h2 : ∀ j ∈ (scanBranchTo pc a k v s).2, j ∈ allEntries) :
    k ∈ allEntries := by
  cases v with
  | const w' =>
    simp only [AVal.Matches] at hw; subst hw
    simp only [scanBranchTo, hnz, ↓reduceIte, List.mem_singleton] at h2
    exact h2 k rfl
  | ret | unk =>
    simp only [scanBranchTo, scanEnter, List.mem_cons] at h2
    exact h2 k (.inl rfl)

private theorem t_3f3d_c139_sound (N : Nat)
    (hrec : ∀ (nx : Frame.Run.Node), (Frame.Run.spine nx.run).length < N → MemWatchClaim nx)
    {nd : Frame.Run.Node} (hlen : (Frame.Run.spine nd.run).length < N)
    (hcode : nd.start.context.code = code) (hpc : nd.start.pc = 0x3f3d)
    {w0 w1 w2 w3 : U256} {base : List U256}
    (hs : nd.start.state.stack = w0 :: w1 :: w2 :: w3 :: base)
    (hw2 : 0x140 ≤ w2.toNat ∧ w2.toNat < pow2_64)
    (hptr : PtrMode.ge140.Matches nd.start.state.memory)
    (hpot : ∀ z ∈ Frame.Run.spine nd.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    {ρ : U256} (hret : w2 = ρ) :
    (∀ x ∈ Frame.Run.spine nd.run, ReachesHookCall x → MemWatchNode x) ∨
      (∃ mid ∈ Frame.Run.spine nd.run, mid.start.pc = ρ.toNat ∧
        (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = 1) ∧
        (∃ outp ∈ [(.ge140, [.ge140 0])], outp.1.Matches mid.start.state.memory ∧
          List.Forall₂ VBound.Matches outp.2 (mid.start.state.stack.take 1)) ∧
        ∀ x ∈ Frame.Run.spine nd.run,
          (ReachesHookCall x → MemWatchNode x) ∨ x ∈ Frame.Run.spine mid.run) := by
  obtain ⟨oldPtr, h64⟩ : ∃ w, nd.start.state.memory.wordAt 64 = w := ⟨_, rfl⟩
  obtain ⟨rd, hrd⟩ : ∃ r, nd.start.state.machine.returnData = r := ⟨_, rfl⟩
  have hold140 : 0x140 ≤ oldPtr.toNat ∧ oldPtr.toNat < pow2_64 := by
    simpa only [PtrMode.Matches, h64] using hptr
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := hptr
  have h40n : (Bytes.toU256 [0x40] : U256).toNat = 64 := by decide
  have h20n : (Bytes.toU256 [0x20] : U256).toNat = 32 := by decide
  have h0n : (Bytes.toU256 [] : U256) = 0 := by decide
  -- 0x3f3d: pop
  refine straight_step_next hcode hpc (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hpc]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_pop hs hr
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_word_returnData (row := .pop) rfl hr).trans hrd
  -- 0x3f3e: pop
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_pop hs hr
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_word_returnData (row := .pop) rfl hr).trans hrd
  -- 0x3f3f: push [0x40]
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_push hr
  have hs : nd.start.state.stack = Bytes.toU256 [0x40] :: w2 :: w3 :: base := by rw [hst', hs]
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_push_returnData hr).trans hrd
  -- 0x3f41: mload
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_mload hs hr
  have hs : nd.start.state.stack = oldPtr :: w2 :: w3 :: base := by
    rw [hst', h40n, h64]
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by
    simpa only [PtrMode.Matches, Memory.wordAt_eq_of_byteEq hmem 64] using hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by
    rw [Memory.wordAt_eq_of_byteEq hmem 64]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_mem_returnData (row := .mload) rfl hr).trans hrd
  -- 0x3f42: swap 1
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_swap hs rfl hr
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_shuffle_returnData (row := .swap 1) rfl hr).trans hrd
  -- 0x3f43: push mask
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_push hr
  have hs : nd.start.state.stack =
      Bytes.toU256 (List.replicate 31 0xff ++ [0xe0]) :: w3 :: w2 :: oldPtr :: base := by
    rw [hst', hs]
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_push_returnData hr).trans hrd
  -- 0x3f64: push [0x3f]
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_push hr
  have hs : nd.start.state.stack = Bytes.toU256 [0x3f] ::
      Bytes.toU256 (List.replicate 31 0xff ++ [0xe0]) :: w3 :: w2 :: oldPtr :: base := by
    rw [hst', hs]
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_push_returnData hr).trans hrd
  -- 0x3f66: returndatasize
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_returndatasize hr
  have hs : nd.start.state.stack = rd.length.toU256 :: Bytes.toU256 [0x3f] ::
      Bytes.toU256 (List.replicate 31 0xff ++ [0xe0]) :: w3 :: w2 :: oldPtr :: base := by
    rw [hst', hs, hrd]
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_word_returnData (row := .context) rfl hr).trans hrd
  -- 0x3f67: add
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_binary (op := .add) rfl hs hr
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_word_returnData (row := .binary _ 3) rfl hr).trans hrd
  -- 0x3f68: and
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_binary (op := .and) rfl hs hr
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_word_returnData (row := .binary _ 3) rfl hr).trans hrd
  -- 0x3f69: dup 3
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_dup (by rw [hs]; rfl) hr
  have hs : nd.start.state.stack = oldPtr :: ((rd.length.toU256 + Bytes.toU256 [0x3f]) &&&
      Bytes.toU256 (List.replicate 31 0xff ++ [0xe0])) :: w3 :: w2 :: oldPtr :: base := by
    rw [hst', hs]
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have h64 : nd.start.state.memory.wordAt 64 = oldPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_shuffle_returnData (row := .dup 3) rfl hr).trans hrd
  -- 0x3f6a: add
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_binary (op := .add) rfl hs hr
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have hrd : nd.start.state.machine.returnData = rd := (step_word_returnData (row := .binary _ 3) rfl hr).trans hrd
  -- 0x3f6b: push [0x40]
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_push hr
  have hs : nd.start.state.stack = Bytes.toU256 [0x40] ::
      (oldPtr + ((rd.length.toU256 + Bytes.toU256 [0x3f]) &&&
        Bytes.toU256 (List.replicate 31 0xff ++ [0xe0]))) :: w3 :: w2 :: oldPtr :: base := by
    rw [hst', hs]
  have hmem0 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem0
  have hrd : nd.start.state.machine.returnData = rd := (step_push_returnData hr).trans hrd
  -- 0x3f6d: mstore (writes newPtr to 0x40)
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem0 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_mstore hs hr
  let newPtr := oldPtr + ((rd.length.toU256 + Bytes.toU256 [0x3f]) &&&
    Bytes.toU256 (List.replicate 31 0xff ++ [0xe0]))
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by
    rw [hmem, h40n]; exact Memory.wordAt_write_self _ _ _
  have hrd : nd.start.state.machine.returnData = rd := (step_mem_returnData (row := .mstore) rfl hr).trans hrd
  -- 0x3f6e..0x3f7a under .any (`ge140WatchPcs` is disjoint from [0x3f6e, 0x3f7c])
  -- 0x3f6e: returndatasize
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_returndatasize hr
  have hs : nd.start.state.stack = rd.length.toU256 :: w3 :: w2 :: oldPtr :: base := by rw [hst', hs, hrd]
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_word_returnData (row := .context) rfl hr).trans hrd
  -- 0x3f6f: dup 3
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_dup (by rw [hs]; rfl) hr
  have hs : nd.start.state.stack = oldPtr :: rd.length.toU256 :: w3 :: w2 :: oldPtr :: base := by rw [hst', hs]
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by rw [hmem]; exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_shuffle_returnData (row := .dup 3) rfl hr).trans hrd
  -- 0x3f70: mstore (writes rds at oldPtr)
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  have hold32 : oldPtr.toNat + 32 < 2 ^ 63 :=
    mstore_addr_lt_of_potential hr hs (hpot nd (spine_self_mem nd))
  obtain ⟨hs, hmem, _⟩ := step_mstore hs hr
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by
    rw [hmem, Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))]
    exact h64
  have hrd : nd.start.state.machine.returnData = rd := (step_mem_returnData (row := .mstore) rfl hr).trans hrd
  -- 0x3f71: returndatasize
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_returndatasize hr
  have hs : nd.start.state.stack = rd.length.toU256 :: w3 :: w2 :: oldPtr :: base := by rw [hst', hs, hrd]
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by rw [hmem]; exact h64
  -- 0x3f72: swap 0
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_swap hs rfl hr
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by rw [hmem]; exact h64
  -- 0x3f73: push [0x20]
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_push hr
  have hs : nd.start.state.stack =
      Bytes.toU256 [0x20] :: w3 :: rd.length.toU256 :: w2 :: oldPtr :: base := by rw [hst', hs]
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by rw [hmem]; exact h64
  -- 0x3f75: dup 4
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_dup (by rw [hs]; rfl) hr
  have hs : nd.start.state.stack =
      oldPtr :: Bytes.toU256 [0x20] :: w3 :: rd.length.toU256 :: w2 :: oldPtr :: base := by rw [hst', hs]
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by rw [hmem]; exact h64
  -- 0x3f76: add
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_binary (op := .add) rfl hs hr
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by rw [hmem]; exact h64
  -- 0x3f77: swap 1
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_swap hs rfl hr
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by rw [hmem]; exact h64
  -- 0x3f78: push []
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_push hr
  have hs : nd.start.state.stack =
      Bytes.toU256 [] :: rd.length.toU256 :: w3 :: (oldPtr + Bytes.toU256 [0x20]) :: w2 :: oldPtr :: base := by
    rw [hst', hs]
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by rw [hmem]; exact h64
  -- 0x3f79: dup 3
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_dup (by rw [hs]; rfl) hr
  have hs : nd.start.state.stack = (oldPtr + Bytes.toU256 [0x20]) :: Bytes.toU256 [] ::
      rd.length.toU256 :: w3 :: (oldPtr + Bytes.toU256 [0x20]) :: w2 :: oldPtr :: base := by
    rw [hst', hs]
  have h64 : nd.start.state.memory.wordAt 64 = newPtr := by rw [hmem]; exact h64
  -- 0x3f7a: returndatacopy
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_any (by rw [hp]; exact watchPcOk_of_3f3d_any (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  have hop20 : (oldPtr + Bytes.toU256 [0x20]).toNat = oldPtr.toNat + 32 := by
    have hlt256 : oldPtr.toNat + 32 < 2 ^ 256 := by
      have : 2 ^ 63 < 2 ^ 256 := by decide
      omega
    rw [WordBits.toNat_add_lt _ _ (by rw [h20n]; exact hlt256), h20n]
  have hrd63 : rd.length.toU256.toNat ≠ 0 → oldPtr.toNat + 32 + rd.length.toU256.toNat < 2 ^ 63 := by
    intro hnz
    rw [← hop20]
    exact returndatacopy_bounds_of_potential hr hs hnz (hpot nd (spine_self_mem nd))
  obtain ⟨hs, hmem, _⟩ := step_returndatacopy hs hr
  have hmem140 : PtrMode.ge140.Matches nd.start.state.memory := by
    have h64' : nd.start.state.memory.wordAt 64 = newPtr := by
      rw [hmem, Memory.wordAt_write_disjoint _ _ _ _ (.inr (by rw [hop20]; omega))]
      exact h64
    rw [PtrMode.Matches, h64']
    exact newPtr_ge140_bounds hold140.1 hold32 hrd63
  -- 0x3f7b..0x3f85 back under .ge140
  -- 0x3f7b: push [0x20]
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem140 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_push hr
  have hs : nd.start.state.stack =
      Bytes.toU256 [0x20] :: w3 :: (oldPtr + Bytes.toU256 [0x20]) :: w2 :: oldPtr :: base := by
    rw [hst', hs]
  have hmem140 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem140
  -- 0x3f7d: dup 4
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem140 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_dup (by rw [hs]; rfl) hr
  have hs : nd.start.state.stack =
      oldPtr :: Bytes.toU256 [0x20] :: w3 :: (oldPtr + Bytes.toU256 [0x20]) :: w2 :: oldPtr :: base := by
    rw [hst', hs]
  have hmem140 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem140
  -- 0x3f7e: mload
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem140 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_mload hs hr
  have hmem140 : PtrMode.ge140.Matches nd.start.state.memory := by
    simpa only [PtrMode.Matches, Memory.wordAt_eq_of_byteEq hmem 64] using hmem140
  -- 0x3f7f: lt
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem140 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_binary (op := .lt) rfl hs hr
  have hmem140 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem140
  -- 0x3f80: swap 1
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem140 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_swap hs rfl hr
  have hmem140 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem140
  -- 0x3f81: dup 2
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem140 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_dup (by rw [hs]; rfl) hr
  have hs : nd.start.state.stack = _ :: (oldPtr + Bytes.toU256 [0x20]) :: w3 :: _ :: w2 :: oldPtr :: base := by
    rw [hst', hs]
  have hmem140 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem140
  -- 0x3f82: iszero
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem140 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hs, hmem, _⟩ := step_unary (op := .iszero) rfl hs hr
  have hmem140 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem140
  -- 0x3f83: push [0x3f, 0x8f] -> 0x3f86
  refine straight_step_next hc hp (by decide) (by decide +kernel) hpot
    (memWatchNode_of_ge140 hmem140 (by rw [hp]; exact watchPcOk_of_3f3d (by decide) (by decide)))
    fun nd hpn hc hp hr hpot => ?_
  have hlen := len_lt_of_parentNext hpn hlen
  obtain ⟨hst', hmem, _⟩ := step_push hr
  have hmem140 : PtrMode.ge140.Matches nd.start.state.memory := by rw [hmem]; exact hmem140
  have h8f : Bytes.toU256 [0x3f, 0x8f] = Nat.toU256 0x3f8f := by decide
  have hs' : nd.start.state.stack = [Nat.toU256 0x3f8f, _, oldPtr + Bytes.toU256 [0x20],
      w3, _, w2, oldPtr] ++ base := by
    rw [hst', hs, h8f]; rfl
  let a86 : List AVal := [.const (Nat.toU256 0x3f8f), .unk, .unk, .unk, .unk, .ret, .unk]
  let st86 : List FVal :=
    [⟨.const 0x3f8f, 0, .none⟩, ⟨.unk, 0, .none⟩, ⟨.unk, 0, .none⟩,
     ⟨.unk, 0, .none⟩, ⟨.unk, 0, .none⟩, ⟨.ge140 0, 0, .none⟩, ⟨.ge140 0, 0, .none⟩]
  have hfm86 : FrameMatches ρ a86 [Nat.toU256 0x3f8f, _, oldPtr + Bytes.toU256 [0x20],
      w3, _, w2, oldPtr] := by
    exact .cons rfl (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons hret (.cons trivial .nil))))))
  have hids86 : IdsBelow 1 st86 := by
    intro v hv
    simp only [st86, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, trivial⟩
  have hsm86 : StackMatches (fun _ => 0) st86 [Nat.toU256 0x3f8f, _, oldPtr + Bytes.toU256 [0x20],
      w3, _, w2, oldPtr] := by
    have hc8f : (Nat.toU256 0x3f8f : U256).toNat = 0x3f8f := U256.toNat_toU256_of_lt (by decide)
    exact .cons ⟨hc8f, .inl rfl, trivial⟩
      (.cons ⟨trivial, .inl rfl, trivial⟩
        (.cons ⟨trivial, .inl rfl, trivial⟩
          (.cons ⟨trivial, .inl rfl, trivial⟩
            (.cons ⟨trivial, .inl rfl, trivial⟩
              (.cons ⟨hw2, .inl rfl, trivial⟩
                (.cons ⟨hold140, .inl rfl, trivial⟩ .nil))))))
  have hscan86 := scan_3f86_tail
  have htail86 : ∀ pa ∈ (treeScan cert.entries nd.start.pc a86 (.branch t_3f87_c62 t_3f8f_c139)).1.tail,
      pa.1 ≠ 0x3f25 := by
    rw [hp]
    intro pa hpa
    simpa only [bne_iff_ne, ne_eq] using List.all_eq_true.mp hscan86.1 pa (List.mem_of_mem_tail hpa)
  have hall86 : ∀ j ∈ (treeScan cert.entries nd.start.pc a86 (.branch t_3f87_c62 t_3f8f_c139)).2,
      j ∈ allEntries := by
    rw [hp]
    intro j hj
    exact decide_eq_true_iff.mp (List.all_eq_true.mp hscan86.2 j hj)
  rcases hrec nd hlen hc hpot 139 1 [(.ge140, [.ge140 0])] a86 (.branch t_3f87_c62 t_3f8f_c139) ρ
      _ base st86 .ge140 1 (fun _ => 0)
      (by rw [hp]; exact checkNode_3f86)
      (by rw [hp]; exact checkMem64_3f86)
      hs' hfm86 (by decide) hids86 hsm86 hmem140
      (fun _ => Bool.or_eq_true _ _ |>.mpr (.inl safe139_3f86))
      (by decide) (fun h => by rw [hp] at h; cases h) htail86 hall86 with
    h | ⟨_, mid, hmid, hpc', hstk, hout, hcov⟩
  · exact .inl h
  · exact .inr ⟨mid, hmid, hpc', hstk, hout, hcov⟩

private theorem outsSubset_sound {sub sup : List (PtrMode × List VBound)} {outp : PtrMode × List VBound}
    (hsub : outsSubset sub sup = true) (hmem : outp ∈ sub) :
    ∃ q ∈ sup, q.1 = outp.1 ∧ stackBoundLe outp.2 q.2 = true := by
  have hp := List.all_eq_true.mp hsub outp hmem
  cases hf : sup.find? (fun q => q.1 == outp.1) with
  | none => rw [hf] at hp; cases hp
  | some q =>
    rw [hf] at hp
    exact ⟨q, List.mem_of_find?_eq_some hf, (beq_iff_eq.mp (List.find?_some hf)).symm, hp⟩

private theorem memSpecs_meta_at {k : Nat} (hk : k < 238) {e : Entry} {sp : EntryMemSpec}
    (he : cert.entries[k]? = some e) (hsp : memSpecs[k]? = some sp) :
    sp.frameLen = e.frame.length ∧ sp.rets = e.rets ∧ sp.retSlot = e.frame.findIdx? (· == .ret) := by
  have h := List.all_eq_true.mp memSpecs_meta_ok k (List.mem_range.mpr hk)
  simp only [he, hsp, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.symm, h.1.2.symm, h.2.symm⟩

private theorem entry44_spec_ok :
    (match cert.entries[44]?, memSpecs[44]? with
    | some e, some sp =>
      e.pc == 0x306c && e.rets == 1 && (e.frame.length == 4) &&
      (e.frame[3]? == some .ret) &&
      (sp.get .any == none) && (sp.get .eqA0 == none) && (sp.get .geA0 == none) &&
      (sp.get .ge140 == some ⟨[.unk, .unk, .ge140 452, .ge140 0], [(.ge140, [.unk])]⟩)
    | _, _ => false) = true := by decide +kernel

private theorem entry139_spec_ok :
    (match cert.entries[139]?, cert.prog[139]?, memSpecs[139]? with
    | some e, some g, some sp =>
      e.pc == 0x3f25 && e.rets == 1 && (e.frame == [.unk, .unk, .ret]) &&
      (g == t_3f25_c139) && liveEntries.getD 139 false &&
      (sp.get .any == none) && (sp.get .eqA0 == none) && (sp.get .geA0 == none) &&
      (sp.get .ge140 == some ⟨[.unk, .ge140 0, .ge140 0], [(.ge140, [.ge140 0])]⟩)
    | _, _, _ => false) = true := by decide +kernel

private theorem map_bound_zip {xs : List VBound} {ys : List Nat} (h : xs.length ≤ ys.length) :
    ((List.zip xs ys).map fun p => (⟨p.1, p.2 + 1, .none⟩ : FVal)).map FVal.bound = xs := by
  induction xs generalizing ys with
  | nil => simp only [List.zip_nil_left, List.map_nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp only [List.length_cons, List.length_nil] at h; omega
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons]
      exact congrArg (x :: ·) (ih (by simp only [List.length_cons] at h; omega))

private theorem memWatch_enter_entry (N : Nat)
    (hrec : ∀ (nx : Frame.Run.Node), (Frame.Run.spine nx.run).length < N → MemWatchClaim nx)
    {nx : Frame.Run.Node} (hlen : (Frame.Run.spine nx.run).length < N)
    (hcode : nx.start.context.code = code)
    (hpot : ∀ z ∈ Frame.Run.spine nx.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    {k : Nat} (hkAll : k ∈ allEntries) {e : Entry} (he : cert.entries[k]? = some e)
    {g : SFunc} (hg : cert.prog[k]? = some g) (hpc : nx.start.pc = e.pc)
    {ρ : U256} {S base : List U256} (hm : FrameMatches ρ e.frame S)
    {st : List FVal} {ptr : PtrMode} {env : Nat → U256} (hsm : StackMatches env st S)
    (hptr : ptr.Matches nx.start.state.memory)
    {sp : EntryMemSpec} (hsp : memSpecs[k]? = some sp) {ms : ModeSpec} (hms : sp.get ptr = some ms)
    (hstkB : stackBoundLe (st.map FVal.bound) ms.inSt = true)
    (hs : nx.start.state.stack = S ++ base) :
    (∀ x ∈ Frame.Run.spine nx.run, ReachesHookCall x → MemWatchNode x) ∨
      (AVal.ret ∈ e.frame ∧ ∃ mid ∈ Frame.Run.spine nx.run, mid.start.pc = ρ.toNat ∧
        (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = e.rets) ∧
        (∃ outp ∈ ms.outs, outp.1.Matches mid.start.state.memory ∧
          List.Forall₂ VBound.Matches outp.2 (mid.start.state.stack.take e.rets)) ∧
        ∀ x ∈ Frame.Run.spine nx.run,
          (ReachesHookCall x → MemWatchNode x) ∨ x ∈ Frame.Run.spine mid.run) := by
  have hc := Cert.checked_of_check cert_check
  have hms_in : List.Forall₂ VBound.Matches ms.inSt S :=
    stackBoundLe_sound hstkB (forall₂_fval_to_vbound hsm)
  by_cases hk44 : k = 44
  · subst hk44
    have hok := entry44_spec_ok
    simp only [he, hsp, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hepc, herets⟩, hflen⟩, hf3⟩, hnone1⟩, hnone2⟩, hnone3⟩, h140⟩ := hok
    have hptr140 : ptr = .ge140 := by
      cases ptr <;> simp only [EntryMemSpec.get, hnone1, hnone2, hnone3, reduceCtorEq] at hms ⊢; rfl
    subst hptr140
    rw [h140, Option.some.injEq] at hms; subst hms
    have hSlen : S.length = 4 := by rw [← hm.length, hflen]
    rcases S with _ | ⟨off, _ | ⟨len, _ | ⟨dst, _ | ⟨ret, _ | _⟩⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons, Nat.reduceEqDiff, Nat.add_eq_cancel_right] at hSlen
    have hret : ret = ρ := by
      rcases hm with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨h3, _⟩⟩⟩⟩
      rcases e.frame with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
          Option.some.injEq, reduceCtorEq] at hf3
      subst hf3; exact h3.symm
    have hretA : AVal.ret ∈ e.frame := by
      rcases e.frame with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
          Option.some.injEq, reduceCtorEq] at hf3
      subst hf3; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hdst : 0x140 ≤ dst.toNat := by
      rcases hms_in with _ | ⟨_, _ | ⟨_, _ | ⟨h2, _⟩⟩⟩
      exact h2.1
    subst hret
    rw [hepc] at hpc
    rcases c44_mem_sound hcode hpc hs hdst hptr hpot with h | ⟨mid, hmid, hmidpc, ⟨endPtr, hmidS⟩, hmidm, hcov⟩
    · exact .inl h
    · refine .inr ⟨hretA, mid, hmid, hmidpc, ⟨[endPtr], hmidS, by rw [herets]; rfl⟩,
        ⟨(.ge140, [.unk]), List.mem_cons_self, hmidm, ?_⟩, hcov⟩
      rw [herets, hmidS]
      exact .cons trivial .nil
  · by_cases hl : liveEntries.getD k false = false
    · have hkNum : k ≠ 139 := by
        intro rfl; rw [mem64_live139] at hl; cases hl
      have hcg := hc k e g he hg
      have hsg := scan_ne_3f25_of_ne139 hkAll hkNum he hg
      have hdg := live_false_entry hkAll hl he hg
      rw [← hpc] at hcg hsg
      obtain ⟨hd, -⟩ := deadSub_prefix N nx hlen hcode e.rets e.frame g ρ S base hcg hs hm hdg hsg
      exact .inl (memWatch_of_deadSub hd)
    · have hliveT : liveEntries.getD k false = true := Bool.eq_true_of_not_eq_false hl
      have hchkE := List.all_eq_true.mp mem64_allEntries k hkAll
      have hmode : checkMem64Mode k ptr = true := by
        cases ptr <;> simp only [checkMem64Entry, Bool.and_eq_true] at hchkE
        · exact hchkE.1.1.1
        · exact hchkE.1.1.2
        · exact hchkE.1.2
        · exact hchkE.2
      simp only [checkMem64Mode, he, hg, hsp, hms, hliveT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmode
      obtain ⟨env_k, hsm_k⟩ := forall₂_init_fval hms_in
      have hids_k := idsBelow_init ms.inSt
      have hpos_k : 0 < e.frame.length + 1 := Nat.succ_pos _
      have hcg := hc k e g he hg
      rw [← hpc] at hcg hmode
      have hmap_k : ((List.zip ms.inSt (List.range ms.inSt.length)).map
          (fun p => (⟨p.1, p.2 + 1, .none⟩ : FVal))).map FVal.bound = ms.inSt :=
        map_bound_zip (by rw [List.length_range])
      by_cases hk139 : k = 139
      · subst hk139
        have hok := entry139_spec_ok
        simp only [he, hg, hsp, Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hepc, herets⟩, hefrm⟩, hgeq⟩, -⟩, hnone1⟩, hnone2⟩, hnone3⟩, h140⟩ := hok
        have hptr140 : ptr = .ge140 := by
          cases ptr <;> simp only [EntryMemSpec.get, hnone1, hnone2, hnone3, reduceCtorEq] at hms ⊢; rfl
        subst hptr140
        rw [h140, Option.some.injEq] at hms; subst hms
        have hscan_tail := scan_ne_3f25_139_tail he hg
        have hscan_ent := scan_entries_139 he hg
        rw [← hpc] at hscan_tail hscan_ent
        exact hrec nx hlen hcode hpot 139 e.rets ms.outs e.frame g ρ S base _ .ge140
          (e.frame.length + 1) env_k hcg hmode hs hm hpos_k hids_k hsm_k hptr
          (fun _ => by
            have hpc139 : nx.start.pc = 0x3f25 := by rw [hpc, hepc]
            rw [hpc139, hefrm, hgeq, herets, hmap_k]
            exact safe139_t_3f25_c139)
          hk44 (fun _ => ⟨rfl, hgeq⟩) hscan_tail hscan_ent
      · have hsc := scan_ne_3f25_of_ne139 hkAll hk139 he hg
        rw [← hpc] at hsc
        exact hrec nx hlen hcode hpot k e.rets ms.outs e.frame g ρ S base _ ptr
          (e.frame.length + 1) env_k hcg hmode hs hm hpos_k hids_k hsm_k hptr
          (fun hi => absurd hi hk139) hk44
          (fun hp => absurd hp hsc.head)
          (fun pa hpa => hsc.1 pa (List.mem_of_mem_tail hpa)) hsc.2

private theorem memWatch_prefix :
    ∀ (N : Nat) (nd : Frame.Run.Node), (Frame.Run.spine nd.run).length < N → MemWatchClaim nd
  | 0, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, nd, hN => by
    intro hcode hpot curIdx rets outs a f ρ S base st ptr nextId env
      hchk hm64 hs hfm hpos hids hsm hptr hsafe hne44 h139 htail hall
    have hc := Cert.checked_of_check cert_check
    have hndw : MemWatchNode nd := by
      simp only [checkMem64Node, Bool.and_eq_true] at hm64
      exact ⟨ptr, env, st, S, base, hptr, hs, hsm, hm64.1⟩
    simp only [checkMem64Node, Bool.and_eq_true] at hm64
    rcases hm64 with ⟨-, hm64⟩
    cases f with
    | ret =>
      simp only [checkNode] at hchk
      match a, hfm, hchk, st, hsm, hm64 with
      | .ret :: a', hfm, hchk, rv :: st', hsm, hm64 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm64
        obtain ⟨hlen_st, hmout⟩ := hm64
        cases houts : outs.find? (fun q => q.1 == ptr) with
        | none => rw [houts] at hmout; cases hmout
        | some q =>
          rw [houts] at hmout
          have hqMem := List.mem_of_find?_eq_some houts
          have hqPtr : q.1 = ptr := beq_iff_eq.mp (List.find?_some houts)
          cases hfm with
          | @cons _ w _ S0 hw hm0 =>
            simp only [AVal.Matches] at hw; subst hw
            cases hsm with
            | @cons _ _ _ _ hrv hsm0 =>
              have hS0len : S0.length = rets := by rw [← hsm0.length, hlen_st]
              rcases hpn : nd.parentNext with _ | nx
              · have hne : nd.start.pc ≠ 0x3f25 := fun hp => absurd (h139 hp).2 (by decide)
                exact .inl (fun x hx hr => absurd hr (no_hook_of_none hpn hne x hx))
              · have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
                  rw [hcode]; exact getOp_of_jumpAt hchk
                obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
                obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
                have hs' : nx.start.state.stack = S0 ++ base := by
                  rw [← hst']; exact tail_stack hs pb
                have hpc0 : nx.start.pc = ρ.toNat := by rw [← hpc', hpc]
                have hmemnx : nx.start.state.memory = nd.start.state.memory := by
                  rw [← hst']; exact pb.machine.memory.symm
                have htake : nx.start.state.stack.take rets = S0 := by
                  rw [hs', List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
                refine .inr ⟨List.mem_cons_self, nx,
                  by rw [spine_of_parentNext_some hpn]; exact List.mem_cons_of_mem _ (spine_self_mem nx),
                  hpc0, ⟨S0, hs', hS0len⟩,
                  ⟨q, hqMem, by rw [hmemnx, hqPtr]; exact hptr,
                    by rw [htake]; exact stackBoundLe_sound hmout (forall₂_fval_to_vbound hsm0)⟩,
                  fun x hx => ?_⟩
                rw [spine_of_parentNext_some hpn] at hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact .inl fun _ => hndw
                · exact .inr hx
      | [], _, hchk, _, _, _ | .const _ :: _, _, hchk, _, _, _ | .unk :: _, _, hchk, _, _, _ =>
        simp only [Bool.false_eq_true] at hchk
      | .ret :: _, _, _, [], _, hm64 => simp only [Bool.false_eq_true] at hm64
    | last l =>
      simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at hchk
      have hop : nd.start.context.code.getOp nd.start.pc = some (.last l) := by
        rw [hcode]; exact getOp_of_haltAt hchk
      have hsp := spine_of_parentNext_none (parentNext_halt hop)
      refine .inl fun x hx _ => ?_
      rw [hsp, List.mem_singleton] at hx; subst hx; exact hndw
    | undefined =>
      simp only [checkNode, Option.isNone_iff_eq_none] at hchk
      have hop : nd.start.context.code.getOp nd.start.pc = none := by rw [hcode]; exact hchk
      have hsp := spine_of_parentNext_none (parentNext_undefined hop)
      refine .inl fun x hx _ => ?_
      rw [hsp, List.mem_singleton] at hx; subst hx; exact hndw
    | pcAt _ _ => simp only [Bool.false_eq_true] at hm64
    | dest f0 =>
      simp only [checkNode, Bool.and_eq_true] at hchk
      rcases hpn : nd.parentNext with _ | nx
      · have hsp := spine_of_parentNext_none hpn
        exact .inl fun x hx _ => by rw [hsp, List.mem_singleton] at hx; subst hx; exact hndw
      · have hsp := spine_of_parentNext_some hpn
        have hlen : (Frame.Run.spine nx.run).length < N := by rw [hsp, List.length_cons] at hN; omega
        have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpdest) := by
          rw [hcode]; exact getOp_of_jumpAt hchk.1
        obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
        obtain ⟨hpc, -, hb⟩ := jumpdest_run hj
        have hs' : nx.start.state.stack = S ++ base := by rw [← hst', ← hb.machine.stack]; exact hs
        have hmem' : nx.start.state.memory = nd.start.state.memory := by
          rw [← hst']; exact hb.machine.memory.symm
        have hpc0 : nx.start.pc = nd.start.pc + 1 := by rw [← hpc', hpc]
        have hscan' := treeScan_tail_of_cons (by simpa only [treeScan] using htail)
          (by simpa only [treeScan] using hall)
        rw [← hpc0] at hchk hm64 hscan'
        have hsafe' : curIdx = 139 → safe139 rets outs nx.start.pc a (st.map FVal.bound) ptr f0 = true := by
          intro hi
          have hs0 := hsafe hi
          simp only [safe139, safe139Plain, safe139Head, Bool.or_eq_true] at hs0 ⊢
          rcases hs0 with hs0 | hs0
          · exact .inl hs0
          · exact .inr (by rw [hpc0]; exact hs0)
        exact memWatch_cons hsp hndw id
          (memWatch_prefix N nx hlen ((parentNext_context hpn).1.trans hcode)
            (fun z hz => hpot z (by rw [hsp]; exact List.mem_cons_of_mem _ hz))
            curIdx rets outs a f0 ρ S base st ptr nextId env hchk.2 hm64 hs' hfm hpos hids hsm
            (by rw [hmem']; exact hptr) hsafe' hne44
            (fun hp => absurd hp hscan'.head)
            (fun pa hpa => hscan'.1 pa (List.mem_of_mem_tail hpa)) hscan'.2)
    | next n f0 =>
      simp only [checkNode, Bool.and_eq_true] at hchk
      obtain ⟨hat, hchk⟩ := hchk
      cases ha : absNext n a with
      | none => rw [ha] at hchk; cases hchk
      | some a' =>
        rw [ha] at hchk
        cases hstep : stepFVal curIdx nd.start.pc n st ptr nextId with
        | none => rw [hstep] at hm64; cases hm64
        | some p =>
          rcases p with ⟨st', ptr', nextId'⟩
          rw [hstep] at hm64
          rcases hpn : nd.parentNext with _ | nx
          · have hsp := spine_of_parentNext_none hpn
            exact .inl fun x hx _ => by rw [hsp, List.mem_singleton] at hx; subst hx; exact hndw
          · have hsp := spine_of_parentNext_some hpn
            have hlen : (Frame.Run.spine nx.run).length < N := by rw [hsp, List.length_cons] at hN; omega
            have hop : nd.start.context.code.getOp nd.start.pc = some (.next n) := by
              rw [hcode]; exact getOp_of_nextAt hat
            obtain ⟨hrun, hpc, _⟩ := parentNext_nextOp hop hpn
            obtain ⟨S', hs', hfm'⟩ := absNext_sound ha (by rw [hs]) hfm hrun.toNextOpRun
            have h139_ms : curIdx = 139 → n ≠ .plain .mstore := by
              intro hi
              have hs0 := hsafe hi
              simp only [safe139, safe139Plain, safe139Head, Bool.or_eq_true, Bool.and_eq_true,
                bne_iff_ne, ne_eq] at hs0
              rcases hs0 with ⟨⟨h1, _⟩, _⟩ | ⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩ <;> exact h1
            have h139_rd : curIdx = 139 → n ≠ .plain .returndatacopy := by
              intro hi
              have hs0 := hsafe hi
              simp only [safe139, safe139Plain, safe139Head, Bool.or_eq_true, Bool.and_eq_true,
                bne_iff_ne, ne_eq] at hs0
              rcases hs0 with ⟨⟨_, h2⟩, _⟩ | ⟨⟨⟨⟨⟨_, h2⟩, _⟩, _⟩, _⟩, _⟩ <;> exact h2
            have hpot' := fun z hz => hpot z (by rw [hsp]; exact List.mem_cons_of_mem _ hz)
            obtain ⟨env', S1', hs1', hids', hsm', hptr'⟩ := stepFVal_sound h139_ms h139_rd hne44 hstep hids hsm
              hs hptr hrun.toNextOpRun (hpot' nx (spine_self_mem nx))
            have hSeq : S' = S1' := by
              have := hs'.symm.trans hs1'
              simpa only [← hfm'.length, hsm'.length, List.append_cancel_right] using List.append_inj_left this
                (by rw [← hfm'.length, hsm'.length])
            subst hSeq
            have hpos' : 0 < nextId' := by
              have hle := stepFVal_nextId_mono hstep
              omega
            have hscan' := treeScan_tail_of_cons (by simpa only [treeScan, ha] using htail)
              (by simpa only [treeScan, ha] using hall)
            rw [← hpc] at hchk hm64 hscan'
            have hsafe' : curIdx = 139 → safe139 rets outs nx.start.pc a' (st'.map FVal.bound) ptr' f0 = true := by
              intro hi
              have hs0 := hsafe hi
              rw [hi] at hstep
              simp only [safe139, safe139Plain, safe139Head, Bool.or_eq_true] at hs0 ⊢
              rcases hs0 with hs0 | hs0
              · simp only [Bool.and_eq_true] at hs0
                exact .inl hs0.2
              · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hs0
                obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hrest⟩ := hs0
                obtain ⟨st0, nextId0, hstep0, hmap⟩ := stepFVal_map_bound h1 h2 h3 h4 h5 hstep
                rw [ha, hstep0] at hrest
                exact .inr (by rw [hpc, ← hmap]; exact hrest)
            exact memWatch_cons hsp hndw (ret_mem_of_absNext ha)
              (memWatch_prefix N nx hlen ((parentNext_context hpn).1.trans hcode) hpot'
                curIdx rets outs a' f0 ρ S' base st' ptr' nextId' env' hchk hm64 hs' hfm' hpos' hids' hsm'
                hptr' hsafe' hne44
                (fun hp => absurd hp hscan'.head)
                (fun pa hpa => hscan'.1 pa (List.mem_of_mem_tail hpa)) hscan'.2)
    | branch f1 f2 =>
      simp only [checkNode] at hchk
      match a, hfm, hchk, st, hsm, hm64 with
      | .const tv :: v :: a', hfm, hchk, t :: cond :: st', hsm, hm64 =>
        simp only [Bool.and_eq_true] at hchk
        obtain ⟨⟨hat, h1⟩, h2⟩ := hchk
        simp only [Bool.and_eq_true] at hm64
        rcases hfm with _ | ⟨hw1, _ | ⟨hw2, hm0⟩⟩
        simp only [AVal.Matches] at hw1; subst hw1
        rcases hsm with _ | ⟨htF, _ | ⟨hcondF, hsm0⟩⟩
        rcases hm64 with ⟨hm64_1, hm64_2⟩
        rcases hpn : nd.parentNext with _ | nx
        · have hsp := spine_of_parentNext_none hpn
          exact .inl fun x hx _ => by rw [hsp, List.mem_singleton] at hx; subst hx; exact hndw
        · have hsp := spine_of_parentNext_some hpn
          have hlen : (Frame.Run.spine nx.run).length < N := by rw [hsp, List.length_cons] at hN; omega
          have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) := by
            rw [hcode]; exact getOp_of_jumpAt hat
          obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
          obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
          have hs' : nx.start.state.stack = _ := by rw [← hst']; exact tail2_stack hs pb
          have hmem' : nx.start.state.memory = nd.start.state.memory := by
            rw [← hst']; exact pb.machine.memory.symm
          have hpot' := fun z hz => hpot z (by rw [hsp]; exact List.mem_cons_of_mem _ hz)
          rename_i w2 S0
          by_cases hw : w2 = 0
          · subst hw
            have hsc1 := scanBranch_tail_zero hw2 (by simpa only [treeScan] using htail)
              (by simpa only [treeScan] using hall)
            have hc1 := taken_zero_a hw2 (Bool.or_eq_true _ _ |>.mp h1)
            have hpc0 : nx.start.pc = nd.start.pc + 1 := by rw [← hpc', hpc]; simp only [↓reduceIte]
            rw [← hpc0] at hc1 hsc1
            by_cases hhd : curIdx = 139 ∧ safe139Head rets outs nd.start.pc
                (.const tv :: v :: a') ((t :: cond :: st').map FVal.bound) ptr (.branch f1 f2) = true
            · obtain ⟨h139_idx, hsHead⟩ := hhd
              simp only [safe139Head, List.map_cons, Bool.and_eq_true, beq_iff_eq] at hsHead
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, _⟩, hlen4⟩, hge2⟩, ha2⟩, rfl⟩, rfl⟩, rfl⟩ := hsHead
              have hS0len : S0.length = 4 := by rw [← hsm0.length, ← List.length_map FVal.bound, hlen4]
              rcases S0 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;>
                simp only [List.length_nil, List.length_cons, Nat.reduceEqDiff, Nat.add_eq_cancel_right] at hS0len
              have hx2_ret : x2 = ρ := by
                rcases hm0 with _ | ⟨_, _ | ⟨_, _ | ⟨h2m, _⟩⟩⟩
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha2
                rw [← ha2, AVal.Matches] at h2m
                exact h2m.symm
              have hx2_ge : 0x140 ≤ x2.toNat ∧ x2.toNat < pow2_64 := by
                rcases hsm0 with _ | ⟨_, _ | ⟨_, _ | ⟨h2s, _⟩⟩⟩
                simp only [stackGe140BoundAt, List.map_cons, List.getElem?_cons_succ,
                  List.getElem?_cons_zero] at hge2
                exact vbound_le_sound hge2 h2s.1
              have hretA : AVal.ret ∈ a' := by
                rcases a' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.getElem?_cons_succ,
                  List.getElem?_cons_zero, Option.some.injEq, List.getElem?_nil] at ha2
                · cases ha2
                · rw [ha2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              rcases t_3f3d_c139_sound N (fun nx' hl' => memWatch_prefix N nx' (by omega)) hlen
                  ((parentNext_context hpn).1.trans hcode) hpc0 hs' hx2_ge
                  (by rw [hmem']; exact hptr) hpot' hx2_ret with h | ⟨mid, hmid, hmidpc, hmidS, hmidout, hmidcov⟩
              · exact .inl fun x hx hrx => by
                  rw [hsp] at hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact hndw
                  · exact h x hx hrx
              · refine .inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hretA), mid,
                  by rw [hsp]; exact List.mem_cons_of_mem _ hmid, hmidpc, hmidS, hmidout, fun x hx => ?_⟩
                rw [hsp] at hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact .inl fun _ => hndw
                · exact hmidcov x hx
            · by_cases hlive : subLive liveEntries f1 = false
              · obtain ⟨hd, -⟩ := deadSub_prefix N nx hlen ((parentNext_context hpn).1.trans hcode)
                  rets a' f1 ρ S0 base hc1 hs' hm0 hlive hsc1
                exact memWatch_cons hsp hndw (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
                  (.inl (memWatch_of_deadSub hd))
              · have hliveT : subLive liveEntries f1 = true := Bool.eq_true_of_not_eq_false hlive
                have hnoJ := (vbound_jumps_sound hcondF.1).2 rfl
                simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm64_1
                rcases hm64_1 with (hjT | hf1F) | ⟨-, hm64_1⟩
                · exact absurd hjT (by intro h; exact hw ( (vbound_jumps_sound hcondF.1).1 h ))
                · exact absurd hf1F (by rw [hliveT]; decide)
                · split at hm64_1
                  · rename_i ht_val
                    have htEq : tv.toNat = tNat := by
                      have := htF.1; rw [VBound.Matches, ht_val] at this; exact this
                    rw [← hpc0] at hm64_1
                    have hsafe' : curIdx = 139 →
                        safe139 rets outs nx.start.pc a' _ ptr f1 = true := by
                      intro hi
                      have hs0 := hsafe hi
                      simp only [safe139, Bool.or_eq_true] at hs0
                      rcases hs0 with hs0 | hs0
                      · simp only [safe139Plain, Bool.and_eq_true, Bool.or_eq_true,
                          Bool.not_eq_true'] at hs0
                        rcases hs0.1 with h | h
                        · exact absurd h (by rw [hliveT]; decide)
                        · exact Bool.or_eq_true _ _ |>.mpr (.inl h)
                      · exact absurd ⟨hi, hs0⟩ hhd
                    have hids1 : IdsBelow nextId _ := by
                      split
                      · exact stackMatches_ids_upgrade (fun u hu => hids u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
                      · exact fun u hu => hids u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
                    have hsm1 : StackMatches env _ S0 := by
                      split
                      · rename_i cid is140 hcondEq
                        have hcb := hcondF.2.2
                        rw [hcondEq, FCond.Matches] at hcb
                        exact stackMatches_upgrade (hcb rfl) hsm0
                      · exact hsm0
                    exact memWatch_cons hsp hndw (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
                      (memWatch_prefix N nx hlen ((parentNext_context hpn).1.trans hcode) hpot'
                        curIdx rets outs a' f1 ρ S0 base _ ptr nextId env hc1 hm64_1 hs' hm0
                        hpos hids1 hsm1 (by rw [hmem']; exact hptr) hsafe' hne44
                        (fun hp => absurd hp hsc1.head)
                        (fun pa hpa => hsc1.1 pa (List.mem_of_mem_tail hpa)) hsc1.2)
          · have hsc2 := scanBranch_tail_succ hw2 hw (by simpa only [treeScan] using htail)
              (by simpa only [treeScan] using hall)
            have hc2 := taken_succ_a hw2 hw (Bool.or_eq_true _ _ |>.mp h2)
            have hpc0 : nx.start.pc = tv.toNat := by rw [← hpc', hpc]; simp only [hw, ↓reduceIte]
            rw [← hpc0] at hc2 hsc2
            by_cases hlive : subLive liveEntries f2 = false
            · obtain ⟨hd, -⟩ := deadSub_prefix N nx hlen ((parentNext_context hpn).1.trans hcode)
                rets a' f2 ρ S0 base hc2 hs' hm0 hlive hsc2
              exact memWatch_cons hsp hndw (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
                (.inl (memWatch_of_deadSub hd))
            · have hliveT : subLive liveEntries f2 = true := Bool.eq_true_of_not_eq_false hlive
              simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm64_2
              rcases hm64_2 with (hjF | hf2F) | hm64_2
              · exact absurd ((vbound_jumps_sound hcondF.1).2 hjF) hw
              · exact absurd hf2F (by rw [hliveT]; decide)
              · split at hm64_2
                · rename_i tNat ht_val
                  have htEq : tv.toNat = tNat := by
                    have := htF.1; rw [VBound.Matches, ht_val] at this; exact this.symm
                  rw [← hpc0, ← htEq] at hm64_2
                  have hsafe' : curIdx = 139 →
                      safe139 rets outs nx.start.pc a' (st'.map FVal.bound) ptr f2 = true := by
                    intro hi
                    have hs0 := hsafe hi
                    simp only [safe139, Bool.or_eq_true] at hs0
                    rcases hs0 with hs0 | hs0
                    · simp only [safe139Plain, Bool.and_eq_true, Bool.or_eq_true,
                        Bool.not_eq_true'] at hs0
                      rcases hs0.2 with h | h
                      · exact absurd h (by rw [hliveT]; decide)
                      · exact Bool.or_eq_true _ _ |>.mpr (.inl h)
                    · simp only [safe139Head, List.map_cons, Bool.and_eq_true, Bool.not_eq_true'] at hs0
                      exact absurd hs0.1.1.1.1.1.2 (by rw [hliveT]; decide)
                  exact memWatch_cons hsp hndw (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
                    (memWatch_prefix N nx hlen ((parentNext_context hpn).1.trans hcode) hpot'
                      curIdx rets outs a' f2 ρ S0 base st' ptr nextId env hc2 hm64_2 hs' hm0
                      hpos (fun u hu => hids u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
                      hsm0 (by rw [hmem']; exact hptr) hsafe' hne44
                      (fun hp => absurd hp hsc2.head)
                      (fun pa hpa => hsc2.1 pa (List.mem_of_mem_tail hpa)) hsc2.2)
      | [], _, hchk, _, _, _ | .ret :: _, _, hchk, _, _, _ | .unk :: _, _, hchk, _, _, _ |
        .const _ :: [], _, hchk, _, _, _ => simp only [Bool.false_eq_true] at hchk
      | .const _ :: _ :: _, _, _, [], _, hm64 | .const _ :: _ :: _, _, _, [_], _, hm64 =>
        simp only [Bool.false_eq_true] at hm64
    | branchTo f1 k =>
      simp only [checkNode] at hchk
      cases hes : cert.entries[k]? with
      | none =>
        rw [hes] at hchk
        rcases a with _ | ⟨_ | _ | _, _ | ⟨_, _⟩⟩ <;> simp only [Bool.false_eq_true] at hchk
      | some e =>
        rw [hes] at hchk
        match a, hfm, hchk, st, hsm, hm64 with
        | .const tv :: v :: a', hfm, hchk, _ :: cond :: st', hsm, hm64 =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
          obtain ⟨⟨⟨⟨hat, hepc⟩, herets⟩, hgoto⟩, h1⟩ := hchk
          cases hms : memSpecs[k]? with
          | none => rw [hms] at hm64; simp only [Bool.false_eq_true] at hm64
          | some sp =>
            rw [hms] at hm64
            cases hget : sp.get ptr with
            | none => rw [hget] at hm64; simp only [Bool.false_eq_true] at hm64
            | some ms =>
              rw [hget] at hm64
              simp only [Bool.and_eq_true] at hm64
              obtain ⟨⟨hstkB, houtSub⟩, hm64_1⟩ := hm64
              rcases hfm with _ | ⟨hw1, _ | ⟨hw2, hm0⟩⟩
              simp only [AVal.Matches] at hw1; subst hw1
              rcases hsm with _ | ⟨_, _ | ⟨hcondF, hsm0⟩⟩
              rcases hpn : nd.parentNext with _ | nx
              · have hsp := spine_of_parentNext_none hpn
                exact .inl fun x hx _ => by rw [hsp, List.mem_singleton] at hx; subst hx; exact hndw
              · have hsp := spine_of_parentNext_some hpn
                have hlen : (Frame.Run.spine nx.run).length < N := by rw [hsp, List.length_cons] at hN; omega
                have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) := by
                  rw [hcode]; exact getOp_of_jumpAt hat
                obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
                obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
                have hs' : nx.start.state.stack = _ := by rw [← hst']; exact tail2_stack hs pb
                have hmem' : nx.start.state.memory = nd.start.state.memory := by
                  rw [← hst']; exact pb.machine.memory.symm
                have hpot' := fun z hz => hpot z (by rw [hsp]; exact List.mem_cons_of_mem _ hz)
                rename_i w2 S0
                by_cases hw : w2 = 0
                · subst hw
                  have hsc1 := scanBranchTo_tail_zero hw2 (by simpa only [treeScan] using htail)
                    (by simpa only [treeScan] using hall)
                  have hc1 := taken_zero_a hw2 h1
                  have hpc0 : nx.start.pc = nd.start.pc + 1 := by rw [← hpc', hpc]; simp only [↓reduceIte]
                  rw [← hpc0] at hc1 hsc1
                  by_cases hlive : subLive liveEntries f1 = false
                  · obtain ⟨hd, -⟩ := deadSub_prefix N nx hlen ((parentNext_context hpn).1.trans hcode)
                      rets a' f1 ρ S0 base hc1 hs' hm0 hlive hsc1
                    exact memWatch_cons hsp hndw (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
                      (.inl (memWatch_of_deadSub hd))
                  · have hliveT : subLive liveEntries f1 = true := Bool.eq_true_of_not_eq_false hlive
                    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm64_1
                    rcases hm64_1 with hjT | hf1F | hm64_1
                    · exact absurd ((vbound_jumps_sound hcondF.1).1 hjT rfl) id
                    · exact absurd hf1F (by rw [hliveT]; decide)
                    · rw [← hpc0] at hm64_1
                      have hsafe' : curIdx = 139 →
                          safe139 rets outs nx.start.pc a' (st'.map FVal.bound) ptr f1 = true := by
                        intro hi
                        have hs0 := hsafe hi
                        simp only [safe139, safe139Plain, safe139Head, Bool.or_false,
                          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs0
                        rcases hs0.2 with h | h
                        · exact absurd h (by rw [hliveT]; decide)
                        · exact Bool.or_eq_true _ _ |>.mpr (.inl h)
                      exact memWatch_cons hsp hndw (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
                        (memWatch_prefix N nx hlen ((parentNext_context hpn).1.trans hcode) hpot'
                          curIdx rets outs a' f1 ρ S0 base st' ptr nextId env hc1 hm64_1 hs' hm0
                          hpos (fun u hu => hids u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
                          hsm0 (by rw [hmem']; exact hptr) hsafe' hne44
                          (fun hp => absurd hp hsc1.head)
                          (fun pa hpa => hsc1.1 pa (List.mem_of_mem_tail hpa)) hsc1.2)
                · have hkAll : k ∈ allEntries :=
                    scanBranchTo_tail_succ hw2 hw (by simpa only [treeScan] using hall)
                  obtain ⟨g, hg⟩ := cert_prog_of_entry cert k e hes
                  have hpc0 : nx.start.pc = e.pc := by rw [← hpc', hpc, hepc]; simp only [hw, ↓reduceIte]
                  rcases memWatch_enter_entry N (fun nx' hl' => memWatch_prefix N nx' (by omega))
                      hlen ((parentNext_context hpn).1.trans hcode) hpot' hkAll hes hg hpc0
                      (frameMatches_gotoCompat hgoto hm0) hsm0 (by rw [hmem']; exact hptr)
                      hms hget hstkB hs' with
                    h | ⟨hret, mid, hmid, hmidpc, ⟨S1, hS1, hlen1⟩, ⟨outp, houtMem, houtP, houtS⟩, hcov⟩
                  · exact memWatch_cons hsp hndw (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (.inl h)
                  · obtain ⟨q, hqMem, hqPtr, hqLe⟩ := outsSubset_sound houtSub houtMem
                    exact memWatch_cons hsp hndw
                      (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ret_mem_of_gotoCompat hgoto h)))
                      (.inr ⟨hret, mid, hmid, hmidpc, ⟨S1, hS1, by rw [← herets, hlen1]⟩,
                        ⟨q, hqMem, by rw [hqPtr]; exact houtP, stackBoundLe_sound hqLe (by rw [herets]; exact houtS)⟩,
                        hcov⟩)
        | [], _, hchk, _, _, _ | [_], _, hchk, _, _, _ | .ret :: _ :: _, _, hchk, _, _, _ |
          .unk :: _ :: _, _, hchk, _, _, _ => simp only [Bool.false_eq_true] at hchk
        | .const _ :: _ :: _, _, _, [], _, hm64 | .const _ :: _ :: _, _, _, [_], _, hm64 =>
          simp only [Bool.false_eq_true] at hm64
    | jump k =>
      simp only [checkNode] at hchk
      cases hes : cert.entries[k]? with
      | none =>
        rw [hes] at hchk
        rcases a with _ | ⟨_ | _ | _, _⟩ <;> simp only [Bool.false_eq_true] at hchk
      | some e =>
        rw [hes] at hchk
        match a, hfm, hchk, st, hsm, hm64 with
        | .const tv :: a', hfm, hchk, _ :: st', hsm, hm64 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨⟨⟨hat, hepc⟩, herets⟩, hgoto⟩ := hchk
          cases hms : memSpecs[k]? with
          | none => rw [hms] at hm64; simp only [Bool.false_eq_true] at hm64
          | some sp =>
            rw [hms] at hm64
            cases hget : sp.get ptr with
            | none => rw [hget] at hm64; simp only [Bool.false_eq_true] at hm64
            | some ms =>
              rw [hget] at hm64
              simp only [Bool.and_eq_true] at hm64
              obtain ⟨hstkB, houtSub⟩ := hm64
              rcases hfm with _ | ⟨hw1, hm0⟩
              simp only [AVal.Matches] at hw1; subst hw1
              rcases hsm with _ | ⟨_, hsm0⟩
              rcases hpn : nd.parentNext with _ | nx
              · have hsp := spine_of_parentNext_none hpn
                exact .inl fun x hx _ => by rw [hsp, List.mem_singleton] at hx; subst hx; exact hndw
              · have hsp := spine_of_parentNext_some hpn
                have hlen : (Frame.Run.spine nx.run).length < N := by rw [hsp, List.length_cons] at hN; omega
                have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
                  rw [hcode]; exact getOp_of_jumpAt hat
                obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
                obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
                have hs' : nx.start.state.stack = _ := by rw [← hst']; exact tail_stack hs pb
                have hmem' : nx.start.state.memory = nd.start.state.memory := by
                  rw [← hst']; exact pb.machine.memory.symm
                have hpot' := fun z hz => hpot z (by rw [hsp]; exact List.mem_cons_of_mem _ hz)
                have hkAll : k ∈ allEntries := hall k (by simp only [treeScan, List.mem_singleton])
                obtain ⟨g, hg⟩ := cert_prog_of_entry cert k e hes
                have hpc0 : nx.start.pc = e.pc := by rw [← hpc', hpc, hepc]
                rcases memWatch_enter_entry N (fun nx' hl' => memWatch_prefix N nx' (by omega))
                    hlen ((parentNext_context hpn).1.trans hcode) hpot' hkAll hes hg hpc0
                    (frameMatches_gotoCompat hgoto hm0) hsm0 (by rw [hmem']; exact hptr)
                    hms hget hstkB hs' with
                  h | ⟨hret, mid, hmid, hmidpc, ⟨S1, hS1, hlen1⟩, ⟨outp, houtMem, houtP, houtS⟩, hcov⟩
                · exact memWatch_cons hsp hndw (fun h => List.mem_cons_of_mem _ h) (.inl h)
                · obtain ⟨q, hqMem, hqPtr, hqLe⟩ := outsSubset_sound houtSub houtMem
                  exact memWatch_cons hsp hndw
                    (fun h => List.mem_cons_of_mem _ (ret_mem_of_gotoCompat hgoto h))
                    (.inr ⟨hret, mid, hmid, hmidpc, ⟨S1, hS1, by rw [← herets, hlen1]⟩,
                      ⟨q, hqMem, by rw [hqPtr]; exact houtP, stackBoundLe_sound hqLe (by rw [herets]; exact houtS)⟩,
                      hcov⟩)
        | [], _, hchk, _, _, _ | .ret :: _, _, hchk, _, _, _ | .unk :: _, _, hchk, _, _, _ =>
          simp only [Bool.false_eq_true] at hchk
        | .const _ :: _, _, _, [], _, hm64 => simp only [Bool.false_eq_true] at hm64
    | callNext k f0 =>
      have hne139 : curIdx ≠ 139 := by
        intro hi
        have hs0 := hsafe hi
        simp only [safe139, safe139Plain, safe139Head, Bool.or_false] at hs0
        cases hs0
      simp only [checkNode] at hchk
      cases hes : cert.entries[k]? with
      | none =>
        rw [hes] at hchk
        rcases a with _ | ⟨_ | _ | _, _⟩ <;> cases f0 <;> simp only [Bool.false_eq_true] at hchk
      | some e =>
        rw [hes] at hchk
        match a, f0, hfm, hchk, st, hsm, hm64 with
        | .const tv :: a', .dest f0', hfm, hchk, _ :: st', hsm, hm64 =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
          obtain ⟨⟨⟨hat, hepc⟩, -⟩, hcall⟩ := hchk
          cases hms : memSpecs[k]? with
          | none => rw [hms] at hm64; simp only [Bool.false_eq_true] at hm64
          | some sp =>
            rw [hms] at hm64
            cases hretSlot : sp.retSlot with
            | none => rw [hretSlot] at hm64; simp only [Bool.false_eq_true] at hm64
            | some ri =>
              rw [hretSlot] at hm64
              cases hget : sp.get ptr with
              | none => rw [hget] at hm64; simp only [Bool.false_eq_true] at hm64
              | some ms =>
                rw [hget] at hm64
                cases hstri : st'[ri]? with
                | none => rw [hstri] at hm64; simp only [Bool.false_eq_true] at hm64
                | some rv =>
                  rw [hstri] at hm64
                  cases hrvb : rv.bound with
                  | bot | ge140 _ | geA0 _ | ge96 _ | unk =>
                    rw [hrvb] at hm64; simp only [Bool.false_eq_true] at hm64
                  | const rNat =>
                    rw [hrvb] at hm64
                    simp only [Bool.and_eq_true, List.all_eq_true] at hm64
                    obtain ⟨hstkB, hcont64⟩ := hm64
                    have hk_lt : k < 238 := by
                      have hcl : cert.entries.length = 238 := by decide +kernel
                      rw [← hcl]; exact (List.getElem?_eq_some_iff.mp hes).1
                    obtain ⟨hflen, hrets_sp, hretIdx⟩ := memSpecs_meta_at hk_lt hes hms
                    have hidx : e.frame.findIdx? (· == .ret) = some ri := by rw [← hretIdx, hretSlot]
                    rw [hidx] at hcall
                    cases hai : a'[ri]? with
                    | none => rw [hai] at hcall; cases hcall
                    | some va =>
                      rw [hai] at hcall
                      cases va with
                      | ret | unk => cases hcall
                      | const rr =>
                        simp only [Bool.and_eq_true] at hcall
                        obtain ⟨hcc, hcont⟩ := hcall
                        rcases hfm with _ | ⟨hw1, hm0⟩
                        simp only [AVal.Matches] at hw1; subst hw1
                        rcases hsm with _ | ⟨_, hsm0⟩
                        rename_i S0
                        have hrr_eq : rr.toNat = rNat := by
                          obtain ⟨w1, hw1, hwa⟩ := forall₂_getElem? hm0 hai
                          obtain ⟨w2, hw2, hws⟩ := forall₂_getElem? hsm0 hstri
                          rw [hw1, Option.some.injEq] at hw2; subst hw2
                          rw [AVal.Matches] at hwa; subst hwa
                          have hvb := hws.1
                          rw [hrvb, VBound.Matches] at hvb
                          exact hvb
                        rcases hpn : nd.parentNext with _ | nx
                        · have hsp := spine_of_parentNext_none hpn
                          exact .inl fun x hx _ => by rw [hsp, List.mem_singleton] at hx; subst hx; exact hndw
                        · have hsp := spine_of_parentNext_some hpn
                          have hlen : (Frame.Run.spine nx.run).length < N := by rw [hsp, List.length_cons] at hN; omega
                          have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
                            rw [hcode]; exact getOp_of_jumpAt hat
                          obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
                          obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
                          have hs' : nx.start.state.stack = _ := by rw [← hst']; exact tail_stack hs pb
                          have hmem' : nx.start.state.memory = nd.start.state.memory := by
                            rw [← hst']; exact pb.machine.memory.symm
                          have hpot' := fun z hz => hpot z (by rw [hsp]; exact List.mem_cons_of_mem _ hz)
                          have hscan' := treeScan_tail_of_enter (by simpa only [treeScan, hes, hidx, hai] using htail)
                            (by simpa only [treeScan, hes, hidx, hai] using hall)
                          obtain ⟨hkAll, hscont⟩ := hscan'
                          obtain ⟨sf, sr, hsfsr, hmf, hmr⟩ := frameMatches_callCompat hcc hm0
                          have hsf_len : sf.length = e.frame.length := (FrameMatches.length hmf).symm
                          have hsm_sf : StackMatches env (st'.take sp.frameLen) sf := by
                            rw [hflen]
                            have h1 := List.forall₂_take e.frame.length hsm0
                            rw [hsfsr, List.take_append_of_le_length (le_of_eq hsf_len.symm),
                              List.take_of_length_le (le_of_eq hsf_len)] at h1
                            exact h1
                          have hsm_sr : StackMatches env (st'.drop sp.frameLen) sr := by
                            rw [hflen]
                            have h1 := List.forall₂_drop e.frame.length hsm0
                            rw [hsfsr, List.drop_append_of_le_length (le_of_eq hsf_len.symm),
                              List.drop_of_length_le (le_of_eq hsf_len), List.nil_append] at h1
                            exact h1
                          rw [← List.map_take] at hstkB
                          obtain ⟨g, hg⟩ := cert_prog_of_entry cert k e hes
                          have hpc0 : nx.start.pc = e.pc := by rw [← hpc', hpc, hepc]
                          rcases memWatch_enter_entry N (fun nx' hl' => memWatch_prefix N nx' (by omega))
                              hlen ((parentNext_context hpn).1.trans hcode) hpot' hkAll hes hg hpc0
                              hmf hsm_sf (by rw [hmem']; exact hptr) hms hget hstkB
                              (by rw [hs', hsfsr, List.append_assoc]) with
                            h | ⟨-, mid, hmid, hmidpc, ⟨S1, hS1, hlen1⟩, ⟨outp, houtMem, houtP, houtS⟩, hcov⟩
                          · exact memWatch_cons hsp hndw (fun h => List.mem_cons_of_mem _ h) (.inl h)
                          · have hmidN : mid ∈ Frame.Run.spine nx.run := hmid
                            have hmidAll : mid ∈ Frame.Run.spine nd.run := by
                              rw [hsp]; exact List.mem_cons_of_mem _ hmidN
                            have hcodem : mid.start.context.code = code := by
                              rw [spine_context_of_mem hmidAll]; exact hcode
                            have hm2 : FrameMatches ρ (List.replicate e.rets .unk ++ a'.drop e.frame.length)
                                (S1 ++ sr) := by
                              rw [← hlen1]
                              exact List.rel_append (frameMatches_unk_length S1) hmr
                            have hscont' : ScanIn (fun p _ => p ≠ 0x3f25) allEntries
                                (treeScan cert.entries mid.start.pc (List.replicate e.rets .unk ++ a'.drop e.frame.length)
                                  (.dest f0')) := by
                              rw [hmidpc]; exact hscont
                            have hcont' : checkNode code cert.entries rets mid.start.pc
                                (List.replicate e.rets .unk ++ a'.drop e.frame.length) (.dest f0') = true := by
                              rw [hmidpc]; exact hcont
                            by_cases hlive : subLive liveEntries f0' = false
                            · have hlenm : (Frame.Run.spine mid.run).length < N :=
                                Nat.lt_of_le_of_lt (spine_length_le_of_mem hmidN) hlen
                              obtain ⟨hd, -⟩ := deadSub_prefix N mid hlenm hcodem rets _ (.dest f0')
                                ρ (S1 ++ sr) base hcont' (by rw [hS1, List.append_assoc]) hm2 hlive hscont'
                              refine .inl fun x hx hrx => ?_
                              rw [hsp] at hx
                              rcases List.mem_cons.mp hx with rfl | hx
                              · exact hndw
                              · rcases hcov x hx with h | h
                                · exact h hrx
                                · exact memWatch_of_deadSub hd x h hrx
                            · have hliveT : subLive liveEntries f0' = true := Bool.eq_true_of_not_eq_false hlive
                              have hm64_2 := hcont64 outp houtMem
                              simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hm64_2
                              rcases hm64_2 with h | ⟨hm64_w, hm64_2⟩
                              · exact absurd h (by rw [hliveT]; decide)
                              · have hsm1 : StackMatches env (outp.2.map fun b => ⟨b, 0, .none⟩) S1 := by
                                  apply forall₂_vbound_to_fval
                                  have htake : (mid.start.state.stack).take e.rets = S1 := by
                                    rw [hS1, List.append_assoc, List.take_append_of_le_length (by omega),
                                      List.take_of_length_le (by omega)]
                                  rw [htake] at houtS
                                  exact houtS
                                have hmidw : MemWatchNode mid :=
                                  ⟨outp.1, env, _, S1 ++ sr, base, houtP, by rw [hS1, List.append_assoc],
                                    List.rel_append hsm1 hsm_sr, by rw [hmidpc, hrr_eq]; exact hm64_w⟩
                                rcases hpn2 : mid.parentNext with _ | nx2
                                · have hno := no_hook_of_none hpn2 hscont'.head
                                  refine .inl fun x hx hrx => ?_
                                  rw [hsp] at hx
                                  rcases List.mem_cons.mp hx with rfl | hx
                                  · exact hndw
                                  · rcases hcov x hx with h | h
                                    · exact h hrx
                                    · exact absurd hrx (hno x h)
                                · have hsp2 := spine_of_parentNext_some hpn2
                                  have hlenm : (Frame.Run.spine mid.run).length < N :=
                                    Nat.lt_of_le_of_lt (spine_length_le_of_mem hmidN) hlen
                                  have hlen2 : (Frame.Run.spine nx2.run).length < N := by
                                    rw [hsp2, List.length_cons] at hlenm; omega
                                  simp only [checkNode, Bool.and_eq_true] at hcont'
                                  have hop2 : mid.start.context.code.getOp mid.start.pc = some (.jump .jumpdest) := by
                                    rw [hcodem]; exact getOp_of_jumpAt hcont'.1
                                  obtain ⟨r2, hj2, hpc2', hst2'⟩ := parentNext_jumpOp hop2 hpn2
                                  obtain ⟨hpc2, -, hb2⟩ := jumpdest_run hj2
                                  have hpc20 : nx2.start.pc = rNat + 1 := by
                                    rw [← hpc2', hpc2, hmidpc, hrr_eq]
                                  have hs2' : nx2.start.state.stack = (S1 ++ sr) ++ base := by
                                    rw [← hst2', ← hb2.machine.stack, hS1, List.append_assoc]
                                  have hmem2' : nx2.start.state.memory = mid.start.state.memory := by
                                    rw [← hst2']; exact hb2.machine.memory.symm
                                  have hpot2 : ∀ z ∈ Frame.Run.spine nx2.run,
                                      Machine.memoryPotential z.start.state.machine < 2 ^ 63 := by
                                    intro z hz
                                    exact hpot' z (spine_mem_spine_trans hmidN (by
                                      rw [hsp2]; exact List.mem_cons_of_mem _ hz))
                                  have hids2 : IdsBelow nextId
                                      ((outp.2.map fun b => (⟨b, 0, .none⟩ : FVal)) ++ st'.drop sp.frameLen) := by
                                    intro u hu
                                    rcases List.mem_append.mp hu with hu | hu
                                    · rw [List.mem_map] at hu
                                      obtain ⟨b, -, rfl⟩ := hu
                                      exact ⟨hpos, trivial⟩
                                    · exact hids u (List.mem_cons_of_mem _ (List.mem_of_mem_drop hu))
                                  have hscan2 := treeScan_tail_of_cons (by simpa only [treeScan] using hscont'.1)
                                    (by simpa only [treeScan] using hscont'.2)
                                  rw [← hmidpc, hpc2', ← hpc2, ← hpc20] at hscan2
                                  have hchk2 := hcont'.2
                                  rw [hmidpc, hrr_eq, ← hpc20] at hchk2
                                  rw [← hpc20] at hm64_2
                                  rcases memWatch_prefix N nx2 hlen2 ((parentNext_context hpn2).1.trans hcodem) hpot2
                                      curIdx rets outs _ f0' ρ (S1 ++ sr) base _ outp.1 nextId env hchk2 hm64_2
                                      hs2' hm2 hpos hids2 (List.rel_append hsm1 hsm_sr)
                                      (by rw [hmem2']; exact houtP) (fun hi => absurd hi hne139) hne44
                                      (fun hp => absurd hp hscan2.head)
                                      (fun pa hpa => hscan2.1 pa (List.mem_of_mem_tail hpa)) hscan2.2 with
                                    h2 | ⟨hret2, mid2, hmid2, hmid2pc, hS2, hout2, hcov2⟩
                                  · refine .inl fun x hx hrx => ?_
                                    rw [hsp] at hx
                                    rcases List.mem_cons.mp hx with rfl | hx
                                    · exact hndw
                                    · rcases hcov x hx with h | h
                                      · exact h hrx
                                      · rw [hsp2] at h
                                        rcases List.mem_cons.mp h with rfl | h
                                        · exact hmidw
                                        · exact h2 x h hrx
                                  · refine .inr ⟨List.mem_cons_of_mem _ (ret_mem_of_return hret2), mid2,
                                      by
                                        rw [hsp]
                                        exact List.mem_cons_of_mem _ (spine_mem_spine_trans hmidN
                                          (by rw [hsp2]; exact List.mem_cons_of_mem _ hmid2)),
                                      hmid2pc, hS2, hout2, fun x hx => ?_⟩
                                    rw [hsp] at hx
                                    rcases List.mem_cons.mp hx with rfl | hx
                                    · exact .inl fun _ => hndw
                                    · rcases hcov x hx with h | h
                                      · exact .inl h
                                      · rw [hsp2] at h
                                        rcases List.mem_cons.mp h with rfl | h
                                        · exact .inl fun _ => hmidw
                                        · exact hcov2 x h
        | [], _, _, hchk, _, _, _ | .ret :: _, _, _, hchk, _, _, _ | .unk :: _, _, _, hchk, _, _, _ |
          .const _ :: _, .next _ _, _, hchk, _, _, _ | .const _ :: _, .last _, _, hchk, _, _, _ |
          .const _ :: _, .branch _ _, _, hchk, _, _, _ | .const _ :: _, .branchTo _ _, _, hchk, _, _, _ |
          .const _ :: _, .jump _, _, hchk, _, _, _ | .const _ :: _, .callNext _ _, _, hchk, _, _, _ |
          .const _ :: _, .ret, _, hchk, _, _, _ | .const _ :: _, .pcAt _ _, _, hchk, _, _, _ |
          .const _ :: _, .undefined, _, hchk, _, _, _ => simp only [Bool.false_eq_true] at hchk
        | .const _ :: _, .dest _, _, _, [], _, hm64 => simp only [Bool.false_eq_true] at hm64

private theorem entry0_spec_ok :
    (match cert.entries[0]?, memSpecs[0]? with
    | some e, some sp =>
      e.pc == 0 && e.frame == [] && e.rets == 0 &&
      liveEntries.getD 0 false &&
      (sp.get .any == some ⟨[], []⟩)
    | _, _ => false) = true := by decide +kernel

/-- **Every spine node that can still reach `0x3f25` satisfies `MemWatchNode`**, in every run
whose spine memory potentials are below `2 ^ 63` (no `Stops` premise). -/
theorem memWatch_of_reachesHook {F x : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hx : x ∈ Frame.Run.spine F.run) (hr : ReachesHookCall x) : MemWatchNode x := by
  have hc := Cert.checked_of_check cert_check
  have hok := entry0_spec_ok
  cases he0 : cert.entries[0]? with
  | none => rw [he0] at hok; cases hok
  | some e0 =>
    cases hsp0 : memSpecs[0]? with
    | none => rw [he0, hsp0] at hok; cases hok
    | some sp0 =>
      rw [he0, hsp0] at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨he0pc, he0f⟩, he0r⟩, hlive0⟩, hms0⟩ := hok
      obtain ⟨g0, hg0⟩ := cert_prog_of_entry cert 0 e0 he0
      have hchkE := List.all_eq_true.mp mem64_allEntries 0 (by decide)
      simp only [checkMem64Entry, Bool.and_eq_true] at hchkE
      have hm0 := hchkE.1.1.1
      simp only [checkMem64Mode, he0, hg0, hsp0, hms0, hlive0, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.length_nil, List.range_zero, List.zip_nil_left, List.map_nil,
        Nat.zero_add] at hm0
      have hcg := hc 0 e0 g0 he0 hg0
      have hsc := scan_ne_3f25_of_ne139 (by decide) (by decide) he0 hg0
      rw [he0pc, ← hpc] at hcg hm0 hsc
      rw [he0f, he0r] at hcg hm0 hsc
      rcases memWatch_prefix ((Frame.Run.spine F.run).length + 1) F (Nat.lt_succ_self _)
          hcode hpot 0 0 [] [] g0 0 [] F.start.state.stack [] .any 1 (fun _ => 0)
          hcg hm0 (List.nil_append _).symm .nil (by decide) (fun _ h => by cases h) .nil trivial
          (fun h => by cases h) (by decide) (fun hp => absurd hp hsc.head)
          (fun pa hpa => hsc.1 pa (List.mem_of_mem_tail hpa)) hsc.2 with
        h | ⟨hret, -⟩
      · exact h x hx hr
      · cases hret

private theorem ge140WatchPcs_ge_0623 :
    ge140WatchPcs.all (fun pc => decide (0x0623 ≤ pc)) = true := by decide +kernel

/-- At every watched hook/builder PC, `(wordAt 64).toNat ∈ [0x140, 2 ^ 64)`. -/
theorem memWatch_ge140 {x : Frame.Run.Node} (hw : MemWatchNode x)
    (hpc : x.start.pc ∈ ge140WatchPcs) :
    0x140 ≤ (x.start.state.memory.wordAt 64).toNat ∧
      (x.start.state.memory.wordAt 64).toNat < pow2_64 := by
  obtain ⟨ptr, env, st, S, base, hptr, -, -, hwok⟩ := hw
  have hge : 0x0623 ≤ x.start.pc :=
    decide_eq_true_iff.mp (List.all_eq_true.mp ge140WatchPcs_ge_0623 x.start.pc hpc)
  have hnotlt : ¬ x.start.pc < 0x0623 := by omega
  have hcont : ge140WatchPcs.contains x.start.pc = true := List.contains_iff_mem.mpr hpc
  simp only [watchPcOk, if_neg hnotlt, hcont, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at hwok
  rcases hwok with ⟨rfl, _⟩
  exact hptr

/-- Recovers a pinned stack constant (`keyPtr = 0xa0` or `hookPtr = 0x120`) from `MemWatchNode`. -/
theorem memWatch_const_at {x : Frame.Run.Node} (hw : MemWatchNode x) {idx c : Nat}
    (hchk : ∀ ptr st, watchPcOk x.start.pc ptr st = true → stackConstAt st idx c = true) :
    ∃ w, x.start.state.stack[idx]? = some w ∧ w.toNat = c := by
  obtain ⟨ptr, env, st, S, base, -, hstk, hsm, hwok⟩ := hw
  have hst := hchk ptr st hwok
  simp only [stackConstAt] at hst
  cases hget : st[idx]? with
  | none => rw [hget] at hst; cases hst
  | some v =>
    rw [hget] at hst
    have hbv : v.bound = .const c := beq_iff_eq.mp hst
    obtain ⟨w, hwS, hvw⟩ := forall₂_getElem? hsm hget
    have hi : idx < S.length := (List.getElem?_eq_some_iff.mp hwS).1
    refine ⟨w, ?_, ?_⟩
    · rw [hstk, List.getElem?_append_left hi, hwS]
    · have hb := hvw.1; rw [hbv, VBound.Matches] at hb; exact hb

/-- Recovers a `≥ 0x140` stack word from `MemWatchNode` at a checked stack slot. -/
theorem memWatch_ge140_at {x : Frame.Run.Node} (hw : MemWatchNode x) {idx : Nat}
    (hchk : ∀ ptr st, watchPcOk x.start.pc ptr st = true → stackGe140At st idx = true) :
    ∃ w, x.start.state.stack[idx]? = some w ∧ 0x140 ≤ w.toNat ∧ w.toNat < pow2_64 := by
  obtain ⟨ptr, env, st, S, base, -, hstk, hsm, hwok⟩ := hw
  have hst := hchk ptr st hwok
  simp only [stackGe140At] at hst
  cases hget : st[idx]? with
  | none => rw [hget] at hst; cases hst
  | some v =>
    rw [hget] at hst
    obtain ⟨w, hwS, hvw⟩ := forall₂_getElem? hsm hget
    have hi : idx < S.length := (List.getElem?_eq_some_iff.mp hwS).1
    refine ⟨w, by rw [hstk, List.getElem?_append_left hi, hwS], ?_⟩
    simpa only [VBound.Matches] using vbound_le_sound hst hvw.1

/-- At helper entry `0x3f25`, the packet offset word `data` satisfies `0x140 ≤ data.toNat < 2 ^ 64`. -/
theorem memWatch_data_ge140 {F entry : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (he : entry ∈ Frame.Run.spine F.run) (hepc : entry.start.pc = 0x3f25)
    {target data ret : U256} {rest : List U256}
    (hs : entry.start.state.stack = target :: data :: ret :: rest) :
    0x140 ≤ data.toNat ∧ data.toNat < pow2_64 := by
  have hw := memWatch_of_reachesHook hcode hpc hpot he ⟨entry, spine_self_mem entry, hepc⟩
  obtain ⟨w, hwidx, hge⟩ := memWatch_ge140_at hw (idx := 1) fun ptr st h => by
    rw [hepc] at h
    simp only [watchPcOk, if_neg (by decide : ¬ (0x3f25 : Nat) < 0x0623), Bool.and_eq_true] at h
    exact h.2
  rw [hs] at hwidx
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwidx
  rw [hwidx]
  exact hge

end Blanc.Lift.UniswapV4.PoolManager
