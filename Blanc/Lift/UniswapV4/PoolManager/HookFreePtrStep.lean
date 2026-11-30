import Blanc.Lift.UniswapV4.PoolManager.HookFreePtrData3
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRead
import Blanc.Lift.Transfer

/-! # PoolManager hook pointer transfer

Relates the abstract stack and free pointer to Jaune memory across one accepted opcode.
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

namespace HookFreePtrStep

theorem vbound_le_sound {b1 b2 : VBound} {w : U256}
    (hle : VBound.le b1 b2 = true) (hw : b1.Matches w) : b2.Matches w := by
  cases b1 <;> cases b2 <;> simp only [VBound.le, VBound.Matches, beq_iff_eq, decide_eq_true_eq,
    Bool.false_eq_true] at hle hw ⊢
  all_goals first | exact False.elim hw | trivial | subst hw; exact hle | exact ⟨by omega, by omega⟩

theorem vbound_jumps_sound {b : VBound} {w : U256} (hw : b.Matches w) :
    (b.jumps? = some true → w ≠ 0) ∧ (b.jumps? = some false → w = 0) := by
  cases b with
  | const c =>
    simp only [VBound.jumps?, Option.some.injEq, bne_iff_ne, ne_eq, Bool.false_eq_true]
    rw [VBound.Matches] at hw
    constructor
    · intro hnz h0; rw [h0, show (0 : U256).toNat = 0 from rfl] at hw; exact hnz hw.symm
    · intro h0
      exact U256.toNat_inj _ _ (hw.trans (bne_eq_false_iff_eq.mp h0))
  | bot | ge140 _ | geA0 _ | ge96 _ | unk =>
    simp only [VBound.jumps?, reduceCtorEq, false_implies, and_self]

theorem stackBoundLe_sound {bs1 bs2 : List VBound} {S : List U256}
    (hle : stackBoundLe bs1 bs2 = true) (hm : List.Forall₂ VBound.Matches bs1 S) :
    List.Forall₂ VBound.Matches bs2 S := by
  simp only [stackBoundLe, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hle
  obtain ⟨hlen, hall⟩ := hle
  rw [List.forall₂_iff_get] at hm ⊢
  refine ⟨by rw [← hlen, hm.1], fun i h1 h2 => ?_⟩
  have h1' : i < bs1.length := by omega
  have hz : i < (bs1.zip bs2).length := by
    rw [List.length_zip]
    omega
  have hp := hall (bs1[i], bs2[i]) (List.mem_iff_getElem.mpr ⟨i, hz, List.getElem_zip⟩)
  exact vbound_le_sound hp (hm.2 i h1' h2)

theorem forall₂_fval_to_vbound {env : Nat → U256} {st : List FVal} {S : List U256}
    (hm : StackMatches env st S) :
    List.Forall₂ VBound.Matches (st.map FVal.bound) S := by
  induction hm with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.1 ih

theorem forall₂_vbound_to_fval (env : Nat → U256) {bs : List VBound} {S : List U256}
    (hm : List.Forall₂ VBound.Matches bs S) :
    StackMatches env (bs.map fun b => ⟨b, 0, .none⟩) S := by
  induction hm with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h, .inl rfl, trivial⟩ ih

theorem forall₂_init_fval {bs : List VBound} {S : List U256}
    (hm : List.Forall₂ VBound.Matches bs S) :
    ∃ env : Nat → U256,
      StackMatches env ((List.zip bs (List.range bs.length)).map fun p => ⟨p.1, p.2 + 1, .none⟩) S := by
  rw [List.forall₂_iff_get] at hm
  have hlen : ((List.zip bs (List.range bs.length)).map fun p => (⟨p.1, p.2 + 1, .none⟩ : FVal)).length =
      bs.length := by
    rw [List.length_map, List.length_zip, List.length_range, Nat.min_self]
  refine ⟨fun i => S.getD (i - 1) 0, List.forall₂_of_length_eq_of_get (hlen.trans hm.1) ?_⟩
  intro i h1 h2
  have hi : i < bs.length := hlen ▸ h1
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zip, List.getElem_range]
  refine ⟨hm.2 i hi h2, .inr ?_, trivial⟩
  simpa only [Nat.add_sub_cancel] using (List.getElem_eq_getD (l := S) (h := h2) 0)

theorem idsBelow_init (bs : List VBound) :
    IdsBelow (bs.length + 1) ((List.zip bs (List.range bs.length)).map fun p => ⟨p.1, p.2 + 1, .none⟩) := by
  intro v hv
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hv
  simp only [List.getElem_map, List.getElem_zip, List.getElem_range] at hget
  rw [← hget]
  simp only [List.length_map, List.length_zip, List.length_range, Nat.min_self] at hi
  exact ⟨Nat.succ_lt_succ hi, trivial⟩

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
    · exact .inr (by simpa only [ite_eq_right (Nat.ne_of_lt hv.1)] using hw)

private theorem addBound_sound {b1 b2 : VBound} {w1 w2 : U256}
    (h1 : b1.Matches w1) (h2 : b2.Matches w2) : (addBound b1 b2).Matches (w1 + w2) := by
  have hwidth : pow2_64 + 4096 < 2 ^ 256 := by decide
  cases b1 <;> cases b2 <;> simp only [addBound]
  all_goals try exact True.intro
  all_goals
    split
    · rename_i hc
      simp only [decide_eq_true_eq] at hc
      simp only [VBound.Matches] at h1 h2 ⊢
      have hfit : w1.toNat + w2.toNat < 2 ^ 256 := by omega
      rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt hfit]
      first | omega | exact ⟨by omega, by omega⟩
    · exact True.intro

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
      · exact hw.trans (congrArg env hid)
    have hb : (if is140 || VBound.le v.bound (.ge140 4096) then .ge140 0 else .geA0 0 : VBound).Matches w := by
      split
      · rename_i hle
        simp only [Bool.or_eq_true] at hle
        rcases hle with rfl | h140
        · simpa only [VBound.Matches, hw, Nat.add_zero, if_true] using hcid.2
        · have hbound := vbound_le_sound h140 hv.1
          refine ⟨hbound.1, ?_⟩
          simpa only [hw, Nat.add_zero] using hcid.2.2
      · have hlo : 0xa0 ≤ w.toNat := by
          rw [hw]
          cases is140 <;> exact Nat.le_trans (by decide) hcid.2.1
        refine ⟨hlo, ?_⟩
        simpa only [hw, Nat.add_zero] using hcid.2.2
    exact ⟨hb, hv.2.1, hv.2.2⟩
  · exact hv

theorem stackMatches_upgrade {env : Nat → U256} {cid : Nat} {is140 : Bool}
    (hcid : cid ≠ 0 ∧ (if is140 then 0x140 else 0xa0) ≤ (env cid).toNat ∧ (env cid).toNat < pow2_64)
    {st : List FVal} {S : List U256} (hm : StackMatches env st S) :
    StackMatches env (st.map (upgradeFVal cid is140)) S := by
  induction hm with
  | nil => exact .nil
  | cons h _ ih => exact .cons (upgradeFVal_sound hcid h) ih

theorem stackMatches_ids_upgrade {bound cid : Nat} {is140 : Bool} {st : List FVal}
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
    exact Memory.wordAt_eq_of_byteEq (step_keccak256 hstk hrun).2.1 64
  · obtain ⟨_, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
    simp only [PlainOp.step, PlainOp.stepCore] at h
    cases hfam : PlainOp.family op with
    | word row =>
      rw [hfam] at h
      obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
      obtain ⟨_, _, _, _, _, _, hmem, _, _⟩ := WordRow.step_ok hm
      change m.memory.wordAt 64 = s.machine.memory.wordAt 64
      rw [hmem]
    | shuffle row =>
      simp only [isSafeNoMemWrite, hfam, Bool.false_eq_true] at hsafe
    | memory row =>
      simp only [isSafeNoMemWrite, hfam, decide_eq_true_eq] at hsafe
      contradiction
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
        exact Memory.wordAt_eq_of_byteEq (Memory.byteAt_extend _ offset.toNat size.toNat) 64
    | read row =>
      rw [hfam] at h
      cases row with
      | mk available target price result =>
        cases result with
        | copyCode perWord =>
          simp only [isSafeNoMemWrite, hfam, Bool.false_eq_true] at hsafe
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

theorem stepFVal_sound {curIdx pc : Nat} {n : NextOp} {st st' : List FVal}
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
      · exact idsBelow_mono (Nat.le_succ _) hids v hv
    · refine .cons ⟨rfl, .inr (by simp only [ite_eq_left rfl, if_true]), trivial⟩ (stackMatches_update _ hids hm)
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
            rw [hr0, VBound.Matches] at hrl'
            have hz : wrl = 0 := U256.toNat_inj _ _ hrl'
            rw [hz] at hstk
            exact Memory.wordAt_eq_of_byteEq (step_call_zero_os hstk hrun).2 64
          · have hro' := vbound_le_sound h96 hro.1
            rw [VBound.Matches] at hro'
            exact wordAt64_eq_of_agreeOn (hag1.mono (Nat.zero_le _) (by omega))
          · have hro' := hro.1; have hrl' := hrl.1
            rw [hro0, VBound.Matches] at hro'
            rw [hrl32, VBound.Matches] at hrl'
            exact wordAt64_eq_of_agreeOn (fun j hj1 _ => hag2 j (by omega))
        refine ⟨fun j => if j = nextId then flag else env j, flag :: ws, hflag, ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨Nat.lt_succ_self _, trivial⟩
          · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
              simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))) u hu
        · refine .cons ⟨trivial, .inr (by simp only [ite_eq_left rfl, if_true]), trivial⟩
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
            rw [hr0, VBound.Matches] at hrl'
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
        · refine .cons ⟨trivial, .inr (by simp only [ite_eq_left rfl, if_true]), trivial⟩
            (stackMatches_update _ (fun x hx => hids x (by
              simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr hx))))))) hrest)
        · cases ptr with
          | any => trivial
          | eqA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64, hptr]
          | geA0 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64]; exact hptr
          | ge140 => simp only [PtrMode.Matches] at hptr ⊢; rw [hmem64]; exact hptr
      · cases hstep
    | callcode | delegatecall | create | create2 =>
      simp only [stepFVal, isSafeNoMemWrite, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hstep
  | dupn _ | swapn _ | exchange _ =>
    simp only [stepFVal, isSafeNoMemWrite, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hstep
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
            simp only [bind, Option.bind, Option.some.injEq] at hsw
            subst hsw
            obtain ⟨wi, hwi, hvi⟩ := forall₂_getElem? hrest hget
            have hi : i.val < ws.length := (List.getElem?_eq_some_iff.mp hwi).1
            have hwi' : (ws ++ base)[i.val]? = some wi := by
              rw [List.getElem?_append_left hi, hwi]
            obtain ⟨hst', hmem', -⟩ := step_swap (by rw [hst]; rfl) hwi' hrun
            refine ⟨env, wi :: ws.set i.val w0, ?_, ?_, .cons hvi (forall₂_set h0 i.val hrest),
              by rw [hmem']; exact hptr⟩
            · rw [hst']
              change wi :: (ws ++ base).set i.val w0 = (wi :: ws.set i.val w0) ++ base
              rw [List.set_append_left _ _ hi]
              rfl
            · intro u hu
              rcases List.mem_cons.mp hu with rfl | hu
              · exact hids u (List.mem_cons_of_mem _ (List.mem_of_getElem? hget))
              · rcases List.mem_or_eq_of_mem_set hu with hu | rfl
                · exact hids u (List.mem_cons_of_mem _ hu)
                · exact hids u List.mem_cons_self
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
      · exact .cons ⟨hb, .inr (by simp only [ite_eq_left rfl, if_true]), trivial⟩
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
      · by_cases hdisj : ((match addr.bound with
            | .const c => decide (c ≤ 32)
            | _ => false) || VBound.le addr.bound (.ge96 4096) || curIdx == 44) = true
        · have hstep' : some (r, ptr, nextId) = some (st', ptr', nextId') :=
            (ite_eq_left hdisj).symm.trans hstep
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep'
          obtain ⟨rfl, rfl, rfl⟩ := hstep'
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
        · have hstep' : none = some (st', ptr', nextId') :=
            (ite_eq_right hdisj).symm.trans hstep
          cases hstep'
    | calldatacopy =>
      simp only [stepFVal, Bool.and_eq_true, beq_iff_eq, h44, false_and,
        ↓reduceIte, reduceCtorEq] at hstep
    | returndatacopy =>
      have hne : curIdx ≠ 139 := fun heq => h139rd heq rfl
      simp only [stepFVal, Bool.and_eq_true, beq_iff_eq, hne, false_and,
        ↓reduceIte, reduceCtorEq] at hstep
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
      · exact .cons ⟨addBound_sound ha.1 hb.1, .inr (by simp only [ite_eq_left rfl, if_true]), trivial⟩
          (stackMatches_update _ (fun x hx => hids x (by simp only [List.mem_cons]; exact .inr (.inr hx))) hrest)
    | and =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [reduceCtorEq] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      rcases hm with _ | ⟨ha, _ | ⟨hb, hrest⟩⟩
      rename_i wa wb ws
      obtain ⟨hst', hmem', -⟩ := step_binary (op := .and) rfl (by rw [hst]; rfl) hrun
      have hband : (match a.bound, b.bound with
          | .const x, .const y => VBound.const (Nat.land x y)
          | _, _ => VBound.unk).Matches (U256.and wa wb) := by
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
      · exact .cons ⟨hband, .inr (by simp only [ite_eq_left rfl, if_true]), trivial⟩
          (stackMatches_update _ (fun x hx => hids x (by simp only [List.mem_cons]; exact .inr (.inr hx))) hrest)
    | sub =>
      simp only [stepFVal] at hstep
      rcases st with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp only [reduceCtorEq] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl, rfl⟩ := hstep
      rcases hm with _ | ⟨ha, _ | ⟨hb, hrest⟩⟩
      rename_i wa wb ws
      obtain ⟨hst', hmem', -⟩ := step_binary (op := .sub) rfl (by rw [hst]; rfl) hrun
      have hbsub : (match a.bound, b.bound with
          | .const x, .const y => if decide (y ≤ x) then VBound.const (x - y) else .unk
          | _, _ => VBound.unk).Matches (wa - wb) := by
        cases hba : a.bound <;> cases hbb : b.bound <;> try trivial
        rename_i x y
        change (if decide (y ≤ x) then VBound.const (x - y) else .unk).Matches (wa - wb)
        by_cases hle : y ≤ x
        · simp only [decide_eq_true hle, ↓reduceIte, VBound.Matches]
          have hwa := ha.1
          have hwb := hb.1
          rw [hba, VBound.Matches] at hwa
          rw [hbb, VBound.Matches] at hwb
          have hwle : wb ≤ wa := U256.le_of_toNat_le_toNat (by omega)
          rw [U256.toNat_sub_eq_of_le _ _ hwle, hwa, hwb]
        · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, VBound.Matches]
      refine ⟨fun j => if j = nextId then wa - wb else env j, (wa - wb) :: ws, hst', ?_, ?_,
        by rw [hmem']; exact hptr⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, trivial⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))) u hu
      · exact .cons ⟨hbsub, .inr (by simp only [ite_eq_left rfl, if_true]), trivial⟩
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
          have hcmp : ¬ wa.toNat < wb.toNat :=
            fun h => U256.ltCheck_ne_zero_of_toNat_lt h h0
          have hwb := (vbound_le_sound hc.2 hb.1).1
          rcases ha.2.1 with h0' | heq
          · exact absurd h0' hc.1
          · simp only [ite_eq_right (Nat.ne_of_lt haid.1), ← heq, if_true]
            exact ⟨hc.1, by omega⟩
        · split
          · rename_i hc
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
            intro h0
            have hcmp : ¬ wa.toNat < wb.toNat :=
              fun h => U256.ltCheck_ne_zero_of_toNat_lt h h0
            have hwb := (vbound_le_sound hc.2 hb.1).1
            rcases ha.2.1 with h0' | heq
            · exact absurd h0' hc.1
            · simp only [ite_eq_right (Nat.ne_of_lt haid.1), ← heq,
                Bool.false_eq_true, ↓reduceIte]
              exact ⟨hc.1, by omega⟩
          · trivial
      refine ⟨fun j => if j = nextId then U256.ltCheck wa wb else env j, U256.ltCheck wa wb :: ws,
        hst', ?_, ?_, by rw [hmem']; exact hptr⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, hcid⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))) u hu
      · exact .cons ⟨trivial, .inr (by simp only [ite_eq_left rfl, if_true]), hcm⟩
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
          have hcmp : ¬ wb.toNat < wa.toNat :=
            fun h => U256.gtCheck_ne_zero_of_toNat_lt h h0
          have hwb := hb.1
          rw [hc.2, VBound.Matches] at hwb
          rcases ha.2.1 with h0' | heq
          · exact absurd h0' hc.1
          · simp only [ite_eq_right (Nat.ne_of_lt haid.1), ← heq]
            exact ⟨hc.1, by unfold pow2_64; omega⟩
        · trivial
      refine ⟨fun j => if j = nextId then U256.gtCheck wa wb else env j, U256.gtCheck wa wb :: ws,
        hst', ?_, ?_, by rw [hmem']; exact hptr⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, hcid⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))) u hu
      · exact .cons ⟨trivial, .inr (by simp only [ite_eq_left rfl, if_true]), hcm⟩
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
      have hor_zero (h : U256.or wa wb = 0) : wa = 0 ∧ wb = 0 := by
        have hn := congrArg U256.toNat h
        rw [U256.toNat_or] at hn
        obtain ⟨ha0, hb0⟩ := Nat.or_eq_zero_iff.mp hn
        exact ⟨U256.toNat_inj _ _ ha0, U256.toNat_inj _ _ hb0⟩
      let join : FCond → FCond → FCond
        | .gt64 i, .ltOld j is140 => if i == j then .both i is140 else .none
        | .ltOld j is140, .gt64 i => if i == j then .both i is140 else .none
        | _, _ => .none
      have join_spec (ca cb : FCond)
          (hia : ca.IdBelow nextId) (hib : cb.IdBelow nextId)
          (hma : FCond.Matches env ca wa) (hmb : FCond.Matches env cb wb) :
          (join ca cb).IdBelow (nextId + 1) ∧
          FCond.Matches (fun j => if j = nextId then U256.or wa wb else env j)
            (join ca cb) (U256.or wa wb) := by
        cases ca <;> cases cb
        all_goals try exact ⟨True.intro, True.intro⟩
        case ltOld.gt64 j is140 i =>
          by_cases heq : i = j
          · subst i
            simp only [join, beq_self_eq_true, ↓reduceIte, FCond.IdBelow, FCond.Matches]
            refine ⟨Nat.lt_succ_of_lt hib, fun h0 => ?_⟩
            obtain ⟨hwa, hwb⟩ := hor_zero h0
            simp only [ite_eq_right (Nat.ne_of_lt hib)]
            exact ⟨(hmb hwb).1, (hma hwa).2, (hmb hwb).2⟩
          · simp only [join, beq_iff_eq, ite_eq_right heq, FCond.IdBelow, FCond.Matches, and_self]
        case gt64.ltOld i j is140 =>
          by_cases heq : i = j
          · subst j
            simp only [join, beq_self_eq_true, ↓reduceIte, FCond.IdBelow, FCond.Matches]
            refine ⟨Nat.lt_succ_of_lt hia, fun h0 => ?_⟩
            obtain ⟨hwa, hwb⟩ := hor_zero h0
            simp only [ite_eq_right (Nat.ne_of_lt hia)]
            exact ⟨(hma hwa).1, (hmb hwb).2, (hma hwa).2⟩
          · simp only [join, beq_iff_eq, ite_eq_right heq, FCond.IdBelow, FCond.Matches, and_self]
      obtain ⟨hcid, hcm⟩ := join_spec a.cond b.cond haid.2 hbid.2 ha.2.2 hb.2.2
      refine ⟨fun j => if j = nextId then U256.or wa wb else env j, U256.or wa wb :: ws, hst', ?_, ?_,
        by rw [hmem']; exact hptr⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨Nat.lt_succ_self _, hcid⟩
        · exact idsBelow_mono (Nat.le_succ _) (fun x hx => hids x (by
            simp only [List.mem_cons]; exact .inr (.inr hx))) u hu
      · exact .cons ⟨trivial, .inr (by simp only [ite_eq_left rfl, if_true]), hcm⟩
          (stackMatches_update _ (fun x hx => hids x (by simp only [List.mem_cons]; exact .inr (.inr hx))) hrest)
    | _ =>
      all_goals
        simp only [stepFVal] at hstep
        split at hstep
        · rename_i hsafe
          split at hstep
          · rename_i k push hsh
            split at hstep
            · rename_i hle
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl, rfl⟩ := hstep
              have hmem64 := step_safeNoMemWrite_memory hsafe hrun
              have hold := nodeRun_shape hsh (fun _ h => by cases h) (NodeRun.of_nextOpRun hrun)
              simp only [Shape.Holds, hst] at hold
              obtain ⟨args, rest, hsb, hlen, hpushed⟩ := hold
              have hrest_eq : rest = S.drop k ++ base := by
                have hleS : k ≤ S.length := hm.length_eq ▸ hle
                have hDropArgs : (args ++ rest).drop k = rest := by rw [← hlen, List.drop_left]
                exact hDropArgs.symm.trans
                  ((congrArg (List.drop k) hsb).symm.trans (List.drop_append_of_le_length hleS))
              have hdrop_ids : IdsBelow (nextId + 1) (st.drop k) :=
                idsBelow_mono (Nat.le_succ _) (fun u hu => hids u (List.mem_of_mem_drop hu))
              have hdrop_m : StackMatches env (st.drop k) (S.drop k) := List.forall₂_drop k hm
              have hptr' : ptr.Matches nx.start.state.memory := by
                cases ptr <;> simp only [PtrMode.Matches, hmem64] <;> exact hptr
              cases push with
              | false =>
                have hs' : nx.start.state.stack = rest := hpushed
                exact ⟨env, S.drop k, hs'.trans hrest_eq, hdrop_ids, hdrop_m, hptr'⟩
              | true =>
                obtain ⟨w, hw⟩ : ∃ w, nx.start.state.stack = w :: rest := hpushed
                refine ⟨fun j => if j = nextId then w else env j, w :: S.drop k,
                  by rw [hw, hrest_eq]; rfl, ?_, ?_, hptr'⟩
                · intro u hu
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact ⟨Nat.lt_succ_self _, trivial⟩
                  · exact hdrop_ids u hu
                · exact .cons ⟨trivial, .inr (by simp only [ite_eq_left rfl, if_true]), trivial⟩
                    (stackMatches_update _ (fun u hu => hids u (List.mem_of_mem_drop hu)) hdrop_m)
            · cases hstep
          · cases hstep
        · cases hstep

private theorem list_swap_map {α β} (f : α → β) :
    ∀ (l : List α) (n : Nat),
      (Jaune.List.swap l n).map (List.map f) = Jaune.List.swap (l.map f) n
  | [], _ => rfl
  | a :: as, n => by
    simp only [Jaune.List.swap, List.map_cons, List.getElem?_map]
    cases as[n]? with
    | none => rfl
    | some b => simp only [bind, Option.bind, Option.map_some, List.map_cons, List.map_set]

theorem stepFVal_map_bound {pc : Nat} {n : NextOp} {st st' : List FVal}
    {ptr ptr' : PtrMode} {nextId nextId' : Nat}
    (h1 : n ≠ .plain .mstore) (h2 : n ≠ .plain .returndatacopy)
    (h3 : n ≠ .plain .lt) (h4 : n ≠ .plain .gt) (h5 : n ≠ .plain .or)
    (hstep : stepFVal 139 pc n st ptr nextId = some (st', ptr', nextId')) :
    ∃ st0 nextId0,
      stepFVal 139 0 n ((st.map FVal.bound).map fun b => ⟨b, 0, .none⟩) ptr 0 =
        some (st0, ptr', nextId0) ∧ st0.map FVal.bound = st'.map FVal.bound := by
  cases n with
  | push bs hb =>
    simp only [stepFVal] at hstep ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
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
        simp only [hok, ↓reduceIte]
        exact ⟨_, _, rfl, by simp only [List.map_cons, List.map_map]; rfl⟩
      · cases hstep
    | staticcall =>
      simp only [stepFVal] at hstep ⊢
      rcases st with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨ro, _ | ⟨rl, r⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.map_cons, List.map_nil, reduceCtorEq] at hstep ⊢
      split at hstep
      · rename_i hok
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        simp only [hok, ↓reduceIte]
        exact ⟨_, _, rfl, by simp only [List.map_cons, List.map_map]; rfl⟩
      · cases hstep
    | callcode | delegatecall | create | create2 =>
      simp only [stepFVal, isSafeNoMemWrite, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hstep
  | dupn _ | swapn _ | exchange _ =>
    simp only [stepFVal, isSafeNoMemWrite, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hstep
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
    | calldatacopy =>
      simp only [stepFVal, show ((139 : Nat) == 44) = false from rfl,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hstep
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
        split at hstep
        · rename_i hsafe
          simp only [hsafe, if_true]
          split at hstep
          · rename_i k push _
            split at hstep
            · rename_i hle
              have hle' : k ≤ ((st.map FVal.bound).map fun b => (⟨b, 0, .none⟩ : FVal)).length := by
                simpa only [List.length_map] using hle
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl, rfl⟩ := hstep
              simp only [hle', if_true]
              refine ⟨_, _, rfl, ?_⟩
              cases push <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append,
                List.singleton_append, List.map_cons, ← List.map_drop, List.map_map] <;> rfl
            · cases hstep
          · cases hstep
        · cases hstep

end HookFreePtrStep

end Blanc.Lift.UniswapV4.PoolManager
