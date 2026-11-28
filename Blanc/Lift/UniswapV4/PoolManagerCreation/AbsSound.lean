import Blanc.Lift.UniswapV4.PoolManagerCreation.Abs

/-!
# Soundness of the abstract interpreter (`Abs.lean`)

Per-family step facts over Jaune's rows (`WordRow.step_ok`, `ShuffleRow.step_ok`,
`MemoryRow.step_ok`, `ReadRow.step_ok`, `LogRow.step_ok`, `SstoreRow.step_ok`), each stated with
what the step keeps of the world and the substate; then `absStep_sound` and `absRun_sound`.
Several of the stack facts restate the walk kit's `Blanc/Lift/StepFacts.lean` (`step_push`,
`step_dup`, `step_swap`, `step_binary`, `step_sload`) with world and self-destruct conjuncts added:
they were written while the kit's import `Blanc.Lift.MemFacts` was missing, and now duplicate the
kit (present since the merge), pending the other host's hoist. The kit states no world or
self-destruct fact for `SSTORE`, `LOG` or `SLOAD`, which these need.
-/

namespace Blanc.Lift.Abs

open Jaune Blanc.Lift

/-! ### From a node step to its family -/

theorem nextOp_run_plain {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    (run : NextOp.Run ctx s (.plain op) s') : ∃ pc, (PlainOp.family op).run ⟨pc, ctx, s⟩ = .ok s' :=
  nodeRun_plain (NodeRun.of_nextOpRun run)

theorem nextOp_run_push {ctx : CallContext} {s s' : Frame.State} {bs : Bytes} {hb : bs.length ≤ 32}
    (run : NextOp.Run ctx s (.push bs hb) s') :
    ∃ pc, (Family.word (NextOp.pushRow bs)).run ⟨pc, ctx, s⟩ = .ok s' := by
  cases NodeRun.of_nextOpRun run with
  | next pc h => exact ⟨pc, (ofHalt_next h).1⟩
  | callDone pc h => exact absurd h ofHalt_ne_spawn
  | callRan pc h => exact absurd h ofHalt_ne_spawn

/-! ### Family facts -/

theorem fam_word {ctx : CallContext} {s s' : Frame.State} {pc : Nat} {row : WordRow}
    (h : (Family.word row).run ⟨pc, ctx, s⟩ = .ok s') :
    ∃ args rest, s.stack = Words.toList row.arity args ++ rest ∧ s'.memory = s.memory ∧
      s'.world = s.world ∧ s'.substate = s.substate ∧
      s'.stack = (match row.result with
        | none => rest
        | some f => f args ⟨⟨pc, ctx⟩, s.memory.size, s.machine.returnData, s'.gasLeft⟩ :: rest) := by
  simp only [Family.run] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest, hs, _, hout, hmem, _, _⟩ := WordRow.step_ok hm
  exact ⟨args, rest, hs, hmem, rfl, rfl, by rw [withMachine_stack, hout]; rfl⟩

theorem fam_shuffle {ctx : CallContext} {s s' : Frame.State} {pc : Nat} {row : ShuffleRow}
    (h : (Family.shuffle row).run ⟨pc, ctx, s⟩ = .ok s') :
    ∃ m, s' = s.withMachine m ∧ row.step ctx.block.rules.opcodes s.machine = .ok m := by
  simp only [Family.run] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  exact ⟨m, rfl, hm⟩

theorem fam_memory {ctx : CallContext} {s s' : Frame.State} {pc : Nat} {row : MemoryRow}
    (h : (Family.memory row).run ⟨pc, ctx, s⟩ = .ok s') :
    ∃ args rest pushed, s.stack = Words.toList row.arity args ++ rest ∧
      row.effect.apply ctx.calldata ctx.code s.machine.returnData args s.memory =
        some (s'.memory, pushed) ∧
      s'.stack = MemoryEffect.stackAfter pushed rest ∧ s'.world = s.world ∧
      s'.substate = s.substate := by
  simp only [Family.run] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest, pushed, hs, _, happ, hout, _, hrd⟩ := MemoryRow.step_ok hm
  exact ⟨args, rest, pushed, hs, happ, hout, rfl, rfl⟩

/-! ### Per-instruction facts: stack, memory bytes, world, self-destruct set -/

/-- What a step keeps: the world and the self-destruct set. -/
def Keeps (s s' : Frame.State) : Prop :=
  s'.world = s.world ∧ s'.substate.selfDestructs = s.substate.selfDestructs

theorem step_push' {ctx : CallContext} {s s' : Frame.State} {bs : Bytes} {hb : bs.length ≤ 32}
    (run : NextOp.Run ctx s (.push bs hb) s') :
    s'.stack = bs.toU256 :: s.stack ∧ s'.memory = s.memory ∧ Keeps s s' := by
  obtain ⟨pc, h⟩ := nextOp_run_push run
  obtain ⟨args, rest, hs, hmem, hw, hsub, hout⟩ := fam_word h
  simp only [NextOp.pushRow, Words.toList, List.nil_append] at hs hout
  exact ⟨by rw [hout, hs], hmem, hw, by rw [hsub]⟩

theorem step_word0 {ctx : CallContext} {s s' : Frame.State} {op : PlainOp} {c : Nat}
    {read : Word.View → U256} (hf : PlainOp.family op = .word (.context c read))
    (run : NextOp.Run ctx s (.plain op) s') :
    ∃ v : Word.View, v.context = ctx ∧ s'.stack = read v :: s.stack ∧
      s'.memory = s.memory ∧ Keeps s s' := by
  obtain ⟨pc, h⟩ := nextOp_run_plain run
  rw [hf] at h
  obtain ⟨args, rest, hs, hmem, hw, hsub, hout⟩ := fam_word h
  simp only [WordRow.context, Words.toList, List.nil_append] at hs hout
  exact ⟨_, rfl, by rw [hout, hs], hmem, hw, by rw [hsub]⟩

theorem step_binary' {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256 → U256} {cost : Nat} {av : OpcodeRules → Bool}
    (hf : PlainOp.family op = .word { WordRow.binary f cost with available := av })
    {x y : U256} {rest : List U256} (hs : s.stack = x :: y :: rest)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.stack = f x y :: rest ∧ s'.memory = s.memory ∧ Keeps s s' := by
  obtain ⟨pc, h⟩ := nextOp_run_plain run
  rw [hf] at h
  obtain ⟨args, rest', hs', hmem, hw, hsub, hout⟩ := fam_word h
  rcases args with ⟨a, b⟩
  simp only [WordRow.binary, Words.toList, List.cons_append, List.nil_append] at hs' hout
  rw [hs] at hs'
  obtain ⟨rfl, hyb⟩ := List.cons.inj hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hyb
  exact ⟨hout, hmem, hw, by rw [hsub]⟩

theorem step_unary' {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256} {cost : Nat} (hf : PlainOp.family op = .word (.unary f cost))
    {x : U256} {rest : List U256} (hs : s.stack = x :: rest)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.stack = f x :: rest ∧ s'.memory = s.memory ∧ Keeps s s' := by
  obtain ⟨pc, h⟩ := nextOp_run_plain run
  rw [hf] at h
  obtain ⟨a, rest', hs', hmem, hw, hsub, hout⟩ := fam_word h
  simp only [WordRow.unary, Words.toList] at hs' hout
  change s.stack = a :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hs'
  exact ⟨hout, hmem, hw, by rw [hsub]⟩

theorem step_shuffle {ctx : CallContext} {s s' : Frame.State} {op : PlainOp} {row : ShuffleRow}
    {sh : Shuffle} (hf : PlainOp.family op = .shuffle row) (hsh : row.shuffle = some sh)
    (run : NextOp.Run ctx s (.plain op) s') :
    sh.apply s.stack = some s'.stack ∧ s'.memory = s.memory ∧ Keeps s s' := by
  obtain ⟨pc, h⟩ := nextOp_run_plain run
  rw [hf] at h
  obtain ⟨m, rfl, hm⟩ := fam_shuffle h
  obtain ⟨_, _, sh', stack, hrow, happ, _, rfl⟩ := ShuffleRow.step_ok hm
  rw [hsh, Option.some.injEq] at hrow
  subst hrow
  exact ⟨happ, rfl, rfl, rfl⟩

theorem step_memory {ctx : CallContext} {s s' : Frame.State} {op : PlainOp} {row : MemoryRow}
    (hf : PlainOp.family op = .memory row) (run : NextOp.Run ctx s (.plain op) s') :
    ∃ args rest pushed, s.stack = Words.toList row.arity args ++ rest ∧
      row.effect.apply ctx.calldata ctx.code s.machine.returnData args s.memory =
        some (s'.memory, pushed) ∧
      s'.stack = MemoryEffect.stackAfter pushed rest ∧ Keeps s s' := by
  obtain ⟨pc, h⟩ := nextOp_run_plain run
  rw [hf] at h
  obtain ⟨args, rest, pushed, hs, happ, hout, hw, hsub⟩ := fam_memory h
  exact ⟨args, rest, pushed, hs, happ, hout, hw, by rw [hsub]⟩

theorem step_sload' {ctx : CallContext} {s s' : Frame.State} {k : U256} {rest : List U256}
    (hs : s.stack = k :: rest) (run : NextOp.Run ctx s (.plain .sload) s') :
    (∃ v, s'.stack = v :: rest) ∧ s'.memory = s.memory ∧ Keeps s s' := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.run, PlainOp.runCore, PlainOp.family, Family.run, Frame.State.liftRead] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨-, key, m1, hpop, -, hsg, hrd, hdone⟩ := ReadRow.step_ok hm
    obtain ⟨rest', hs', rfl⟩ := InstructionStep.pop_eq_ok hpop
    change s.stack = (key : U256) :: rest' at hs'
    rw [hs] at hs'
    obtain ⟨hkk, rfl⟩ := List.cons.inj hs'
    obtain ⟨_, _, hm1⟩ := hdone
    have hkeeps := Frame.State.applyReadTouch_keeps ctx.block.rules t (s.withMachine m)
    refine ⟨⟨(s.world.state.get ctx.recipient).storage.get k, ?_⟩, ?_, hkeeps.2.1,
      hkeeps.2.2.2.2.1⟩
    · rw [Frame.State.stack, hkeeps.1, Frame.State.withMachine_machine, hm1, hkk]
      rfl
    · rw [Frame.State.memory, hkeeps.1, Frame.State.withMachine_machine, hm1]

theorem step_log' {ctx : CallContext} {s s' : Frame.State} {n : Fin 5}
    {off sz : U256} {topics rest : List U256}
    (hs : s.stack = off :: sz :: topics ++ rest) (hlen : topics.length = n.val)
    (run : NextOp.Run ctx s (.plain (.log n)) s') :
    s'.stack = rest ∧ s'.memory.data = s.memory.data ∧ Keeps s s' := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.run, PlainOp.runCore, PlainOp.family, Family.run, Frame.State.liftLog] at h
  split at h
  · cases h
  · rename_i m log hm
    cases h
    obtain ⟨-, off', sz', topics', rest', hs', hlen', -, -, rfl⟩ := LogRow.step_ok hm
    change s.stack = off' :: sz' :: topics' ++ rest' at hs'
    rw [hs] at hs'
    obtain ⟨rfl, hst⟩ := List.cons.inj hs'
    obtain ⟨rfl, htr⟩ := List.cons.inj hst
    have htr' := List.append_inj htr (by rw [hlen, hlen'])
    exact ⟨by simp only [Frame.State.stack, Frame.State.withSubstate_machine,
      Frame.State.withMachine_machine, htr'.2], rfl, rfl, rfl⟩

theorem step_sstore' {ctx : CallContext} {s s' : Frame.State} {key val : U256} {rest : List U256}
    (hs : s.stack = key :: val :: rest) (run : NextOp.Run ctx s (.plain .sstore) s') :
    s'.stack = rest ∧ s'.memory = s.memory ∧
      s'.world.state = s.world.state.setStorageValue ctx.recipient key val ∧
      s'.world.transientStorage = s.world.transientStorage ∧
      s'.substate.selfDestructs = s.substate.selfDestructs := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.run, PlainOp.runCore, PlainOp.family, Family.run, Frame.State.liftStore] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨key', val', rest', -, hs', -, -, hout, hmem, -, -, ht⟩ := SstoreRow.step_ok hm
    change s.stack = key' :: val' :: rest' at hs'
    rw [hs] at hs'
    obtain ⟨rfl, hvr⟩ := List.cons.inj hs'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hvr
    subst ht
    refine ⟨by simp only [Frame.State.stack, Frame.State.applyStoreTouch_machine,
      Frame.State.withMachine_machine, hout],
      by simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine,
        Frame.State.withMachine_machine, hmem], ?_, ?_, ?_⟩ <;>
    · simp only [Frame.State.applyStoreTouch]
      repeat' split
      all_goals rfl

theorem halt_revert {ctx : CallContext} {s : Frame.State} {e : Frame.Exit}
    (h : HaltOp.run ctx s .revert = .ok e) : ∀ out s', e ≠ .finished out s' := by
  intro out s' he
  subst he
  simp only [HaltOp.run] at h
  unfold Frame.Exit.catchHalt at h
  split at h
  · cases h
  · rename_i r heq
    subst h
    simp only [bind, Except.bind] at heq
    repeat' split at heq
    all_goals cases heq

theorem halt_return {ctx : CallContext} {s : Frame.State} {e : Frame.Exit} {o n : U256}
    {rest : List U256} (hs : s.stack = o :: n :: rest) (h : HaltOp.run ctx s .return_ = .ok e) :
    ∀ out s', e = .finished out s' → out = (s.memory.read o.toNat n.toNat).1 ∧ Keeps s s' := by
  intro out s' he
  subst he
  have hs' : s.machine.stack = o :: n :: rest := hs
  simp only [HaltOp.run] at h
  unfold Frame.Exit.catchHalt at h
  split at h
  · cases h
  · rename_i r heq
    subst h
    simp only [bind, Except.bind, Frame.State.popToNat, Frame.State.liftMachineValue,
      Machine.popToNat, Machine.pop, hs', Frame.State.withMachine_machine, Frame.State.chargeGas,
      Frame.State.liftMachine, Machine.chargeGas] at heq
    split at heq
    · cases heq
    · rename_i g hg
      split at hg
      · cases hg
      · cases hg
        rename_i hm
        split at hm
        · cases hm
        · cases hm
          simp only [pure, Except.pure, Except.ok.injEq, Frame.Exit.finished.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨rfl, rfl, rfl⟩

/-! ### Storage: every slot of an account but slot 0 zero -/

/-- Every slot of the account but slot 0 holds zero. -/
def ZeroBut0 (ac : Account) : Prop := ∀ k : U256, k ≠ 0 → ac.storage.get k = 0

theorem zeroBut0_nil : ZeroBut0 Account.nil := by
  intro k _
  simp only [Storage.get, Account.nil, Storage.empty, Std.TreeMap.empty_eq_emptyc,
    Std.TreeMap.getD_emptyc]

theorem zeroBut0_ite {w : State} {b a : Address} {x : Account} (c : Bool)
    (h : ZeroBut0 (w.get a)) (hx : b = a → ZeroBut0 x) :
    ZeroBut0 (State.get (if c = true then Std.TreeMap.erase w b else Std.TreeMap.insert w b x) a) := by
  by_cases hba : b = a
  · subst hba
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte, State.get, Std.TreeMap.getD_insert_self]
      exact hx rfl
    · simp only [↓reduceIte, State.get, Std.TreeMap.getD_erase_self]
      exact zeroBut0_nil
  · have hc : compare b a ≠ .eq := fun e => hba (Std.LawfulEqCmp.eq_of_compare e)
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte, State.get]
      rw [Std.TreeMap.getD_insert, if_neg hc]; exact h
    · simp only [↓reduceIte, State.get]
      rw [Std.TreeMap.getD_erase, if_neg hc]; exact h

/-- An account write keeps `ZeroBut0` of `a` when its update keeps it. -/
theorem zeroBut0_writeAccount {w : State} {r : EmptyRule} {b a : Address} {upd : Account → Account}
    (h : ZeroBut0 (w.get a)) (hupd : b = a → ZeroBut0 (upd (w.get b))) :
    ZeroBut0 ((w.writeAccount r b upd).get a) := by
  unfold State.writeAccount
  dsimp only
  split <;> exact zeroBut0_ite _ h hupd

theorem zeroBut0_set0 {ac : Account} {v : U256} (h : ZeroBut0 ac) :
    ZeroBut0 { ac with storage := ac.storage.set 0 v } := by
  intro k hk
  have hc : compare (0 : U256) k ≠ .eq := fun e => hk (Std.LawfulEqCmp.eq_of_compare e).symm
  have hs : (ac.storage.set 0 v).get k = ac.storage.get k := by
    by_cases hv : v = 0
    · have he : ac.storage.set 0 v =
          (Std.TreeMap.erase (ac.storage : Std.TreeMap U256 U256 compare) 0 : Storage) := by
        unfold Storage.set; exact if_pos hv
      rw [he]
      exact (Std.TreeMap.getD_erase (t := (ac.storage : Std.TreeMap U256 U256 compare))).trans
        (if_neg hc)
    · have he : ac.storage.set 0 v =
          (Std.TreeMap.insert (ac.storage : Std.TreeMap U256 U256 compare) 0 v : Storage) := by
        unfold Storage.set; exact if_neg hv
      rw [he]
      exact (Std.TreeMap.getD_insert (t := (ac.storage : Std.TreeMap U256 U256 compare))).trans
        (if_neg hc)
  exact hs.trans (h k hk)

theorem zeroBut0_setStorageValue {w : State} {b a : Address} {v : U256} (h : ZeroBut0 (w.get a)) :
    ZeroBut0 ((w.setStorageValue b 0 v).get a) := by
  unfold State.setStorageValue
  exact zeroBut0_writeAccount h fun hba => zeroBut0_set0 (hba ▸ h)

/-! ### The step -/

theorem matches_cons {o : Option U256} {v : U256} {os : List (Option U256)} {vs : List U256}
    (h : ∀ x, o = some x → x = v) (t : Matches os vs) : Matches (o :: os) (v :: vs) :=
  List.Forall₂.cons h t

theorem matches_cons_inv {o : Option U256} {os : List (Option U256)} {vs : List U256}
    (h : Matches (o :: os) vs) : ∃ v vs', vs = v :: vs' ∧ (∀ x, o = some x → x = v) ∧ Matches os vs' := by
  cases h with
  | cons h t => exact ⟨_, _, rfl, h, t⟩

theorem matches_getElem? {os : List (Option U256)} {vs : List U256} (h : Matches os vs) (i : Nat)
    {o : Option U256} (ho : os[i]? = some o) : ∃ v, vs[i]? = some v ∧ ∀ x, o = some x → x = v := by
  induction h generalizing i with
  | nil => simp only [List.getElem?_nil, reduceCtorEq] at ho
  | cons hx _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ho ⊢
      subst ho
      exact ⟨_, rfl, hx⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at ho ⊢
      exact ih i ho

theorem matches_set {os : List (Option U256)} {vs : List U256} (h : Matches os vs) (i : Nat)
    {o : Option U256} {v : U256} (hv : ∀ x, o = some x → x = v) : Matches (os.set i o) (vs.set i v) := by
  induction h generalizing i with
  | nil => exact List.Forall₂.nil
  | cons hx t ih =>
    cases i with
    | zero => exact List.Forall₂.cons hv t
    | succ i => exact List.Forall₂.cons hx (ih i)

theorem Inv.of_keeps {env : Env} {T0 : TransientStorage} {D0 : AddressSet} {s s' : Frame.State}
    (hk : Keeps s s') (h : Inv env T0 D0 s) : Inv env T0 D0 s' where
  transient := by rw [hk.1]; exact h.transient
  selfDestructs := by rw [hk.2]; exact h.selfDestructs
  storage := by rw [hk.1]; exact h.storage

theorem mem_of_eq {s s' : Frame.State} (h : s'.memory = s.memory) (k : Nat) :
    byteAt s'.memory k = byteAt s.memory k := by rw [h]

theorem readW_cons (env : Env) (i : Nat) (w : AWrite) (ws : List (Nat × AWrite)) (k : Nat) :
    readW env ((i, w) :: ws) k =
      if i ≤ k ∧ k < i + w.len then (w.bytesOf env).getD (k - i) 0 else readW env ws k := rfl

theorem mem_write {env : Env} {ws : List (Nat × AWrite)} {m : Memory}
    (hm : ∀ k, byteAt m k = readW env ws k) (i : Nat) (w : AWrite) (k : Nat) :
    byteAt (m.write i (w.bytesOf env)) k = readW env ((i, w) :: ws) k := by
  rw [Blanc.Lift.Memory.byteAt_write, readW_cons, AWrite.length_bytesOf, hm]

theorem readKnown_sound (env : Env) :
    ∀ (ws : List (Nat × AWrite)) (k : Nat) (b : UInt8), readKnown ws k = some b → readW env ws k = b := by
  intro ws
  induction ws with
  | nil => intro k b h; exact (Option.some.inj h)
  | cons p ws ih =>
    intro k b h
    obtain ⟨i, w⟩ := p
    cases w with
    | bytes bs =>
      simp only [readKnown] at h
      rw [readW_cons]
      split at h
      · rename_i hk
        exact (if_pos hk).trans (Option.some.inj h)
      · rename_i hk
        exact (if_neg hk).trans (ih k b h)
    | code o n =>
      simp only [readKnown] at h
      rw [readW_cons]
      split at h
      · cases h
      · rename_i hk
        exact (if_neg hk).trans (ih k b h)

theorem mapM_readKnown {env : Env} {ws : List (Nat × AWrite)} {f : Nat → Nat} :
    ∀ {l : List Nat} {bs : List UInt8}, l.mapM (fun t => readKnown ws (f t)) = some bs →
      bs = l.map (fun t => readW env ws (f t)) := by
  intro l
  induction l with
  | nil => intro bs h; exact (Option.some.inj h).symm
  | cons t l ih =>
    intro bs h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs', rfl⟩ := h
    rw [List.map_cons, readKnown_sound env ws _ b hb, ih hbs']

/-- What the context must agree with. -/
structure EnvOk (env : Env) (ctx : CallContext) : Prop where
  recipient : ctx.recipient = env.recipient
  value : ∀ v, env.value = some v → ctx.value = v
  code : ctx.code = env.code
  codeSize : ctx.code.size = env.codeSize

theorem bin_sound {env : Env} {T0 : TransientStorage} {D0 : AddressSet} {ctx : CallContext}
    {s s' : Frame.State} {op : PlainOp} {f : U256 → U256 → U256} {cost : Nat}
    {av : OpcodeRules → Bool}
    (hf : PlainOp.family op = .word { WordRow.binary f cost with available := av })
    (run : NextOp.Run ctx s (.plain op) s') {a a' : AState} (hr : Rel env T0 D0 a s)
    (ha : bin f a = some a') : Rel env T0 D0 a' s' := by
  unfold bin at ha
  split at ha
  · rename_i x y rest hst
    cases ha
    have hm := hr.stack
    rw [hst] at hm
    obtain ⟨xv, vs, hs, hx, hm'⟩ := matches_cons_inv hm
    obtain ⟨yv, rv, rfl, hy, hm''⟩ := matches_cons_inv hm'
    obtain ⟨hst', hmem, hk⟩ := step_binary' hf hs run
    refine ⟨?_, fun k => by rw [mem_of_eq hmem]; exact hr.memory k, hr.inv.of_keeps hk⟩
    rw [hst']
    refine matches_cons ?_ hm''
    intro z hz
    cases x with
    | none => simp only [Option.bind_none, reduceCtorEq] at hz
    | some x =>
      cases y with
      | none => simp only [Option.bind_some, Option.map_none, reduceCtorEq] at hz
      | some y =>
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hz
        rw [← hz, hx x rfl, hy y rfl]
  · cases ha

theorem push_sound {env : Env} {T0 : TransientStorage} {D0 : AddressSet} {s s' : Frame.State}
    {a : AState} {v : U256} (hr : Rel env T0 D0 a s) (hst : s'.stack = v :: s.stack)
    (hmem : s'.memory = s.memory) (hk : Keeps s s') (o : Option U256)
    (ho : ∀ x, o = some x → x = v) : Rel env T0 D0 ⟨o :: a.stack, a.writes⟩ s' :=
  ⟨by rw [hst]; exact matches_cons ho hr.stack, fun k => by rw [mem_of_eq hmem]; exact hr.memory k,
    hr.inv.of_keeps hk⟩

/-- **One instruction, sound.** -/
theorem absStep_sound {env : Env} {T0 : TransientStorage} {D0 : AddressSet} {ctx : CallContext}
    (hctx : EnvOk env ctx) {n : NextOp} {s s' : Frame.State} {a a' : AState}
    (run : NextOp.Run ctx s n s') (hr : Rel env T0 D0 a s) (ha : absStep env n a = some a') :
    Rel env T0 D0 a' s' := by
  unfold absStep at ha
  split at ha
  · -- push
    cases ha
    obtain ⟨hst, hmem, hk⟩ := step_push' run
    exact push_sound hr hst hmem hk _ fun x hx => (Option.some.inj hx).symm
  · -- dup
    rename_i i
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨v, hv, hov⟩ := matches_getElem? hr.stack i.val ho
    obtain ⟨happ, hmem, hk⟩ := step_shuffle (op := .dup i) (row := { shuffle := some (.dup i.val) })
      rfl rfl run
    simp only [Shuffle.apply, hv, Option.map_some, Option.some.injEq] at happ
    exact push_sound hr happ.symm hmem hk o hov
  · -- swap
    rename_i i
    split at ha
    swap
    · cases ha
    rename_i x xs hst
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ha
    have hm := hr.stack
    rw [hst] at hm
    obtain ⟨xv, xsv, hs, hx, hxs⟩ := matches_cons_inv hm
    obtain ⟨yv, hyv, hoy⟩ := matches_getElem? hxs i.val hy
    obtain ⟨happ, hmem, hk⟩ := step_shuffle (op := .swap i) (row := { shuffle := some (.swap i.val) })
      rfl rfl run
    have hs' : s.machine.stack = xv :: xsv := hs
    rw [Frame.State.stack, hs'] at happ
    simp only [Shuffle.apply, Jaune.List.swap, Option.bind_eq_bind, hyv, Option.bind_some,
      Option.some.injEq] at happ
    refine ⟨?_, fun k => by rw [mem_of_eq hmem]; exact hr.memory k, hr.inv.of_keeps hk⟩
    rw [← happ]
    exact matches_cons hoy (matches_set hxs i.val hx)
  · exact bin_sound (op := .add) rfl run hr ha
  · exact bin_sound (op := .sub) rfl run hr ha
  · exact bin_sound (op := .and) rfl run hr ha
  · exact bin_sound (op := .or) rfl run hr ha
  · exact bin_sound (op := .lt) rfl run hr ha
  · exact bin_sound (op := .gt) rfl run hr ha
  · exact bin_sound (op := .slt) rfl run hr ha
  · exact bin_sound (op := .shl) rfl run hr ha
  · -- not
    split at ha
    swap
    · cases ha
    rename_i x rest hst
    cases ha
    have hm := hr.stack
    rw [hst] at hm
    obtain ⟨xv, rv, hs, hx, hrest⟩ := matches_cons_inv hm
    obtain ⟨hst', hmem, hk⟩ := step_unary' (op := .not) rfl hs run
    refine ⟨?_, fun k => by rw [mem_of_eq hmem]; exact hr.memory k, hr.inv.of_keeps hk⟩
    rw [hst']
    refine matches_cons ?_ hrest
    intro z hz
    cases x with
    | none => cases hz
    | some x =>
      simp only [Option.map_some, Option.some.injEq] at hz
      rw [← hz, hx x rfl]
  · -- callvalue
    cases ha
    obtain ⟨v, hv, hst, hmem, hk⟩ := step_word0 (op := .callvalue) rfl run
    exact push_sound hr hst hmem hk _ fun x hx => by rw [hv, hctx.value x hx]
  · -- codesize
    cases ha
    obtain ⟨v, hv, hst, hmem, hk⟩ := step_word0 (op := .codesize) rfl run
    exact push_sound hr hst hmem hk _ fun x hx => by
      rw [← Option.some.inj hx, hv, hctx.codeSize]
  · -- address
    cases ha
    obtain ⟨v, hv, hst, hmem, hk⟩ := step_word0 (op := .address) rfl run
    exact push_sound hr hst hmem hk _ fun x hx => by
      rw [← Option.some.inj hx, hv, hctx.recipient]
  · -- mstore
    split at ha
    swap
    · cases ha
    rename_i i x rest hst
    cases ha
    have hm := hr.stack
    rw [hst] at hm
    obtain ⟨iv, vs, hs, hi, hm'⟩ := matches_cons_inv hm
    obtain ⟨xv, rv, rfl, hx, hrest⟩ := matches_cons_inv hm'
    obtain ⟨args, rest', pushed, hs', happ, hout, hk⟩ := step_memory (op := .mstore) rfl run
    rcases args with ⟨a1, a2⟩
    change s.stack = a1 :: a2 :: rest' at hs'
    rw [hs] at hs'
    obtain ⟨rfl, hs2⟩ := List.cons.inj hs'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hs2
    simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
    obtain ⟨hmem, rfl⟩ := happ
    rw [← hi i rfl, ← hx x rfl] at hmem
    refine ⟨by rw [hout]; exact hrest, fun k => ?_, hr.inv.of_keeps hk⟩
    rw [← hmem]
    exact mem_write hr.memory i.toNat (.bytes x.toBytes) k
  · -- mload
    split at ha
    swap
    · cases ha
    rename_i i rest hst
    cases ha
    have hm := hr.stack
    rw [hst] at hm
    obtain ⟨iv, rv, hs, hi, hrest⟩ := matches_cons_inv hm
    obtain ⟨args, rest', pushed, hs', happ, hout, hk⟩ := step_memory (op := .mload) rfl run
    change s.stack = args :: rest' at hs'
    rw [hs] at hs'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hs'
    simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
    obtain ⟨hmem, rfl⟩ := happ
    refine ⟨?_, fun k => ?_, hr.inv.of_keeps hk⟩
    · rw [hout]
      refine matches_cons ?_ hrest
      intro z hz
      obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hz
      rw [Blanc.Lift.Memory.read_fst, ← hi i rfl, mapM_readKnown hbs]
      congr 1
      apply List.map_congr_left
      intro t _
      exact (hr.memory _).symm
    · rw [← hmem]
      exact hr.memory k
  · -- codecopy
    split at ha
    swap
    · cases ha
    rename_i d o n rest hst
    cases ha
    have hm := hr.stack
    rw [hst] at hm
    obtain ⟨dv, vs, hs, hd, hm'⟩ := matches_cons_inv hm
    obtain ⟨ov, vs', rfl, ho, hm''⟩ := matches_cons_inv hm'
    obtain ⟨nv, rv, rfl, hn, hrest⟩ := matches_cons_inv hm''
    obtain ⟨args, rest', pushed, hs', happ, hout, hk⟩ := step_memory (op := .codecopy) rfl run
    rcases args with ⟨a1, a2, a3⟩
    change s.stack = a1 :: a2 :: a3 :: rest' at hs'
    rw [hs] at hs'
    obtain ⟨rfl, hs2⟩ := List.cons.inj hs'
    obtain ⟨rfl, hs3⟩ := List.cons.inj hs2
    obtain ⟨rfl, rfl⟩ := List.cons.inj hs3
    simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
    obtain ⟨hmem, rfl⟩ := happ
    rw [← hd d rfl, ← ho o rfl, ← hn n rfl, hctx.code] at hmem
    refine ⟨by rw [hout]; exact hrest, fun k => ?_, hr.inv.of_keeps hk⟩
    rw [← hmem]
    exact mem_write hr.memory d.toNat (.code o.toNat n.toNat) k
  · -- sload
    split at ha
    swap
    · cases ha
    rename_i x rest hst
    cases ha
    have hm := hr.stack
    rw [hst] at hm
    obtain ⟨xv, rv, hs, -, hrest⟩ := matches_cons_inv hm
    obtain ⟨⟨v, hst'⟩, hmem, hk⟩ := step_sload' hs run
    refine ⟨?_, fun k => by rw [mem_of_eq hmem]; exact hr.memory k, hr.inv.of_keeps hk⟩
    rw [hst']
    exact matches_cons (fun _ h => by cases h) hrest
  · -- sstore
    split at ha
    swap
    · cases ha
    rename_i k x rest hst
    split at ha
    · rename_i hk0
      cases ha
      have hm := hr.stack
      rw [hst] at hm
      obtain ⟨kv, vs, hs, hkv, hm'⟩ := matches_cons_inv hm
      obtain ⟨xv, rv, rfl, -, hrest⟩ := matches_cons_inv hm'
      obtain ⟨hst', hmem, hstate, htr, hsd⟩ := step_sstore' hs run
      refine ⟨by rw [hst']; exact hrest, fun j => by rw [mem_of_eq hmem]; exact hr.memory j, ?_⟩
      refine ⟨by rw [htr]; exact hr.inv.transient, by rw [hsd]; exact hr.inv.selfDestructs, ?_⟩
      rw [hstate, ← hkv k rfl, hk0]
      exact zeroBut0_setStorageValue hr.inv.storage
    · cases ha
  · -- log
    rename_i nn
    split at ha
    · rename_i h3
      split at ha
      · rename_i o1 o2 t1 t2 t3 rest hst
        cases ha
        have hm := hr.stack
        rw [hst] at hm
        obtain ⟨v1, vs1, hs, -, hm1⟩ := matches_cons_inv hm
        obtain ⟨v2, vs2, rfl, -, hm2⟩ := matches_cons_inv hm1
        obtain ⟨v3, vs3, rfl, -, hm3⟩ := matches_cons_inv hm2
        obtain ⟨v4, vs4, rfl, -, hm4⟩ := matches_cons_inv hm3
        obtain ⟨v5, rv, rfl, -, hrest⟩ := matches_cons_inv hm4
        obtain ⟨hst', hdata, hk⟩ := step_log' (topics := [v3, v4, v5]) (rest := rv) hs
          (by rw [h3]; rfl) run
        refine ⟨by rw [hst']; exact hrest, fun k => ?_, hr.inv.of_keeps hk⟩
        rw [← hr.memory k]
        simp only [byteAt, hdata]
      · cases ha
    · cases ha
  · cases ha

/-! ### The run -/

theorem world_eq_of_related {w w' : World} (h : World.Related {} w w') : w' = w := by
  rcases w with ⟨a, b, c⟩
  rcases w' with ⟨a', b', c'⟩
  have h1 : a = a' := h.state
  have h2 : b = b' := h.transientStorage
  have h3 : c = c' := h.storageWrites
  subst h1 h2 h3
  rfl

theorem popBurn_facts {xs : List U256} {s s' : Frame.State} (h : PopBurn xs s s') :
    s.stack = xs ++ s'.stack ∧ s'.memory = s.memory ∧ Keeps s s' :=
  ⟨h.machine.stack, h.machine.memory.symm, world_eq_of_related h.world, h.substate.selfDestructs.symm⟩

theorem burn_facts {s s' : Frame.State} (h : Burn s s') :
    s'.stack = s.stack ∧ s'.memory = s.memory ∧ Keeps s s' :=
  ⟨h.machine.stack.symm, h.machine.memory.symm, world_eq_of_related h.world,
    h.substate.selfDestructs.symm⟩

theorem rel_pop2 {env : Env} {T0 : TransientStorage} {D0 : AddressSet} {a : AState}
    {s s' : Frame.State} {d w : U256} (hr : Rel env T0 D0 a s) (h : PopBurn [d, w] s s')
    {od ow : Option U256} {rest : List (Option U256)} (hst : a.stack = od :: ow :: rest) :
    (∀ x, ow = some x → x = w) ∧ Rel env T0 D0 ⟨rest, a.writes⟩ s' := by
  obtain ⟨hs, hmem, hk⟩ := popBurn_facts h
  have hm := hr.stack
  rw [hst, hs] at hm
  obtain ⟨_, _, h1, -, hm1⟩ := matches_cons_inv hm
  obtain ⟨_, _, h2, hw, hm2⟩ := matches_cons_inv hm1
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1 h2
  obtain ⟨-, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨hw, hm2, fun k => by rw [mem_of_eq hmem]; exact hr.memory k, hr.inv.of_keeps hk⟩

theorem rel_pop1 {env : Env} {T0 : TransientStorage} {D0 : AddressSet} {a : AState}
    {s s' : Frame.State} {d : U256} (hr : Rel env T0 D0 a s) (h : PopBurn [d] s s')
    {od : Option U256} {rest : List (Option U256)} (hst : a.stack = od :: rest) :
    Rel env T0 D0 ⟨rest, a.writes⟩ s' := by
  obtain ⟨hs, hmem, hk⟩ := popBurn_facts h
  have hm := hr.stack
  rw [hst, hs] at hm
  obtain ⟨_, _, h1, -, hm1⟩ := matches_cons_inv hm
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  exact ⟨hm1, fun k => by rw [mem_of_eq hmem]; exact hr.memory k, hr.inv.of_keeps hk⟩

theorem outs_append_left {env : Env} {T0 : TransientStorage} {D0 : AddressSet} {e : Frame.Exit}
    {x y : List AOut} (h : ∃ o ∈ x, OutMatch env T0 D0 o e) : ∃ o ∈ x ++ y, OutMatch env T0 D0 o e :=
  let ⟨o, ho, hm⟩ := h; ⟨o, List.mem_append_left _ ho, hm⟩

theorem outs_append_right {env : Env} {T0 : TransientStorage} {D0 : AddressSet} {e : Frame.Exit}
    {x y : List AOut} (h : ∃ o ∈ y, OutMatch env T0 D0 o e) : ∃ o ∈ x ++ y, OutMatch env T0 D0 o e :=
  let ⟨o, ho, hm⟩ := h; ⟨o, List.mem_append_right _ ho, hm⟩

/-- **The abstract run is sound**: every run of the tree that halts ends in one of the outcomes
`absRun` returns. -/
theorem absRun_sound {env : Env} {T0 : TransientStorage} {D0 : AddressSet} {ctx : CallContext}
    (hctx : EnvOk env ctx) {P : CallContext → Frame.State → NextOp → Frame.State → Prop}
    (hP : ∀ {c s n s'}, P c s n s' → NextOp.Run c s n s') {fs : List SFunc} {s : Frame.State}
    {f : SFunc} {o : Outcome} (run : SFunc.RunP P fs ctx s f o) :
    ∀ e, o = .halted e → ∀ fuel a outs, Rel env T0 D0 a s → absRun env fs fuel f a = some outs →
      ∃ x ∈ outs, OutMatch env T0 D0 x e := by
  induction run with
  | zero d pop _ ih =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
        unfold absRun at ha
        split at ha
        · rename_i od w rest hst
          obtain ⟨hw, hr'⟩ := rel_pop2 hr pop hst
          rw [if_pos (hw w rfl)] at ha
          exact ih e he fuel _ outs hr' ha
        · rename_i od rest hst
          obtain ⟨-, hr'⟩ := rel_pop2 hr pop hst
          obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
          obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp ha
          exact outs_append_left (ih e he fuel _ x hr' hx)
        · cases ha
  | succ d w hnz pop _ ih =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
        unfold absRun at ha
        split at ha
        · rename_i od w' rest hst
          obtain ⟨hw, hr'⟩ := rel_pop2 hr pop hst
          rw [if_neg (by rw [hw w' rfl]; exact hnz)] at ha
          exact ih e he fuel _ outs hr' ha
        · rename_i od rest hst
          obtain ⟨-, hr'⟩ := rel_pop2 hr pop hst
          obtain ⟨x, -, ha⟩ := Option.bind_eq_some_iff.mp ha
          obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ha
          exact outs_append_right (ih e he fuel _ y hr' hy)
        · cases ha
  | toZero d pop _ ih =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
      unfold absRun at ha
      split at ha
      · rename_i od w rest hst
        obtain ⟨hw, hr'⟩ := rel_pop2 hr pop hst
        rw [if_pos (hw w rfl)] at ha
        exact ih e he _ _ outs hr' ha
      · rename_i od rest hst
        obtain ⟨-, hr'⟩ := rel_pop2 hr pop hst
        obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.mp ha
        exact outs_append_left (ih e he _ _ x hr' hx)
      · cases ha
  | toSucc d w hnz lookup pop _ ih =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
      unfold absRun at ha
      split at ha
      · rename_i od w' rest hst
        obtain ⟨hw, hr'⟩ := rel_pop2 hr pop hst
        rw [if_neg (by rw [hw w' rfl]; exact hnz), lookup, Option.bind_some] at ha
        exact ih e he _ _ outs hr' ha
      · rename_i od rest hst
        obtain ⟨-, hr'⟩ := rel_pop2 hr pop hst
        obtain ⟨x, -, ha⟩ := Option.bind_eq_some_iff.mp ha
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ha
        rw [lookup, Option.bind_some] at hy
        exact outs_append_right (ih e he _ _ y hr' hy)
      · cases ha
  | @last s l e' h =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
        cases he
        cases l
        case return_ =>
          unfold absRun at ha
          split at ha
          · rename_i oo on rest hst
            cases ha
            have hm := hr.stack
            rw [hst] at hm
            obtain ⟨ov, vs, hs, hov, hm1⟩ := matches_cons_inv hm
            obtain ⟨nv, rv, rfl, hnv, -⟩ := matches_cons_inv hm1
            refine ⟨_, List.mem_singleton_self _, ?_⟩
            intro out s' hfin
            obtain ⟨hout, hk⟩ := halt_return hs h out s' hfin
            refine ⟨?_, hr.inv.of_keeps hk⟩
            rw [hout, Blanc.Lift.Memory.read_fst, ← hov oo rfl, ← hnv on rfl]
            apply List.map_congr_left
            intro t _
            exact hr.memory _
          · cases ha
        case revert =>
          unfold absRun at ha
          cases ha
          exact ⟨_, List.mem_singleton_self _, halt_revert h⟩
        all_goals (simp only [absRun] at ha; cases ha)
  | next h _ ih =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
        unfold absRun at ha
        obtain ⟨a', ha', ha⟩ := Option.bind_eq_some_iff.mp ha
        exact ih e he fuel a' outs (absStep_sound hctx (hP h) hr ha') ha
  | dest burn _ ih =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
        unfold absRun at ha
        obtain ⟨hst, hmem, hk⟩ := burn_facts burn
        exact ih e he fuel a outs ⟨by rw [hst]; exact hr.stack,
          fun k => by rw [mem_of_eq hmem]; exact hr.memory k, hr.inv.of_keeps hk⟩ ha
  | jump d lookup pop _ ih =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
      unfold absRun at ha
      split at ha
      · rename_i od rest hst
        have hr' := rel_pop1 hr pop hst
        rw [lookup, Option.bind_some] at ha
        exact ih e he _ _ outs hr' ha
      · cases ha
  | ret d pop =>
    intro e he
    cases he
  | callHalt d lookup pop _ ih =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
        unfold absRun at ha
        cases ha
  | callRet d lookup pop _ _ ih1 ih2 =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
        unfold absRun at ha
        cases ha
  | pcAt h hpc _ ih =>
    intro e he fuel a outs hr ha
    cases fuel with
    | zero => simp only [absRun] at ha; cases ha
    | succ fuel =>
        unfold absRun at ha
        cases ha

end Blanc.Lift.Abs
