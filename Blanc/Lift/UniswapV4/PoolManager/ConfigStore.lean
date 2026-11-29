import Blanc.Lift.UniswapV4.PoolManager.DispatchEntry
import Blanc.Lift.Store
import Jaune.Instructions.LogFacts

/-! A checked configuration tree may store only the constant word just pushed as its key. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- Only the designated persistent slot can change. All transient storage is preserved. -/
structure ConfigWords (slot : U256) (w w' : World) : Prop where
  persistent : ∀ a k, k ≠ slot → (w'.state.get a).storage.get k = (w.state.get a).storage.get k
  transient : w'.transientStorage = w.transientStorage

theorem ConfigWords.refl (slot : U256) (w : World) : ConfigWords slot w w := ⟨fun _ _ _ => rfl, rfl⟩

theorem ConfigWords.of_eq {slot : U256} {w w' : World} (h : w' = w) : ConfigWords slot w w' := by
  cases h
  exact .refl _ _

theorem ConfigWords.trans {slot : U256} {w w' w'' : World} (h : ConfigWords slot w w')
    (h' : ConfigWords slot w' w'') : ConfigWords slot w w'' :=
  ⟨fun a k hk => (h'.persistent a k hk).trans (h.persistent a k hk), h'.transient.trans h.transient⟩

private def configNext (recent : Bool) : NextOp → Bool
  | .plain .sstore => recent
  | .plain (.log _) => true
  | op => nextOpPreservesWorld op

private def configPushed (slot : U256) : NextOp → Bool
  | .push bytes _ => bytes.toU256 == slot
  | _ => false

/-- The stack fact checked at every store is lost across all instructions except a fresh push.
Branches, calls and entry markers reset it, too. -/
def configTree (targets : Nat → Bool) (slot : U256) (recent : Bool) : SFunc → Bool
  | .next op f => configNext recent op && configTree targets slot (configPushed slot op) f
  | .branch f g => configTree targets slot false f && configTree targets slot false g
  | .branchTo f i | .callNext i f => configTree targets slot false f && targets i
  | .jump i => targets i
  | .dest f | .pcAt _ f => configTree targets slot false f
  | .last .stop | .last .revert | .ret => true
  | _ => false

private theorem config_store_stack {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .sstore) s') :
    ∃ key val rest, s.stack = key :: val :: rest := by
  obtain ⟨_, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h
  split at h
  · cases h
  · rename_i m touch hrow
    obtain ⟨key, val, rest, _, hst, _⟩ := SstoreRow.step_ok hrow
    exact ⟨key, val, rest, hst⟩

private theorem config_store_words {slot : U256} {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .sstore) s') (hkey : s.stack.headD 0 = slot) :
    ConfigWords slot s.world s'.world := by
  obtain ⟨key, val, rest, hst⟩ := config_store_stack run
  have eq : key = slot := by simpa only [hst, List.headD_cons] using hkey
  obtain ⟨_, _, transient, _, otherKey, otherAccount, _⟩ := step_sstore_world hst run
  refine ⟨fun a k hk => ?_, transient⟩
  by_cases owner : a = ctx.recipient
  · subst a
    exact otherKey k (fun he => hk (he.trans eq))
  · rw [otherAccount a owner]

private theorem config_log_world {ctx : CallContext} {s s' : Frame.State} {i : Fin 5}
    (run : NextOp.Run ctx s (.plain (.log i)) s') : s'.world = s.world := by
  obtain ⟨pc, executed⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  have kept := PlainOp.log_run_keeps (op := .log i) (by rfl) ⟨pc, ctx, s⟩
  rw [executed] at kept
  exact kept.1

private theorem config_next_words {slot : U256} {recent : Bool} {ctx : CallContext}
    {s s' : Frame.State} {op : NextOp} (run : NextOp.Run ctx s op s')
    (safe : configNext recent op = true) (hkey : recent = true → s.stack.headD 0 = slot) :
    ConfigWords slot s.world s'.world := by
  unfold configNext at safe
  split at safe
  · exact config_store_words run (hkey safe)
  · exact .of_eq (config_log_world run)
  · exact .of_eq (NextOp.Run.world_eq_of_preservesWorld safe run)

private theorem config_next_key {slot : U256} {ctx : CallContext} {s s' : Frame.State} {op : NextOp}
    (run : NextOp.Run ctx s op s') (pushed : configPushed slot op = true) :
    s'.stack.headD 0 = slot := by
  cases op with
  | push bytes h =>
    have eq : bytes.toU256 = slot := beq_iff_eq.mp pushed
    rw [(step_push run).1, List.headD_cons, eq]
  | plain | message | dupn | swapn | exchange => cases pushed

private def ConfigOutcome (slot : U256) (w : World) : Outcome → Prop
  | .returned s | .halted (.finished _ s) => ConfigWords slot w s.world
  | .halted _ => True

private theorem ConfigOutcome.prepend {slot : U256} {w w' : World} {o : Outcome}
    (words : ConfigWords slot w w') (outcome : ConfigOutcome slot w' o) : ConfigOutcome slot w o := by
  cases o with
  | returned _ => exact words.trans outcome
  | halted e => cases e with
    | finished => exact words.trans outcome
    | reverted | halted => trivial

/-- A successful checked configuration execution has only its permitted persistent write effect. -/
private theorem config_run_words {slot : U256} {targets : Nat → Bool} {T : Frame.Run.Node} {ctx : CallContext}
    {s : Frame.State} {f : SFunc} {o : Outcome} {recent : Bool}
    (closure : ∀ k g, targets k = true → cert.prog[k]? = some g → configTree targets slot false g = true)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s f o)
    (check : configTree targets slot recent f = true) (key : recent = true → s.stack.headD 0 = slot) :
    ConfigOutcome slot s.world o := by
  induction hs generalizing recent with
  | zero _ pop _ ih =>
    exact (ih (Bool.and_eq_true_iff.mp check).1 (fun h => by cases h)).prepend (.of_eq pop.world_eq)
  | succ _ _ _ pop _ ih =>
    exact (ih (Bool.and_eq_true_iff.mp check).2 (fun h => by cases h)).prepend (.of_eq pop.world_eq)
  | toZero _ pop _ ih =>
    exact (ih (Bool.and_eq_true_iff.mp check).1 (fun h => by cases h)).prepend (.of_eq pop.world_eq)
  | toSucc _ _ _ found pop _ ih =>
    exact (ih (closure _ _ (Bool.and_eq_true_iff.mp check).2 found) (fun h => by cases h)).prepend
      (.of_eq pop.world_eq)
  | @last st op exit h =>
    cases op with
    | stop =>
      simp only [HaltOp.step, Except.ok.injEq] at h
      subst exit
      exact .refl _ _
    | revert =>
      cases exit with
      | finished _ _ => exact (HaltOp.run_revert_ne_finished h).elim
      | reverted | halted => trivial
    | _ => cases check
  | next run _ ih =>
    obtain ⟨safe, later⟩ := Bool.and_eq_true_iff.mp check
    exact (ih later (config_next_key run.run)).prepend (config_next_words run.run safe key)
  | dest burn _ ih =>
    exact (ih check (fun h => by cases h)).prepend (.of_eq burn.world_eq)
  | jump _ found pop _ ih =>
    exact (ih (closure _ _ check found) (fun h => by cases h)).prepend (.of_eq pop.world_eq)
  | ret _ pop => exact .of_eq pop.world_eq
  | callHalt _ found pop _ ih =>
    exact (ih (closure _ _ (Bool.and_eq_true_iff.mp check).2 found) (fun h => by cases h)).prepend
      (.of_eq pop.world_eq)
  | callRet _ found pop _ _ ihCall ihRest =>
    obtain ⟨rest, callee⟩ := Bool.and_eq_true_iff.mp check
    have hw := (ihCall (closure _ _ callee found) (fun h => by cases h)).prepend (.of_eq pop.world_eq)
    exact (ihRest rest (fun h => by cases h)).prepend hw
  | pcAt run _ _ ih =>
    exact (ih check (fun h => by cases h)).prepend
      (.of_eq (NextOp.Run.world_eq_of_preservesWorld rfl run.run))

theorem config_run_finished_words {slot : U256} {targets : Nat → Bool} {T : Frame.Run.Node} {ctx : CallContext}
    {s st : Frame.State} {f : SFunc} {out : Bytes}
    (closure : ∀ k g, targets k = true → cert.prog[k]? = some g → configTree targets slot false g = true)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s f (.halted (.finished out st)))
    (check : configTree targets slot false f = true) : ConfigWords slot s.world st.world :=
  config_run_words closure hs check (fun h => by cases h)

end Blanc.Lift.UniswapV4.PoolManager
