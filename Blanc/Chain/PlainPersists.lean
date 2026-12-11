import Blanc.Chain.RootCallerCode
import Blanc.Chain.CodePersists
import Blanc.Chain.TriedCallSites

/-!
# A plain account stays plain, and a call to it returns at once

Contract-neutral (goal `blanc-uniswap-line-v1`). An account that has no code and a nonzero nonce
(a *plain* account, one that has sent a transaction) keeps both, under the forks without state
gas whose `SELFDESTRUCT` schedules only an account created in the same transaction (Cancun
through BPO2):

* inside a frame run, at every spine node and in what every frame tried, kept or not
  (`spine_nonce_code`; built on `frame_nonce_keeps_code`, `CodeHistoryConstructor`): a creation
  at it collides (its nonce), no step writes code, and its nonce never falls;
* a call spawned to it from code running as another account (`callSpawn_post`) moves its value
  without fault (the caller's balance is checked first), and runs its empty code, so it stops at
  once with all its gas and the world it entered (`codeless_spawn_returns`);
* so every such call among what a frame tried returns that way (`tried_codeless_returns`).

The history and block-in-progress halves follow `CodePersists`.
-/

namespace Blanc.Chain

open Jaune CallView

/-! ## 1. What a spawned call keeps of the spawning world -/

/-- What a spawned call keeps of the world `W` its spawning step started in: its checkpoint is
`W`, its value moves without fault, and it runs as the spawning frame's own account or as its
target `x`, whose empty code (in `W`) is what it runs, at code address `x`. -/
def CallSpawnPost (ctx : CallContext) (W : World) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.kind = .call →
      f.checkpoint.world = W ∧ (∃ w, f.message.transfer f.checkpoint.world = .ok w) ∧
      (f.message.target = some ctx.recipient ∨ ∃ x, f.message.target = some x ∧
        ((W.state.get x).code.size = 0 →
          f.message.codeAddress = some x ∧ f.message.context.code.size = 0))

private theorem csp_ofExcept {ctx : CallContext} {W : World}
    {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk (fun _ => True) (CallSpawnPost ctx W) x) :
    CallSpawnPost ctx W (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error => trivial
  | ok => exact hx

private theorem csp_lv {ε α : Type} {s : Frame.State} {W : World} (h : s.world = W)
    (core : Machine → Except (ε × Machine) (α × Machine)) :
    Walk (fun _ => True) (fun p : α × Frame.State => p.2.world = W) (s.liftMachineValue core) := by
  unfold Frame.State.liftMachineValue
  split
  · trivial
  · exact h

private theorem csp_l {ε : Type} {s : Frame.State} {W : World} (h : s.world = W)
    (core : Machine → Except (ε × Machine) Machine) :
    Walk (fun _ => True) (fun t : Frame.State => t.world = W) (s.liftMachine core) := by
  unfold Frame.State.liftMachine
  split
  · trivial
  · exact h

private theorem csp_pop {s : Frame.State} {W : World} (h : s.world = W) :
    Walk (fun _ => True) (fun p : U256 × Frame.State => p.2.world = W) s.pop :=
  csp_lv h _

private theorem csp_popToNat {s : Frame.State} {W : World} (h : s.world = W) :
    Walk (fun _ => True) (fun p : Nat × Frame.State => p.2.world = W) s.popToNat :=
  csp_lv h _

private theorem csp_popToAddress {s : Frame.State} {W : World} (h : s.world = W) :
    Walk (fun _ => True) (fun p : Address × Frame.State => p.2.world = W) s.popToAddress :=
  csp_lv h _

private theorem csp_chargeGas {s : Frame.State} {W : World} (cost : Nat) (h : s.world = W) :
    Walk (fun _ => True) (fun t : Frame.State => t.world = W) (s.chargeGas cost) :=
  csp_l h _

/-- Delegation lookup keeps the world, and reads an account with no code as itself. -/
private theorem csp_accessDelegation (rules : ForkRules) (s : Frame.State) (adr : Address) :
    (rules.accessDelegation s adr).2.2.2.2.world = s.world ∧
      ((s.world.state.get adr).code.size = 0 →
        (rules.accessDelegation s adr).2.1 = adr ∧ (rules.accessDelegation s adr).2.2.1.size = 0) := by
  have hnone : ∀ c : ByteArray, c.size = 0 → getDelegatedCodeAddress c = none := by
    intro c hc
    have hnv : ¬ isValidDelegation c := by
      intro hv
      have := hv.1
      rw [hc] at this
      cases this
    unfold getDelegatedCodeAddress
    simp only [hnv, ↓reduceIte]
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split
    · rename_i hd
      refine ⟨rfl, fun hc => ?_⟩
      rw [hnone _ hc] at hd
      cases hd
    · exact ⟨rfl, fun hc => ⟨rfl, hc⟩⟩
  · exact ⟨rfl, fun hc => ⟨rfl, hc⟩⟩

/-- `prepareCall.step` keeps what `CallSpawnPost` asks, given the state's world, the balance check
the caller made, and the target's code. -/
private theorem csp_prepareCall (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfer static : Bool) (i n j k : Nat)
    (code : ByteArray) (d : Bool) {W : World} (hw : s.world = W)
    (hbal : transfer = true → value ≠ 0 → ¬ (s.account caller).balance < value)
    (htarget : target = ctx.recipient ∨
      ((W.state.get target).code.size = 0 → codeAddress = target ∧ code.size = 0)) :
    CallSpawnPost ctx W
      (prepareCall.step ctx s gas value caller target codeAddress transfer static i n j k code d) := by
  unfold prepareCall.step
  split
  · exact csp_ofExcept (walkAny' fun _ => trivial)
  · intro _
    refine ⟨hw, ?_, ?_⟩
    · show ∃ w, Message.transfer _ (s.withReturnData []).world = .ok w
      unfold Message.transfer
      split
      · rename_i hv
        have hb : ¬ (W.state.get caller).balance < value := by
          rw [← hw]
          exact hbal hv.1 hv.2
        obtain ⟨st, hst⟩ : ∃ st, W.state.subtractBalance caller value = some st := by
          unfold State.subtractBalance State.balance
          simp only [hb, ↓reduceIte]
          exact ⟨_, rfl⟩
        simp only [callMessage, show (s.withReturnData []).world = W from hw,
          World.subtractBalance, hst]
        exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · rcases htarget with h | h
      · exact .inl (congrArg some h)
      · exact .inr ⟨target, rfl, fun hc => ⟨congrArg some (h hc).1, (h hc).2⟩⟩

private theorem csp_target (rules : ForkRules) (t : Frame.State) (adr : Address) {W : World}
    (hw : t.world = W) :
    (W.state.get adr).code.size = 0 →
      (rules.accessDelegation t adr).2.1 = adr ∧ (rules.accessDelegation t adr).2.2.1.size = 0 :=
  fun hc => (csp_accessDelegation rules t adr).2 (by rw [hw]; exact hc)

private theorem csp_prepareCreate (ctx : CallContext) (s : Frame.State) (v : U256) (b : Address)
    (i n : Nat) (W : World) : CallSpawnPost ctx W (prepareCreate.step ctx s v b i n) := by
  unfold prepareCreate.step
  apply csp_ofExcept
  repeat' first
    | (with_reducible apply walkAny'; intro _)
    | exact (trivial : True)
    | (intro hk; cases hk)
    | dsimp only
    | split

local macro "csp_world" : tactic => `(tactic| first
  | assumption
  | (apply Eq.trans (csp_accessDelegation _ _ _).1; assumption))

local macro "csp_walk" : tactic => `(tactic| repeat' first
  | (refine Walk.bind (csp_pop (by csp_world)) ?_; intro ⟨_, _⟩ _; try dsimp only at *)
  | (refine Walk.bind (csp_popToNat (by csp_world)) ?_; intro ⟨_, _⟩ _; try dsimp only at *)
  | (refine Walk.bind (csp_popToAddress (by csp_world)) ?_; intro ⟨_, _⟩ _; try dsimp only at *)
  | (refine Walk.bind (csp_chargeGas _ (by csp_world)) ?_; intro _ _; try dsimp only at *)
  | (refine Walk.bind (Walk.assert (H := fun _ => True) trivial) ?_; intro _ _)
  | (apply csp_prepareCall <;> first
      | csp_world
      | exact fun h1 h2 => by first | assumption | exact absurd rfl h2 | nomatch h1
      | exact .inl rfl
      | exact .inr (csp_target _ _ _ (by csp_world)))
  | apply csp_prepareCreate
  | (with_reducible apply csp_ofExcept)
  | exact (trivial : True)
  | split
  | (with_reducible apply walkAny'; intro _))

/-- **A spawned call keeps what `CallSpawnPost` asks** of the world its step started in, under
the forks without state gas. -/
theorem MessageOp.step_callSpawnPost (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp)
    (hn : ctx.block.rules.stateGas = none) :
    CallSpawnPost ctx s.world (MessageOp.step ctx s op) := by
  have hw : s.world = s.world := rfl
  cases op <;> simp only [MessageOp.step, hn]
  all_goals csp_walk

/-- `MessageOp.step_callSpawnPost` at a frame step that spawns. -/
theorem step_callSpawnPost {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (legacy : r.context.block.rules.stateGas = none) (hs : step r = .ok (.spawn f p pc)) :
    CallSpawnPost r.context r.state.world (.spawn f p) := by
  obtain ⟨op, hop⟩ := step_spawn_message hs
  have h := MessageOp.step_callSpawnPost r.context r.state op legacy
  rw [hop] at h
  exact h

/-! ## 2. A call to an account with no code returns at once -/

/-- **A call spawned to an account with no code returns at once**: from code running as another
account, to target `a`, which has no code where the spawning step starts and is not a precompile,
the call enters a running frame, and however that frame runs, it succeeds with no output, all the
gas it was given, and the world it was entered on. -/
theorem codeless_spawn_returns {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat} {a : Address}
    (legacy : r.context.block.rules.stateGas = none) (hs : step r = .ok (.spawn f p pc))
    (hk : f.message.kind = .call) (htarget : f.message.target = some a)
    (hne : r.context.recipient ≠ a) (hcode : (r.state.world.state.get a).code.size = 0)
    (hpre : ¬ r.context.block.rules.isPrecompile a) :
    ∃ cr, enter f = .run cr ∧ ∀ raw (_ : Frame.Run cr (.exit raw)), ∃ meters sub tr,
      raw >>= settle f = .ok (.success [] f.message.gas meters cr.state.world sub tr) := by
  obtain ⟨hcp, ⟨w, htr⟩, htg⟩ := step_callSpawnPost legacy hs hk
  obtain ⟨hca, hcc⟩ : f.message.codeAddress = some a ∧ f.message.context.code.size = 0 := by
    rcases htg with h | ⟨x, hx, h⟩
    · rw [htarget] at h
      exact absurd (Option.some.inj h).symm hne
    · rw [htarget] at hx
      cases hx
      exact h hcode
  have hblock : f.message.context.block = r.context.block := by
    obtain ⟨op, hop⟩ := step_spawn_message hs
    exact (MessageOp.step_spawn_context hop).1
  have hentered : f.enteredWorld = f.checkpoint.world := by
    unfold Frame.enteredWorld
    rw [hk]
  have henter : enter f = .run (Frame.entered f f.startState w) := by
    simp only [enter, enterWith, hentered, htr, hca, hblock, hpre, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, henter, fun raw t => ?_⟩
  have hstep : step (Frame.entered f f.startState w) =
      .ok (.exit (.finished [] (Frame.entered f f.startState w).state)) := by
    unfold step
    have hop : (Frame.entered f f.startState w).getOp = some (.halt .stop) := by
      show f.message.context.code.getOp 0 = _
      simp only [ByteArray.getOp, hcc, Nat.lt_irrefl, ↓reduceDIte]
    rw [hop]
    rfl
  have hraw : raw = .ok (.finished [] (Frame.entered f f.startState w).state) := by
    cases t with
    | halt h =>
      rw [hstep] at h
      cases raw with
      | error => cases h
      | ok e => cases h; rfl
    | next h _ => rw [hstep] at h; cases h
    | callDone h _ _ _ => rw [hstep] at h; cases h
    | callRan h _ _ _ _ => rw [hstep] at h; cases h
    | callDoneEnd h _ _ => rw [hstep] at h; cases h
    | callRanEnd h _ _ _ => rw [hstep] at h; cases h
  subst hraw
  simp only [bind, Except.bind, settle, hk]
  exact ⟨_, _, _, rfl⟩

/-! ## 3. Every call to it among what a frame tried returns at once -/

open private step_preserves_code resume_code code_after_run code_after_done spawn_from_nonce
  from Blanc.Chain.CodeHistoryConstructor

/-- **A call returns at once**: it succeeded, with no output, all the gas it was given and the
world it started in. -/
def ReturnsAtOnce (made : Call) : Prop :=
  ∃ meters sub tr, made.result = .ok (.success [] made.message.gas meters made.start sub tr)

/-- The call item a spawning step records returns at once, if it goes to `a`, which has no code
and is not a precompile, from code running as another account. -/
private theorem spawned_returns {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {a : Address} {code : ByteArray}
    (legacy : r.context.block.rules.stateGas = none) (hpre : ¬ r.context.block.rules.isPrecompile a)
    (hc : r.state.world.state.getCode a = code) (hsize : code.size = 0)
    (hs : step r = .ok (.spawn f p pc)) (hne : r.context.recipient ≠ a)
    (hk : f.message.kind = .call) (htarget : f.message.target = some a) :
    ∃ cr, enter f = .run cr ∧ ∀ raw (_ : Frame.Run cr (.exit raw)), ∃ meters sub tr,
      raw >>= settle f = .ok (.success [] f.message.gas meters cr.state.world sub tr) :=
  codeless_spawn_returns legacy hs hk htarget hne
    (by change (r.state.world.state.getCode a).size = 0; rw [hc]; exact hsize) hpre

/-- **Every call to a plain account among what a frame tried returns at once**: a frame entered
where `a` has no code and a nonzero nonce, under a fork without state gas in which `a` is not a
precompile. Each call listed anywhere in what the frame tried (kept or not, nested calls
included) that goes to `a`, from code running as another account, returns at once. -/
theorem tried_codeless_returns {a : Address} {code : ByteArray} {r : Frame.Running}
    {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (legacy : r.context.block.rules.stateGas = none) (hpre : ¬ r.context.block.rules.isPrecompile a)
    (hn : (r.state.world.state.get a).nonce ≠ 0) (hc : r.state.world.state.getCode a = code)
    (hsize : code.size = 0) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (tried t) →
      (∃ ctx, made.caller = some ctx ∧ ctx.recipient ≠ a) → made.message.kind = .call →
      made.message.target = some a → ReturnsAtOnce made := by
  cases t with
  | halt hs =>
    intro made inside after hm
    rw [tried, everywhere, everywhere] at hm
    rcases List.mem_singleton.mp hm with h
    cases h
  | next hs rest =>
    have hrest := tried_codeless_returns rest legacy hpre ((step_protects _ _ hs a).1 hn)
      ((step_preserves_code (a := a) hs : _ = _).trans hc) hsize
    intro made inside after hm
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · exact hrest made inside after hm
  | @callDone _ f p pc res s _ hs he hres rest =>
    have hresult := code_after_done legacy hn hc hs he
    obtain ⟨res', hr, hw⟩ := resumeCaller_ok_world hres
    rw [hr] at hresult
    have hcc := resume_code (f := _) ((step_preserves_code (a := a) hs : _ = _).trans hc) hresult
    have hprotected := (resumed_protects hs (.inl he) hres a).1 hn
    have hrest := tried_codeless_returns rest legacy hpre hprotected (hw ▸ hcc) hsize
    intro made inside after hm
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    rw [everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
      rintro ⟨ctx, hctx, hne⟩ hk htarget
      cases hctx
      obtain ⟨cr, hrun, -⟩ := spawned_returns legacy hpre hc hsize hs hne hk htarget
      rw [hrun] at he
      cases he
    · rw [everywhere, List.nil_append] at hm
      exact hrest made inside after hm
  | @callRan _ f p pc cr raw s _ hs he child hres rest =>
    have hlegacy : cr.context.block.rules.stateGas = none :=
      (step_spawn_enter_context hs he).1 ▸ legacy
    have hcpre : ¬ cr.context.block.rules.isPrecompile a :=
      (step_spawn_enter_context hs he).1 ▸ hpre
    obtain ⟨hprot, hdep⟩ := spawn_from_nonce legacy hn hs
    have hck : f.checkpoint.world.state.getCode a = r.state.world.state.getCode a :=
      step_preserves_code (a := a) hs
    have hccode : cr.state.world.state.getCode a = code :=
      ((enter_keeps a f hprot hdep).1 cr he).code.trans (hck.trans hc)
    have hcp := step_protects r (.spawn f p pc) hs
    have hcn : (cr.state.world.state.get a).nonce ≠ 0 :=
      ((enter_protects f hcp.2).1 cr he).1 a |>.1 ((hcp.1 a).1 hn)
    have hchild := tried_codeless_returns child hlegacy hcpre hcn hccode hsize
    have hresult := code_after_run legacy hn hc hs he
      (fun e he' hnc hcc => frame_nonce_keeps_code child hlegacy hnc hcc e he')
    obtain ⟨res, hr, hw⟩ := resumeCaller_ok_world hres
    rw [hr] at hresult
    have hnext : s.world.state.getCode a = code :=
      hw ▸ resume_code (f := f) ((step_preserves_code (a := a) hs : _ = _).trans hc) hresult
    have hprotected := (resumed_protects hs (.inr ⟨cr, raw, ⟨child⟩, he, rfl⟩) hres a).1 hn
    have hrest := tried_codeless_returns rest legacy hpre hprotected hnext hsize
    intro made inside after hm
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    rw [everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
      rintro ⟨ctx, hctx, hne⟩ hk htarget
      cases hctx
      obtain ⟨cr', hrun, hret⟩ := spawned_returns legacy hpre hc hsize hs hne hk htarget
      rw [hrun] at he
      cases he
      exact hret raw child
    · rcases List.mem_append.mp hm with hm | hm
      · exact hchild made inside after hm
      · exact hrest made inside after hm
  | @callDoneEnd _ f p pc res out' hs he hres =>
    intro made inside after hm
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    rw [everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
      rintro ⟨ctx, hctx, hne⟩ hk htarget
      cases hctx
      obtain ⟨cr, hrun, -⟩ := spawned_returns legacy hpre hc hsize hs hne hk htarget
      rw [hrun] at he
      cases he
    · rw [everywhere, List.nil_append] at hm
      cases hm
  | @callRanEnd _ f p pc cr raw out' hs he child hres =>
    have hlegacy : cr.context.block.rules.stateGas = none :=
      (step_spawn_enter_context hs he).1 ▸ legacy
    have hcpre : ¬ cr.context.block.rules.isPrecompile a :=
      (step_spawn_enter_context hs he).1 ▸ hpre
    obtain ⟨hprot, hdep⟩ := spawn_from_nonce legacy hn hs
    have hck : f.checkpoint.world.state.getCode a = r.state.world.state.getCode a :=
      step_preserves_code (a := a) hs
    have hccode : cr.state.world.state.getCode a = code :=
      ((enter_keeps a f hprot hdep).1 cr he).code.trans (hck.trans hc)
    have hcp := step_protects r (.spawn f p pc) hs
    have hcn : (cr.state.world.state.get a).nonce ≠ 0 :=
      ((enter_protects f hcp.2).1 cr he).1 a |>.1 ((hcp.1 a).1 hn)
    have hchild := tried_codeless_returns child hlegacy hcpre hcn hccode hsize
    intro made inside after hm
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    rw [everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
      rintro ⟨ctx, hctx, hne⟩ hk htarget
      cases hctx
      obtain ⟨cr', hrun, hret⟩ := spawned_returns legacy hpre hc hsize hs hne hk htarget
      rw [hrun] at he
      cases he
      exact hret raw child
    · rw [everywhere, List.append_nil] at hm
      exact hchild made inside after hm
termination_by sizeOf t

end Blanc.Chain
