import Blanc.Chain.PlainPersists
import Blanc.Chain.TransientKept
import Blanc.Chain.PlainHistory
import Blanc.Chain.WordsHistoryMessage

/-!
# A plain account that sends nothing keeps its nonce exactly

Contract-neutral (goal `blanc-uniswap-line-v1`, section 8, flag F5). `PlainHistory` shows that an
account with a nonzero nonce keeps a nonzero nonce and its code; this file shows that an account
with **no code** and a nonzero nonce (a plain account) keeps its nonce **exactly**, and its storage,
through any frame run that is not its own, under the forks without state gas:

* a call spawned with kind `call` is sent to the account it names (`step_spawn_target`): its
  target is its recipient. (`CALLCODE` and `DELEGATECALL` name the caller's own account.)
* so a call whose recipient is the plain account, spawned from code running as another account,
  runs its empty code and returns at once with the world it entered (`codeless_spawn_returns`);
* so a frame run whose account is not the plain account keeps the plain account's nonce, code,
  storage and transient storage, at every cut and at a finished exit (`run_endKept_plain`). It is
  `run_endKept` with its premise on frames (no kept call runs code as the account) discharged by
  the account having no code.
-/

namespace Blanc.Chain

open Jaune CallView

/-! ## 1. A call is sent to the account it names -/

/-- What a message operation's spawn says of its call kind: a call child's target is its
recipient. -/
def TargetPost : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.kind = .call → f.message.target = some f.message.context.recipient

theorem targetPost_ofExcept {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk (fun _ => True) TargetPost x) : TargetPost (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error => trivial
  | ok => exact hx

theorem prepareCall_target (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) (code : ByteArray) (disablePrecompiles : Bool) :
    TargetPost (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · apply targetPost_ofExcept
    exact walkAny' fun _ => trivial
  · intro _
    rfl

theorem prepareCreate_target (ctx : CallContext) (s : Frame.State) (endowment : U256)
    (address : Address) (offset size : Nat) :
    TargetPost (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply targetPost_ofExcept
  refine walkAny' fun _ => ?_
  refine walkAny' fun _ => ?_
  dsimp only
  split
  · exact walkAny' fun _ => trivial
  · split
    · exact walkAny' fun _ => trivial
    · intro hk
      cases hk

local macro "target_walk" : tactic => `(tactic| repeat' (first
  | (with_reducible apply walkAny'; intro a; try (guard_hyp a : _ × _; rcases a with ⟨_, _⟩); try dsimp only)
  | (exact prepareCall_target ..)
  | (exact prepareCreate_target ..)
  | (with_reducible apply targetPost_ofExcept)
  | (exact (trivial : True))
  | trivial
  | split))

/-- Every message operation's call child is sent to the account it names, under the forks
without state gas. -/
theorem MessageOp.step_target (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp)
    (hn : ctx.block.rules.stateGas = none) : TargetPost (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step, hn]
  all_goals target_walk

/-- **A call child is sent to the account it names**: a frame step that spawns a child of kind
`call` gives it its recipient as its target, under the forks without state gas. -/
theorem step_spawn_target {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hn : r.context.block.rules.stateGas = none) (hs : step r = .ok (.spawn child p pc))
    (hk : child.message.kind = .call) :
    child.message.target = some child.message.context.recipient := by
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have h := MessageOp.step_target r.context r.state x hn
  rw [hx] at h
  exact h hk

/-! ## 2. A frame run keeps a plain account that is not its own -/

/-- **A run that is not a plain account's own keeps it exactly.** A run of a frame whose account
is not `a`, under a fork without state gas in which `a` is not a precompile, from a world where `a`
is protected and has no code: `a`'s storage, transient storage, code and nonce are, at the run's
cut or at its finished exit, as at its start. A call to `a` runs its empty code and returns at
once; any other frame is not `a`'s. -/
theorem run_endKept_plain {a : Address} {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    r.context.block.rules.stateGas = none → ¬ r.context.block.rules.isPrecompile a →
      r.context.recipient ≠ a → r.state.world.state.Protected a →
      (r.state.world.state.get a).code.size = 0 → EndKept a r.state.world e := by
  induction t with
  | stop r =>
    intro _ _ _ _ _
    exact AccountKept.refl a _
  | @halt r o hs =>
    intro _ _ hr hp _ x hx _
    subst hx
    exact step_keeps a r (.exit x) hr hp hs
  | @next r pc st e hs rest ih =>
    intro legacy hpre hr hp hcode
    have k : AccountKept a r.state.world st.world := step_keeps a r (.next pc st) hr hp hs
    exact EndKept.of_kept k (ih legacy hpre hr (k.prot hp) (by rw [k.code]; exact hcode))
  | @callDone r child pending pc result st e hs he hres rest ih =>
    intro legacy hpre hr hp hcode
    have k0 : AccountKept a r.state.world child.checkpoint.world :=
      step_keeps a r (.spawn child pending pc) hr hp hs
    have hk := spawn_kind_or hs hr (k0.prot hp)
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    have kmid : AccountKept a r.state.world st.world := by
      rw [hw]
      cases res with
      | success o g m w sub tr =>
        exact k0.trans ((enter_keeps a child (k0.prot hp) hk).2 o g m w sub tr he)
      | revert => exact k0
      | halt => exact k0
    exact EndKept.of_kept kmid (ih legacy hpre hr (kmid.prot hp) (by rw [kmid.code]; exact hcode))
  | @callRan r child pending pc cr raw st e hs he run hres rest ihc ih =>
    intro legacy hpre hr hp hcode
    have k0 : AccountKept a r.state.world child.checkpoint.world :=
      step_keeps a r (.spawn child pending pc) hr hp hs
    have hp0 := k0.prot hp
    have hk := spawn_kind_or hs hr hp0
    have kent : AccountKept a child.checkpoint.world cr.state.world :=
      (enter_keeps a child hp0 hk).1 cr he
    obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
    have kmid : AccountKept a r.state.world st.world := by
      rw [hw]
      cases res with
      | revert => exact k0
      | halt => exact k0
      | success o g m w sub tr =>
        obtain ⟨x, hraw, hsettle⟩ := Except.bind_eq_ok hres'
        by_cases hne : child.message.context.recipient = a
        · -- a call to the plain account: it runs empty code and returns the world it entered
          have hkind : child.message.kind = .call := by
            rcases hk with h | h
            · exact h
            · exact absurd hne h
          have htarget : child.message.target = some a := by
            rw [step_spawn_target legacy hs hkind, hne]
          obtain ⟨cr', he', back⟩ := codeless_spawn_returns legacy hs hkind htarget hr hcode hpre
          rw [he] at he'
          cases he'
          obtain ⟨meters, sub', tr', hback⟩ := back raw run
          rw [hres'] at hback
          cases hback
          exact k0.trans kent
        · have hcr : cr.context.recipient ≠ a := by
            rw [Frame.enter_run_context he]
            exact hne
          have hctx := step_spawn_enter_context hs he
          have kexit : ∀ x, raw = .ok x → Frame.rawFinished raw = true →
              AccountKept a cr.state.world x.state.world :=
            ihc (hctx.1 ▸ legacy) (hctx.1 ▸ hpre) hcr (kent.prot hp0)
              (by rw [kent.code, k0.code]; exact hcode)
          have finished : Frame.rawFinished raw = true := by
            rw [hraw]
            exact settle_success_rawFinished hsettle
          exact k0.trans (kent.trans ((kexit x hraw finished).trans
            ((settle_world hsettle).2 a (.inr hne))))
    exact EndKept.of_kept kmid (ih legacy hpre hr (kmid.prot hp) (by rw [kmid.code]; exact hcode))
  | @callDoneEnd r child pending pc result o hs he hres =>
    intro _ _ _ _ _ x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished
  | @callRanEnd r child pending pc cr raw o hs he run hres ihc =>
    intro _ _ _ _ _ x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished

/-- A child entered at a spawn of a frame that is not `a`'s keeps `a` from the spawning frame's
world to the world the child is entered on (its value not yet moved). -/
theorem spawn_enteredWorld_kept {a : Address} {r : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (hs : step r = .ok (.spawn child p pc)) (hr : r.context.recipient ≠ a)
    (hp : r.state.world.state.Protected a) : AccountKept a r.state.world child.enteredWorld := by
  have k0 : AccountKept a r.state.world child.checkpoint.world := step_keeps a r (.spawn child p pc) hr hp hs
  have hk := spawn_kind_or hs hr (k0.prot hp)
  refine k0.trans ?_
  unfold Frame.enteredWorld
  cases hkind : child.message.kind with
  | call => exact AccountKept.refl _ _
  | create =>
    rw [hkind] at hk
    rcases hk with h | h
    · cases h
    · exact createSetUp_kept h

/-- A frame at the first instruction of empty code stops there, in the state it is in. -/
theorem step_emptyCode {r : Frame.Running} (hcode : r.context.code.size = 0) (hpc : r.pc = 0) :
    step r = .ok (.exit (.finished [] r.state)) := by
  unfold step
  have hop : r.getOp = some (.halt .stop) := by
    show r.context.code.getOp r.pc = _
    simp only [ByteArray.getOp, hcode, hpc, Nat.lt_irrefl, ↓reduceDIte]
  rw [hop]
  rfl

/-- A frame running empty code from its first instruction tries no call. -/
theorem tried_emptyCode {r : Frame.Running} {e : Frame.Run.End} (hcode : r.context.code.size = 0)
    (hpc : r.pc = 0) (t : Frame.Run r e) :
    ∀ made inside after, Item.call made inside after ∉ everywhere (tried t) := by
  have hstep := step_emptyCode hcode hpc
  intro made inside after seen
  cases t with
  | stop => simp only [tried, everywhere, List.not_mem_nil] at seen
  | halt h => simp only [tried, everywhere, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at seen
  | next h _ => rw [hstep] at h; cases h
  | callDone h _ _ _ => rw [hstep] at h; cases h
  | callRan h _ _ _ _ => rw [hstep] at h; cases h
  | callDoneEnd h _ _ => rw [hstep] at h; cases h
  | callRanEnd h _ _ _ => rw [hstep] at h; cases h

/-- A call child sent to a plain account from another account's code runs its empty code from its
first instruction. -/
theorem spawn_plain_emptyCode {a : Address} {r : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} {cr : Frame.Running} (legacy : r.context.block.rules.stateGas = none)
    (hs : step r = .ok (.spawn child p pc)) (he : enter child = .run cr)
    (hr : r.context.recipient ≠ a) (hcode : (r.state.world.state.get a).code.size = 0)
    (hk : child.message.kind = .call) (hrec : child.message.context.recipient = a) :
    cr.context.code.size = 0 ∧ cr.pc = 0 := by
  have htarget : child.message.target = some a := by
    rw [step_spawn_target legacy hs hk, hrec]
  obtain ⟨-, -, htg⟩ := step_callSpawnPost legacy hs hk
  have hcc : child.message.context.code.size = 0 := by
    rcases htg with h | ⟨x, hx, h⟩
    · rw [htarget] at h
      exact absurd (Option.some.inj h).symm hr
    · rw [htarget] at hx
      cases hx
      exact (h hcode).2
  refine ⟨by rw [Frame.enter_run_context he]; exact hcc, (Frame.enterWith_run he).1⟩

/-- **Wherever a call starts in a run that is not a plain account's own, the account is as at the
run's start**: every call listed at any depth in what the run tried, kept or not, starts in a
world that keeps `a`'s nonce, code, storage and transient storage as at the run's start. -/
theorem tried_starts_plainKept {a : Address} {r : Frame.Running} {e : Frame.Run.End}
    (t : Frame.Run r e) :
    r.context.block.rules.stateGas = none → ¬ r.context.block.rules.isPrecompile a →
      r.context.recipient ≠ a → r.state.world.state.Protected a →
      (r.state.world.state.get a).code.size = 0 →
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried t) →
        AccountKept a r.state.world made.start := by
  induction t with
  | stop r =>
    intro _ _ _ _ _ made inside after seen
    simp only [tried, everywhere, List.not_mem_nil] at seen
  | halt hs =>
    intro _ _ _ _ _ made inside after seen
    simp only [tried, everywhere, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at seen
  | @next r pc st e hs rest ih =>
    intro legacy hpre hr hp hcode made inside after seen
    have k : AccountKept a r.state.world st.world := step_keeps a r (.next pc st) hr hp hs
    rw [tried] at seen
    simp only [everywhere, List.mem_cons, reduceCtorEq, false_or] at seen
    exact k.trans (ih legacy hpre hr (k.prot hp) (by rw [k.code]; exact hcode) made inside after seen)
  | @callDone r child pending pc result st e hs he hres rest ih =>
    intro legacy hpre hr hp hcode made inside after seen
    have kmid : AccountKept a r.state.world st.world :=
      run_endKept_plain (Frame.Run.callDone hs he hres (.stop ⟨pc, r.context, st⟩)) legacy hpre hr
        hp hcode
    rw [tried] at seen
    simp only [everywhere, List.mem_cons, reduceCtorEq,
      false_or, List.nil_append] at seen
    rcases seen with same | later
    · rw [Item.call.injEq] at same
      rw [same.1]
      exact spawn_enteredWorld_kept hs hr hp
    · exact kmid.trans
        (ih legacy hpre hr (kmid.prot hp) (by rw [kmid.code]; exact hcode) made inside after later)
  | @callRan r child pending pc cr raw st e hs he run hres rest ihc ih =>
    intro legacy hpre hr hp hcode made inside after seen
    have k0 : AccountKept a r.state.world child.checkpoint.world :=
      step_keeps a r (.spawn child pending pc) hr hp hs
    have hk := spawn_kind_or hs hr (k0.prot hp)
    have kent : AccountKept a r.state.world cr.state.world :=
      k0.trans ((enter_keeps a child (k0.prot hp) hk).1 cr he)
    have kmid : AccountKept a r.state.world st.world :=
      run_endKept_plain (Frame.Run.callRan hs he run hres (.stop ⟨pc, r.context, st⟩)) legacy hpre
        hr hp hcode
    rw [tried] at seen
    simp only [everywhere, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at seen
    rcases seen with same | inChild | later
    · rw [Item.call.injEq] at same
      rw [same.1]
      exact kent
    · by_cases hrec : child.message.context.recipient = a
      · have hkind : child.message.kind = .call := hk.resolve_right (fun hne => hne hrec)
        obtain ⟨hcc, hpc⟩ := spawn_plain_emptyCode legacy hs he hr hcode hkind hrec
        exact (tried_emptyCode hcc hpc run made inside after inChild).elim
      · have hctx := step_spawn_enter_context hs he
        have hcr : cr.context.recipient ≠ a := by
          rw [Frame.enter_run_context he]
          exact hrec
        exact kent.trans (ihc (hctx.1 ▸ legacy) (hctx.1 ▸ hpre) hcr (kent.prot hp)
          (by rw [kent.code]; exact hcode) made inside after inChild)
    · exact kmid.trans
        (ih legacy hpre hr (kmid.prot hp) (by rw [kmid.code]; exact hcode) made inside after later)
  | @callDoneEnd r child pending pc result o hs he hres =>
    intro legacy hpre hr hp hcode made inside after seen
    simp only [tried, everywhere, List.mem_cons, List.not_mem_nil, reduceCtorEq,
      false_or, or_false, List.nil_append] at seen
    rw [Item.call.injEq] at seen
    rw [seen.1]
    exact spawn_enteredWorld_kept hs hr hp
  | @callRanEnd r child pending pc cr raw o hs he run hres ihc =>
    intro legacy hpre hr hp hcode made inside after seen
    have k0 : AccountKept a r.state.world child.checkpoint.world :=
      step_keeps a r (.spawn child pending pc) hr hp hs
    have hk := spawn_kind_or hs hr (k0.prot hp)
    have kent : AccountKept a r.state.world cr.state.world :=
      k0.trans ((enter_keeps a child (k0.prot hp) hk).1 cr he)
    simp only [tried, everywhere, List.mem_cons, reduceCtorEq,
      false_or, List.append_nil] at seen
    rcases seen with same | inChild
    · rw [Item.call.injEq] at same
      rw [same.1]
      exact kent
    · by_cases hrec : child.message.context.recipient = a
      · have hkind : child.message.kind = .call := hk.resolve_right (fun hne => hne hrec)
        obtain ⟨hcc, hpc⟩ := spawn_plain_emptyCode legacy hs he hr hcode hkind hrec
        exact (tried_emptyCode hcc hpc run made inside after inChild).elim
      · have hctx := step_spawn_enter_context hs he
        have hcr : cr.context.recipient ≠ a := by
          rw [Frame.enter_run_context he]
          exact hrec
        exact kent.trans (ihc (hctx.1 ▸ legacy) (hctx.1 ▸ hpre) hcr (kent.prot hp)
          (by rw [kent.code]; exact hcode) made inside after inChild)

/-! ## 3. A top-level message -/

/-- **A plain account keeps its nonce and code**: `a` in state `s` has nonce `n` and code `code`.
Used with `n ≠ 0` and an empty code. -/
def KeptAs (a : Address) (n : UInt64) (code : ByteArray) (s : State) : Prop :=
  (s.get a).nonce = n ∧ (s.get a).code = code

theorem KeptAs.protected {a : Address} {n : UInt64} {code : ByteArray} {s : State}
    (h : KeptAs a n code s) (hn : n ≠ 0) : s.Protected a := by
  left
  rw [h.1]
  exact hn

theorem KeptAs.of_accountKept {a : Address} {n : UInt64} {code : ByteArray} {w w' : World}
    (h : KeptAs a n code w.state) (k : AccountKept a w w') : KeptAs a n code w'.state :=
  ⟨k.nonce.trans h.1, k.code.trans h.2⟩

theorem KeptAs.setBalance {a : Address} {n : UInt64} {code : ByteArray} {s : State}
    (h : KeptAs a n code s) (hn : n ≠ 0) (b : Address) (v : U256) :
    KeptAs a n code (s.setBalance b v) := by
  have hk := State.setBalance_get_protected (h.protected hn) b v
  exact ⟨hk.2.2.trans h.1, hk.2.1.trans h.2⟩

theorem KeptAs.addBalance {a : Address} {n : UInt64} {code : ByteArray} {s : State}
    (h : KeptAs a n code s) (hn : n ≠ 0) (b : Address) (v : U256) :
    KeptAs a n code (s.addBalance b v) :=
  h.setBalance hn b _

theorem KeptAs.foldl {α : Type} {a : Address} {n : UInt64} {code : ByteArray}
    {f : State → α → State} {xs : List α} {s : State} (h : KeptAs a n code s)
    (keep : ∀ st x, x ∈ xs → KeptAs a n code st → KeptAs a n code (f st x)) :
    KeptAs a n code (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    exact ih (keep s x List.mem_cons_self h) (fun st y hy => keep st y (List.mem_cons_of_mem _ hy))

theorem KeptAs.selfDestruct {a : Address} {n : UInt64} {code : ByteArray} {rules : ForkRules}
    {s : State} {b : Address} (hne : b ≠ a) (h : KeptAs a n code s) :
    KeptAs a n code (selfDestructStep rules s b) := by
  have hg : (selfDestructStep rules s b).get a = s.get a := by
    unfold selfDestructStep
    split
    · exact destroyAccount_get_ne hne
    · exact State.get_set_ne _ hne _
  exact ⟨by rw [hg]; exact h.1, by rw [hg]; exact h.2⟩

theorem KeptAs.sweep {a : Address} {n : UInt64} {code : ByteArray} {rules : ForkRules} {s : State}
    (hn : n ≠ 0) (b : Address) (h : KeptAs a n code s) : KeptAs a n code (sweepStep rules s b) := by
  unfold sweepStep
  split
  · split
    · rename_i hempty
      have hne : b ≠ a := by
        intro hab
        subst b
        exact hn (h.1.symm.trans hempty.2.2.1)
      have hg := destroyAccount_get_ne (s := s) hne
      exact ⟨by rw [hg]; exact h.1, by rw [hg]; exact h.2⟩
    · exact h
  · exact h

/-- The account keeps its nonce and code through a transaction's fee credits, deletion scan and
touched-account sweep, if it is not scheduled. -/
theorem txSettledState_keptAs {run : Transaction.Result} {a : Address} {n : UInt64}
    {code : ByteArray} (hn : n ≠ 0)
    (hc : KeptAs a n code (run.messageResult.settlement run.entry).state)
    (hd : a ∉ (run.messageResult.settlement run.entry).accountsToDelete) :
    KeptAs a n code (txSettledState run) := by
  unfold txSettledState
  dsimp only
  rw [scanl_getLast, scanl_getLast]
  refine KeptAs.foldl (KeptAs.foldl ((hc.addBalance hn _ _).addBalance hn _ _)
    (fun st x hx hst => KeptAs.selfDestruct ?_ hst)) (fun st x _ hst => hst.sweep hn x)
  rintro rfl
  exact hd (Std.HashSet.mem_toList.mp hx)

/-- A frame entered with empty code stops at once: it finishes with no output in the state it
entered. -/
theorem run_emptyCode {r : Frame.Running} {raw : Except Fault Frame.Exit}
    (hcode : r.context.code.size = 0) (hpc : r.pc = 0) (t : Frame.Run r (.exit raw)) :
    raw = .ok (.finished [] r.state) := by
  have hstep := step_emptyCode hcode hpc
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

/-- **A top-level frame keeps a plain account that is not running as itself**: entered where `a`
is protected and has no code, under a fork without state gas in which `a` is not a precompile,
a frame that is a call or is not at `a`, and that runs empty code if it is at `a`, keeps `a`'s
nonce, code, storage and transient storage where it succeeds. -/
theorem runTop_plainKept {f : Frame} {a : Address} {out : Bytes} {gas : Nat}
    {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (hn : f.message.context.block.rules.stateGas = none)
    (hpre : ¬ f.message.context.block.rules.isPrecompile a)
    (hp : f.checkpoint.world.state.Protected a)
    (hcode : (f.checkpoint.world.state.get a).code.size = 0)
    (hdep : f.message.kind = .call ∨ f.message.context.recipient ≠ a)
    (hself : f.message.context.recipient = a → f.message.context.code.size = 0)
    (h : f.runTop = .ok (.success out gas meter w sub trail)) :
    AccountKept a f.checkpoint.world w := by
  have keeps := enterWith_keeps_account a f f.checkpoint hp hdep
  rw [Frame.runTop_eq] at h
  split at h
  · rename_i result henter
    rw [h] at henter
    exact keeps.2 _ _ _ _ _ _ henter
  · rename_i r henter
    obtain ⟨x, hx, hs⟩ := Except.bind_eq_ok h
    have kent := keeps.1 r henter
    obtain ⟨hpc, hctx, -⟩ := Frame.enterWith_run henter
    have t : Frame.Run r (.exit (Frame.run r)) := Frame.Run.canonical r
    by_cases hrec : f.message.context.recipient = a
    · have hk : f.message.kind = .call := by
        rcases hdep with hk | hk
        · exact hk
        · exact absurd hrec hk
      have hempty : r.context.code.size = 0 := by rw [hctx]; exact hself hrec
      have hraw := run_emptyCode hempty hpc t
      rw [hraw] at hx
      cases hx
      have hw := (settle_world hs).1 hk
      rw [hw]
      exact kent
    · have hr : r.context.recipient ≠ a := by rw [hctx]; exact hrec
      have kexit := run_endKept_plain t (by rw [hctx]; exact hn) (by rw [hctx]; exact hpre) hr
        (kent.prot hp) (by rw [kent.code]; exact hcode) x hx
        (by rw [hx]; exact settle_success_rawFinished hs)
      exact kent.trans (kexit.trans ((settle_world hs).2 a (.inr hrec)))

/-- **A prepared call at a plain account runs its empty code**: no authorization recovers to the
account, so its code is still empty, and empty code designates no delegate. -/
theorem prepare_plain_code {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    {a : Address} (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (hauth : NoAuthorizationBy a input.authorizationList)
    (hcode : (input.checkpoint.world.state.get a).code.size = 0)
    (hp : TopLevel.prepare input = .ok (.frame m cp refund)) :
    m.kind = .call → m.context.recipient = a → m.context.code.size = 0 := by
  have kept := prepare_kept_of_not hauth hn hp
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at hp
  split at hp
  · rename_i hk
    split at hp
    · cases hp
    · cases hp
      intro hk'
      rw [hk] at hk'
      cases hk'
  · rename_i hk
    obtain ⟨⟨input', refund'⟩, ha, hp⟩ := Except.bind_eq_ok hp
    cases hp
    intro _ hrec
    obtain ⟨hr', hc'⟩ := applyAuthorizations_code ha (hin hk).1 (hin hk).2
    have hworld : (TopLevel.resolveCodeDelegation input').checkpoint.world = input'.checkpoint.world := by
      unfold TopLevel.resolveCodeDelegation
      dsimp only
      split <;> rfl
    have hrec' : input'.message.context.recipient = a := by
      have : (TopLevel.resolveCodeDelegation input').message.context.recipient =
          input'.message.context.recipient := by
        unfold TopLevel.resolveCodeDelegation
        dsimp only
        split <;> rfl
      rw [← this]
      exact hrec
    have hsize : input'.message.context.code.size = 0 := by
      rw [hc', hrec']
      change (input'.checkpoint.world.state.get a).code.size = 0
      rw [← hworld, kept.code]
      exact hcode
    have hnd : ¬ isValidDelegation input'.message.context.code := by
      intro hv
      have := hv.1
      rw [hsize] at this
      cases this
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    rw [delegatedCodeAddress_of_not_valid _ hnd]
    exact hsize

/-- **At the settlement of a top-level message, a plain account keeps its nonce and code**, and is
not scheduled for deletion, if no authorization of the message recovers to it, it is not a
precompile, and it is neither scheduled nor created when the message starts. -/
theorem topLevel_settlement_plainKept {input : TopLevel.Input} {run : TopLevel.Result}
    {a : Address} {n : UInt64} {code : ByteArray}
    (hn : input.message.context.block.rules.stateGas = none)
    (honly : input.message.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ input.message.context.block.rules.isPrecompile a)
    (hauth : NoAuthorizationBy a input.authorizationList) (hin : InputCodeOK input)
    (hn0 : n ≠ 0) (hsize : code.size = 0) (hc : KeptAs a n code input.checkpoint.world.state)
    (hd : a ∉ input.checkpoint.selfDestructs) (hca : a ∉ input.checkpoint.createdAccounts)
    (h : TopLevel.run input = .ok run) :
    KeptAs a n code (run.settlement input).state ∧ a ∉ (run.settlement input).accountsToDelete := by
  have hnz : (input.checkpoint.world.state.get a).nonce ≠ 0 := by rw [hc.1]; exact hn0
  have notDeleted := (topLevel_settlement_nonce hn honly hauth hnz rfl hd hca h).2.2
  refine ⟨?_, notDeleted⟩
  unfold TopLevel.run at h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  cases prepared with
  | refused refusal =>
    cases h
    cases refusal <;> exact hc
  | frame m cp refund =>
    have kept := prepare_kept_of_not hauth hn hp
    have hcp : KeptAs a n code cp.world.state := hc.of_accountKept kept
    have hb := prepare_checkpoint_block hn hp
    have hcn : (cp.world.state.get a).nonce ≠ 0 := by rw [hcp.1]; exact hn0
    have hdep := prepared_dep_of_nonce hcn hp
    have hself := prepare_plain_code hn hin hauth (by rw [hc.2]; exact hsize) hp
    change (Frame.mk m cp).runTop.map (.frame ⟨m, cp⟩ refund) = .ok run at h
    obtain ⟨top, htop, rfl⟩ := map_ok_source h
    cases top with
    | halt | revert =>
      simp only [TopLevel.Result.settlement, hn]
      exact hcp
    | success out gas meter world sub trail =>
      have k := runTop_plainKept (f := ⟨m, cp⟩) (by rw [hb]; exact hn) (by rw [hb]; exact hpre)
        (hcp.protected hn0) (by rw [hcp.2]; exact hsize) hdep
        (fun hrec => hself (hdep.resolve_right (fun hne => hne hrec)) hrec) htop
      simp only [TopLevel.Result.settlement, hn]
      exact hcp.of_accountKept k

/-! ## 4. A transaction, a block's operations, a block in progress -/

/-- **A transaction's admitted sender is the address its signature recovers to.** -/
theorem transaction_admitted_sender {block : BlockContext} {s : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {admitted : Transaction.Admitted}
    (h : Transaction.admit block s bout tx index = .ok admitted) :
    recoverSender block.chainId tx = .ok admitted.sender := by
  unfold Transaction.admit at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := Except.bind_eq_ok h
  dsimp only at h
  obtain ⟨⟨sender, _, _, _⟩, hc, h⟩ := Except.bind_eq_ok h
  dsimp only at h
  cases h
  unfold checkTransaction at hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨snd, hsnd, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨⟨⟩, _, hc⟩ := Except.bind_eq_ok hc
  cases hc
  exact Except.mapError_eq_ok_iff.mp hsnd

/-- **Transaction preparation keeps a plain account that does not send it**: the nonce increment
and the fee debit are the sender's. -/
theorem transaction_prepare_keptAs {block : BlockContext} {state : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    {a : Address} {n : UInt64} {code : ByteArray} (hn0 : n ≠ 0) (hc : KeptAs a n code state)
    (hsender : admitted.sender ≠ a)
    (hp : Transaction.prepare block state admitted tx = .ok prepared) :
    KeptAs a n code prepared.input.checkpoint.world.state := by
  unfold Transaction.prepare at hp
  obtain ⟨feePaid, hfee, hp⟩ := Except.bind_eq_ok hp
  have hbalance : ∃ fee, (state.incrementNonce admitted.sender).subtractBalance admitted.sender fee =
      some feePaid := by
    unfold Option.toExcept at hfee
    split at hfee
    · cases hfee
    · cases hfee
      exact ⟨_, by assumption⟩
  obtain ⟨fee, hfee⟩ := hbalance
  have hinc : KeptAs a n code (state.incrementNonce admitted.sender) := by
    have hg : (state.incrementNonce admitted.sender).get a = state.get a :=
      State.get_writeAccount_ne _ _ hsender _
    exact ⟨by rw [hg]; exact hc.1, by rw [hg]; exact hc.2⟩
  have hpaid : KeptAs a n code feePaid := by
    rw [(State.of_subtractBalance hfee).2]
    exact hinc.setBalance hn0 _ _
  cases ht : tx.type.to? <;> simp only [ht, pure, Except.pure] at hp <;> cases hp <;> exact hpaid

/-- **A transaction keeps a plain account that neither sends it nor authorizes in it**: its nonce
and code after the transaction are as before, under the forks without state gas whose
`SELFDESTRUCT` schedules only an account created in the same transaction, if the account is not a
precompile. -/
theorem transaction_plainKept {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {next : BlockOutput}
    {a : Address} {n : UInt64} {code : ByteArray} (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ block.rules.isPrecompile a) (hsender : recoverSender block.chainId tx ≠ .ok a)
    (hauth : NoAuthorizationBy a tx.authorizationList) (hn0 : n ≠ 0) (hsize : code.size = 0)
    (hc : KeptAs a n code q) (h : Transaction.run block q bout tx index = .ok (run, next)) :
    KeptAs a n code run.state := by
  rw [← txSettledState_of_run h]
  unfold Transaction.run at h
  obtain ⟨admitted, had, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, hm, h⟩ := Except.bind_eq_ok h
  have hne : admitted.sender ≠ a := by
    intro he
    apply hsender
    rw [← he]
    exact transaction_admitted_sender had
  have hin := transaction_prepare_keptAs hn0 hc hne hp
  obtain ⟨-, hauths, hb, hsd, hca⟩ :=
    transaction_prepare_nonce (code := code) ⟨by rw [hc.1]; exact hn0, hc.2⟩
      (transaction_admitted_sender_nonce had) hp
  obtain ⟨-, -, hcodeOK, -⟩ := transaction_prepare_start hp
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  obtain ⟨h1, h2⟩ := topLevel_settlement_plainKept (by rw [hb]; exact hn) (by rw [hb]; exact honly)
    (by rw [hb]; exact hpre) (hauths ▸ hauth) hcodeOK hn0 hsize hin hsd hca
    (Except.mapError_eq_ok_iff.mp hm)
  exact txSettledState_keptAs hn0 h1 h2

/-- **A system call to another account keeps a plain account**, whatever code it runs. -/
theorem systemRun_plainKept {block : BlockContext} {q : State} {target a : Address}
    {data : Bytes} {sr : SystemCall.Result} {n : UInt64} {code : ByteArray}
    (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ block.rules.isPrecompile a) (hn0 : n ≠ 0) (hsize : code.size = 0)
    (hc : KeptAs a n code q)
    (h : SystemCall.run block q target (q.getCode target) data = .ok sr) :
    KeptAs a n code sr.settlement.state := by
  obtain ⟨hq, hb, hin, hsd, hrun⟩ := systemRun_input h
  have hstate : sr.settlement.state = (sr.messageResult.settlement sr.input).state := rfl
  rw [hstate]
  refine (topLevel_settlement_plainKept (by rw [hb]; exact hn) (by rw [hb]; exact honly)
    (by rw [hb]; exact hpre) ?_ hin hn0 hsize (by rw [hq]; exact hc) (hsd a) ?_ hrun).1
  · unfold SystemCall.run at h
    obtain ⟨run, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    intro auth hauth
    exact nomatch hauth
  · unfold SystemCall.run at h
    obtain ⟨run, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    unfold TopLevel.systemInput
    dsimp only
    split <;> exact Std.HashSet.not_mem_emptyWithCapacity

/-- **A body operation that leaves a plain account alone**: a transaction it neither sends nor
authorizes in, or a system call to another account. -/
def OpLeavesPlain (block : BlockContext) (a : Address) : BodyOperation → Prop
  | .transaction tx _ =>
    recoverSender block.chainId tx ≠ .ok a ∧ NoAuthorizationBy a tx.authorizationList
  | .systemCall target _ _ => target ≠ a
  | _ => False

/-- **A recorded run of operations that leave a plain account alone keeps its nonce and code**,
under the forks without state gas whose `SELFDESTRUCT` schedules only an account created in the
same transaction, if the account is not a precompile. -/
theorem body_plainKept {block : BlockContext} {q : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {a : Address} {n : UInt64}
    {code : ByteArray} (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ block.rules.isPrecompile a) (hn0 : n ≠ 0) (hsize : code.size = 0)
    (hops : ∀ op ∈ ops, OpLeavesPlain block a op)
    (hc : KeptAs a n code q.state) (h : Body.runRecorded block q ops = .ok res) :
    KeptAs a n code res.final.state := by
  induction ops generalizing q res with
  | nil =>
    cases h
    exact hc
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    have hop := hops op List.mem_cons_self
    have hnext : KeptAs a n code next.state := by
      cases op with
      | transaction tx idx =>
        simp only [Body.stepRecorded, Body.stepWith] at hstep
        obtain ⟨⟨run, bout⟩, hrun, hstep⟩ := Except.bind_eq_ok hstep
        cases hstep
        exact transaction_plainKept hn honly hpre hop.1 hop.2 hn0 hsize hc hrun
      | systemCall address data idx =>
        simp only [Body.stepRecorded, Body.stepWith] at hstep
        obtain ⟨bytes, _, hstep⟩ := Except.bind_eq_ok hstep
        obtain ⟨sr, hsr, hstep⟩ := Except.bind_eq_ok hstep
        cases hstep
        exact systemRun_plainKept hn honly hpre hn0 hsize hc (Except.mapError_eq_ok_iff.mp hsr)
      | _ => exact hop.elim
    exact ih (res := ⟨tail, endPrefix⟩) (fun o ho => hops o (List.mem_cons_of_mem _ ho)) hnext hbody

/-- A block's pre-execution system calls leave alone a plain account that is neither system
contract. -/
theorem preExecutionOperations_leavePlain {block : BlockContext} {a : Address}
    (notBeacon : a ≠ beaconRootsAddress) (notHistory : a ≠ historyStorageAddress) :
    ∀ op ∈ Body.preExecutionOperations block, OpLeavesPlain block a op := by
  intro op hop
  unfold Body.preExecutionOperations at hop
  dsimp only at hop
  rcases List.mem_append.mp hop with one | one <;> split at one
  · rcases List.mem_singleton.mp one with rfl
    exact Ne.symm notBeacon
  · cases one
  · rcases List.mem_singleton.mp one with rfl
    exact Ne.symm notHistory
  · cases one

open private putIndex_go_mem from Blanc.Chain.PlainHistory

/-- The operations of transactions that a plain account neither sends nor authorizes in leave it
alone. -/
theorem transactionOperations_leavePlain {block : BlockContext} {a : Address}
    {txs : List Jaune.Transaction}
    (h : ∀ tx ∈ txs, recoverSender block.chainId tx ≠ .ok a ∧
      NoAuthorizationBy a tx.authorizationList) :
    ∀ op ∈ Body.transactionOperations txs, OpLeavesPlain block a op := by
  intro op hop
  unfold Body.transactionOperations at hop
  obtain ⟨⟨i, tx⟩, hm, rfl⟩ := List.mem_map.mp hop
  exact h tx (putIndex_go_mem 0 txs _ hm)

/-- **Where a call of a block's next transaction starts, a plain account that neither sends it
nor authorizes in it is as where the transaction starts**: at the transaction's own call and at
every call tried inside it, kept or not, at any depth. -/
theorem prepared_call_starts_plainKept {block : BlockContext} {σ : State}
    {adm : Transaction.Admitted} {tx : Jaune.Transaction} {prep : Transaction.Prepared} {f : Frame}
    {refund : Nat} {execution : TopLevel.Execution} {a : Address} {n : UInt64} {code : ByteArray}
    (hn : block.rules.stateGas = none) (hpre : ¬ block.rules.isPrecompile a) (hn0 : n ≠ 0)
    (hsize : code.size = 0) (hc : KeptAs a n code σ) (hsender : adm.sender ≠ a)
    (hmax : (σ.get adm.sender).nonce ≠ UInt64.max) (hauth : NoAuthorizationBy a tx.authorizationList)
    (hprep : Transaction.prepare block σ adm tx = .ok prep)
    (htop : TopLevel.prepare prep.input = .ok (.frame f.message f.checkpoint refund))
    (hex : f.topLevelExecution? = some execution) :
    KeptAs a n code execution.running.state.world.state ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried execution.run) →
        KeptAs a n code made.start.state := by
  have hin := transaction_prepare_keptAs hn0 hc hsender hprep
  obtain ⟨-, hauths, hb, -, -⟩ :=
    transaction_prepare_nonce (code := code) ⟨by rw [hc.1]; exact hn0, hc.2⟩ hmax hprep
  obtain ⟨-, -, hcodeOK, -⟩ := transaction_prepare_start hprep
  have hn' : prep.input.message.context.block.rules.stateGas = none := by rw [hb]; exact hn
  have kept := prepare_kept_of_not (hauths ▸ hauth) hn' htop
  have hcp : KeptAs a n code f.checkpoint.world.state := hin.of_accountKept kept
  have hfb : f.message.context.block = block := (prepare_checkpoint_block hn' htop).trans hb
  have hcn : (f.checkpoint.world.state.get a).nonce ≠ 0 := by rw [hcp.1]; exact hn0
  have hdep := prepared_dep_of_nonce hcn htop
  have hself := prepare_plain_code hn' hcodeOK (hauths ▸ hauth) (by rw [hin.2]; exact hsize) htop
  obtain ⟨running, hentry, rfl⟩ := Frame.topLevelExecution?_eq_some hex
  have kent := (enterWith_keeps_account a f f.checkpoint (hcp.protected hn0) hdep).1 running hentry
  have hrun : KeptAs a n code running.state.world.state := hcp.of_accountKept kent
  refine ⟨hrun, ?_⟩
  obtain ⟨hpc, hctx, -⟩ := Frame.enterWith_run hentry
  intro made inside after seen
  by_cases hrec : f.message.context.recipient = a
  · have hk : f.message.kind = .call := hdep.resolve_right (fun hne => hne hrec)
    have hempty : running.context.code.size = 0 := by rw [hctx]; exact hself hk hrec
    exact (tried_emptyCode hempty hpc (TopLevel.Execution.ofEntry f running hentry).run
      made inside after seen).elim
  · have hr : running.context.recipient ≠ a := by rw [hctx]; exact hrec
    have k := tried_starts_plainKept (TopLevel.Execution.ofEntry f running hentry).run
      (show running.context.block.rules.stateGas = none by rw [hctx, hfb]; exact hn)
      (show ¬ running.context.block.rules.isPrecompile a by rw [hctx, hfb]; exact hpre) hr
      (hrun.protected hn0)
      (show (running.state.world.state.get a).code.size = 0 by rw [hrun.2]; exact hsize)
      made inside after seen
    exact hrun.of_accountKept k

end Blanc.Chain
