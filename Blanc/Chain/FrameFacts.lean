import Jaune.FrameRun.CallsHistory
import Jaune.SufficiencyWalk
import Jaune.MessageCall.AccountWriteFacts
import Jaune.MessageCall.ResumeFacts
import Jaune.MessageCall.SpawnFacts
import Jaune.MessageCall.Canonical

/-!
# Facts about how Jaune runs frames: locality, static calls, creation, delegation

General facts about Jaune's frame steps (`Jaune.step`), frame entry (`Jaune.enter`), return
(`Jaune.settle`, `Jaune.resume`), whole frame runs (`Jaune.Frame.Run`) and top-level
preparation (`Jaune.TopLevel.prepare`, the EIP-7702 authorisation loop), about any account `a`.
They are written as Jaune's own facts would be: nothing here names a contract. They live in
Blanc's shared layer for now (goal `blanc-uniswap-line-v1`, unit hist-a); whether they move into
Jaune is a separate question.

Each fact is first stated as a proposition (`…Statement`), then proved
(`theorem … : …Statement`).

* **J1** (locality). A step of a frame whose recipient (the account whose storage it acts on) is
  not `a` leaves `a`'s persistent storage, transient storage, code and nonce unchanged, provided
  `a` is *protected* (`Jaune.State.Protected`: a nonzero nonce or nonempty code). This covers
  every opcode, the child's checkpoint and entry at a spawn, and a child that finishes at entry.
  At a return boundary the same holds unless the child is a creation at `a`.

  *Finding (J1 as designed is false without the protection premise).* Jaune's balance writers
  erase an account that becomes empty (`State.setBalance` uses `EmptyRule.erase`; EIP-161), and
  the erased account's storage goes with it. Counterexample: an account `a` with nonce 0, no
  code, balance 0 and storage `{1 ↦ 1}` (a state Jaune admits, e.g. a genesis allocation); a
  frame at `b ≠ a` runs `SELFDESTRUCT` with beneficiary `a` and balance 0 under a Paris-or-later
  fork. `creditBeneficiary` is `addBalance a 0`, which writes the empty account and erases it,
  so `a`'s storage becomes empty. With `Protected a` no balance write erases `a`. An account with
  code (every contract the corpus proves about) is protected, and J1 keeps it protected.

* **J2** (static calls). A static frame run changes no account and no transient storage: every
  account (balance included) and the whole transient storage are the same at its exit as at its
  entry, provided its recipient is protected or its code is empty.

  *Finding (J2 as designed is false for arbitrary runs).* `CALLCODE` moves value from the frame's
  recipient to itself and is allowed in a static context (as in the EVM). If the recipient is
  unprotected and the value equals its balance, the debit erases it and the credit recreates it
  with empty storage. A static frame entered at an unprotected account `X` (nonce 0, no code,
  balance 5, storage `{1 ↦ 1}`) whose code runs `CALLCODE` with value 5 ends with `X`'s storage
  empty. Such a frame is not reachable as a call to `X` (it would run `X`'s empty code), so the
  premise excludes only unreachable starts; every child of a protected or code-free static frame
  satisfies it again.

* **J11** (creation never enters at an account with code or nonce). The checkpoint of a creation
  child, and a prepared top-level creation, have empty code and nonce 0 at the new address.

* **J10** (EIP-7702 never re-codes a contract). An authorisation leaves every account whose code
  is nonempty and not a delegation designator unchanged in storage, code and nonce.
-/

namespace Blanc.Chain

open Jaune

/-! ## Statements -/

/-- Account `a` has the same persistent storage, transient storage, code and nonce in `w'` as in
`w` (its balance may differ). -/
structure AccountKept (a : Address) (w w' : World) : Prop where
  storage : (w'.state.get a).storage = (w.state.get a).storage
  transient : w'.transientStorage.getD a .empty = w.transientStorage.getD a .empty
  code : (w'.state.get a).code = (w.state.get a).code
  nonce : (w'.state.get a).nonce = (w.state.get a).nonce

/-- What the first transition of a node leaves of `a`, against the node's start world: the next
state of a plain step, the resumed caller of a child that finished at entry, the entered child of
a child that ran code, and the state of an exit. -/
def HeadKeeps (a : Address) (n : Frame.Run.Node) : Prop :=
  match n.head with
  | .halt out => ∀ e, out = .ok e → AccountKept a n.start.state.world e.state.world
  | .next _ s => AccountKept a n.start.state.world s.world
  | .callDone _ _ _ s => AccountKept a n.start.state.world s.world
  | .callRan _ cr _ _ _ => AccountKept a n.start.state.world cr.state.world
  | .callDoneEnd _ _ out => ∀ e, out = .ok e → AccountKept a n.start.state.world e.state.world
  | .callRanEnd _ cr _ _ => AccountKept a n.start.state.world cr.state.world

/-- **J1, one step.** A step of a frame whose recipient is not `a` keeps `a` (protected) on every
outcome: the next state, an exit's state, and a spawned child's checkpoint. -/
def StepKeepsStatement : Prop :=
  ∀ (a : Address) (r : Frame.Running) (out : Step),
    r.context.recipient ≠ a → r.state.world.state.Protected a → step r = .ok out →
      match out with
      | .next _ s => AccountKept a r.state.world s.world
      | .exit e => AccountKept a r.state.world e.state.world
      | .spawn child _ _ => AccountKept a r.state.world child.checkpoint.world

/-- **J1, entry.** Entering a child keeps a protected `a` from the checkpoint to the entered
frame (a value transfer only moves balances), unless the child is a creation at `a`; and a child
that finishes at entry (a precompile) succeeds on a world that keeps `a`. -/
def EnterKeepsStatement : Prop :=
  ∀ (a : Address) (f : Frame),
    f.checkpoint.world.state.Protected a →
      (f.message.kind = .call ∨ f.message.context.recipient ≠ a) →
        (∀ cr, enter f = .run cr → AccountKept a f.checkpoint.world cr.state.world) ∧
        (∀ out gas meters w sub trail, enter f = .done (.ok (.success out gas meters w sub trail)) →
          AccountKept a f.checkpoint.world w)

/-- **J1, the node form** (what a history's consecutive events need). The first transition of a
node whose frame's recipient is not `a` keeps a protected `a`. -/
def HeadKeepsStatement : Prop :=
  ∀ (a : Address) (n : Frame.Run.Node),
    n.start.context.recipient ≠ a → n.start.state.world.state.Protected a → HeadKeeps a n

/-- **J1, return boundary.** At a return boundary of a child that ran code (`callRan`): if the
child's settlement commits, the resumed caller's world keeps `a` against the child's exit world
unless the child is a creation at `a` (whose code deposit sets `a`'s code); if it does not commit,
the resumed caller's world is the child's checkpoint world (the call site's after preparation). -/
def ReturnKeepsStatement : Prop :=
  ∀ (a : Address) (n : Frame.Run.Node) (f : Frame) (cr : Frame.Running) (raw : Except Fault Frame.Exit)
    (pc : Nat) (s : Frame.State),
    n.head = .callRan f cr raw pc s →
      (∀ e, raw = .ok e → Frame.settlementCommits f raw = true →
        (f.message.kind = .call ∨ f.message.context.recipient ≠ a) →
          AccountKept a e.state.world s.world) ∧
      (Frame.settlementCommits f raw = false → s.world = f.checkpoint.world)

/-- A frame start a static run's world facts can rely on: static, and its recipient protected
(or its code empty, so that it runs no instruction). -/
def StaticStart (r : Frame.Running) : Prop :=
  r.context.isStatic = true ∧
    (r.context.code.size = 0 ∨ r.state.world.state.Protected r.context.recipient)

/-- **J2.** A static frame run ends (in any exit) with every account and the whole transient
storage as it was entered. -/
def StaticRunStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit), Frame.Run r (.exit out) → StaticStart r →
    ∀ e, out = .ok e →
      (∀ b, e.state.world.state.get b = r.state.world.state.get b) ∧
        e.state.world.transientStorage = r.state.world.transientStorage

/-- Every account protected in `w` keeps its storage, code and nonce in `w'`, and the whole
transient storage is the same. -/
def ProtectedKept (w w' : World) : Prop :=
  w'.transientStorage = w.transientStorage ∧
    ∀ a, w.state.Protected a → (w'.state.get a).storage = (w.state.get a).storage ∧
      (w'.state.get a).code = (w.state.get a).code ∧ (w'.state.get a).nonce = (w.state.get a).nonce

/-- **J2, the form proved.** A static frame run ends (in any exit) with the whole transient storage
as it was entered, and every account that was protected at entry with its storage, code and
nonce (its balance may move only by a `CALLCODE` self-transfer). This needs no premise on the
frame's start; `StaticRunStatement`'s stronger form (every account, balances included) needs the
start premise and is left (see the report). -/
def StaticRunKeepsStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit), Frame.Run r (.exit out) →
    r.context.isStatic = true → ∀ e, out = .ok e → ProtectedKept r.state.world e.state.world

/-- **J2, at the call site.** A call child that moves no value is entered on the call site's
state and transient storage. With J2 and `ReturnKeeps`, a successful static call returns its
caller to the site's transient storage and to every protected account's storage. -/
def CallEntryWorldStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat) (cr : Frame.Running),
    step r = .ok (.spawn child p pc) → child.message.kind = .call →
      (child.message.transfersValue = false ∨ child.message.context.value = 0) →
        enter child = .run cr →
          cr.state.world.state = r.state.world.state ∧
            cr.state.world.transientStorage = r.state.world.transientStorage

/-- **J11, in a frame.** A creation child's checkpoint holds no code at the new address, and
nonce 0 there unless the new address is the creator itself (under state gas the creator's nonce
is incremented after the collision check, so an address equal to its creator's, which no
theorem excludes, would carry the incremented nonce). So no creation enters at a protected
account other than its creator.

*Correction to the design*: the design's J11 said "nonce 0" outright; the creator exception is
needed on forks with state gas (Amsterdam), and is vacuous for Cancun through BPO2. -/
def CreateFreshStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    step r = .ok (.spawn child p pc) → child.message.kind = .create →
      (child.checkpoint.world.state.get child.message.context.recipient).code.size = 0 ∧
        ((child.checkpoint.world.state.get child.message.context.recipient).nonce = 0 ∨
          child.message.context.recipient = r.context.recipient)

/-- **J11, at top level.** A prepared top-level creation has neither code nor nonce at its
address. -/
def TopCreateFreshStatement : Prop :=
  ∀ (input : TopLevel.Input) (m : Message) (cp : Frame.State) (refund : Nat),
    TopLevel.prepare input = .ok (.frame m cp refund) → m.kind = .create →
      accountHasCodeOrNonce cp.world.state m.context.recipient = false

/-- An account holds contract code: nonempty, and not an EIP-7702 delegation designator. -/
def HoldsContractCode (w : World) (a : Address) : Prop :=
  (w.state.get a).code.size ≠ 0 ∧ ¬ isValidDelegation (w.state.get a).code

/-- **J10.** The EIP-7702 authorisation loop (forks without state gas) keeps every account that
holds contract code. -/
def AuthorizationsKeepStatement : Prop :=
  ∀ (a : Address) (auths : List Authorization) (input input' : TopLevel.Input) (refund refund' : U256),
    HoldsContractCode input.checkpoint.world a →
      TopLevel.authorizationLoop auths input refund = .ok (input', refund') →
        AccountKept a input.checkpoint.world input'.checkpoint.world

/-! ## Account-level writes -/

namespace AccountKept

theorem refl (a : Address) (w : World) : AccountKept a w w := ⟨rfl, rfl, rfl, rfl⟩

theorem trans {a : Address} {w₁ w₂ w₃ : World} (h₁ : AccountKept a w₁ w₂) (h₂ : AccountKept a w₂ w₃) :
    AccountKept a w₁ w₃ :=
  ⟨h₂.storage.trans h₁.storage, h₂.transient.trans h₁.transient, h₂.code.trans h₁.code,
    h₂.nonce.trans h₁.nonce⟩

theorem of_eq {a : Address} {w w' : World} (h : w' = w) : AccountKept a w w' := h ▸ refl a w

/-- Two worlds with the same account at `a` and the same transient storage keep `a`. -/
theorem of_get {a : Address} {w w' : World} (hg : w'.state.get a = w.state.get a)
    (ht : w'.transientStorage = w.transientStorage) : AccountKept a w w' :=
  ⟨by rw [hg], by rw [ht], by rw [hg], by rw [hg]⟩

/-- A protected account stays protected. -/
theorem prot {a : Address} {w w' : World} (h : AccountKept a w w') (hp : w.state.Protected a) :
    w'.state.Protected a := by
  unfold State.Protected at hp ⊢
  rw [h.code, h.nonce]
  exact hp

end AccountKept

theorem State.get_writeAccount_ne (w : State) (rule : EmptyRule) {b a : Address} (h : b ≠ a)
    (f : Account → Account) : (w.writeAccount rule b f).get a = w.get a := by
  rw [State.get_eq_getD, State.get_eq_getD]
  cases rule <;> simp only [State.writeAccount] <;> split_ifs <;>
    simp only [Std.TreeMap.getElem?_erase, Std.TreeMap.getElem?_insert, compare_eq_iff_eq, h,
      ite_false]

theorem TransientStorage.getD_set_ne (τ : TransientStorage) {b a : Address} (h : b ≠ a) (s : Storage) :
    (τ.set b s).getD a .empty = τ.getD a .empty := by
  rw [Std.TreeMap.getD_eq_getD_getElem?, Std.TreeMap.getD_eq_getD_getElem?,
    TransientStorage.getElem?_set, ite_eq_right h]

theorem TransientStorage.getD_setStorageValue_ne (τ : TransientStorage) {b a : Address} (h : b ≠ a)
    (k v : U256) : (τ.setStorageValue b k v).getD a .empty = τ.getD a .empty :=
  TransientStorage.getD_set_ne τ h _

/-- A balance write keeps a protected account (it is never erased). -/
theorem State.setBalance_get_protected {w : State} {a : Address} (hp : w.Protected a) (b : Address)
    (v : U256) : ((w.setBalance b v).get a).storage = (w.get a).storage ∧
      ((w.setBalance b v).get a).code = (w.get a).code ∧
      ((w.setBalance b v).get a).nonce = (w.get a).nonce := by
  by_cases hb : b = a
  · subst hb
    have hne : ¬ ((w.get b).withBalance v).isEmpty := by
      intro he
      rcases hp with hn | hc
      · exact hn he.2.1
      · exact hc he.1
    rw [State.setBalance_get_self]
    unfold Account.clearIfEmpty
    rw [ite_eq_right hne]
    exact ⟨rfl, rfl, rfl⟩
  · rw [State.setBalance_get_ne hb]
    exact ⟨rfl, rfl, rfl⟩

/-- A world balance write keeps a protected account. -/
theorem World.setBalance_kept {w : World} {a : Address} (hp : w.state.Protected a) (b : Address)
    (v : U256) : AccountKept a w ({ w with state := w.state.setBalance b v }.clearStorageWritesIfEmpty b) :=
  have h := State.setBalance_get_protected hp b v
  ⟨h.1, rfl, h.2.1, h.2.2⟩

theorem World.addBalance_kept {w : World} {a : Address} (hp : w.state.Protected a) (b : Address)
    (v : U256) : AccountKept a w (w.addBalance b v) :=
  World.setBalance_kept hp b _

theorem World.subtractBalance_kept {w w' : World} {a : Address} (hp : w.state.Protected a)
    {b : Address} {v : U256} (h : w.subtractBalance b v = some w') : AccountKept a w w' := by
  unfold World.subtractBalance at h
  cases hs : w.state.subtractBalance b v with
  | none => rw [hs] at h; cases h
  | some st =>
    simp only [hs] at h
    cases h
    rw [(State.of_subtractBalance hs).2]
    exact World.setBalance_kept hp b _

/-! ## A generic walk over one step

The proofs of J1 and J2 share one walk through `step`'s instruction bodies, adapted from Jaune's
own canonicality walk (`Jaune.MessageCall.Canonical`): a relation `R` on the world's state and
transient storage, closed under the writes a frame at `ctx.recipient` can make when it is not
static, holds of every state a step stops in or returns. -/

/-- The walk invariant: `R` of a state's world. -/
abbrev WK (R : State → TransientStorage → Prop) (s : Frame.State) : Prop :=
  R s.world.state s.world.transientStorage

/-- `R` is closed under every world write of a non-static frame at `ctx.recipient`. -/
structure Closed (R : State → TransientStorage → Prop) (ctx : CallContext) : Prop where
  storage : ctx.isStatic = false → ∀ st τ k v, R st τ → R (st.setStorageValue ctx.recipient k v) τ
  transient : ctx.isStatic = false → ∀ st τ k v, R st τ → R st (τ.setStorageValue ctx.recipient k v)
  nonce : ctx.isStatic = false → ∀ st τ, R st τ → R (st.incrementNonce ctx.recipient) τ
  balance : ctx.isStatic = false → ∀ st τ b v, R st τ → R (st.setBalance b v) τ
  present : ctx.isStatic = false → ∀ st τ b v, R st τ → R (st.setPresent b ((st.get b).withBalance v)) τ

section Walks

variable {R : State → TransientStorage → Prop}

theorem wk_liftMachine {ε : Type} {s : Frame.State} (h : WK R s)
    (f : Machine → Except (ε × Machine) Machine) : Walk (WK R) (WK R) (s.liftMachine f) := by
  unfold Frame.State.liftMachine
  split <;> exact h

theorem wk_liftMachineValue {ε α : Type} {s : Frame.State} (h : WK R s)
    (f : Machine → Except (ε × Machine) (α × Machine)) :
    Walk (WK R) (fun p => WK R p.2) (s.liftMachineValue f) := by
  unfold Frame.State.liftMachineValue
  split <;> exact h

theorem wk_push (x : U256) {s : Frame.State} (h : WK R s) : Walk (WK R) (WK R) (s.push x) :=
  wk_liftMachine h _
theorem wk_pop {s : Frame.State} (h : WK R s) : Walk (WK R) (fun p => WK R p.2) (s.pop) :=
  wk_liftMachineValue h _
theorem wk_chargeGas (cost : Nat) {s : Frame.State} (h : WK R s) :
    Walk (WK R) (WK R) (s.chargeGas cost) := wk_liftMachine h _
theorem wk_chargeStateGas (amount : Nat) {s : Frame.State} (h : WK R s) :
    Walk (WK R) (WK R) (s.chargeStateGas amount) := wk_liftMachine h _
theorem wk_popToNat {s : Frame.State} (h : WK R s) : Walk (WK R) (fun p => WK R p.2) (s.popToNat) :=
  wk_liftMachineValue h _
theorem wk_popToAddress {s : Frame.State} (h : WK R s) :
    Walk (WK R) (fun p => WK R p.2) (s.popToAddress) := wk_liftMachineValue h _
theorem wk_popList (k : Nat) {s : Frame.State} (h : WK R s) :
    Walk (WK R) (fun p => WK R p.2) (s.popList k) := wk_liftMachineValue h _
theorem wk_pushItem (x : U256) (cost : Nat) {s : Frame.State} (h : WK R s) :
    Walk (WK R) (WK R) (s.pushItem x cost) := wk_liftMachine h _
theorem wk_applyUnary (f : U256 → U256) (cost : Nat) {s : Frame.State} (h : WK R s) :
    Walk (WK R) (WK R) (s.applyUnary f cost) := wk_liftMachine h _
theorem wk_applyBinary (f : U256 → U256 → U256) (cost : Nat) {s : Frame.State} (h : WK R s) :
    Walk (WK R) (WK R) (s.applyBinary f cost) := wk_liftMachine h _
theorem wk_applyTernary (f : U256 → U256 → U256 → U256) (cost : Nat) {s : Frame.State}
    (h : WK R s) : Walk (WK R) (WK R) (s.applyTernary f cost) := wk_liftMachine h _

/-- `assertDynamic` passes only in a non-static frame. -/
theorem wk_assertDynamic (ctx : CallContext) {s : Frame.State} (h : WK R s) :
    Walk (WK R) (fun _ => ctx.isStatic = false) (s.assertDynamic ctx) := by
  unfold Frame.State.assertDynamic Except.assert
  split
  · rename_i hc
    cases hs : ctx.isStatic
    · rfl
    · rw [hs] at hc; exact absurd hc (by decide)
  · exact h

theorem accessDelegation_world (rules : ForkRules) (s : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules s a).2.2.2.2.world = s.world := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem completeDelegation_world (s : Frame.State) (b : Bool) (a : Address) :
    (completeDelegationAccess s b a).2.world = s.world := by
  cases b <;> rfl

theorem wk_accessDelegation {s : Frame.State} (h : WK R s) (rules : ForkRules) (a : Address) :
    WK R (ForkRules.accessDelegation rules s a).2.2.2.2 := by
  unfold WK
  rw [accessDelegation_world]
  exact h

theorem wk_completeDelegation {s : Frame.State} (h : WK R s) (b : Bool) (a : Address) :
    WK R (completeDelegationAccess s b a).2 := by
  unfold WK
  rw [completeDelegation_world]
  exact h

theorem wk_incrementNonce {ctx : CallContext} (hR : Closed R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} (h : WK R s) : WK R (s.incrementNonce ctx.recipient) :=
  hR.nonce hns _ _ h

theorem wk_setBalance {ctx : CallContext} (hR : Closed R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} (h : WK R s) (b : Address) (v : U256) : WK R (s.setBalance b v) :=
  hR.balance hns _ _ b v h

theorem wk_addBalance {ctx : CallContext} (hR : Closed R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} (h : WK R s) (b : Address) (v : U256) : WK R (s.addBalance b v) :=
  hR.balance hns _ _ b _ h

theorem wk_subtractBalance {ctx : CallContext} (hR : Closed R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} {w : World} (h : WK R s) {b : Address} {v : U256}
    (ht : s.world.subtractBalance b v = some w) : WK R (s.withWorld w) := by
  unfold World.subtractBalance at ht
  cases hs : s.world.state.subtractBalance b v with
  | none => rw [hs] at ht; cases ht
  | some st =>
    simp only [hs] at ht
    cases ht
    show R st _
    rw [(State.of_subtractBalance hs).2]
    exact hR.balance hns _ _ b _ h

theorem wk_creditBeneficiary {ctx : CallContext} (hR : Closed R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} (h : WK R s) (rules : ForkRules) (b : Address) (v : U256) :
    WK R (s.creditBeneficiary rules b v) := by
  unfold Frame.State.creditBeneficiary
  split
  · exact hR.balance hns _ _ b _ h
  · exact hR.present hns _ _ b _ h

theorem wk_applyStoreTouch {ctx : CallContext} (hR : Closed R ctx) (rules : ForkRules)
    (touch : StoreTouch) {s : Frame.State} (h : WK R s)
    (hw : touch.write ≠ none → ctx.isStatic = false) :
    WK R (s.applyStoreTouch rules ctx.recipient touch) := by
  rcases touch with ⟨readStorage, warmKey, newRefund, readAccount, write⟩
  revert hw
  have hp : WK R
      (let s := match readStorage with | none => s | some k => s.recordStorageRead rules ctx.recipient k
       let s := match warmKey with | none => s | some k => s.addAccessedStorageKey ctx.recipient k
       let s := match newRefund with | none => s | some r => s.withRefund r
       if readAccount then s.recordAccountRead rules ctx.recipient else s) := by
    rcases readStorage with _ | k <;> rcases warmKey with _ | k' <;> rcases newRefund with _ | r <;>
      cases readAccount <;> exact h
  intro hw
  unfold Frame.State.applyStoreTouch
  dsimp only at hp ⊢
  rcases write with _ | ⟨k, v⟩ | ⟨k, v⟩
  · exact hp
  · exact hR.storage (hw (fun hc => nomatch hc)) _ _ _ _ hp
  · exact hR.transient (hw (fun hc => nomatch hc)) _ _ _ _ hp

end Walks

local macro "wk_leaf" : tactic => `(tactic| first
  | assumption
  | (with_reducible apply wk_incrementNonce <;> assumption)
  | (solve | simp only [WK, accessDelegation_world, completeDelegation_world,
      Frame.State.addAccessedAddress, Frame.State.recordAccountRead, Frame.State.withTrail,
      Frame.State.withSubstate] at * <;> assumption)
  | exact True.intro)

open Lean Elab Tactic Meta in
/-- Carry `WK R` across the primitive at the head of a bind (Jaune's `canonical_primitive`). -/
elab "wk_primitive" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOf ``Walk do throwError "expected a state walk"
  let x := target.appArg!.headBeta
  let bound := x.isAppOf ``Bind.bind
  let op := if bound then (x.getArg! 4).headBeta else x
  let some head := op.getAppFn.constName? | throwError "expected a primitive"
  if head == ``Frame.State.liftMachine && !bound then
    evalTactic (← `(tactic| exact wk_liftMachine (by wk_leaf) _))
    return
  let some (rule, arity, pair) :=
      (if head == ``Frame.State.push then some (``wk_push, 1, false)
      else if head == ``Frame.State.pop then some (``wk_pop, 0, true)
      else if head == ``Frame.State.chargeGas then some (``wk_chargeGas, 1, false)
      else if head == ``Frame.State.chargeStateGas then some (``wk_chargeStateGas, 1, false)
      else if head == ``Frame.State.popToNat then some (``wk_popToNat, 0, true)
      else if head == ``Frame.State.popToAddress then some (``wk_popToAddress, 0, true)
      else if head == ``Frame.State.popList then some (``wk_popList, 1, true)
      else if head == ``Frame.State.pushItem then some (``wk_pushItem, 2, false)
      else if head == ``Frame.State.applyUnary then some (``wk_applyUnary, 2, false)
      else if head == ``Frame.State.applyBinary then some (``wk_applyBinary, 2, false)
      else if head == ``Frame.State.applyTernary then some (``wk_applyTernary, 2, false)
      else if head == ``Frame.State.assertDynamic then some (``wk_assertDynamic, 1, false)
      else if head == ``Except.assert then some (``Walk.assert, 0, false)
      else none : Option (Name × Nat × Bool))
    | throwError "expected a machine or state operation"
  let rule := mkIdent rule
  let fact ← match arity with
    | 0 => `($rule (by wk_leaf))
    | 1 => `($rule _ (by wk_leaf))
    | _ => `($rule _ _ (by wk_leaf))
  let combinator := mkIdent (if bound then ``Walk.bind else ``Walk.mono)
  if pair then
    evalTactic (← `(tactic| (refine $combinator $fact ?_; intro ⟨_, _⟩ _; try dsimp only at *)))
  else
    evalTactic (← `(tactic| (refine $combinator $fact ?_; intro _ _; try dsimp only at *)))

local macro "wk_walk" : tactic => `(tactic| repeat' first
  | wk_primitive
  | simp only [Walk.ok_iff, Walk.error_iff]
  | wk_leaf
  | dsimp only
  | split)

section Step

variable {R : State → TransientStorage → Prop}

theorem Family.run_wk (f : Family) {x : Frame.Running} (hR : Closed R x.context)
    (h : WK R x.state) : Walk (WK R) (WK R) (f.step x) := by
  cases f with
  | word row => exact wk_liftMachine h _
  | shuffle row => exact wk_liftMachine h _
  | memory row => exact wk_liftMachine h _
  | log row =>
    have hk := Frame.State.liftLog_keeps x.state (row.step x.context x.state.machine)
    show Walk _ _ (x.state.liftLog (row.step x.context x.state.machine))
    revert hk
    generalize x.state.liftLog (row.step x.context x.state.machine) = r
    intro hk
    cases r with
    | error p =>
      obtain ⟨e, s'⟩ := p
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
    | ok s' =>
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
  | read row =>
    have hk := Frame.State.liftRead_keeps x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) x.state
    show Walk _ _ (x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView))
    revert hk
    generalize x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) = r
    intro hk
    cases r with
    | error p =>
      obtain ⟨e, s'⟩ := p
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
    | ok s' =>
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
  | store kind =>
    cases kind with
    | persistent =>
      show Walk _ _ (x.state.liftStore _ _ _)
      unfold Frame.State.liftStore
      split
      · rename_i e m touch hs
        exact wk_applyStoreTouch hR _ _ h (fun hn => absurd (SstoreRow.step_error hs).2.2.2.2.2.1 hn)
      · rename_i m touch hs
        exact wk_applyStoreTouch hR _ _ h (fun _ => (SstoreRow.step_ok hs).choose_spec.choose_spec.choose_spec.1)
    | transient =>
      show Walk _ _ (x.state.liftStore _ _ _)
      unfold Frame.State.liftStore
      split
      · rename_i e m touch hs
        exact wk_applyStoreTouch hR _ _ h (fun hn => by
          rw [(TstoreRow.step_error hs).2.2.2.2.2] at hn; exact absurd rfl hn)
      · rename_i m touch hs
        exact wk_applyStoreTouch hR _ _ h (fun _ => (TstoreRow.step_ok hs).choose_spec.choose_spec.choose_spec.2.1)

theorem JumpOp.runCore_wk (pc : Nat) (ctx : CallContext) {s : Frame.State} (h : WK R s)
    (op : Jaune.JumpOp) : Walk (WK R) (fun p => WK R p.2) (JumpOp.stepCore pc ctx s op) := by
  cases op <;> simp only [JumpOp.stepCore] <;> wk_walk

/-- An exit's state satisfies `WK R` (a fault has none). -/
def ExitWK (R : State → TransientStorage → Prop) : Except Fault Frame.Exit → Prop
  | .error _ => True
  | .ok e => WK R e.state

theorem catchHalt_wk {body : Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)}
    (h : Walk (WK R) (ExitWK R) body) : ExitWK R (Frame.Exit.catchHalt body) := by
  cases body with
  | error e => cases e; exact h
  | ok result => exact h

theorem selfdestructRefund_wk {s : Frame.State} (h : WK R s) (rules : ForkRules) (p : Prop)
    [Decidable p] (a : Address) : WK R ((s.addSelfDestruct a).creditSelfdestructRefund rules p) := by
  unfold Frame.State.creditSelfdestructRefund
  split <;> exact h

theorem selfdestruct_wk (ctx : CallContext) (hR : Closed R ctx) {s : Frame.State} (h : WK R s) :
    ExitWK R (HaltOp.step ctx s .selfdestruct) := by
  cases hs : ctx.block.rules.stateGas with
  | none =>
    simp only [HaltOp.step, hs]
    apply catchHalt_wk
    refine Walk.bind (wk_liftMachineValue h _) ?_
    rintro ⟨donee, t⟩ ht
    cases ctx.block.rules.access <;> simp only
    all_goals repeat' split
    all_goals
      refine Walk.bind (wk_liftMachine (by exact ht) _) ?_
      intro u hu
      refine Walk.bind (wk_assertDynamic ctx hu) ?_
      intro _ hns
      unfold Frame.State.subtractBalance
      cases hb : u.world.subtractBalance ctx.recipient _ with
      | none => trivial
      | some w =>
        simp only [Option.map]
        have hw : WK R (u.withWorld w) := wk_subtractBalance hR hns hu hb
        split
        · exact selfdestructRefund_wk
            (wk_setBalance hR hns (wk_creditBeneficiary hR hns hw _ _ _) _ _) _ _ _
        · exact wk_creditBeneficiary hR hns hw _ _ _
  | some state =>
    simp only [HaltOp.step, hs]
    apply catchHalt_wk
    refine Walk.bind (wk_assertDynamic ctx h) ?_
    intro _ hns
    refine Walk.bind (wk_liftMachineValue h _) ?_
    rintro ⟨donee, t⟩ ht
    refine Walk.bind (Walk.assert (H := WK R) ht) ?_
    intro _ _
    split <;> refine Walk.bind (wk_liftMachine (by exact ht) _) ?_ <;>
      intro u hu <;> refine Walk.bind (wk_liftMachine hu _) ?_ <;> intro v hv
    all_goals
      unfold Frame.State.subtractBalance
      cases hb : v.world.subtractBalance ctx.recipient _ with
      | none => trivial
      | some w =>
        simp only [Option.map]
        have hw : WK R (v.withWorld w) := wk_subtractBalance hR hns hv hb
        unfold Frame.State.emitTransferLog
        repeat' split
        all_goals exact wk_addBalance hR hns hw _ _

theorem HaltOp.run_wk (ctx : CallContext) (hR : Closed R ctx) {s : Frame.State} (hs : WK R s)
    (op : Jaune.HaltOp) {e : Frame.Exit} (h : HaltOp.step ctx s op = .ok e) : WK R e.state := by
  suffices hp : ExitWK R (HaltOp.step ctx s op) by rw [h] at hp; exact hp
  cases op with
  | stop => exact hs
  | selfdestruct => exact selfdestruct_wk _ hR hs
  | revert | return_ => apply catchHalt_wk; wk_walk

/-- What a message operation's outcome satisfies: every halt and finished state, and a spawned
child's checkpoint. -/
def OutcomeWK (R : State → TransientStorage → Prop) : MessageOp.Outcome → Prop
  | .done x => Walk (WK R) (WK R) x
  | .spawn child _ => WK R child.checkpoint

theorem OutcomeWK.ofExcept {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk (WK R) (OutcomeWK R) x) : OutcomeWK R (MessageOp.Outcome.ofExcept x) := by
  cases x <;> exact h

theorem pushZero_wk {s : Frame.State} (h : WK R s) :
    Walk (WK R) (OutcomeWK R) (do
      let t ← s.push 0
      return .done (.ok t)) := by
  refine Walk.bind (wk_liftMachine h _) ?_
  intro t ht
  exact ht

theorem prepareCall.step_wk (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) (code : ByteArray) (disablePrecompiles : Bool)
    (h : WK R s) :
    OutcomeWK R (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · apply OutcomeWK.ofExcept
    exact pushZero_wk h
  · exact h

theorem prepareCallAmsterdam.step_wk (ctx : CallContext) (state : StateGasRules)
    (s : Frame.State) (gas reservoir : Nat) (value : U256) (caller target codeAddress : Address)
    (transfersValue isStaticcall : Bool) (inputIndex inputSize outputIndex outputSize : Nat)
    (code : ByteArray) (disablePrecompiles newAccountCharged insufficientBalance : Bool)
    (h : WK R s) :
    OutcomeWK R (prepareCallAmsterdam.step ctx state
      s gas reservoir value caller target codeAddress transfersValue isStaticcall inputIndex
      inputSize outputIndex outputSize code disablePrecompiles newAccountCharged insufficientBalance) := by
  unfold prepareCallAmsterdam.step
  split
  · apply OutcomeWK.ofExcept
    cases newAccountCharged <;> exact pushZero_wk h
  · exact h

theorem prepareCreate.step_wk (ctx : CallContext) (hR : Closed R ctx) (s : Frame.State)
    (endowment : U256) (address : Address) (offset size : Nat) (h : WK R s) :
    OutcomeWK R (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply OutcomeWK.ofExcept
  refine Walk.bind (Walk.assert (H := WK R) h) ?_
  intro _ _
  refine Walk.bind (wk_assertDynamic ctx h) ?_
  intro _ hns
  dsimp only
  split
  · exact pushZero_wk h
  · split
    · exact pushZero_wk (wk_incrementNonce hR hns h)
    · exact wk_incrementNonce hR hns h

theorem prepareCreateAmsterdam.step_wk (ctx : CallContext) (hR : Closed R ctx)
    (hns : ctx.isStatic = false) (rules : StateGasRules) (s : Frame.State) (endowment : U256)
    (address : Address) (offset size : Nat) (h : WK R s) :
    OutcomeWK R (prepareCreateAmsterdam.step ctx rules s endowment address offset size) := by
  unfold prepareCreateAmsterdam.step
  apply OutcomeWK.ofExcept
  dsimp only
  split
  · exact pushZero_wk h
  · split
    · refine Walk.bind (wk_chargeStateGas _ (by exact h)) ?_
      intro t ht
      split
      · exact pushZero_wk (wk_incrementNonce hR hns ht)
      · exact wk_incrementNonce hR hns ht
    · simp only [bind, Except.bind]
      split
      · exact pushZero_wk (wk_incrementNonce hR hns h)
      · exact wk_incrementNonce hR hns h

theorem bind_ok' {ε α β : Type} (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a := rfl

local macro "wk_message " name:ident " for " op:term : command =>
  `(theorem $name (ctx : CallContext) (hR : Closed R ctx) (s : Frame.State)
      (h : WK R s) : OutcomeWK R (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step]
    repeat' first
      | wk_primitive
      | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
      | (with_reducible apply OutcomeWK.ofExcept)
      | (solve | wk_leaf)
      | simp only [bind_ok']
      | dsimp only
      | split
    all_goals first
      | (apply prepareCall.step_wk <;> wk_leaf)
      | (apply prepareCallAmsterdam.step_wk <;> wk_leaf)
      | (apply prepareCreate.step_wk <;> wk_leaf)
      | (apply prepareCreateAmsterdam.step_wk <;> wk_leaf))

wk_message message_call_wk for .call
wk_message message_callcode_wk for .callcode
wk_message message_delegatecall_wk for .delegatecall
wk_message message_staticcall_wk for .staticcall
wk_message message_create_wk for .create
wk_message message_create2_wk for .create2

theorem MessageOp.step_wk (ctx : CallContext) (hR : Closed R ctx) (s : Frame.State) (h : WK R s)
    (op : Jaune.MessageOp) : OutcomeWK R (MessageOp.step ctx s op) := by
  cases op with
  | call => exact message_call_wk _ hR _ h
  | callcode => exact message_callcode_wk _ hR _ h
  | delegatecall => exact message_delegatecall_wk _ hR _ h
  | staticcall => exact message_staticcall_wk _ hR _ h
  | create => exact message_create_wk _ hR _ h
  | create2 => exact message_create2_wk _ hR _ h

/-- What a step's outcome satisfies. -/
def StepWK (R : State → TransientStorage → Prop) : Step → Prop
  | .next _ s => WK R s
  | .exit e => WK R e.state
  | .spawn child _ _ => WK R child.checkpoint

theorem Step.ofHalt_wk {pc : Nat} {x} (h : Walk (WK R) (WK R) x) : StepWK R (Step.ofHalt pc x) := by
  cases x with
  | error e => cases e; exact h
  | ok _ => exact h

theorem MessageOp.Outcome.toStep_wk {pc : Nat} {o : MessageOp.Outcome} (h : OutcomeWK R o) :
    StepWK R (o.toStep pc) := by
  cases o with
  | done _ => exact Step.ofHalt_wk h
  | spawn _ _ => exact h

theorem NextOp.step_wk {r : Frame.Running} (hR : Closed R r.context) (h : WK R r.state)
    (op : Jaune.NextOp) : StepWK R (NextOp.step r op) := by
  cases op with
  | plain p => exact Step.ofHalt_wk (Family.run_wk (PlainOp.family p) (x := ⟨r.pc, r.context, r.state⟩) hR h)
  | message m => exact MessageOp.Outcome.toStep_wk (MessageOp.step_wk _ hR _ h m)
  | push xs _ => exact Step.ofHalt_wk (Family.run_wk _ hR h)
  | dupn imm | swapn imm | exchange imm => exact Step.ofHalt_wk (Family.run_wk _ hR h)

/-- **The step walk.** Every outcome of a step satisfies `R`, for `R` closed under the frame's
writes. -/
theorem step_wk {r : Frame.Running} (hR : Closed R r.context) (h : WK R r.state) {out : Step}
    (hs : step r = .ok out) : StepWK R out := by
  unfold step at hs
  split at hs
  · cases hs; exact h
  · cases hs; exact NextOp.step_wk hR h _
  · rename_i j _
    have hj := JumpOp.runCore_wk r.pc r.context h j
    unfold JumpOp.step at hs
    split at hs
    · rename_i p he; rw [he] at hj; cases hs; cases p; exact hj
    · rename_i pc s he; rw [he] at hj; cases hs; exact hj
  · rename_i op _
    cases he : HaltOp.step r.context r.state op with
    | error f => rw [he] at hs; cases hs
    | ok exit => rw [he] at hs; cases hs; exact HaltOp.run_wk _ hR h op he

end Step

/-! ## J1 -/

/-- J1's walk relation: the account `a` kept against `w₀`. -/
def KeptRel (a : Address) (w₀ : World) (st : State) (τ : TransientStorage) : Prop :=
  AccountKept a w₀ ⟨st, τ, .emptyWithCapacity⟩

theorem keptRel_iff {a : Address} {w₀ : World} {s : Frame.State} :
    WK (KeptRel a w₀) s ↔ AccountKept a w₀ s.world :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

/-- J1's relation is closed under the writes of a frame whose recipient is not `a`. -/
theorem keptRel_closed {a : Address} {w₀ : World} (hp : w₀.state.Protected a) {ctx : CallContext}
    (hr : ctx.recipient ≠ a) : Closed (KeptRel a w₀) ctx where
  storage _ st τ k v h := by
    have hg := State.setStorageValue_get_ne st hr k v
    exact ⟨by rw [hg]; exact h.1, h.2, by rw [hg]; exact h.3, by rw [hg]; exact h.4⟩
  transient _ st τ k v h :=
    ⟨h.1, (TransientStorage.getD_setStorageValue_ne τ hr k v).trans h.2, h.3, h.4⟩
  nonce _ st τ h := by
    have hg : (st.incrementNonce ctx.recipient).get a = st.get a := State.get_writeAccount_ne _ _ hr _
    exact ⟨by rw [hg]; exact h.1, h.2, by rw [hg]; exact h.3, by rw [hg]; exact h.4⟩
  balance _ st τ b v h := by
    have hpst : st.Protected a := AccountKept.prot (w' := ⟨st, τ, .emptyWithCapacity⟩) h hp
    have hb := State.setBalance_get_protected hpst b v
    exact ⟨hb.1.trans h.1, h.2, hb.2.1.trans h.3, hb.2.2.trans h.4⟩
  present _ st τ b v h := by
    have hg : ((st.setPresent b ((st.get b).withBalance v)).get a).storage = (st.get a).storage ∧
        ((st.setPresent b ((st.get b).withBalance v)).get a).code = (st.get a).code ∧
        ((st.setPresent b ((st.get b).withBalance v)).get a).nonce = (st.get a).nonce := by
      by_cases hb : b = a
      · subst hb; rw [State.get_setPresent_self]; exact ⟨rfl, rfl, rfl⟩
      · rw [State.get_setPresent_ne _ hb]; exact ⟨rfl, rfl, rfl⟩
    exact ⟨hg.1.trans h.1, h.2, hg.2.1.trans h.3, hg.2.2.trans h.4⟩

/-- **J1, one step.** -/
theorem step_keeps : StepKeepsStatement := by
  intro a r out hr hp hs
  have h := step_wk (R := KeptRel a r.state.world) (keptRel_closed hp hr)
    (keptRel_iff.mpr (AccountKept.refl a _)) hs
  cases out with
  | next pc s => exact keptRel_iff.mp h
  | exit e => exact keptRel_iff.mp h
  | spawn child p pc => exact keptRel_iff.mp h

/-- A creation's set-up at `b ≠ a` keeps `a`. -/
theorem createSetUp_kept {w : World} {a b : Address} (hb : b ≠ a) : AccountKept a w (w.createSetUp b) := by
  have h1 : (w.state.setStorage b .empty).get a = w.state.get a := State.get_writeAccount_ne _ _ hb _
  have h2 : ((w.state.setStorage b .empty).incrementNonce b).get a = w.state.get a :=
    (State.get_writeAccount_ne _ _ hb _).trans h1
  exact AccountKept.of_get h2 rfl

/-- A value transfer keeps a protected account. -/
theorem transfer_kept {m : Message} {w w' : World} {a : Address} (hp : w.state.Protected a)
    (h : m.transfer w = .ok w') : AccountKept a w w' := by
  unfold Message.transfer at h
  split at h
  · split at h
    · cases h
    · rename_i w1 h1
      cases h
      have k1 := World.subtractBalance_kept hp h1
      exact k1.trans (World.addBalance_kept (k1.prot hp) _ _)
  · cases h; exact AccountKept.refl a w

/-- A precompile's exit is on its running frame's world. -/
theorem runPrecompile_world {run : Frame.Running} (b : Address) {e : Frame.Exit}
    (h : runPrecompile run b = .ok e) : e.state.world = run.state.world := by
  unfold runPrecompile Frame.Exit.ofPrecompileResult at h
  split at h
  · cases h; rfl
  · split at h <;> cases h <;> rfl

/-- A successful settlement keeps `a` from the exit world unless it deposits code at `a`; a
call's settlement keeps the exit world itself. -/
theorem settle_world {f : Frame} {e : Frame.Exit} {out : Bytes} {gas : Nat} {meters : StateGasMeter}
    {w : World} {sub : Substate} {trail : Trail}
    (h : settle f e = .ok (.success out gas meters w sub trail)) :
    (f.message.kind = .call → w = e.state.world) ∧
      ∀ a, (f.message.kind = .call ∨ f.message.context.recipient ≠ a) → AccountKept a e.state.world w := by
  cases e with
  | reverted o st => simp only [settle] at h; cases h
  | halted r st => simp only [settle] at h; cases h
  | finished o st =>
    simp only [settle] at h
    split at h
    · rename_i hk
      cases h
      exact ⟨fun _ => rfl, fun a _ => AccountKept.refl a _⟩
    · rename_i hk
      unfold depositCode at h
      cases hd : chargeDeposit f.message.context.block.rules o
          (Frame.State.recordTouch f.message.context.block.rules true f.message.context.recipient st) with
      | error p => rw [hd] at h; rcases p with ⟨_, _⟩; cases h
      | ok t =>
        rw [hd] at h
        cases h
        have ht := chargeDeposit_world hd
        refine ⟨fun hc => (by rw [hk] at hc; cases hc), fun a ha => ?_⟩
        have hne : f.message.context.recipient ≠ a := by
          rcases ha with ha | ha
          · rw [hk] at ha; cases ha
          · exact ha
        have hg : (t.world.state.setCode f.message.context.recipient ⟨⟨out⟩⟩).get a = t.world.state.get a :=
          State.get_writeAccount_ne _ _ hne _
        refine AccountKept.of_get ?_ ?_
        · show (t.world.state.setCode _ _).get a = st.world.state.get a
          rw [hg, ht]
          rfl
        · show t.world.transientStorage = st.world.transientStorage
          rw [ht]
          rfl

/-- **J1, entry.** -/
theorem enter_keeps : EnterKeepsStatement := by
  intro a f hp hk
  have hent : AccountKept a f.checkpoint.world f.enteredWorld := by
    unfold Frame.enteredWorld
    split
    · exact AccountKept.refl a _
    · rename_i hc
      rcases hk with hk | hk
      · rw [hk] at hc; cases hc
      · exact createSetUp_kept hk
  have hpe := hent.prot hp
  unfold enter enterWith
  dsimp only
  split
  · exact ⟨fun _ h => (nomatch h), fun _ _ _ _ _ _ h => (nomatch h)⟩
  · rename_i world hw
    have hkw := hent.trans (transfer_kept hpe hw)
    refine ⟨?_, ?_⟩
    · intro cr hcr
      split at hcr
      · split at hcr
        · cases hcr
        · cases hcr; exact hkw
      · cases hcr; exact hkw
    · intro out gas meters w sub trail hd
      split at hd
      · split at hd
        · rename_i b _ _
          cases he : runPrecompile (Frame.entered f f.startState world) b with
          | error fault => rw [he] at hd; cases hd
          | ok e =>
            rw [he] at hd
            have hew := runPrecompile_world b he
            simp only [Frame.Entry.done.injEq] at hd
            have hs := (settle_world hd).2 a hk
            rw [runPrecompile_world b he] at hs
            exact hkw.trans hs
        · cases hd
      · cases hd

/-! ## J11 -/

/-- What J11 says of a message operation's outcome. -/
def CreateFreshPost (ctx : CallContext) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.kind = .create →
      (f.checkpoint.world.state.get f.message.context.recipient).code.size = 0 ∧
        ((f.checkpoint.world.state.get f.message.context.recipient).nonce = 0 ∨
          f.message.context.recipient = ctx.recipient)

theorem walkAny' {α β : Type} {P : β → Prop} {x : Except (ExceptionalHalt × Frame.State) α}
    {k : α → Except (ExceptionalHalt × Frame.State) β}
    (h : ∀ a, Walk (fun _ => True) P (k a)) : Walk (fun _ => True) P (x >>= k) := by
  cases x with
  | error e => trivial
  | ok a => exact h a

theorem createFresh_ofExcept {ctx : CallContext} {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk (fun _ => True) (CreateFreshPost ctx) x) : CreateFreshPost ctx (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error p => trivial
  | ok o => exact hx

theorem prepareCall_fresh (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) (code : ByteArray) (disablePrecompiles : Bool) :
    CreateFreshPost ctx (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · apply createFresh_ofExcept
    exact walkAny' fun _ => trivial
  · intro hk; cases hk

theorem prepareCallAmsterdam_fresh (ctx : CallContext) (state : StateGasRules)
    (s : Frame.State) (gas reservoir : Nat) (value : U256) (caller target codeAddress : Address)
    (transfersValue isStaticcall : Bool) (inputIndex inputSize outputIndex outputSize : Nat)
    (code : ByteArray) (disablePrecompiles newAccountCharged insufficientBalance : Bool) :
    CreateFreshPost ctx (prepareCallAmsterdam.step ctx state
      s gas reservoir value caller target codeAddress transfersValue isStaticcall inputIndex
      inputSize outputIndex outputSize code disablePrecompiles newAccountCharged insufficientBalance) := by
  unfold prepareCallAmsterdam.step
  split
  · apply createFresh_ofExcept
    exact walkAny' fun _ => trivial
  · intro hk; cases hk

theorem prepareCreate_fresh (ctx : CallContext) (s : Frame.State) (endowment : U256)
    (address : Address) (offset size : Nat) :
    CreateFreshPost ctx (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply createFresh_ofExcept
  refine walkAny' fun _ => ?_
  refine walkAny' fun _ => ?_
  dsimp only
  split
  · exact walkAny' fun _ => trivial
  · split
    · exact walkAny' fun _ => trivial
    · rename_i hc
      intro _
      rw [not_or, not_not, not_not] at hc
      exact ⟨hc.2, .inl hc.1⟩

theorem prepareCreateAmsterdam_fresh (ctx : CallContext) (rules : StateGasRules)
    (s : Frame.State) (endowment : U256) (address : Address) (offset size : Nat) :
    CreateFreshPost ctx (prepareCreateAmsterdam.step ctx rules s endowment address offset size) := by
  have tail : ∀ t u : Frame.State, u.world = t.world →
      ¬ ((t.account address).nonce ≠ 0 ∨ (t.account address).code.size ≠ 0) →
      ((u.incrementNonce ctx.recipient).world.state.get address).code.size = 0 ∧
        (((u.incrementNonce ctx.recipient).world.state.get address).nonce = 0 ∨
          address = ctx.recipient) := by
    intro t u hu hc
    show ((Jaune.State.incrementNonce u.world.state ctx.recipient).get address).code.size = 0 ∧
      (((Jaune.State.incrementNonce u.world.state ctx.recipient).get address).nonce = 0 ∨
        address = ctx.recipient)
    rw [hu]
    rw [not_or, not_not, not_not] at hc
    refine ⟨by rw [State.incrementNonce_get_code]; exact hc.2, ?_⟩
    by_cases he : address = ctx.recipient
    · exact .inr he
    · left
      rw [show (Jaune.State.incrementNonce t.world.state ctx.recipient).get address =
        t.world.state.get address from State.get_writeAccount_ne _ _ (Ne.symm he) _]
      exact hc.1
  unfold prepareCreateAmsterdam.step
  apply createFresh_ofExcept
  dsimp only
  split
  · exact walkAny' fun _ => trivial
  · have jp : ∀ u : Frame.State, Walk (fun _ => True) (CreateFreshPost ctx)
        (match u.withholdCreateGas with
        | (createGas, s_2) =>
          if (s_2.account address).nonce ≠ 0 ∨ (s_2.account address).code.size ≠ 0 then do
            let s ← Frame.State.push 0 (s_2.incrementNonce ctx.recipient)
            pure (MessageOp.Outcome.done (Except.ok s))
          else
            match s_2.drainStateGasReservoir with
            | (reservoir, s_3) =>
              pure (MessageOp.Outcome.spawn
                { message := { createMessage ctx createGas endowment address
                    (s.memory.data.sliceD offset size 0) with stateGasGrant := reservoir },
                  checkpoint := s_3.incrementNonce ctx.recipient }
                ⟨.create address, decide (((Frame.State.recordAccountRead ctx.block.rules address
                  ((Frame.State.recordAccountRead ctx.block.rules ctx.recipient
                    (s.withReturnData [])).addAccessedAddress address)).account address).isEmpty)⟩)) := by
      intro u
      split
      split
      · exact walkAny' fun _ => trivial
      · rename_i hc
        split
        rename_i hd
        intro _
        exact tail _ _ (congrArg (fun p : Nat × Frame.State => p.2.world) hd).symm hc
    split
    · exact walkAny' fun u => jp u
    · exact walkAny' fun u => jp u

local macro "fresh_walk" : tactic => `(tactic| repeat' (first
  | (with_reducible apply walkAny'; intro a; try (guard_hyp a : _ × _; rcases a with ⟨_, _⟩); try dsimp only)
  | (exact prepareCall_fresh ..)
  | (exact prepareCallAmsterdam_fresh ..)
  | (exact prepareCreate_fresh ..)
  | (exact prepareCreateAmsterdam_fresh ..)
  | (with_reducible apply createFresh_ofExcept)
  | (exact (trivial : True))
  | trivial
  | split))

theorem MessageOp.step_fresh (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp) :
    CreateFreshPost ctx (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step]
  all_goals fresh_walk

/-- **J11, in a frame.** -/
theorem create_fresh : CreateFreshStatement := by
  intro r child p pc hs hk
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have h := MessageOp.step_fresh r.context r.state x
  rw [hx] at h
  exact h hk

/-! ## J1 across a whole first transition, and at a return boundary -/

/-- The world a caller resumes on after its child's result: the result's world on success, the
saved checkpoint's otherwise. -/
def afterWorld (saved : Frame.State) : Frame.Result → World
  | .success _ _ _ w _ _ => w
  | _ => saved.world

theorem resume_world {rules : ForkRules} {p : Pending} {saved : Frame.State} {r : Frame.Result} {x}
    (h : resume rules p saved r = .ok x) :
    Walk (fun t => t.world = afterWorld saved r) (fun t => t.world = afterWorld saved r) x := by
  cases r <;>
  · unfold resume at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals cases h
    all_goals exact rfl

theorem resumeCaller_ok_world {rules : ForkRules} {child : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {s : Frame.State} (h : resumeCaller rules child p res = .ok s) :
    ∃ r, res = .ok r ∧ s.world = afterWorld child.checkpoint r := by
  unfold resumeCaller at h
  split at h
  · cases h
  · rename_i r
    split at h
    · cases h
    · cases h
    · rename_i st hr
      cases h
      exact ⟨r, rfl, resume_world hr⟩

theorem resumeCaller_error_world {rules : ForkRules} {child : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {e : Frame.Exit} (h : resumeCaller rules child p res = .error (.ok e)) :
    ∃ r, res = .ok r ∧ e.state.world = afterWorld child.checkpoint r := by
  unfold resumeCaller at h
  split at h
  · cases h
  · rename_i r
    split at h
    · cases h
    · rename_i reason st hr
      cases h
      exact ⟨r, rfl, resume_world hr⟩
    · cases h

/-- A creation child of a frame at `b ≠ a` never targets a protected `a`. -/
theorem spawn_kind_or {a : Address} {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hr : r.context.recipient ≠ a)
    (hp : child.checkpoint.world.state.Protected a) :
    child.message.kind = .call ∨ child.message.context.recipient ≠ a := by
  cases hk : child.message.kind with
  | call => exact .inl rfl
  | create =>
    right
    intro he
    obtain ⟨hc, hn⟩ := create_fresh r child p pc hs hk
    rw [he] at hc hn
    rcases hn with hn | hn
    · rcases hp with hp | hp
      · exact hp hn
      · exact hp hc
    · exact hr (hn ▸ rfl)

/-- **J1, the node form.** -/
theorem head_keeps : HeadKeepsStatement := by
  intro a n hr hp
  rcases n with ⟨r, out, t⟩
  dsimp only at hr hp
  cases t with
  | halt hs =>
    unfold HeadKeeps Frame.Run.Node.head; dsimp only
    intro e he
    subst he
    exact step_keeps a r (.exit e) hr hp hs
  | next hs rest =>
    unfold HeadKeeps Frame.Run.Node.head; dsimp only
    exact step_keeps a r _ hr hp hs
  | callDone hs he hres rest =>
    unfold HeadKeeps Frame.Run.Node.head; dsimp only
    have hck := step_keeps a r _ hr hp hs
    have hpc := hck.prot hp
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    rw [hw]
    cases res with
    | success o g m w sub tr =>
      exact hck.trans ((enter_keeps a _ hpc (spawn_kind_or hs hr hpc)).2 o g m w sub tr he)
    | revert => exact hck
    | halt => exact hck
  | callRan hs he run hres rest =>
    unfold HeadKeeps Frame.Run.Node.head; dsimp only
    have hck := step_keeps a r _ hr hp hs
    have hpc := hck.prot hp
    exact hck.trans ((enter_keeps a _ hpc (spawn_kind_or hs hr hpc)).1 _ he)
  | callDoneEnd hs he hres =>
    unfold HeadKeeps Frame.Run.Node.head; dsimp only
    intro e hout
    subst hout
    have hck := step_keeps a r _ hr hp hs
    have hpc := hck.prot hp
    obtain ⟨res, rfl, hw⟩ := resumeCaller_error_world hres
    rw [hw]
    cases res with
    | success o g m w sub tr =>
      exact hck.trans ((enter_keeps a _ hpc (spawn_kind_or hs hr hpc)).2 o g m w sub tr he)
    | revert => exact hck
    | halt => exact hck
  | callRanEnd hs he run hres =>
    unfold HeadKeeps Frame.Run.Node.head; dsimp only
    have hck := step_keeps a r _ hr hp hs
    have hpc := hck.prot hp
    exact hck.trans ((enter_keeps a _ hpc (spawn_kind_or hs hr hpc)).1 _ he)

/-- **J1, return boundary.** -/
theorem return_keeps : ReturnKeepsStatement := by
  intro a n f cr raw pc s hh
  rcases n with ⟨r, out, t⟩
  cases t <;> unfold Frame.Run.Node.head at hh <;> dsimp only at hh <;> cases hh
  rename_i hs he run hres rest
  obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
  refine ⟨fun e hraw hc hk => ?_, fun hc => ?_⟩
  · subst hraw
    obtain ⟨o, g, m, w, sub, tr, hsettle⟩ := Frame.settlementCommits_iff.mp hc
    rw [hsettle] at hres'
    cases hres'
    rw [hw]
    exact (settle_world hsettle).2 a hk
  · rw [hw]
    cases res with
    | success o g m w sub tr =>
      exfalso
      have : Frame.settlementCommits f raw = true :=
        Frame.settlementCommits_iff.mpr ⟨o, g, m, w, sub, tr, hres'⟩
      rw [this] at hc
      cases hc
    | revert => rfl
    | halt => rfl

/-! ## J2 -/

namespace ProtectedKept

theorem refl (w : World) : ProtectedKept w w := ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem prot {w w' : World} (h : ProtectedKept w w') {a : Address} (hp : w.state.Protected a) :
    w'.state.Protected a := by
  unfold State.Protected at hp ⊢
  rw [(h.2 a hp).2.1, (h.2 a hp).2.2]
  exact hp

theorem trans {w₁ w₂ w₃ : World} (h₁ : ProtectedKept w₁ w₂) (h₂ : ProtectedKept w₂ w₃) :
    ProtectedKept w₁ w₃ :=
  ⟨h₂.1.trans h₁.1, fun a hp =>
    let k₁ := h₁.2 a hp
    let k₂ := h₂.2 a (h₁.prot hp)
    ⟨k₂.1.trans k₁.1, k₂.2.1.trans k₁.2.1, k₂.2.2.trans k₁.2.2⟩⟩

theorem of_eq {w w' : World} (h : w' = w) : ProtectedKept w w' := h ▸ refl w

end ProtectedKept

/-- J2's walk relation. -/
def StaticRel (w₀ : World) (st : State) (τ : TransientStorage) : Prop :=
  ProtectedKept w₀ ⟨st, τ, .emptyWithCapacity⟩

theorem staticRel_iff {w₀ : World} {s : Frame.State} :
    WK (StaticRel w₀) s ↔ ProtectedKept w₀ s.world := Iff.rfl

/-- In a static frame no step write is reachable, so every relation is closed. -/
theorem closed_of_static {R : State → TransientStorage → Prop} {ctx : CallContext}
    (hst : ctx.isStatic = true) : Closed R ctx where
  storage h := by rw [hst] at h; cases h
  transient h := by rw [hst] at h; cases h
  nonce h := by rw [hst] at h; cases h
  balance h := by rw [hst] at h; cases h
  present h := by rw [hst] at h; cases h

/-- What a static frame's message operation can spawn: a static call. -/
def StaticSpawnPost (ctx : CallContext) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => ctx.isStatic = true → f.message.kind = .call ∧ f.message.context.isStatic = true

theorem staticSpawn_ofExcept {ctx : CallContext} {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk (fun _ => True) (StaticSpawnPost ctx) x) : StaticSpawnPost ctx (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error p => trivial
  | ok o => exact hx

theorem walk_of_all {α : Type} {P : α → Prop} (h : ∀ o, P o)
    {x : Except (ExceptionalHalt × Frame.State) α} : Walk (fun _ => True) P x := by
  cases x with
  | error e => trivial
  | ok o => exact h o

theorem assertDynamic_any (ctx : CallContext) (s : Frame.State) :
    Walk (fun _ => True) (fun _ => ctx.isStatic = false) (s.assertDynamic ctx) :=
  wk_assertDynamic (R := fun _ _ => True) ctx trivial

theorem staticSpawn_of_dynamic {ctx : CallContext} (hns : ctx.isStatic = false) (o : MessageOp.Outcome) :
    StaticSpawnPost ctx o := by
  cases o with
  | done => trivial
  | spawn f p => intro h; rw [hns] at h; cases h

theorem prepareCall_static (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) (code : ByteArray) (disablePrecompiles : Bool) :
    StaticSpawnPost ctx (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · apply staticSpawn_ofExcept
    exact walkAny' fun _ => trivial
  · intro h
    refine ⟨rfl, ?_⟩
    show (isStaticcall || ctx.isStatic) = true
    rw [h, Bool.or_true]

theorem prepareCallAmsterdam_static (ctx : CallContext) (state : StateGasRules)
    (s : Frame.State) (gas reservoir : Nat) (value : U256) (caller target codeAddress : Address)
    (transfersValue isStaticcall : Bool) (inputIndex inputSize outputIndex outputSize : Nat)
    (code : ByteArray) (disablePrecompiles newAccountCharged insufficientBalance : Bool) :
    StaticSpawnPost ctx (prepareCallAmsterdam.step ctx state
      s gas reservoir value caller target codeAddress transfersValue isStaticcall inputIndex
      inputSize outputIndex outputSize code disablePrecompiles newAccountCharged insufficientBalance) := by
  unfold prepareCallAmsterdam.step
  split
  · apply staticSpawn_ofExcept
    exact walkAny' fun _ => trivial
  · intro h
    refine ⟨rfl, ?_⟩
    show (isStaticcall || ctx.isStatic) = true
    rw [h, Bool.or_true]

theorem prepareCreate_static (ctx : CallContext) (s : Frame.State) (endowment : U256)
    (address : Address) (offset size : Nat) :
    StaticSpawnPost ctx (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply staticSpawn_ofExcept
  refine walkAny' fun _ => ?_
  refine Walk.bind (assertDynamic_any ctx _) ?_
  intro _ hns
  exact walk_of_all (staticSpawn_of_dynamic hns)

theorem prepareCreateAmsterdam_static (ctx : CallContext) (hns : ctx.isStatic = false)
    (rules : StateGasRules) (s : Frame.State) (endowment : U256) (address : Address)
    (offset size : Nat) :
    StaticSpawnPost ctx (prepareCreateAmsterdam.step ctx rules s endowment address offset size) :=
  staticSpawn_of_dynamic hns _

local macro "static_walk" : tactic => `(tactic| repeat' (first
  | (exact prepareCall_static ..)
  | (exact prepareCallAmsterdam_static ..)
  | (exact prepareCreate_static ..)
  | (apply prepareCreateAmsterdam_static; assumption)
  | (with_reducible apply staticSpawn_ofExcept)
  | (refine Walk.bind (assertDynamic_any _ _) ?_; intro _ _)
  | (with_reducible apply walkAny'; intro a; try (guard_hyp a : _ × _; rcases a with ⟨_, _⟩); try dsimp only)
  | (exact (trivial : True))
  | trivial
  | split))

theorem MessageOp.step_static (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp) :
    StaticSpawnPost ctx (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step]
  all_goals static_walk

/-- A static frame spawns only static calls. -/
theorem step_spawn_static {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hst : r.context.isStatic = true) :
    child.message.kind = .call ∧ child.message.context.isStatic = true := by
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have h := MessageOp.step_static r.context r.state x
  rw [hx] at h
  exact h hst


/-- A value transfer keeps the transient storage and every protected account. -/
theorem transfer_protectedKept {m : Message} {w w' : World} (h : m.transfer w = .ok w') :
    ProtectedKept w w' := by
  refine ⟨?_, fun a hp => let k := transfer_kept hp h; ⟨k.storage, k.code, k.nonce⟩⟩
  unfold Message.transfer at h
  split at h
  · split at h
    · cases h
    · rename_i w1 h1
      cases h
      unfold World.subtractBalance at h1
      cases hs : w.state.subtractBalance m.context.caller m.context.value with
      | none => rw [hs] at h1; cases h1
      | some st => simp only [hs] at h1; cases h1; rfl
  · cases h; rfl

/-- A call child is entered on its checkpoint's world after the value transfer, and one that
finishes at entry succeeds on that world. -/
theorem enter_call_world {f : Frame} (hk : f.message.kind = .call) :
    (∀ cr, enter f = .run cr → f.message.transfer f.checkpoint.world = .ok cr.state.world) ∧
      (∀ out gas meters w sub trail, enter f = .done (.ok (.success out gas meters w sub trail)) →
        f.message.transfer f.checkpoint.world = .ok w) := by
  have hent : f.enteredWorld = f.checkpoint.world := by
    unfold Frame.enteredWorld; rw [hk]
  unfold enter enterWith
  rw [hent]
  dsimp only
  split
  · exact ⟨fun _ h => (nomatch h), fun _ _ _ _ _ _ h => (nomatch h)⟩
  · rename_i world hw
    refine ⟨fun cr hcr => ?_, fun out gas meters w sub trail hd => ?_⟩
    · split at hcr
      · split at hcr
        · cases hcr
        · cases hcr; exact hw
      · cases hcr; exact hw
    · split at hd
      · split at hd
        · rename_i b _ _
          cases he : runPrecompile (Frame.entered f f.startState world) b with
          | error fault => rw [he] at hd; cases hd
          | ok e =>
            rw [he] at hd
            simp only [Frame.Entry.done.injEq] at hd
            rw [(settle_world hd).1 hk, runPrecompile_world b he]
            exact hw
        · cases hd
      · cases hd

theorem static_step_pk {r : Frame.Running} {out : Step} (hst : r.context.isStatic = true)
    (hs : step r = .ok out) :
    match out with
    | .next _ s => ProtectedKept r.state.world s.world
    | .exit e => ProtectedKept r.state.world e.state.world
    | .spawn child _ _ => ProtectedKept r.state.world child.checkpoint.world := by
  have h := step_wk (R := StaticRel r.state.world) (closed_of_static hst) (ProtectedKept.refl _) hs
  cases out <;> exact h

/-- After the spawn of a static frame, the resumed caller's world keeps the site's, given that a
child that ran code kept its entered world. -/
theorem static_resume_pk {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hst : r.context.isStatic = true) (hs : step r = .ok (.spawn child p pc)) {res : Frame.Result}
    (hres : ∀ o g m w sub tr, res = .success o g m w sub tr → ProtectedKept child.checkpoint.world w) :
    ProtectedKept r.state.world (afterWorld child.checkpoint res) := by
  have hcp : ProtectedKept r.state.world child.checkpoint.world := static_step_pk hst hs
  cases res with
  | success o g m w sub tr => exact hcp.trans (hres o g m w sub tr rfl)
  | revert => exact hcp
  | halt => exact hcp

/-- **J2, the form proved.** -/
theorem static_run_keeps : StaticRunKeepsStatement := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit),
      e = .exit out → r.context.isStatic = true → ∀ x, out = .ok x →
        ProtectedKept r.state.world x.state.world by
    intro r out t hst x hx
    exact aux t out rfl hst x hx
  intro r e t
  induction t with
  | stop => intro out h; cases h
  | @halt r o hs =>
    intro out h hst x hx
    cases h
    subst hx
    exact static_step_pk (out := .exit x) hst hs
  | @next r pc st e hs rest ih =>
    intro out h hst x hx
    exact (static_step_pk (out := .next pc st) hst hs).trans (ih out h hst x hx)
  | @callDone r child pending pc result st e hs he hres rest ih =>
    intro out h hst x hx
    have hk := (step_spawn_static hs hst).1
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    have hmid : ProtectedKept r.state.world st.world := by
      rw [hw]
      refine static_resume_pk hst hs fun o g m w sub tr hr => ?_
      subst hr
      exact transfer_protectedKept ((enter_call_world hk).2 o g m w sub tr he)
    exact hmid.trans (ih out h hst x hx)
  | @callRan r child pending pc cr raw st e hs he run hres rest ihc ih =>
    intro out h hst x hx
    obtain ⟨hk, hcs⟩ := step_spawn_static hs hst
    have hentry := transfer_protectedKept ((enter_call_world hk).1 _ he)
    have hcst : cr.context.isStatic = true := by rw [Frame.enter_run_context he]; exact hcs
    obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
    have hmid : ProtectedKept r.state.world st.world := by
      rw [hw]
      refine static_resume_pk hst hs fun o g m w sub tr hr => ?_
      subst hr
      obtain ⟨e', hraw, hsettle⟩ := Except.bind_eq_ok hres'
      rw [(settle_world hsettle).1 hk]
      exact hentry.trans (ihc _ rfl hcst e' hraw)
    exact hmid.trans (ih out h hst x hx)
  | @callDoneEnd r child pending pc result o hs he hres =>
    intro out h hst x hx
    cases h
    subst hx
    have hk := (step_spawn_static hs hst).1
    obtain ⟨res, rfl, hw⟩ := resumeCaller_error_world hres
    rw [hw]
    refine static_resume_pk hst hs fun o g m w sub tr hr => ?_
    subst hr
    exact transfer_protectedKept ((enter_call_world hk).2 o g m w sub tr he)
  | @callRanEnd r child pending pc cr raw o hs he run hres ihc =>
    intro out h hst x hx
    cases h
    subst hx
    obtain ⟨hk, hcs⟩ := step_spawn_static hs hst
    have hentry := transfer_protectedKept ((enter_call_world hk).1 _ he)
    have hcst : cr.context.isStatic = true := by rw [Frame.enter_run_context he]; exact hcs
    obtain ⟨res, hres', hw⟩ := resumeCaller_error_world hres
    rw [hw]
    refine static_resume_pk hst hs fun o g m w sub tr hr => ?_
    subst hr
    obtain ⟨e', hraw, hsettle⟩ := Except.bind_eq_ok hres'
    rw [(settle_world hsettle).1 hk]
    exact hentry.trans (ihc _ rfl hcst e' hraw)

/-! ## J2 at the call site -/

/-- The kind a message operation's spawn has. -/
def KindPost (k : Jaune.Message.Kind) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.kind = k

theorem kindPost_ofExcept {k : Jaune.Message.Kind} {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk (fun _ => True) (KindPost k) x) : KindPost k (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error p => trivial
  | ok o => exact hx

theorem prepareCreate_kind (ctx : CallContext) (s : Frame.State) (endowment : U256)
    (address : Address) (offset size : Nat) :
    KindPost .create (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply kindPost_ofExcept
  refine walkAny' fun _ => ?_
  refine walkAny' fun _ => ?_
  dsimp only
  split
  · exact walkAny' fun _ => trivial
  · split
    · exact walkAny' fun _ => trivial
    · rfl

theorem prepareCreateAmsterdam_kind (ctx : CallContext) (rules : StateGasRules)
    (s : Frame.State) (endowment : U256) (address : Address) (offset size : Nat) :
    KindPost .create (prepareCreateAmsterdam.step ctx rules s endowment address offset size) := by
  unfold prepareCreateAmsterdam.step
  apply kindPost_ofExcept
  dsimp only
  split
  · exact walkAny' fun _ => trivial
  · have jp : ∀ u : Frame.State, Walk (fun _ => True) (KindPost .create)
        (match u.withholdCreateGas with
        | (createGas, s_2) =>
          if (s_2.account address).nonce ≠ 0 ∨ (s_2.account address).code.size ≠ 0 then do
            let s ← Frame.State.push 0 (s_2.incrementNonce ctx.recipient)
            pure (MessageOp.Outcome.done (Except.ok s))
          else
            match s_2.drainStateGasReservoir with
            | (reservoir, s_3) =>
              pure (MessageOp.Outcome.spawn
                { message := { createMessage ctx createGas endowment address
                    (s.memory.data.sliceD offset size 0) with stateGasGrant := reservoir },
                  checkpoint := s_3.incrementNonce ctx.recipient }
                ⟨.create address, decide (((Frame.State.recordAccountRead ctx.block.rules address
                  ((Frame.State.recordAccountRead ctx.block.rules ctx.recipient
                    (s.withReturnData [])).addAccessedAddress address)).account address).isEmpty)⟩)) := by
      intro u
      split
      split
      · exact walkAny' fun _ => trivial
      · split
        rfl
    split
    · exact walkAny' fun u => jp u
    · exact walkAny' fun u => jp u

local macro "kind_walk" : tactic => `(tactic| repeat' (first
  | (exact prepareCreate_kind ..)
  | (exact prepareCreateAmsterdam_kind ..)
  | (with_reducible apply kindPost_ofExcept)
  | (with_reducible apply walkAny'; intro a; try (guard_hyp a : _ × _; rcases a with ⟨_, _⟩); try dsimp only)
  | (exact (trivial : True))
  | trivial
  | split))

theorem message_create_kind (ctx : CallContext) (s : Frame.State) :
    KindPost .create (MessageOp.step ctx s .create) := by
  simp only [MessageOp.step]
  kind_walk

theorem message_create2_kind (ctx : CallContext) (s : Frame.State) :
    KindPost .create (MessageOp.step ctx s .create2) := by
  simp only [MessageOp.step]
  kind_walk

/-- The call operations' walk needs no closure: they write nothing before they spawn. -/
local macro "wk_call_message " name:ident " for " op:term : command =>
  `(theorem $name {R : State → TransientStorage → Prop} (ctx : CallContext) (s : Frame.State)
      (h : WK R s) : OutcomeWK R (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step]
    repeat' first
      | wk_primitive
      | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
      | (with_reducible apply OutcomeWK.ofExcept)
      | (solve | wk_leaf)
      | simp only [bind_ok']
      | dsimp only
      | split
    all_goals first
      | (apply prepareCall.step_wk <;> wk_leaf)
      | (apply prepareCallAmsterdam.step_wk <;> wk_leaf))

wk_call_message call_open_wk for .call
wk_call_message callcode_open_wk for .callcode
wk_call_message delegatecall_open_wk for .delegatecall
wk_call_message staticcall_open_wk for .staticcall

/-- **J2, at the call site.** -/
theorem call_entry_world : CallEntryWorldStatement := by
  intro r child p pc cr hs hk hv he
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have hcp : child.checkpoint.world.state = r.state.world.state ∧
      child.checkpoint.world.transientStorage = r.state.world.transientStorage := by
    let R : State → TransientStorage → Prop := fun st τ =>
      st = r.state.world.state ∧ τ = r.state.world.transientStorage
    have h0 : WK R r.state := ⟨rfl, rfl⟩
    cases x with
    | call => have h := @call_open_wk R r.context r.state h0; rw [hx] at h; exact h
    | callcode => have h := @callcode_open_wk R r.context r.state h0; rw [hx] at h; exact h
    | delegatecall => have h := @delegatecall_open_wk R r.context r.state h0; rw [hx] at h; exact h
    | staticcall => have h := @staticcall_open_wk R r.context r.state h0; rw [hx] at h; exact h
    | create =>
      have h := message_create_kind r.context r.state; rw [hx] at h
      exact absurd (h.symm.trans hk) (by intro hc; cases hc)
    | create2 =>
      have h := message_create2_kind r.context r.state; rw [hx] at h
      exact absurd (h.symm.trans hk) (by intro hc; cases hc)
  have ht := (enter_call_world hk).1 cr he
  unfold Message.transfer at ht
  split at ht
  · rename_i hc
    exfalso
    rcases hv with hv | hv
    · rw [hv] at hc; exact Bool.false_ne_true hc.1
    · exact hc.2 hv
  · have hw := Except.ok.inj ht
    rw [← hw]
    exact hcp

/-! ## J10 -/

theorem writeDelegation_kept {s : Frame.State} {authority target a : Address} (h : authority ≠ a) :
    AccountKept a s.world (s.writeDelegation authority target).world := by
  unfold Frame.State.writeDelegation
  refine AccountKept.of_get ?_ rfl
  show ((s.world.state.setCode authority _).incrementNonce authority).get a = s.world.state.get a
  rw [show ((s.world.state.setCode authority _).incrementNonce authority).get a =
      (s.world.state.setCode authority _).get a from State.get_writeAccount_ne _ _ h _]
  exact State.get_writeAccount_ne _ _ h _

theorem not_delegable {w : World} {b : Address} (hc : HoldsContractCode w b) :
    ¬ ((w.state.get b).code.isEmpty = true ∨ isValidDelegation (w.state.get b).code) := by
  rintro (he | hd)
  · exact hc.1 (beq_iff_eq.mp he)
  · exact hc.2 hd

theorem authorizationStep_kept {a : Address} {auth : Authorization} {input input' : TopLevel.Input}
    {refund refund' : U256} (hc : HoldsContractCode input.checkpoint.world a)
    (h : TopLevel.authorizationStep auth input refund = .ok (input', refund')) :
    AccountKept a input.checkpoint.world input'.checkpoint.world := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  split_ifs at h with h1 h2
  · rw [← (Prod.mk.inj (Except.ok.inj h)).1]; exact AccountKept.refl a _
  · rw [← (Prod.mk.inj (Except.ok.inj h)).1]; exact AccountKept.refl a _
  · split at h
    · rw [← (Prod.mk.inj (Except.ok.inj h)).1]; exact AccountKept.refl a _
    · cases h
    · rename_i authority _
      split_ifs at h with h3 h4
      all_goals rw [← (Prod.mk.inj (Except.ok.inj h)).1]
      all_goals first
        | exact AccountKept.refl a _
        | exact writeDelegation_kept (s := input.checkpoint.addAccessedAddress authority)
            (fun he => not_delegable (he ▸ hc) h3)

/-- The authorisation loop keeps an account holding contract code (and it keeps holding it). -/
theorem authorizations_keep : AuthorizationsKeepStatement := by
  intro a auths
  induction auths with
  | nil =>
    intro input input' refund refund' _ h
    cases h
    exact AccountKept.refl a _
  | cons auth rest ih =>
    intro input input' refund refund' hc h
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, rmid⟩, hstep, hrest⟩ := Except.bind_eq_ok h
    have k1 := authorizationStep_kept hc hstep
    have hc' : HoldsContractCode mid.checkpoint.world a := by
      unfold HoldsContractCode; rw [k1.code]; exact hc
    exact k1.trans (ih mid input' rmid refund' hc' hrest)

/-! ## J11 at top level -/

theorem authorizationStep_message {auth : Authorization} {input input' : TopLevel.Input}
    {refund refund' : U256} (h : TopLevel.authorizationStep auth input refund = .ok (input', refund')) :
    input'.message = input.message := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  split_ifs at h
  · rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  · rw [← (Prod.mk.inj (Except.ok.inj h)).1]
  · split at h
    · rw [← (Prod.mk.inj (Except.ok.inj h)).1]
    · cases h
    · split_ifs at h
      all_goals rw [← (Prod.mk.inj (Except.ok.inj h)).1]

theorem authorizationLoop_message {auths : List Authorization} {input input' : TopLevel.Input}
    {refund refund' : U256} (h : TopLevel.authorizationLoop auths input refund = .ok (input', refund')) :
    input'.message = input.message := by
  induction auths generalizing input refund with
  | nil => cases h; rfl
  | cons auth rest ih =>
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, rmid⟩, hstep, hrest⟩ := Except.bind_eq_ok h
    exact (ih hrest).trans (authorizationStep_message hstep)

theorem applyAuthorizations_kind {input input' : TopLevel.Input} {refund : Nat}
    (h : TopLevel.applyAuthorizations input = .ok (input', refund)) :
    input'.message.kind = input.message.kind := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h; rfl
  · obtain ⟨⟨mid, rmid⟩, hloop, hrest⟩ := Except.bind_eq_ok h
    dsimp only at hrest
    split at hrest
    · cases hrest
    · cases hrest
      show mid.message.kind = _
      rw [authorizationLoop_message hloop]

theorem dispatch_create_fresh {rules : StateGasRules} {msg msg' : Message} {s s' : Frame.State}
    (h : TopLevel.dispatchAmsterdam rules msg s = .ok (msg', s')) (hk : msg'.kind = .create) :
    accountHasCodeOrNonce s'.world.state msg'.context.recipient = false := by
  unfold TopLevel.dispatchAmsterdam at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · rename_i hcode
      have key : ∀ (x : Except (TopLevel.PreparationFailure × Frame.State) Frame.State),
          (∀ s1, x = .ok s1 → s1.world = s.world) → (x >>= fun s => .ok (msg, s)) = .ok (msg', s') →
          accountHasCodeOrNonce s'.world.state msg'.context.recipient = false := by
        intro x hx hb
        obtain ⟨s1, hs1, hfin⟩ := Except.bind_eq_ok hb
        have hw := hx s1 hs1
        cases hfin
        rw [hw]
        exact Bool.eq_false_iff.mpr hcode
      split at h
      · refine key _ (fun s1 hs1 => ?_) h
        unfold TopLevel.preparationCharge Frame.State.chargeStateGas Frame.State.liftMachine at hs1
        split at hs1
        · cases hs1
        · cases hs1; rfl
      · exact key _ (fun s1 hs1 => by cases hs1; rfl) h
  · rename_i hcall
    have key : ∀ (x : Except (TopLevel.PreparationFailure × Frame.State) Frame.State),
        (x >>= fun s => TopLevel.resolveAmsterdamCall msg s) = .ok (msg', s') → False := by
      intro x hb
      obtain ⟨s1, -, hres⟩ := Except.bind_eq_ok hb
      unfold TopLevel.resolveAmsterdamCall at hres
      obtain ⟨s2, -, hres2⟩ := Except.bind_eq_ok hres
      cases hres2
      rw [hcall] at hk
      cases hk
    split at h
    · exact (key _ h).elim
    · exact (key _ h).elim

/-- **J11, at top level.** -/
theorem top_create_fresh : TopCreateFreshStatement := by
  intro input m cp refund h hk
  unfold TopLevel.prepare at h
  split at h
  · unfold TopLevel.prepareWithoutStateGas at h
    split at h
    · split at h
      · cases h
      · rename_i hc
        cases h
        exact Bool.eq_false_iff.mpr hc
    · rename_i hcall
      obtain ⟨⟨i2, r2⟩, happ, hrest⟩ := Except.bind_eq_ok h
      cases hrest
      have : (TopLevel.resolveCodeDelegation i2).message.kind = .call := by
        unfold TopLevel.resolveCodeDelegation
        dsimp only
        split
        · rw [applyAuthorizations_kind happ, hcall]
        · show i2.message.kind = _
          rw [applyAuthorizations_kind happ, hcall]
      rw [this] at hk
      cases hk
  · split at h
    · rename_i msg st hframe
      cases h
      unfold TopLevel.prepareAmsterdamFrame at hframe
      dsimp only at hframe
      split at hframe
      all_goals
        obtain ⟨s0, -, hdisp⟩ := Except.bind_eq_ok hframe
        exact dispatch_create_fresh hdisp hk
    · cases h
    · cases h

/-! ## H7: restoration across an undone child (unit hist-b)

At the return boundary of a call whose child ran code and whose settlement does not commit, the
caller resumes on the child's checkpoint (`ReturnKeepsStatement`, second clause). The checkpoint is
what the spawning step leaves of the call site: a spawning step (a `CALL`-family or `CREATE`-family
instruction) writes no storage, no transient storage and no balance; a creation increments its
creator's nonce. So the restored world is the site's on every account, except the creator's nonce
for a creation (and a creator without code, whose nonce increment Jaune's erase rule could in
principle empty, is excluded from the creator clause). -/

/-- **H7, `restore_skip`.** At a node whose step is a call whose child ran code and whose
settlement does not commit (`callRan f cr raw pc s`, an undoing at its return boundary), the
resumed state `s` has the call site's transient storage, every account other than the site's
storage account exactly as at the site, and the site's storage account with the same storage, code
and balance when it holds code (its nonce moves for a creation). -/
def RestoreSkipStatement : Prop :=
  ∀ (n : Frame.Run.Node) (f : Frame) (cr : Frame.Running) (raw : Except Fault Frame.Exit) (pc : Nat)
    (s : Frame.State), n.head = .callRan f cr raw pc s → Frame.settlementCommits f raw = false →
      s.world.transientStorage = n.start.state.world.transientStorage ∧
      (∀ b, b ≠ n.start.context.recipient → s.world.state.get b = n.start.state.world.state.get b) ∧
      ((n.start.state.world.state.get n.start.context.recipient).code.size ≠ 0 →
        (s.world.state.get n.start.context.recipient).storage =
            (n.start.state.world.state.get n.start.context.recipient).storage ∧
          (s.world.state.get n.start.context.recipient).code =
            (n.start.state.world.state.get n.start.context.recipient).code ∧
          (s.world.state.get n.start.context.recipient).balance =
            (n.start.state.world.state.get n.start.context.recipient).balance)


/-! ### H7's walk: a spawning step writes only its creator's nonce -/

/-- `R` is closed under the one world write a `CALL`- or `CREATE`-family instruction makes: the
creator's nonce increment. -/
structure NonceClosed (R : State → TransientStorage → Prop) (ctx : CallContext) : Prop where
  nonce : ctx.isStatic = false → ∀ st τ, R st τ → R (st.incrementNonce ctx.recipient) τ

section NonceWalk

variable {R : State → TransientStorage → Prop}

theorem wkn_incrementNonce {ctx : CallContext} (hR : NonceClosed R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} (h : WK R s) : WK R (s.incrementNonce ctx.recipient) :=
  hR.nonce hns _ _ h

theorem prepareCreate.step_wkn (ctx : CallContext) (hR : NonceClosed R ctx) (s : Frame.State)
    (endowment : U256) (address : Address) (offset size : Nat) (h : WK R s) :
    OutcomeWK R (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply OutcomeWK.ofExcept
  refine Walk.bind (Walk.assert (H := WK R) h) ?_
  intro _ _
  refine Walk.bind (wk_assertDynamic ctx h) ?_
  intro _ hns
  dsimp only
  split
  · exact pushZero_wk h
  · split
    · exact pushZero_wk (wkn_incrementNonce hR hns h)
    · exact wkn_incrementNonce hR hns h

theorem prepareCreateAmsterdam.step_wkn (ctx : CallContext) (hR : NonceClosed R ctx)
    (hns : ctx.isStatic = false) (rules : StateGasRules) (s : Frame.State) (endowment : U256)
    (address : Address) (offset size : Nat) (h : WK R s) :
    OutcomeWK R (prepareCreateAmsterdam.step ctx rules s endowment address offset size) := by
  unfold prepareCreateAmsterdam.step
  apply OutcomeWK.ofExcept
  dsimp only
  split
  · exact pushZero_wk h
  · split
    · refine Walk.bind (wk_chargeStateGas _ (by exact h)) ?_
      intro t ht
      split
      · exact pushZero_wk (wkn_incrementNonce hR hns ht)
      · exact wkn_incrementNonce hR hns ht
    · simp only [bind, Except.bind]
      split
      · exact pushZero_wk (wkn_incrementNonce hR hns h)
      · exact wkn_incrementNonce hR hns h

end NonceWalk

local macro "wkn_leaf" : tactic => `(tactic| first
  | assumption
  | (with_reducible apply wkn_incrementNonce <;> assumption)
  | (solve | simp only [WK, accessDelegation_world, completeDelegation_world,
      Frame.State.addAccessedAddress, Frame.State.recordAccountRead, Frame.State.withTrail,
      Frame.State.withSubstate] at * <;> assumption)
  | exact True.intro)

local macro "wkn_message " name:ident " for " op:term : command =>
  `(theorem $name {R : State → TransientStorage → Prop} (ctx : CallContext) (hR : NonceClosed R ctx)
      (s : Frame.State) (h : WK R s) : OutcomeWK R (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step]
    repeat' first
      | wk_primitive
      | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
      | (with_reducible apply OutcomeWK.ofExcept)
      | (solve | wkn_leaf)
      | simp only [bind_ok']
      | dsimp only
      | split
    all_goals first
      | (apply prepareCall.step_wk <;> wkn_leaf)
      | (apply prepareCallAmsterdam.step_wk <;> wkn_leaf)
      | (apply prepareCreate.step_wkn <;> wkn_leaf)
      | (apply prepareCreateAmsterdam.step_wkn <;> wkn_leaf))

wkn_message message_call_wkn for .call
wkn_message message_callcode_wkn for .callcode
wkn_message message_delegatecall_wkn for .delegatecall
wkn_message message_staticcall_wkn for .staticcall
wkn_message message_create_wkn for .create
wkn_message message_create2_wkn for .create2

theorem MessageOp.step_wkn {R : State → TransientStorage → Prop} (ctx : CallContext)
    (hR : NonceClosed R ctx) (s : Frame.State) (h : WK R s) (op : Jaune.MessageOp) :
    OutcomeWK R (MessageOp.step ctx s op) := by
  cases op with
  | call => exact message_call_wkn _ hR _ h
  | callcode => exact message_callcode_wkn _ hR _ h
  | delegatecall => exact message_delegatecall_wkn _ hR _ h
  | staticcall => exact message_staticcall_wkn _ hR _ h
  | create => exact message_create_wkn _ hR _ h
  | create2 => exact message_create2_wkn _ hR _ h

/-- A spawning step's checkpoint satisfies every relation closed under the creator's nonce
increment. -/
theorem spawn_wkn {R : State → TransientStorage → Prop} {r : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (hR : NonceClosed R r.context) (h : WK R r.state) (hs : step r = .ok (.spawn child p pc)) :
    WK R child.checkpoint := by
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have := MessageOp.step_wkn r.context hR r.state h x
  rw [hx] at this
  exact this

/-- H7's relation: the transient storage, every account other than `a`, and `a`'s storage, code and
balance when it holds code, as in `s₀`, `τ₀`. -/
def RestoreRel (a : Address) (s₀ : State) (τ₀ : TransientStorage) (st : State) (τ : TransientStorage) : Prop :=
  τ = τ₀ ∧ (∀ b, b ≠ a → st.get b = s₀.get b) ∧
    ((s₀.get a).code.size ≠ 0 →
      (st.get a).storage = (s₀.get a).storage ∧ (st.get a).code = (s₀.get a).code ∧
        (st.get a).balance = (s₀.get a).balance)

theorem State.get_writeAccount_erase_self (w : State) (a : Address) (f : Account → Account)
    (h : (f (w.get a)).code.size ≠ 0) : (w.writeAccount .erase a f).get a = f (w.get a) := by
  have hne : decide (f (w.get a)).isEmpty = false := decide_eq_false fun he => h he.1
  unfold State.writeAccount
  dsimp only
  rw [hne]
  show State.get (Std.TreeMap.insert w a (f (w.get a))) a = _
  rw [State.get, Std.TreeMap.getD_insert, ite_eq_left (compare_eq_iff_eq.mpr rfl)]

theorem restoreRel_closed (a : Address) (s₀ : State) (τ₀ : TransientStorage) {ctx : CallContext}
    (ha : ctx.recipient = a) : NonceClosed (RestoreRel a s₀ τ₀) ctx where
  nonce _ st τ h := by
    subst ha
    refine ⟨h.1, fun b hb => (State.get_writeAccount_ne _ _ (Ne.symm hb) _).trans (h.2.1 b hb), fun hc => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h.2.2 hc
    have hc' : (st.get ctx.recipient).code.size ≠ 0 := by rw [h2]; exact hc
    unfold State.incrementNonce
    rw [State.get_writeAccount_erase_self _ _ _ hc']
    exact ⟨h1, h2, h3⟩


/-- **H7, `restore_skip`.** -/
theorem restore_skip : RestoreSkipStatement := by
  intro n f cr raw pc s hh hc
  have hsw : s.world = f.checkpoint.world :=
    ((return_keeps n.start.context.recipient n f cr raw pc s hh).2) hc
  obtain ⟨st, ex, run⟩ := n
  cases run with
  | halt _ => cases hh
  | next _ _ => cases hh
  | callDone _ _ _ _ => cases hh
  | callDoneEnd _ _ _ => cases hh
  | callRanEnd _ _ _ _ => cases hh
  | callRan hs _ _ _ _ =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callRan.injEq] at hh
    obtain ⟨rfl, -, -, rfl, -⟩ := hh
    have hR := spawn_wkn (R := RestoreRel st.context.recipient st.state.world.state
      st.state.world.transientStorage) (restoreRel_closed _ _ _ rfl)
      ⟨rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩ hs
    obtain ⟨h1, h2, h3⟩ := hR
    dsimp only
    rw [hsw]
    exact ⟨h1, h2, h3⟩


/-! ### J12's walk: a step other than `SELFDESTRUCT` writes no balance -/

/-- `R` is closed under the world writes of a step other than `SELFDESTRUCT`: storage, transient
storage and the creator's nonce. -/
structure ClosedNB (R : State → TransientStorage → Prop) (ctx : CallContext) : Prop where
  storage : ctx.isStatic = false → ∀ st τ k v, R st τ → R (st.setStorageValue ctx.recipient k v) τ
  transient : ctx.isStatic = false → ∀ st τ k v, R st τ → R st (τ.setStorageValue ctx.recipient k v)
  nonce : ctx.isStatic = false → ∀ st τ, R st τ → R (st.incrementNonce ctx.recipient) τ

section BalanceWalk

variable {R : State → TransientStorage → Prop}

theorem wk_applyStoreTouchNB {ctx : CallContext} (hR : ClosedNB R ctx) (rules : ForkRules)
    (touch : StoreTouch) {s : Frame.State} (h : WK R s)
    (hw : touch.write ≠ none → ctx.isStatic = false) :
    WK R (s.applyStoreTouch rules ctx.recipient touch) := by
  rcases touch with ⟨readStorage, warmKey, newRefund, readAccount, write⟩
  revert hw
  have hp : WK R
      (let s := match readStorage with | none => s | some k => s.recordStorageRead rules ctx.recipient k
       let s := match warmKey with | none => s | some k => s.addAccessedStorageKey ctx.recipient k
       let s := match newRefund with | none => s | some r => s.withRefund r
       if readAccount then s.recordAccountRead rules ctx.recipient else s) := by
    rcases readStorage with _ | k <;> rcases warmKey with _ | k' <;> rcases newRefund with _ | r <;>
      cases readAccount <;> exact h
  intro hw
  unfold Frame.State.applyStoreTouch
  dsimp only at hp ⊢
  rcases write with _ | ⟨k, v⟩ | ⟨k, v⟩
  · exact hp
  · exact hR.storage (hw (fun hc => nomatch hc)) _ _ _ _ hp
  · exact hR.transient (hw (fun hc => nomatch hc)) _ _ _ _ hp

theorem Family.run_wkNB (f : Family) {x : Frame.Running} (hR : ClosedNB R x.context)
    (h : WK R x.state) : Walk (WK R) (WK R) (f.step x) := by
  cases f with
  | word row => exact wk_liftMachine h _
  | shuffle row => exact wk_liftMachine h _
  | memory row => exact wk_liftMachine h _
  | log row =>
    have hk := Frame.State.liftLog_keeps x.state (row.step x.context x.state.machine)
    show Walk _ _ (x.state.liftLog (row.step x.context x.state.machine))
    revert hk
    generalize x.state.liftLog (row.step x.context x.state.machine) = r
    intro hk
    cases r with
    | error p =>
      obtain ⟨e, s'⟩ := p
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
    | ok s' =>
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
  | read row =>
    have hk := Frame.State.liftRead_keeps x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) x.state
    show Walk _ _ (x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView))
    revert hk
    generalize x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) = r
    intro hk
    cases r with
    | error p =>
      obtain ⟨e, s'⟩ := p
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
    | ok s' =>
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
  | store kind =>
    cases kind with
    | persistent =>
      show Walk _ _ (x.state.liftStore _ _ _)
      unfold Frame.State.liftStore
      split
      · rename_i e m touch hs
        exact wk_applyStoreTouchNB hR _ _ h (fun hn => absurd (SstoreRow.step_error hs).2.2.2.2.2.1 hn)
      · rename_i m touch hs
        exact wk_applyStoreTouchNB hR _ _ h (fun _ => (SstoreRow.step_ok hs).choose_spec.choose_spec.choose_spec.1)
    | transient =>
      show Walk _ _ (x.state.liftStore _ _ _)
      unfold Frame.State.liftStore
      split
      · rename_i e m touch hs
        exact wk_applyStoreTouchNB hR _ _ h (fun hn => by
          rw [(TstoreRow.step_error hs).2.2.2.2.2] at hn; exact absurd rfl hn)
      · rename_i m touch hs
        exact wk_applyStoreTouchNB hR _ _ h (fun _ => (TstoreRow.step_ok hs).choose_spec.choose_spec.choose_spec.2.1)

theorem NextOp.step_wkNB {r : Frame.Running} (hR : ClosedNB R r.context) (h : WK R r.state)
    (op : Jaune.NextOp) : StepWK R (NextOp.step r op) := by
  cases op with
  | plain p => exact Step.ofHalt_wk (Family.run_wkNB (PlainOp.family p) (x := ⟨r.pc, r.context, r.state⟩) hR h)
  | message m => exact MessageOp.Outcome.toStep_wk (MessageOp.step_wkn _ ⟨hR.nonce⟩ _ h m)
  | push xs _ => exact Step.ofHalt_wk (Family.run_wkNB _ hR h)
  | dupn imm | swapn imm | exchange imm => exact Step.ofHalt_wk (Family.run_wkNB _ hR h)

theorem HaltOp.run_wkNB (ctx : CallContext) {s : Frame.State} (hs : WK R s)
    (op : Jaune.HaltOp) (hop : op ≠ .selfdestruct) {e : Frame.Exit} (h : HaltOp.step ctx s op = .ok e) :
    WK R e.state := by
  suffices hp : ExitWK R (HaltOp.step ctx s op) by rw [h] at hp; exact hp
  cases op with
  | stop => exact hs
  | selfdestruct => exact absurd rfl hop
  | revert | return_ => apply catchHalt_wk; wk_walk

/-- **The balance-free step walk.** Every outcome of a step other than `SELFDESTRUCT` satisfies
`R`, for `R` closed under storage, transient storage and nonce writes. -/
theorem step_wkNB {r : Frame.Running} (hR : ClosedNB R r.context) (h : WK R r.state)
    (hop : r.getOp ≠ some (.halt .selfdestruct)) {out : Step} (hs : step r = .ok out) : StepWK R out := by
  unfold step at hs
  split at hs
  · cases hs; exact h
  · cases hs; exact NextOp.step_wkNB hR h _
  · rename_i j _
    have hj := JumpOp.runCore_wk r.pc r.context h j
    unfold JumpOp.step at hs
    split at hs
    · rename_i p he; rw [he] at hj; cases hs; cases p; exact hj
    · rename_i pc s he; rw [he] at hj; cases hs; exact hj
  · rename_i op hgo
    have hne : op ≠ .selfdestruct := fun he => hop (by rw [hgo, he])
    cases he : HaltOp.step r.context r.state op with
    | error f => rw [he] at hs; cases hs
    | ok exit => rw [he] at hs; cases hs; exact HaltOp.run_wkNB _ h op hne he

end BalanceWalk


theorem State.get_erase_self (w : State) (a : Address) : State.get (w.erase a) a = .nil := by
  unfold State.get
  rw [Std.TreeMap.getD_erase, ite_eq_left (compare_eq_iff_eq.mpr rfl)]

theorem State.get_insert_self (w : State) (a : Address) (ac : Account) :
    State.get (w.insert a ac) a = ac := by
  unfold State.get
  rw [Std.TreeMap.getD_insert, ite_eq_left (compare_eq_iff_eq.mpr rfl)]

theorem State.ite_balance_self (w : State) (c : Bool) (a : Address) (ac : Account)
    (hc : c = true → ac.balance = 0) :
    (State.get (if c = true then w.erase a else w.insert a ac) a).balance = ac.balance := by
  split
  · rename_i he
    rw [State.get_erase_self, hc he]
    rfl
  · rw [State.get_insert_self]

/-- A write that keeps the written account's balance keeps it at its address, erased or not. -/
theorem State.get_writeAccount_balance (w : State) (r : EmptyRule) (a : Address) (f : Account → Account)
    (hf : (f (w.get a)).balance = (w.get a).balance) :
    ((w.writeAccount r a f).get a).balance = (w.get a).balance := by
  rw [← hf]
  cases r
  · exact State.ite_balance_self w _ a _ (fun he => (of_decide_eq_true he).2.2)
  · exact State.ite_balance_self w _ a _ (fun he => by cases he)
  · exact State.ite_balance_self w _ a _ (fun he => by rw [of_decide_eq_true he]; rfl)
  · exact State.ite_balance_self w _ a _ (fun he => by
      rw [Bool.and_eq_true] at he
      rw [of_decide_eq_true he.2]; rfl)

/-- J12's walk relation: every balance as in `s₀`. -/
def BalRel (s₀ : State) (st : State) (_τ : TransientStorage) : Prop :=
  ∀ b, (st.get b).balance = (s₀.get b).balance

theorem balRel_closed (s₀ : State) (ctx : CallContext) : ClosedNB (BalRel s₀) ctx where
  storage _ st τ k v h b := by
    by_cases hb : ctx.recipient = b
    · subst hb
      exact (State.get_writeAccount_balance _ _ _ _ rfl).trans (h _)
    · exact (congrArg Account.balance (State.get_writeAccount_ne _ _ hb _)).trans (h b)
  transient _ st τ k v h := h
  nonce _ st τ h b := by
    by_cases hb : ctx.recipient = b
    · subst hb
      exact (State.get_writeAccount_balance _ _ _ _ rfl).trans (h _)
    · exact (congrArg Account.balance (State.get_writeAccount_ne _ _ hb _)).trans (h b)

end Blanc.Chain
