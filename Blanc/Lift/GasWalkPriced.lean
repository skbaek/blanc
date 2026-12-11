import Blanc.Lift.GasWalk
import Jaune.FrameRun.Warmth

/-!
# Storage priced by what the walk knows (W12, contract-neutral)

`Sh.sload` counts every `SLOAD` cold (`2100`) and `Sh.sstore` every `SSTORE` at its worst case
(`22100`). This module prices them by facts a walk can prove at the site:

* Jaune's cost, read off `SstoreRow.ofRules` under the walks' rules (`WalkRules`): an `SSTORE`
  that does not set a clear word from zero (`¬ (current = 0 ∧ new ≠ 0)`) costs at most `5000`
  (`sstoreCost_le_nz`); on a warm slot at most `2900` (`sstoreCost_warm_le_nz`); any `SSTORE` on
  a warm slot at most `20000` (`sstoreCost_warm_le`); a warm `SLOAD` costs `100`.
* Warmth is Jaune's `(recipient, key) ∈ s.accessedStorageKeys`, in the frame state's substate,
  which `Sh` does not carry. No new `Sh` field: `Sh.sload_mark` / `Sh.sstore_mark` hand the
  continuation the key's warmth after the step, and `Sh.warm` carries a warm key across any
  stretch of steps that goes on in the frame (accessed keys only grow there:
  `step_next_accessedStorageKeys`), so the warm fact is proved at the use site.
* The combinators `Sh.sstore_nz`, `Sh.sstore_warm`, `Sh.sstore_warm_nz`, `Sh.sload_warm` have
  `Sh.sstore`'s and `Sh.sload`'s interface, with the warm fact or the nonzero fact as one more
  premise and a smaller numeral.
-/

namespace Blanc.Lift

open Jaune

/-! ### Jaune's `SSTORE` cost under the walks' rules -/

/-- The execution charge of an `SSTORE` under a fork with the walks' rules, as Jaune's table
row prices it: the cold surcharge, then net metering by the original, current and new words. -/
theorem sstoreRow_gasCost {f : Fork} (hf : WalkRules f) (cold : Bool) (n o c : U256) :
    (SstoreRow.ofRules (Fork.ruleSet f)).gasCost cold n o c =
      sstoreRegimeGasCost istanbulSstore .eip2929 (if cold then Gas.coldSloadCost else 0) n o c := by
  unfold SstoreRow.ofRules
  rw [hf.noStateGas]
  dsimp only
  rw [hf.sstore, hf.access]

/-- **An `SSTORE` that does not set a clear word costs at most `5000`**: when the current word
is nonzero or the new word is zero, the charge is at most the cold surcharge `2100` and the
reset price `2900`. Only the current word is needed: if the original word differs, the charge
is the warm price `100` and the surcharge. -/
theorem sstoreCost_le_nz (cold : Bool) {n o c : U256} (hnz : ¬ (c = 0 ∧ n ≠ 0)) :
    sstoreRegimeGasCost istanbulSstore .eip2929 (if cold then Gas.coldSloadCost else 0) n o c ≤
      5000 := by
  unfold sstoreRegimeGasCost
  dsimp only [istanbulSstore]
  unfold Gas.sstoreSetGas Gas.sstoreResetGas Gas.warmStorageReadCost Gas.coldSloadCost
  by_cases h1 : o = c ∧ c ≠ n
  · obtain ⟨rfl, hcn⟩ := h1
    have ho : o ≠ 0 := fun h0 => hnz ⟨h0, fun hn => hcn (h0.trans hn.symm)⟩
    cases cold <;> simp only [hcn, ho, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
      Bool.false_eq_true] <;> omega
  · cases cold <;> simp only [h1, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- **On a warm slot, an `SSTORE` that does not set a clear word costs at most `2900`.** -/
theorem sstoreCost_warm_le_nz {n o c : U256} (hnz : ¬ (c = 0 ∧ n ≠ 0)) :
    sstoreRegimeGasCost istanbulSstore .eip2929 (if false then Gas.coldSloadCost else 0) n o c ≤
      2900 := by
  unfold sstoreRegimeGasCost
  dsimp only [istanbulSstore]
  unfold Gas.sstoreSetGas Gas.sstoreResetGas Gas.warmStorageReadCost Gas.coldSloadCost
  by_cases h1 : o = c ∧ c ≠ n
  · obtain ⟨rfl, hcn⟩ := h1
    have ho : o ≠ 0 := fun h0 => hnz ⟨h0, fun hn => hcn (h0.trans hn.symm)⟩
    simp only [hcn, ho, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Bool.false_eq_true]
    omega
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]
    omega

/-- **On a warm slot, any `SSTORE` costs at most `20000`.** -/
theorem sstoreCost_warm_le (n o c : U256) :
    sstoreRegimeGasCost istanbulSstore .eip2929 (if false then Gas.coldSloadCost else 0) n o c ≤
      20000 := by
  unfold sstoreRegimeGasCost
  dsimp only [istanbulSstore]
  unfold Gas.sstoreSetGas Gas.sstoreResetGas Gas.warmStorageReadCost Gas.coldSloadCost
  simp only [↓reduceIte, Bool.false_eq_true]
  split_ifs <;> omega

/-- The three bounds on a fork with the walks' rules, as Jaune's table row charges them: the
`SSTORE` row's charge is at most `5000` when it does not set a clear word, at most `2900` when
moreover the slot is warm, and at most `20000` on a warm slot. -/
theorem sstoreRow_gasCost_le {f : Fork} (hf : WalkRules f) {n o c : U256} :
    (∀ cold, ¬ (c = 0 ∧ n ≠ 0) → (SstoreRow.ofRules (Fork.ruleSet f)).gasCost cold n o c ≤ 5000) ∧
    (¬ (c = 0 ∧ n ≠ 0) → (SstoreRow.ofRules (Fork.ruleSet f)).gasCost false n o c ≤ 2900) ∧
    (SstoreRow.ofRules (Fork.ruleSet f)).gasCost false n o c ≤ 20000 := by
  refine ⟨fun cold hnz => ?_, fun hnz => ?_, ?_⟩ <;> rw [sstoreRow_gasCost hf]
  · exact sstoreCost_le_nz cold hnz
  · exact sstoreCost_warm_le_nz hnz
  · exact sstoreCost_warm_le n o c

/-! ### The storage steps, with their exact charge and the key's warmth -/

/-- A store row's touch changes the accessed keys only by the key it warms. -/
theorem applyStoreTouch_accessedStorageKeys (rules : ForkRules) (a : Address) (touch : StoreTouch)
    (s : Frame.State) :
    (s.applyStoreTouch rules a touch).accessedStorageKeys =
      match touch.warmKey with
      | none => s.accessedStorageKeys
      | some k => s.accessedStorageKeys.insert (a, k) := by
  rcases touch with ⟨rs, wk, nr, ra, wr⟩
  cases rs <;> cases wk <;> cases nr <;> cases ra <;> (try rcases wr with _ | ⟨_ | _⟩) <;>
    rfl

/-- A key warmed by a touch, or already warm, is warm after it. -/
theorem mem_applyStoreTouch_accessedStorageKeys {rules : ForkRules} {a : Address}
    {touch : StoreTouch} {s : Frame.State} {x : Address × U256}
    (h : x ∈ s.accessedStorageKeys) : x ∈ (s.applyStoreTouch rules a touch).accessedStorageKeys := by
  rw [applyStoreTouch_accessedStorageKeys]
  cases touch.warmKey with
  | none => exact h
  | some k => exact Std.HashSet.mem_insert.2 (Or.inr h)

/-- The slot's charge as Jaune's `SSTORE` row reads it from the running frame: coldness from the
accessed keys, the original word from the transaction's start state, the current word. -/
abbrev sstoreCharge (r : Frame.Running) (k v : U256) : Nat :=
  sstoreRegimeGasCost istanbulSstore .eip2929
    (if decide ((r.context.recipient, k) ∉ r.state.accessedStorageKeys) then Gas.coldSloadCost
      else 0)
    v (r.state.originalStorageValue r.context.tx.originalState r.context.recipient k)
    (r.state.storageValue r.context.recipient k)

/-- `SSTORE` under the walks' rules, priced exactly: with more than the stipend left and at
least the slot's charge, the recipient's word is written for exactly `sstoreCharge`, the key
is warm after the step, and no accessed key is lost. -/
theorem Forward.step_sstore_priced {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .sstore))
    (hsg : r.context.block.rules.stateGas = none)
    (hacc : r.context.block.rules.access = .eip2929)
    (hss : r.context.block.rules.sstore = istanbulSstore)
    (hst : r.context.isStatic = false)
    {k v : U256} {rest : List U256} (hs : r.state.machine.stack = k :: v :: rest)
    (hsen : Gas.callStipend + 1 ≤ r.state.machine.gasLeft)
    (hg : sstoreCharge r k v ≤ r.state.machine.gasLeft) :
    ∃ s', step r = .ok (.next (r.pc + 1) s') ∧
      s'.machine.stack = rest ∧ s'.machine.memory = r.state.machine.memory ∧
      s'.machine.gasLeft = r.state.machine.gasLeft - sstoreCharge r k v ∧
      s'.world = sstoreWorld r.state.world r.context.recipient k v ∧
      (r.context.recipient, k) ∈ s'.accessedStorageKeys ∧
      ∀ x ∈ r.state.accessedStorageKeys, x ∈ s'.accessedStorageKeys := by
  rw [step_of_next hdec]
  have hsentry : ¬ r.state.machine.gasLeft < Gas.callStipend + 1 := by omega
  refine ⟨?s, ?h1, ?h2⟩
  case h1 =>
    simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      SstoreRow.step, SstoreRow.ofRules, Frame.State.liftStore, Frame.State.slotView, hsg, hacc,
      hss, hst, NextOp.size, Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub,
      ↓reduceIte, Step.ofHalt, Bool.true_and, Bool.false_eq_true, Bool.not_false,
      Bool.and_false, show istanbulSstore.stipendSentry = true from rfl,
      show istanbulSstore.netMetering = true from rfl, Machine.creditStateGasRefund, Nat.zero_min, Nat.add_zero,
      Nat.sub_zero, hsentry, hg, Machine.chargeStateGas, Nat.zero_le]
    rfl
  case h2 =>
    refine ⟨?_, ?_, ?_, ?_, ?_, fun x hx => mem_applyStoreTouch_accessedStorageKeys hx⟩
    · rw [Frame.State.applyStoreTouch_machine]
    · rw [Frame.State.applyStoreTouch_machine]
    · rw [Frame.State.applyStoreTouch_machine]
    · cases decide ((r.context.recipient, k) ∉ r.state.accessedStorageKeys) <;> rfl
    · rw [applyStoreTouch_accessedStorageKeys]
      by_cases hk : (r.context.recipient, k) ∈ r.state.accessedStorageKeys
      · simp only [hk, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [hk, not_false_eq_true, decide_true, ↓reduceIte]
        exact Std.HashSet.mem_insert_self

/-- A read row's touch changes the accessed keys only by the slot it warms. -/
theorem applyReadTouch_accessedStorageKeys (rules : ForkRules) (t : ReadTouch) (s : Frame.State) :
    (s.applyReadTouch rules t).accessedStorageKeys =
      match t.warmed with
      | some (.slot a k) => s.accessedStorageKeys.insert (a, k)
      | _ => s.accessedStorageKeys := by
  rcases t with ⟨w, rd⟩
  rcases w with _ | ⟨_⟩ | ⟨_, _⟩ <;> rcases rd with _ | ⟨_⟩ | ⟨_, _⟩ <;> rfl

theorem mem_applyReadTouch_accessedStorageKeys {rules : ForkRules} {t : ReadTouch}
    {s : Frame.State} {x : Address × U256} (h : x ∈ s.accessedStorageKeys) :
    x ∈ (s.applyReadTouch rules t).accessedStorageKeys := by
  rw [applyReadTouch_accessedStorageKeys]
  rcases t with ⟨w, rd⟩
  rcases w with _ | ⟨_⟩ | ⟨_, _⟩
  · exact h
  · exact h
  · exact Std.HashSet.mem_insert.2 (Or.inr h)

/-- `SLOAD` under EIP-2929 access, with the key's warmth: the charge is the warm price exactly
when the key is warm, the key is warm after the step, and no accessed key is lost. -/
theorem Forward.step_sload_keys {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .sload))
    (hacc : r.context.block.rules.access = .eip2929)
    {k : U256} {rest : List U256} (hs : r.state.machine.stack = k :: rest)
    (hg : Gas.coldSloadCost ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    ∃ s' acc, ((r.context.recipient, k) ∈ r.state.accessedStorageKeys →
        acc = Gas.warmStorageReadCost) ∧
      (acc = Gas.warmStorageReadCost ∨ acc = Gas.coldSloadCost) ∧
      step r = .ok (.next (r.pc + 1) s') ∧
      s'.machine.stack = (Jaune.State.get r.state.world.state r.context.recipient).storage.get k
        :: rest ∧
      s'.machine.memory = r.state.machine.memory ∧
      s'.machine.gasLeft = r.state.machine.gasLeft - acc ∧ s'.world = r.state.world ∧
      (r.context.recipient, k) ∈ s'.accessedStorageKeys ∧
      ∀ x ∈ r.state.accessedStorageKeys, x ∈ s'.accessedStorageKeys := by
  have hwarm : Gas.warmStorageReadCost ≤ r.state.machine.gasLeft :=
    Nat.le_trans (by decide) hg
  rw [step_of_next hdec]
  by_cases hk : ((r.context.recipient, k) : Address × U256) ∈ r.state.accessedStorageKeys
  · refine ⟨?s, Gas.warmStorageReadCost, fun _ => rfl, .inl rfl, ?h1, ?h2⟩
    case h1 =>
      simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
        ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
        Frame.State.liftRead, Frame.State.readView, NextOp.size, hacc, hk,
        Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hwarm, ↓reduceIte,
        Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
      rfl
    case h2 =>
      refine ⟨rfl, rfl, rfl, rfl, mem_applyReadTouch_accessedStorageKeys hk,
        fun x hx => mem_applyReadTouch_accessedStorageKeys hx⟩
  · refine ⟨?t, Gas.coldSloadCost, fun h => absurd h hk, .inr rfl, ?h1, ?h2⟩
    case h1 =>
      simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
        ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
        Frame.State.liftRead, Frame.State.readView, NextOp.size, hacc, hk,
        Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hg, ↓reduceIte,
        Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
      rfl
    case h2 =>
      refine ⟨rfl, rfl, rfl, rfl, ?_, fun x hx => mem_applyReadTouch_accessedStorageKeys hx⟩
      rw [applyReadTouch_accessedStorageKeys]
      exact Std.HashSet.mem_insert_self

/-- `SLOAD` of a warm key: the charge is the warm price, which is all the gas it needs. -/
theorem Forward.step_sload_warm {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .sload))
    (hacc : r.context.block.rules.access = .eip2929)
    {k : U256} {rest : List U256} (hs : r.state.machine.stack = k :: rest)
    (hk : ((r.context.recipient, k) : Address × U256) ∈ r.state.accessedStorageKeys)
    (hwarm : Gas.warmStorageReadCost ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    ∃ s', step r = .ok (.next (r.pc + 1) s') ∧
      s'.machine.stack = (Jaune.State.get r.state.world.state r.context.recipient).storage.get k
        :: rest ∧
      s'.machine.memory = r.state.machine.memory ∧
      s'.machine.gasLeft = r.state.machine.gasLeft - Gas.warmStorageReadCost ∧
      s'.world = r.state.world ∧
      ∀ x ∈ r.state.accessedStorageKeys, x ∈ s'.accessedStorageKeys := by
  rw [step_of_next hdec]
  refine ⟨?s, ?h1, ?h2⟩
  case h1 =>
    simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
      Frame.State.liftRead, Frame.State.readView, NextOp.size, hacc, hk,
      Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hwarm, ↓reduceIte,
      Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
    rfl
  case h2 =>
    exact ⟨rfl, rfl, rfl, rfl, fun x hx => mem_applyReadTouch_accessedStorageKeys hx⟩

/-! ### Accessed keys only grow while a frame goes on

The storage-key counterpart of Jaune's `step_next_accessedAddresses`
(`Jaune/FrameRun/Warmth.lean`), with the same walk: every instruction that goes on in the same
frame keeps every accessed storage key (`step_next_accessedStorageKeys`), so a stretch of a
walk that makes no call does too (`CallFreePrefix.keys`, `Sh.warm`). No premise on the fork. -/


/-! ### Primitive laws -/

private theorem keys_addAccessedAddress {a : Address × U256} {s : Frame.State} (x : Address)
    (h : a ∈ s.accessedStorageKeys) : a ∈ (s.addAccessedAddress x).accessedStorageKeys :=
  h

private theorem keys_accessDelegation {a : Address × U256} {s : Frame.State} (rules : ForkRules) (x : Address)
    (h : a ∈ s.accessedStorageKeys) : a ∈ (ForkRules.accessDelegation rules s x).2.2.2.2.accessedStorageKeys := by
  unfold ForkRules.accessDelegation
  cases rules.delegationEnabled with
  | false => exact h
  | true =>
    unfold GasSchedule.accessDelegation
    dsimp only
    cases getDelegatedCodeAddress (s.code x) with
    | none => exact h
    | some adr => exact keys_addAccessedAddress adr h

private theorem keys_completeDelegation {a : Address × U256} {s : Frame.State} (d : Bool) (x : Address)
    (h : a ∈ s.accessedStorageKeys) : a ∈ (completeDelegationAccess s d x).2.accessedStorageKeys := by
  cases d with
  | false => exact h
  | true => exact keys_addAccessedAddress x h

private theorem keys_accessRule {a : Address × U256} {s : Frame.State} (acc : AccessSchedule) (x : Address)
    (h : a ∈ s.accessedStorageKeys) :
    a ∈ (match acc with | .eip2929 => s.addAccessedAddress x | .flat _ => s).accessedStorageKeys := by
  cases acc with
  | flat _ => exact h
  | eip2929 => exact keys_addAccessedAddress x h

private theorem keys_withMachine {a : Address × U256} {s : Frame.State} (m : Machine)
    (h : a ∈ s.accessedStorageKeys) : a ∈ (s.withMachine m).accessedStorageKeys := h

private theorem keys_withWorld {a : Address × U256} {s : Frame.State} (w : World)
    (h : a ∈ s.accessedStorageKeys) : a ∈ (s.withWorld w).accessedStorageKeys := h

private theorem keys_withTrail {a : Address × U256} {s : Frame.State} (t : Trail)
    (h : a ∈ s.accessedStorageKeys) : a ∈ (s.withTrail t).accessedStorageKeys := h

/-- Close a membership goal on a state built from a warm one by the primitives. Every step
matches at reducible transparency, so no state function is unfolded. -/
syntax "keys_leaf" : tactic
macro_rules | `(tactic| keys_leaf) => `(tactic| with_reducible assumption)
macro_rules | `(tactic| keys_leaf) => `(tactic| ((with_reducible apply keys_withMachine); keys_leaf))
macro_rules | `(tactic| keys_leaf) => `(tactic| ((with_reducible apply keys_withWorld); keys_leaf))
macro_rules | `(tactic| keys_leaf) => `(tactic| ((with_reducible apply keys_withTrail); keys_leaf))
macro_rules | `(tactic| keys_leaf) => `(tactic| ((with_reducible apply keys_addAccessedAddress); keys_leaf))
macro_rules | `(tactic| keys_leaf) => `(tactic| ((with_reducible apply keys_accessDelegation); keys_leaf))
macro_rules | `(tactic| keys_leaf) => `(tactic| ((with_reducible apply keys_completeDelegation); keys_leaf))
macro_rules | `(tactic| keys_leaf) => `(tactic| ((apply keys_accessRule); keys_leaf))

/-! ### Plain instructions and jumps -/

/-- A family step that goes on keeps every accessed storage key. -/
theorem Family.step_accessedStorageKeys {f : Family} {x : Frame.Running} {s : Frame.State}
    (h : f.step x = .ok s) {a : Address × U256} (ha : a ∈ x.state.accessedStorageKeys) :
    a ∈ s.accessedStorageKeys := by
  cases f with
  | word row | shuffle row | memory row =>
    simp only [Family.step, Frame.State.liftMachine] at h
    split at h
    · cases h
    · cases h; exact ha
  | log row =>
    simp only [Family.step, Frame.State.liftLog] at h
    split at h
    · cases h
    · cases h; exact ha
  | read row =>
    simp only [Family.step, Frame.State.liftRead] at h
    split at h
    · cases h
    · cases h
      rename_i t _
      unfold Frame.State.applyReadTouch
      rcases t with ⟨warmed, read⟩
      rcases warmed with _ | ⟨b⟩ | ⟨b, k⟩ <;> rcases read with _ | ⟨c⟩ | ⟨c, l⟩
      all_goals first | exact ha | exact Std.HashSet.mem_insert.2 (Or.inr ha)
  | store kind =>
    cases kind <;> simp only [Family.step, Frame.State.liftStore] at h <;> split at h
    all_goals first
      | cases h; done
      | (cases h; exact mem_applyStoreTouch_accessedStorageKeys ha)

/-! ### Message instructions that finish without a frame -/

/-- What a finished message instruction leaves warm. A spawn is covered by
`step_spawn_accessedStorageKeys`. -/
private def KeyDonePost (a : Address × U256) : MessageOp.Outcome → Prop
  | .done (.ok t) => a ∈ t.accessedStorageKeys
  | _ => True

private abbrev KeyDoneWalk (a : Address × U256) (x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome) : Prop :=
  Walk (fun _ => True) (KeyDonePost a) x

private theorem ofExcept_keyDonePost {a : Address × U256} {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : KeyDoneWalk a x) : KeyDonePost a (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error _ => trivial
  | ok _ => exact hx

private theorem kwalk_liftMachineValue {α β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {s : Frame.State}
    {core : Machine → Except (ExceptionalHalt × Machine) (α × Machine)}
    {k : α × Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : a ∈ s.accessedStorageKeys)
    (hk : ∀ v s', a ∈ s'.accessedStorageKeys → Walk (fun _ => True) (P a) (k (v, s'))) :
    Walk (fun _ => True) (P a) (s.liftMachineValue core >>= k) := by
  unfold Frame.State.liftMachineValue
  cases core s.machine with
  | error _ => trivial
  | ok p => exact hk p.1 (s.withMachine p.2) hs

private theorem kwalk_liftMachine {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {s : Frame.State}
    {core : Machine → Except (ExceptionalHalt × Machine) Machine}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : a ∈ s.accessedStorageKeys) (hk : ∀ s', a ∈ s'.accessedStorageKeys → Walk (fun _ => True) (P a) (k s')) :
    Walk (fun _ => True) (P a) (s.liftMachine core >>= k) := by
  unfold Frame.State.liftMachine
  cases core s.machine with
  | error _ => trivial
  | ok m => exact hk (s.withMachine m) hs

private theorem kwalk_pop {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {s : Frame.State}
    {k : U256 × Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : a ∈ s.accessedStorageKeys) (hk : ∀ v s', a ∈ s'.accessedStorageKeys → Walk (fun _ => True) (P a) (k (v, s'))) :
    Walk (fun _ => True) (P a) (s.pop >>= k) :=
  kwalk_liftMachineValue hs hk

private theorem kwalk_popToNat {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {s : Frame.State}
    {k : Nat × Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : a ∈ s.accessedStorageKeys) (hk : ∀ v s', a ∈ s'.accessedStorageKeys → Walk (fun _ => True) (P a) (k (v, s'))) :
    Walk (fun _ => True) (P a) (s.popToNat >>= k) :=
  kwalk_liftMachineValue hs hk

private theorem kwalk_popToAddress {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {s : Frame.State}
    {k : Address × Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : a ∈ s.accessedStorageKeys) (hk : ∀ v s', a ∈ s'.accessedStorageKeys → Walk (fun _ => True) (P a) (k (v, s'))) :
    Walk (fun _ => True) (P a) (s.popToAddress >>= k) :=
  kwalk_liftMachineValue hs hk

private theorem kwalk_chargeGas {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {s : Frame.State} {cost : Nat}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : a ∈ s.accessedStorageKeys) (hk : ∀ s', a ∈ s'.accessedStorageKeys → Walk (fun _ => True) (P a) (k s')) :
    Walk (fun _ => True) (P a) (s.chargeGas cost >>= k) :=
  kwalk_liftMachine hs hk

private theorem kwalk_chargeStateGas {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {s : Frame.State} {amount : Nat}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : a ∈ s.accessedStorageKeys) (hk : ∀ s', a ∈ s'.accessedStorageKeys → Walk (fun _ => True) (P a) (k s')) :
    Walk (fun _ => True) (P a) (s.chargeStateGas amount >>= k) :=
  kwalk_liftMachine hs hk

private theorem kwalk_push {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {s : Frame.State} {x : U256}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : a ∈ s.accessedStorageKeys) (hk : ∀ s', a ∈ s'.accessedStorageKeys → Walk (fun _ => True) (P a) (k s')) :
    Walk (fun _ => True) (P a) (s.push x >>= k) :=
  kwalk_liftMachine hs hk

private theorem kwalk_ok {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {s : Frame.State}
    {k : Frame.State → Except (ExceptionalHalt × Frame.State) β}
    (hs : a ∈ s.accessedStorageKeys) (hk : ∀ s', a ∈ s'.accessedStorageKeys → Walk (fun _ => True) (P a) (k s')) :
    Walk (fun _ => True) (P a) (Except.ok s >>= k) :=
  hk s hs

private theorem kwalk_assert {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {p : Prop} [Decidable p] {e : ExceptionalHalt × Frame.State}
    {k : Unit → Except (ExceptionalHalt × Frame.State) β} (hk : Walk (fun _ => True) (P a) (k ())) :
    Walk (fun _ => True) (P a) (Except.assert p e >>= k) := by
  unfold Except.assert
  split
  · exact hk
  · trivial

private theorem kwalk_assertDynamic {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {s : Frame.State} {ctx : CallContext}
    {k : Unit → Except (ExceptionalHalt × Frame.State) β} (hk : Walk (fun _ => True) (P a) (k ())) :
    Walk (fun _ => True) (P a) (s.assertDynamic ctx >>= k) :=
  kwalk_assert hk

private theorem kwalk_ite {β : Type} {P : Address × U256 → β → Prop} {a : Address × U256} {c : Prop} [Decidable c]
    {t e : Except (ExceptionalHalt × Frame.State) β} (ht : Walk (fun _ => True) (P a) t) (he : Walk (fun _ => True) (P a) e) :
    Walk (fun _ => True) (P a) (if c then t else e) := by
  split
  · exact ht
  · exact he

/-- What a jump leaves warm. -/
private def KeyJumpPost (a : Address × U256) (p : Nat × Frame.State) : Prop := a ∈ p.2.accessedStorageKeys

private theorem key_jump_walk (pc : Nat) (ctx : CallContext) (s : Frame.State) (j : JumpOp) {a : Address × U256}
    (h : a ∈ s.accessedStorageKeys) :
    Walk (fun _ => True) (KeyJumpPost a) (JumpOp.stepCore pc ctx s j) := by
  cases j <;> simp only [JumpOp.stepCore]
  all_goals repeat' (first
    | (apply kwalk_pop; assumption; intro _ _ _)
    | (apply kwalk_chargeGas; assumption; intro _ _)
    | apply kwalk_assert
    | split
    | assumption)

/-- A jump that goes on keeps every accessed storage key. -/
theorem JumpOp.step_accessedStorageKeys {x r : Frame.Running} {j : JumpOp} (h : JumpOp.step x j = .ok r)
    {a : Address × U256} (ha : a ∈ x.state.accessedStorageKeys) : a ∈ r.state.accessedStorageKeys := by
  unfold JumpOp.step at h
  cases hj : JumpOp.stepCore x.pc x.context x.state j with
  | error e => rw [hj] at h; cases h
  | ok p =>
    rcases p with ⟨pc, s⟩
    rw [hj] at h
    cases h
    have hw := key_jump_walk x.pc x.context x.state j ha
    rw [hj] at hw
    exact hw

private theorem kwalk_done {a : Address × U256} {t : Frame.State} (h : a ∈ t.accessedStorageKeys) :
    KeyDoneWalk a (pure (.done (.ok t))) := h

private theorem kwalk_tail {a : Address × U256} {o : MessageOp.Outcome} (h : KeyDonePost a o) : KeyDoneWalk a (pure o) := h

private theorem prepareCall_keyDonePost {a : Address × U256} {ctx s gas value caller target addr transfer static
    ii il oi ol code disabled} (h : a ∈ s.accessedStorageKeys) :
    KeyDonePost a (prepareCall.step ctx s gas value caller target addr transfer static ii il oi ol code
      disabled) := by
  unfold prepareCall.step
  dsimp only
  split
  · apply ofExcept_keyDonePost
    exact kwalk_push h fun t ht => kwalk_done ht
  · trivial

private theorem prepareCallAmsterdam_keyDonePost {a : Address × U256} {ctx rules s gas reservoir value caller
    target addr transfer static ii il oi ol code disabled charged insufficient}
    (h : a ∈ s.accessedStorageKeys) :
    KeyDonePost a (prepareCallAmsterdam.step ctx rules s gas reservoir value caller target addr transfer
      static ii il oi ol code disabled charged insufficient) := by
  unfold prepareCallAmsterdam.step
  dsimp only
  split
  · apply ofExcept_keyDonePost
    cases charged <;> exact kwalk_push h fun t ht => kwalk_done ht
  · trivial

private theorem prepareCreate_keyDonePost {a : Address × U256} {ctx s value addr i len}
    (h : a ∈ s.accessedStorageKeys) : KeyDonePost a (prepareCreate.step ctx s value addr i len) := by
  unfold prepareCreate.step
  apply ofExcept_keyDonePost
  try dsimp only
  apply kwalk_assert
  apply kwalk_assertDynamic
  split
  · exact kwalk_push h fun t ht => kwalk_done ht
  · split
    · exact kwalk_push (keys_addAccessedAddress _ h) fun t ht => kwalk_done ht
    · exact True.intro

private theorem prepareCreateAmsterdam_keyDonePost {a : Address × U256} {ctx rules s value addr i len}
    (h : a ∈ s.accessedStorageKeys) : KeyDonePost a (prepareCreateAmsterdam.step ctx rules s value addr i len) := by
  unfold prepareCreateAmsterdam.step
  apply ofExcept_keyDonePost
  try dsimp only
  split
  · exact kwalk_push h fun t ht => kwalk_done ht
  · split
    all_goals first
      | (apply kwalk_chargeStateGas; exact keys_addAccessedAddress addr h)
      | (apply kwalk_ok; exact keys_addAccessedAddress addr h)
    all_goals
      intro t ht
      split
      · exact kwalk_push ht fun u hu => kwalk_done hu
      · exact True.intro

local macro "key_done_walk" : tactic => `(tactic| repeat' (first
  | (with_reducible apply kwalk_ite)
  | ((with_reducible apply kwalk_pop); (solve | keys_leaf); intro _ _ _; try dsimp only)
  | ((with_reducible apply kwalk_popToNat); (solve | keys_leaf); intro _ _ _; try dsimp only)
  | ((with_reducible apply kwalk_popToAddress); (solve | keys_leaf); intro _ _ _; try dsimp only)
  | ((with_reducible apply kwalk_chargeGas); (solve | keys_leaf); intro _ _; try dsimp only)
  | ((with_reducible apply kwalk_chargeStateGas); (solve | keys_leaf); intro _ _; try dsimp only)
  | ((with_reducible apply kwalk_ok); (solve | keys_leaf); intro _ _; try dsimp only)
  | ((with_reducible apply kwalk_push); (solve | keys_leaf); intro _ _; try dsimp only)
  | ((with_reducible apply kwalk_assert); try dsimp only)
  | ((with_reducible apply kwalk_assertDynamic); try dsimp only)
  | ((with_reducible apply kwalk_done); keys_leaf)
  | ((with_reducible apply kwalk_tail); first
      | (apply prepareCall_keyDonePost; keys_leaf)
      | (apply prepareCallAmsterdam_keyDonePost; keys_leaf)
      | (apply prepareCreate_keyDonePost; keys_leaf)
      | (apply prepareCreateAmsterdam_keyDonePost; keys_leaf))
  | (apply (Walk.error_iff _).mpr; trivial)))

/-- One message operation's walk, under each state-gas regime, as its own declaration. -/
local macro "key_done_message " name:ident " for " op:term : command =>
  `(private theorem $name (ctx : CallContext) (s : Frame.State) {a : Address × U256}
      (h : a ∈ s.accessedStorageKeys) : KeyDonePost a (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step]
    split <;> apply ofExcept_keyDonePost <;> key_done_walk)

key_done_message call_keyDonePost for .call
key_done_message callcode_keyDonePost for .callcode
key_done_message delegatecall_keyDonePost for .delegatecall
key_done_message staticcall_keyDonePost for .staticcall
key_done_message create_keyDonePost for .create

private theorem create2_keyDonePost (ctx : CallContext) (s : Frame.State) {a : Address × U256}
    (h : a ∈ s.accessedStorageKeys) : KeyDonePost a (MessageOp.step ctx s .create2) := by
  simp only [MessageOp.step]
  cases ctx.block.rules.opcodes.create2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; trivial
  | true =>
    simp only [↓reduceIte]
    split <;> apply ofExcept_keyDonePost <;> key_done_walk

private theorem op_keyDonePost (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp) {a : Address × U256}
    (h : a ∈ s.accessedStorageKeys) : KeyDonePost a (MessageOp.step ctx s op) := by
  cases op with
  | call => exact call_keyDonePost ctx s h
  | callcode => exact callcode_keyDonePost ctx s h
  | delegatecall => exact delegatecall_keyDonePost ctx s h
  | staticcall => exact staticcall_keyDonePost ctx s h
  | create => exact create_keyDonePost ctx s h
  | create2 => exact create2_keyDonePost ctx s h

/-- A message instruction that finishes without opening a frame keeps every accessed storage key. -/
theorem MessageOp.step_done_accessedStorageKeys {ctx : CallContext} {s t : Frame.State}
    {x : Jaune.MessageOp} (h : MessageOp.step ctx s x = .done (.ok t)) {a : Address × U256}
    (ha : a ∈ s.accessedStorageKeys) : a ∈ t.accessedStorageKeys := by
  have hp := op_keyDonePost ctx s x ha
  rw [h] at hp
  exact hp

/-! ### One step and one resumption -/

/-- An instruction that goes on in the same frame keeps every accessed storage key. -/
theorem step_next_accessedStorageKeys {r : Frame.Running} {pc : Nat} {s : Frame.State}
    (h : step r = .ok (.next pc s)) {a : Address × U256} (ha : a ∈ r.state.accessedStorageKeys) :
    a ∈ s.accessedStorageKeys := by
  have ofHalt : ∀ {pc' : Nat} {x : Except (ExceptionalHalt × Frame.State) Frame.State},
      Step.ofHalt pc' x = .next pc s → x = .ok s := by
    intro pc' x hx
    cases x with
    | error e => cases hx
    | ok t => cases hx; rfl
  unfold step at h
  split at h
  · cases h
  · rename_i n _
    have hn := Except.ok.inj h
    cases n with
    | plain op => exact Family.step_accessedStorageKeys (ofHalt hn) ha
    | push xs _ => exact Family.step_accessedStorageKeys (ofHalt hn) ha
    | dupn imm => exact Family.step_accessedStorageKeys (ofHalt hn) ha
    | swapn imm => exact Family.step_accessedStorageKeys (ofHalt hn) ha
    | exchange imm => exact Family.step_accessedStorageKeys (ofHalt hn) ha
    | message x =>
      simp only [NextOp.step] at hn
      cases hs : MessageOp.step r.context r.state x with
      | spawn f p => rw [hs] at hn; cases hn
      | done res =>
        rw [hs] at hn
        exact MessageOp.step_done_accessedStorageKeys (by rw [hs, ofHalt hn]) ha
  · rename_i j _
    have hj := Except.ok.inj h
    unfold Step.ofJump at hj
    split at hj
    · cases hj
    · rename_i r' hr
      cases hj
      exact JumpOp.step_accessedStorageKeys hr ha
  · rename_i l _
    cases he : HaltOp.step r.context r.state l <;> rw [he] at h <;> cases h

/-- Every storage key accessed at the start of a stretch that makes no call is accessed at its
end. -/
theorem CallFreePrefix.keys {r s : Frame.Running} (p : Frame.Run.Prefix r s) (hp : CallFree p)
    {a : Address × U256} (ha : a ∈ r.state.accessedStorageKeys) : a ∈ s.state.accessedStorageKeys := by
  cases p with
  | stop => exact ha
  | next h rest => exact CallFreePrefix.keys rest hp (step_next_accessedStorageKeys h ha)
  | callDone => exact hp.elim
  | callRan => exact hp.elim
termination_by sizeOf p

/-- A walk keeps a warm storage key: what it reaches is reached with the key still warm. -/
theorem Reach.keys {r : Frame.Running} {Q : Frame.Running → Prop} {a : Address × U256}
    (h : Reach r Q) (ha : a ∈ r.state.accessedStorageKeys) :
    Reach r fun t => Q t ∧ a ∈ t.state.accessedStorageKeys := by
  obtain ⟨e, ⟨p, hp⟩, he⟩ := h
  exact ⟨e, ⟨⟨p, hp⟩⟩, he, CallFreePrefix.keys p hp ha⟩

/-- **A warm key stays warm across a stretch of a walk.** `run` is any stretch of combinators
from `s`, written as for any target (`fun k => h.bin … fun _ h' => … k`), handing its end
state's fact `R` to the continuation; the continuation then also knows the key is still warm.
Accessed keys only grow along a stretch that makes no call (`step_next_accessedStorageKeys`),
so this needs no field in `Sh`. -/
theorem Sh.warm {ctx : CallContext} {pc pc' : Nat} {s : Frame.State} {a : Address × U256}
    {R : Frame.State → Prop} {P : Frame.Running → Prop}
    (ha : a ∈ s.accessedStorageKeys)
    (run : ∀ {P' : Frame.Running → Prop}, (∀ t, R t → Reach ⟨pc', ctx, t⟩ P') →
      Reach ⟨pc, ctx, s⟩ P')
    (k : ∀ t, R t → a ∈ t.accessedStorageKeys → Reach ⟨pc', ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hr := Reach.keys (run (P' := fun e => e.pc = pc' ∧ e.context = ctx ∧ R e.state)
    fun t ht => Reach.here ⟨rfl, rfl, ht⟩) ha
  refine hr.trans fun e he => ?_
  obtain ⟨⟨hpc, hctx, hR⟩, hwarm⟩ := he
  rcases e with ⟨epc, ectx, es⟩
  dsimp only at hpc hctx hR hwarm
  subst hpc hctx
  exact k es hR hwarm

/-! ### The priced combinators

Each has the interface of `Sh.sload` or `Sh.sstore`: one more premise (the slot's warmth in the
frame state, or that the store does not set a clear word, read from the walk's world), and a
smaller numeral. -/

variable {code : ByteArray} {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- The `SSTORE` step under a fork with the walks' rules, for a walk: exact charge, warmth. -/
private theorem sstore_step {pc : Nat} {s : Frame.State} {key v : U256} {S : List U256}
    {m : Memory} {G c : Nat} (h : Sh W s (key :: v :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .sstore) = true)
    (hf : WalkRules ctx.block.fork) (hst : ctx.isStatic = false) {bound : Nat}
    (hb : sstoreCharge ⟨pc, ctx, s⟩ key v ≤ bound) (hsen : 2301 ≤ bound) (hg : c + bound ≤ G) :
    ∃ s', step ⟨pc, ctx, s⟩ = .ok (.next (pc + 1) s') ∧
      Sh (sstoreWorld W ctx.recipient key v) s' S m (G + (bound - sstoreCharge ⟨pc, ctx, s⟩ key v))
        (c + bound) ∧
      (ctx.recipient, key) ∈ s'.accessedStorageKeys := by
  obtain ⟨s', hstep, hstk, hmem, hgas, hw, hkey, -⟩ :=
    Forward.step_sstore_priced (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) (forks_gas _ hf).2
      (forks_access _ hf).2 (forks_sstore _ hf) hst h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.callStipend; omega)
      (by dsimp only; rw [h.gas]; omega)
  dsimp only at hstk hmem hgas hw hkey
  refine ⟨s', hstep, ⟨hstk, ?_, ?_, by omega, ?_⟩, hkey⟩
  · rw [hmem, h.memory]
  · rw [hgas, h.gas]
    omega
  · rw [hw, h.world]

/-- **`SSTORE` that does not set a clear word, priced `5000`.** As `Sh.sstore`, with the fact
that the slot's current word in the walk's world is nonzero or the new word is zero
(`¬ (current = 0 ∧ v ≠ 0)`): the charge is at most the cold surcharge and the reset price. -/
theorem Sh.sstore_nz {pc : Nat} {s : Frame.State} {key v : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (key :: v :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .sstore) = true)
    (hf : WalkRules ctx.block.fork) (hst : ctx.isStatic = false)
    (hnz : ¬ ((Jaune.State.get W.state ctx.recipient).storage.get key = 0 ∧ v ≠ 0))
    (hg : c + 5000 ≤ G) (c' : Nat) (hc' : c + 5000 = c')
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 5000 →
      Sh (sstoreWorld W ctx.recipient key v) s' S m G' c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hb : sstoreCharge ⟨pc, ctx, s⟩ key v ≤ 5000 := by
    apply sstoreCost_le_nz
    dsimp only
    change ¬ ((Jaune.State.get s.world.state ctx.recipient).storage.get key = 0 ∧ v ≠ 0)
    rw [h.world]
    exact hnz
  obtain ⟨s', hstep, hsh, -⟩ := sstore_step h hc hdec hf hst hb (by decide) hg
  exact Reach.next hstep (k s' _ (by omega) (by omega) (hc' ▸ hsh))

/-- **`SSTORE` on a warm slot, priced `20000`.** As `Sh.sstore`, with the slot's warmth in the
frame state. -/
theorem Sh.sstore_warm {pc : Nat} {s : Frame.State} {key v : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (key :: v :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .sstore) = true)
    (hf : WalkRules ctx.block.fork) (hst : ctx.isStatic = false)
    (hot : (ctx.recipient, key) ∈ s.accessedStorageKeys)
    (hg : c + 20000 ≤ G) (c' : Nat) (hc' : c + 20000 = c')
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 20000 →
      Sh (sstoreWorld W ctx.recipient key v) s' S m G' c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hb : sstoreCharge ⟨pc, ctx, s⟩ key v ≤ 20000 := by
    unfold sstoreCharge
    dsimp only
    rw [show decide ((ctx.recipient, key) ∉ s.accessedStorageKeys) = false from
      decide_eq_false (not_not.2 hot)]
    exact sstoreCost_warm_le _ _ _
  obtain ⟨s', hstep, hsh, -⟩ := sstore_step h hc hdec hf hst hb (by decide) hg
  exact Reach.next hstep (k s' _ (by omega) (by omega) (hc' ▸ hsh))

/-- **`SSTORE` on a warm slot that does not set a clear word, priced `2900`.** -/
theorem Sh.sstore_warm_nz {pc : Nat} {s : Frame.State} {key v : U256} {S : List U256}
    {m : Memory} {G c : Nat} (h : Sh W s (key :: v :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .sstore) = true)
    (hf : WalkRules ctx.block.fork) (hst : ctx.isStatic = false)
    (hot : (ctx.recipient, key) ∈ s.accessedStorageKeys)
    (hnz : ¬ ((Jaune.State.get W.state ctx.recipient).storage.get key = 0 ∧ v ≠ 0))
    (hg : c + 2900 ≤ G) (c' : Nat) (hc' : c + 2900 = c')
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2900 →
      Sh (sstoreWorld W ctx.recipient key v) s' S m G' c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hb : sstoreCharge ⟨pc, ctx, s⟩ key v ≤ 2900 := by
    unfold sstoreCharge
    dsimp only
    rw [show decide ((ctx.recipient, key) ∉ s.accessedStorageKeys) = false from
      decide_eq_false (not_not.2 hot)]
    apply sstoreCost_warm_le_nz
    change ¬ ((Jaune.State.get s.world.state ctx.recipient).storage.get key = 0 ∧ v ≠ 0)
    rw [h.world]
    exact hnz
  obtain ⟨s', hstep, hsh, -⟩ := sstore_step h hc hdec hf hst hb (by decide) hg
  exact Reach.next hstep (k s' _ (by omega) (by omega) (hc' ▸ hsh))

/-- **`SSTORE` at its worst case, handing on the key's warmth.** As `Sh.sstore` (`22100`), and
the continuation also knows the key is warm after the step. -/
theorem Sh.sstore_mark {pc : Nat} {s : Frame.State} {key v : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (key :: v :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .sstore) = true)
    (hf : WalkRules ctx.block.fork) (hst : ctx.isStatic = false)
    (hg : c + 22100 ≤ G) (c' : Nat) (hc' : c + 22100 = c')
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 22100 →
      Sh (sstoreWorld W ctx.recipient key v) s' S m G' c' →
      (ctx.recipient, key) ∈ s'.accessedStorageKeys → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hb : sstoreCharge ⟨pc, ctx, s⟩ key v ≤ 22100 := sstoreCost_le _ _ _ _
  obtain ⟨s', hstep, hsh, hkey⟩ := sstore_step h hc hdec hf hst hb (by decide) hg
  exact Reach.next hstep (k s' _ (by omega) (by omega) (hc' ▸ hsh) hkey)

/-- **`SLOAD` on a warm key, priced `100`.** As `Sh.sload`, with the key's warmth in the frame
state: the charge is exactly the warm price, so the start figure is unchanged. -/
theorem Sh.sload_warm {pc : Nat} {s : Frame.State} {key : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (key :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .sload) = true)
    (hf : WalkRules ctx.block.fork) (hot : (ctx.recipient, key) ∈ s.accessedStorageKeys)
    (hg : c + 100 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 100 = c')
    (k : ∀ s', Sh W s' ((Jaune.State.get W.state ctx.recipient).storage.get key :: S) m G c' →
        Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  obtain ⟨s', hstep, hstk, hmem, hgas, hw, -⟩ :=
    Forward.step_sload_warm (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) (forks_access _ hf).2 h.stack
      hot (by dsimp only; rw [h.gas]; unfold Gas.warmStorageReadCost; omega) hr
  dsimp only at hstk hmem hgas hw
  refine Reach.next hstep (k s' ⟨?_, ?_, ?_, by omega, ?_⟩)
  · rw [hstk, h.world]
  · rw [hmem, h.memory]
  · rw [hgas, h.gas]
    unfold Gas.warmStorageReadCost
    omega
  · rw [hw, h.world]

/-- **`SLOAD` priced cold, handing on the key's warmth.** As `Sh.sload` (`2100`), and the
continuation also knows the key is warm after the step. -/
theorem Sh.sload_mark {pc : Nat} {s : Frame.State} {key : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (key :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .sload) = true)
    (hf : WalkRules ctx.block.fork) (hg : c + 2100 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2100 = c')
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 →
      Sh W s' ((Jaune.State.get W.state ctx.recipient).storage.get key :: S) m G' c' →
      (ctx.recipient, key) ∈ s'.accessedStorageKeys → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  obtain ⟨s', acc, -, hle, hstep, hstk, hmem, hgas, hw, hkey, -⟩ :=
    Forward.step_sload_keys (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) (forks_access _ hf).2 h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.coldSloadCost; omega) hr
  dsimp only at hstk hmem hgas hw hkey hle
  have hacc' : 100 ≤ acc ∧ acc ≤ 2100 := by
    unfold Gas.warmStorageReadCost Gas.coldSloadCost at hle
    omega
  refine Reach.next hstep (k s' (G + (2100 - acc)) (by omega) (by omega)
    ⟨?_, ?_, ?_, by omega, ?_⟩ hkey)
  · rw [hstk, h.world]
  · rw [hmem, h.memory]
  · rw [hgas, h.gas]
    omega
  · rw [hw, h.world]

/-! ### Accessed addresses (EIP-2929) at a walk's calls

The address counterparts of `CallFreePrefix.keys`, `Reach.keys` and `Sh.warm`: accessed
addresses only grow along a stretch that makes no call (Jaune's `step_next_accessedAddresses`).
A `CALL` or `STATICCALL` whose callee is warm pays the warm access price, `100`, so its step
opens the child with `except64th (G − c − 100)` gas, with no existential over the price. -/

/-- Every address accessed at the start of a stretch that makes no call is accessed at its end. -/
theorem CallFreePrefix.warmAddr {r s : Frame.Running} (p : Frame.Run.Prefix r s) (hp : CallFree p)
    {a : Address} (ha : a ∈ r.state.accessedAddresses) : a ∈ s.state.accessedAddresses := by
  cases p with
  | stop => exact ha
  | next h rest => exact CallFreePrefix.warmAddr rest hp (step_next_accessedAddresses h ha)
  | callDone => exact hp.elim
  | callRan => exact hp.elim
termination_by sizeOf p

/-- A walk keeps a warm address: what it reaches is reached with the address still warm. -/
theorem Reach.warmAddr {r : Frame.Running} {Q : Frame.Running → Prop} {a : Address}
    (h : Reach r Q) (ha : a ∈ r.state.accessedAddresses) :
    Reach r fun t => Q t ∧ a ∈ t.state.accessedAddresses := by
  obtain ⟨e, ⟨p, hp⟩, he⟩ := h
  exact ⟨e, ⟨⟨p, hp⟩⟩, he, CallFreePrefix.warmAddr p hp ha⟩

/-- **A warm address stays warm across a stretch of a walk**, as `Sh.warm` for a storage key. -/
theorem Sh.warmAddr {ctx : CallContext} {pc pc' : Nat} {s : Frame.State} {a : Address}
    {R : Frame.State → Prop} {P : Frame.Running → Prop}
    (ha : a ∈ s.accessedAddresses)
    (run : ∀ {P' : Frame.Running → Prop}, (∀ t, R t → Reach ⟨pc', ctx, t⟩ P') →
      Reach ⟨pc, ctx, s⟩ P')
    (k : ∀ t, R t → a ∈ t.accessedAddresses → Reach ⟨pc', ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hr := Reach.warmAddr (run (P' := fun e => e.pc = pc' ∧ e.context = ctx ∧ R e.state)
    fun t ht => Reach.here ⟨rfl, rfl, ht⟩) ha
  refine hr.trans fun e he => ?_
  obtain ⟨⟨hpc, hctx, hR⟩, hwarm⟩ := he
  rcases e with ⟨epc, ectx, es⟩
  dsimp only at hpc hctx hR hwarm
  subst hpc hctx
  exact k es hR hwarm

/-- Under a fork with the walks' rules, a warm address costs the warm access price. -/
theorem accessCost_warm {ctx : CallContext} (hf : WalkRules ctx.block.fork) {a : Address}
    {s : Frame.State} (warm : a ∈ s.accessedAddresses) :
    ctx.block.rules.gas.accessCost a s.accessedAddresses = 100 := by
  rw [show ctx.block.rules.gas = pragueGasSchedule from (forks_gas _ hf).1, GasSchedule.accessCost,
    ite_eq_left warm]
  rfl

/-- The quote of a call with no value whose requested gas is exactly what is left, `G − c`, and
whose callee is warm. -/
private theorem warmQuote {ctx : CallContext} (hf : WalkRules ctx.block.fork) {a : Address}
    {s : Frame.State} (warm : a ∈ s.accessedAddresses) {G c : Nat}
    (hgl : s.machine.gasLeft = G - c) (hg : c + 100 ≤ G) (hG : G < 2 ^ 256) :
    MessageCall.gasCostAndChildGas 0 ((G - c).toU256).toNat s.machine.gasLeft 0
      (ctx.block.rules.gas.accessCost a s.accessedAddresses) =
        (except64th (G - c - 100) + 100, except64th (G - c - 100)) := by
  have hcover : G - c ≤ ((G - c).toU256).toNat := by
    rw [U256.toNat_toU256_of_lt (by omega)]
  have hq := callQuote_eq (gas := ((G - c).toU256).toNat) (gasLeft := G - c) (memoryCost := 0)
    (extraGas := 100) (cs := Gas.callStipend) hcover (by omega)
  rw [Nat.sub_zero] at hq
  rw [accessCost_warm hf warm, hgl]
  exact hq

/-- **The `CALL` step of a walk, on a warm callee.** As `Sh.call_step`, with the callee's warmth
in the frame state and `c + 100 ≤ G`: the access costs `100`, so the step opens the child with
exactly `except64th (G − c − 100)` gas, and the caller's checkpoint has paid that and `100`. -/
theorem Sh.call_step_warm {pc : Nat} {s : Frame.State} {callee inI inS outI outS : U256}
    {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s ((G - c).toU256 :: callee :: 0 :: inI :: inS :: outI :: outS :: S) m G c)
    (hc : ctx.code = code) (hdec : nextAt code pc (.message .call) = true)
    (hf : WalkRules ctx.block.fork)
    (hnd : getDelegatedCodeAddress (W.state.get callee.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0)
    (hext : calculateMemoryGasCost (memorySizeAfterAccesses m.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) - calculateMemoryGasCost m.size = 0)
    (warm : callee.toAddress ∈ s.accessedAddresses)
    (hg : c + 100 ≤ G) (hG : G < 2 ^ 256) :
    step ⟨pc, ctx, s⟩ = .ok (.spawn
      ⟨callMessage ctx (except64th (G - c - 100)) 0 ctx.recipient callee.toAddress
          callee.toAddress true false (Array.sliceD m.data inI.toNat inS.toNat 0)
          (W.state.get callee.toAddress).code false,
        callCheckpoint s callee.toAddress S (except64th (G - c - 100) + 100)
          [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]⟩
      ⟨.call outI.toNat outS.toNat, false⟩ (pc + 1)) := by
  have hgl : s.machine.gasLeft = G - c := h.gas
  have hext' : calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) -
        calculateMemoryGasCost s.machine.memory.size = 0 := by
    rw [h.memory]
    exact hext
  have hs := Forward.step_call (r := ⟨pc, ctx, s⟩)
    (dec_next hc hdec)
    (forks_gas _ hf).2 (forks_access _ hf).2 h.stack
    (by
      show getDelegatedCodeAddress (Jaune.State.get s.world.state _).code = none
      rw [h.world]
      exact hnd)
    hdepth hext'
    (by
      show ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses + 0 ≤
        s.machine.gasLeft
      rw [accessCost_warm hf warm, hgl]
      omega)
    (warmQuote hf warm hgl hg hG)
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state, Nat.add_zero] at hs
  rw [h.memory, h.world] at hs
  exact hs

/-- **The `STATICCALL` step of a walk, on a warm callee.** At an `Sh` whose stack holds the `GAS`
word `G − c`, a callee and two windows inside the memory, under a covered fork, with the callee's
code not a delegation designator, depth left, the callee warm and `c + 100 ≤ G < 2^256`: the step
opens a static child of the callee's code as the callee, from the frame's account, with no value,
on the bytes of the input window, with exactly `except64th (G − c − 100)` gas; the caller's
checkpoint has paid that and `100`. -/
theorem Sh.staticcall_step_warm {pc : Nat} {s : Frame.State} {callee inI inS outI outS : U256}
    {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s ((G - c).toU256 :: callee :: inI :: inS :: outI :: outS :: S) m G c)
    (hc : ctx.code = code) (hdec : nextAt code pc (.message .staticcall) = true)
    (hf : WalkRules ctx.block.fork)
    (hnd : getDelegatedCodeAddress (W.state.get callee.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0)
    (hext : calculateMemoryGasCost (memorySizeAfterAccesses m.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) - calculateMemoryGasCost m.size = 0)
    (warm : callee.toAddress ∈ s.accessedAddresses)
    (hg : c + 100 ≤ G) (hG : G < 2 ^ 256) :
    step ⟨pc, ctx, s⟩ = .ok (.spawn
      ⟨callMessage ctx (except64th (G - c - 100)) 0 ctx.recipient callee.toAddress
          callee.toAddress true true (Array.sliceD m.data inI.toNat inS.toNat 0)
          (W.state.get callee.toAddress).code false,
        callCheckpoint s callee.toAddress S (except64th (G - c - 100) + 100)
          [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]⟩
      ⟨.call outI.toNat outS.toNat, false⟩ (pc + 1)) := by
  have hgl : s.machine.gasLeft = G - c := h.gas
  have hext' : calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) -
        calculateMemoryGasCost s.machine.memory.size = 0 := by
    rw [h.memory]
    exact hext
  have hs := Forward.step_staticcall (r := ⟨pc, ctx, s⟩)
    (dec_next hc hdec)
    (forks_gas _ hf).2 (forks_access _ hf).2 h.stack
    (by
      show getDelegatedCodeAddress (Jaune.State.get s.world.state _).code = none
      rw [h.world]
      exact hnd)
    hdepth hext'
    (by
      show ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses + 0 ≤
        s.machine.gasLeft
      rw [accessCost_warm hf warm, hgl]
      omega)
    (warmQuote hf warm hgl hg hG)
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state, Nat.add_zero] at hs
  rw [h.memory, h.world] at hs
  exact hs

/-- A caller's `CALL` checkpoint keeps every address the caller had accessed. -/
theorem callCheckpoint_warm {s : Frame.State} {a callee : Address} {rest : List U256} {cost : Nat}
    {ranges : List (Nat × Nat)} (ha : a ∈ s.accessedAddresses) :
    a ∈ (callCheckpoint s callee rest cost ranges).accessedAddresses :=
  Std.HashSet.mem_insert.2 (.inr ha)

/-- A caller's `CALL` checkpoint has the callee accessed. -/
theorem callCheckpoint_callee_warm {s : Frame.State} {callee : Address} {rest : List U256}
    {cost : Nat} {ranges : List (Nat × Nat)} :
    callee ∈ (callCheckpoint s callee rest cost ranges).accessedAddresses :=
  Std.HashSet.mem_insert.2 (.inl (BEq.refl _))

/-! ### Moving the start figure

`Sh W s S m G c` fixes only the gas left, `G - c`. A walk that spends less at a priced step than
the old walk can go on with the old walk's numerals by raising the start figure by the saving
(`Sh.raise`), and state its own count at the end by lowering both again (`Sh.lower`). -/

/-- The same state, with the start figure and the count both raised by `d`. -/
theorem Sh.raise {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (d : Nat) : Sh W s S m (G + d) (c + d) :=
  ⟨h.stack, h.memory, by rw [h.gas]; omega, by have := h.le; omega, h.world⟩

/-- The same state, with the start figure and the count both lowered by `d ≤ c`. -/
theorem Sh.lower {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) {d : Nat} (hd : d ≤ c) : Sh W s S m (G - d) (c - d) :=
  ⟨h.stack, h.memory, by rw [h.gas]; omega, by have := h.le; omega, h.world⟩

end Blanc.Lift
