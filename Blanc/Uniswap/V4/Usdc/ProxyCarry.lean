import Blanc.Uniswap.V4.Usdc.ProxyWalk
import Blanc.Chain.SpineCarry
import Blanc.Chain.CodePersists
import Blanc.Chain.CodeHistoryRoute
import Blanc.Chain.WordsHistoryMessage
import Blanc.Lift.SpineStorage
import Blanc.Lift.SpinePred

/-! # The proxy's two slots across a whole proxy frame (step 1 of the USDC windows)

`ProxyWalk.proxy_frame` constrains the proxy's own steps. This file carries the two proxy slots
(admin, implementation) of `usdc` through a whole committed frame running the proxy code as
`usdc`, children included:

* `spine_flat_carry` (contract-neutral, a hoisting candidate for `Blanc/Chain`): a world
  invariant carried along one frame's spine, each call crossed by a rule about the call as a
  whole (no descent into the child).
* `proxy_slots_of_children`: given that every committed child of the frame keeps both slots, the
  frame keeps both slots unless its caller is the admin read at entry; then `changeAdmin` writes
  only the admin slot, and `upgradeTo`/`upgradeToAndCall` only the implementation slot, each with
  the call's address argument (`SlotsMove`).
* `proxy_frame_slots`: the children discharged. A `CALL` child (only `upgradeToAndCall`'s call of
  the proxy itself) is a proxy frame whose caller is `usdc`, so, the admin not being `usdc`, it
  keeps both slots given that its own `DELEGATECALL` children do; the `DELEGATECALL` children
  (implementation frames) are the hypothesis `DelegateKids`, which the implementation side's
  `UsdcFrameKeeps` (E) discharges at each child.
-/

namespace Blanc.V4.Usdc.ProxyCarry

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.Usdc.Proxy Blanc.V4.Headline
  Blanc.V4.Usdc.ProxyWalk

/-! ## 1. A flat spine carry -/

/-- **A world invariant along one frame's spine, calls crossed whole.** From `Inv` where `F`
starts: if every plain step, every call that finished at entry, every call whose child ran code
(as a whole, from the call site to the resumed caller) and every finishing halt keeps `Inv`, given
`Inv` at the spine nodes so far, then `Inv` holds at every spine node and at a finished exit. -/
theorem spine_flat_carry {Inv : World → Prop} (F : Frame.Run.Node) (start : Inv F.start.state.world)
    (next : ∀ i (c : NextAt F i), SpineUpTo Inv F i → Inv c.state.world)
    (done : ∀ i (c : DoneAt F i), SpineUpTo Inv F i → Inv c.state.world)
    (ran : ∀ i (c : RanAt F i), SpineUpTo Inv F i → Inv c.state.world)
    (halt : ∀ i (c : HaltAt F i), SpineUpTo Inv F i → ∀ e, c.out = .ok e →
      Frame.rawFinished c.out = true → Inv e.state.world) :
    (∀ n ∈ Frame.Run.spine F.run, Inv n.start.state.world) ∧
      (∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true → Inv e.state.world) := by
  have gives : ∀ i n, (Frame.Run.spine F.run)[i]? = some n → SpineUpTo Inv F i →
      ∀ m, n.parentNext = some m → Inv m.start.state.world := by
    intro i n at_ upTo m h
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt stepped | callDoneEnd stepped entered returned | callRanEnd stepped entered child returned =>
      simp only [Frame.Run.Node.parentNext, reduceCtorEq] at h
    | next stepped rest =>
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
      subst h
      exact next i ⟨r, _, _, out, stepped, rest, at_⟩ upTo
    | callDone stepped entered returned rest =>
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
      subst h
      exact done i ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, at_⟩ upTo
    | callRan stepped entered child returned rest =>
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
      subst h
      exact ran i ⟨r, _, _, _, _, _, _, out, stepped, entered, child, returned, rest, at_⟩ upTo
  have upTo : ∀ i, SpineUpTo Inv F i := by
    intro i
    induction i with
    | zero =>
      intro j hj n at_
      rw [Nat.le_zero.mp hj] at at_
      rcases F with ⟨r, out, run⟩
      rw [spine_zero run, Option.some.injEq] at at_
      rw [← at_]
      exact start
    | succ i ih' =>
      intro j hj n at_
      rcases Nat.lt_or_eq_of_le hj with lt | rfl
      · exact ih' j (Nat.lt_succ_iff.mp lt) n at_
      · have before : i < (Frame.Run.spine F.run).length :=
          Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1
        let w := (Frame.Run.spine F.run)[i]
        have atPrior : (Frame.Run.spine F.run)[i]? = some w := List.getElem?_eq_getElem before
        exact gives i w atPrior ih' n (spine_next F.run i w n atPrior at_)
  refine ⟨fun n member => ?_, fun e exited finished => ?_⟩
  · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
    exact upTo i i (Nat.le_refl i) n at_
  · rcases F with ⟨r, out, run⟩
    obtain ⟨i, r', stepped, at_⟩ := halt_of_finished run finished
    exact halt i ⟨r', out, stepped, at_⟩ (upTo i) e exited finished

/-! ## 2. Generic step facts (copies of facts proved in Uniswap-specific modules) -/

/-- A frame's last instruction keeps a protected account's storage, if the frame does not run as
it or the instruction is no `SELFDESTRUCT`. (Same as `IntegrityBlockCarryFrame`'s
`HaltAt.storage_kept`, which lives in a heavy module.) -/
theorem haltAt_storage_kept {F : Frame.Run.Node} {i : Nat} (c : HaltAt F i) {a : Address}
    (prot : c.r.state.world.state.Protected a)
    (safe : c.r.context.recipient ≠ a ∨ c.r.getOp ≠ some (.halt .selfdestruct)) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true →
      (e.state.world.state.get a).storage = (c.r.state.world.state.get a).storage := by
  intro e out finished
  have stepped : step c.r = .ok (.exit e) := by
    rw [c.stepped, out]
    rfl
  rcases safe with other | noDestruct
  · exact (step_keeps a c.r (.exit e) other prot stepped).storage
  · rcases e with ⟨o, s⟩ | ⟨o, s⟩ | ⟨o, s⟩
    · exact congrArg (fun st : State => (st.get a).storage) (finished_step_state noDestruct stepped).1
    · rw [out] at finished
      cases finished
    · rw [out] at finished
      cases finished

/-- A kept call returns its child's exit world to the caller, for every account holding code at
the call site. (Same as `IntegrityBlockCarryFrame`'s `RanAt.returned_kept`.) -/
theorem ranAt_returned_kept {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) {a : Address}
    (coded : (c.r.state.world.state.get a).code.size ≠ 0) (kept : succeeded c.made.result = true) :
    ∃ e, c.raw = .ok e ∧ AccountKept a e.state.world c.state.world := by
  have commits : Frame.settlementCommits c.f c.raw = true :=
    (succeeded_bind_settle c.f c.raw).symm.trans kept
  obtain ⟨out', gas, sg, w, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
  obtain ⟨e, rawEq, settled⟩ := Except.bind_eq_ok success
  have settleKept : AccountKept a e.state.world w :=
    (settle_world settled).2 a (create_recipient_ne c.stepped coded)
  obtain ⟨res, resEq, world⟩ := resumeCaller_ok_world c.returned
  rw [success] at resEq
  cases resEq
  refine ⟨e, rawEq, ?_⟩
  rw [world]
  exact settleKept

/-- The successor of a storing node holds the stored value at the stored key of the recipient,
and every other key as before. (Same as the pool manager's `sstoreNode_post_world`.) -/
theorem sstore_post_world {ss ssNext : Frame.Run.Node} {a : Address}
    (hss : IsSStoreNode ss) (hpn : ss.parentNext = some ssNext)
    (hrec : ss.start.context.recipient = a) :
    (ssNext.start.state.world.state.get a).storage.get (SStoreKey ss) = SStoreVal ss ∧
      (∀ k', k' ≠ SStoreKey ss →
        (ssNext.start.state.world.state.get a).storage.get k' =
          (ss.start.state.world.state.get a).storage.get k') := by
  rcases ss with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd | callDone | callRan =>
    obtain ⟨_, _, _, hh⟩ := hss; simp only [Frame.Run.Node.head] at hh; cases hh
  | next hs rest =>
    have hnx : ssNext = ⟨_, out, rest⟩ := (Option.some.inj hpn).symm
    have hop := hss.1
    dsimp only at hrec
    have hs_next : NextOp.step r (.plain .sstore) = .next ssNext.start.pc ssNext.start.state := by
      rw [hnx]
      rw [step_of_next hop] at hs
      exact Except.ok.inj hs
    have hrun : NextOp.Run r.context r.state (.plain .sstore) ssNext.start.state :=
      ⟨r.pc, ssNext.start.pc, Or.inl hs_next⟩
    obtain ⟨_, h0⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
    simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h0
    split at h0
    · cases h0
    · rename_i m t hm
      obtain ⟨k, v, rst, -, hstk, -⟩ := SstoreRow.step_ok hm
      have hst : r.state.stack = k :: v :: rst := hstk
      obtain ⟨_, _, _, hst_self, hst_ne, _, _⟩ := step_sstore_world hst hrun
      have hk : SStoreKey ⟨r, out, .next hs rest⟩ = k := by unfold SStoreKey; rw [hst]; rfl
      have hv : SStoreVal ⟨r, out, .next hs rest⟩ = v := by unfold SStoreVal; rw [hst]; rfl
      rw [hk, hv, ← hrec]
      exact ⟨hst_self, hst_ne⟩

/-- **A plain step's word**: a plain step of a frame running as `a`, where `a` holds code, keeps
word `k` of `a`, or is an `SSTORE` to `k` that leaves there the value it stored. -/
theorem nextAt_word {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) {a : Address}
    (coded : (c.r.state.world.state.get a).code.size ≠ 0) (hrec : c.r.context.recipient = a)
    (k : U256) :
    (c.state.world.state.get a).storage.get k = (c.r.state.world.state.get a).storage.get k ∨
      (IsSStoreNode ⟨c.r, c.out, .next c.stepped c.rest⟩ ∧
        SStoreKey ⟨c.r, c.out, .next c.stepped c.rest⟩ = k ∧
        (c.state.world.state.get a).storage.get k = SStoreVal ⟨c.r, c.out, .next c.stepped c.rest⟩) := by
  by_cases hs : c.r.context.code.getOp c.r.pc = some (.next (.plain .sstore)) ∧
      c.r.state.stack.headD 0 = k
  · have isStore : IsSStoreNode ⟨c.r, c.out, .next c.stepped c.rest⟩ := ⟨hs.1, _, _, rfl⟩
    have post := (sstore_post_world isStore rfl hrec).1
    have key : SStoreKey ⟨c.r, c.out, .next c.stepped c.rest⟩ = k := hs.2
    refine .inr ⟨isStore, key, ?_⟩
    rw [← key]
    exact post
  · exact .inl (next_sload_eq (.inl coded) c.stepped fun hop _ heq => hs ⟨hop, heq⟩)

/-! ## 3. The two proxy slots of `usdc` -/

/-- The admin slot's word of `usdc`. -/
def admAt (w : World) : U256 := (w.state.get usdc).storage.get usdcAdminSlot.toU256

/-- The implementation slot's word of `usdc`. -/
def implAt (w : World) : U256 := (w.state.get usdc).storage.get usdcImplSlot.toU256

/-- **The admin path**: the caller is the admin read at `W`, as the proxy compares them. -/
def AdminPath (ctx : CallContext) (W : World) : Prop := ctx.caller.toU256 = admAt W &&& mask160

/-- **How a proxy frame entered with context `ctx` at world `W` may move the two slots**, at `w`:
each slot holds what it held at `W`, or, on the admin path, the admin slot holds the call's
address argument under `changeAdmin`, and the implementation slot holds it under `upgradeTo` or
`upgradeToAndCall`. -/
def SlotsMove (ctx : CallContext) (W w : World) : Prop :=
  (admAt w = admAt W ∨ (AdminPath ctx W ∧ selW ctx = selChangeAdmin ∧ admAt w = argW ctx)) ∧
    (implAt w = implAt W ∨ (AdminPath ctx W ∧ (selW ctx = selUpgradeTo ∨ selW ctx = selUpgradeToAndCall) ∧
      implAt w = argW ctx))

theorem SlotsMove.of_storage {ctx : CallContext} {W w w' : World}
    (h : (w'.state.get usdc).storage = (w.state.get usdc).storage) (m : SlotsMove ctx W w) :
    SlotsMove ctx W w' := by
  unfold SlotsMove admAt implAt at *
  rw [h]
  exact m

theorem SlotsMove.of_words {ctx : CallContext} {W w w' : World} (ha : admAt w' = admAt w)
    (hi : implAt w' = implAt w) (m : SlotsMove ctx W w) : SlotsMove ctx W w' := by
  unfold SlotsMove at *
  rw [ha, hi]
  exact m

/-- Off the admin path both slots are kept. -/
theorem SlotsMove.kept {ctx : CallContext} {W w : World} (m : SlotsMove ctx W w)
    (h : ¬ AdminPath ctx W) : admAt w = admAt W ∧ implAt w = implAt W :=
  ⟨m.1.resolve_right fun x => h x.1, m.2.resolve_right fun x => h x.1⟩

theorem slots_ne : usdcAdminSlot.toU256 ≠ usdcImplSlot.toU256 := by decide +kernel

theorem code_size_ne : code.size ≠ 0 := by decide +kernel

theorem code_not_designator : ¬ isValidDelegation code := by decide +kernel

theorem admW_usdc {ctx : CallContext} (h : ctx.recipient = usdc) (W : World) :
    admW ctx W = admAt W := by
  unfold admW admAt
  rw [h]

theorem implW_usdc {ctx : CallContext} (h : ctx.recipient = usdc) (W : World) :
    implW ctx W = implAt W := by
  unfold implW implAt
  rw [h]

/-- Words of `usdc` read by `sload` give the slot words. -/
theorem words_of_sload {w w' : World} (h : ∀ k, sload usdc w' k = sload usdc w k) :
    admAt w' = admAt w ∧ implAt w' = implAt w :=
  ⟨U256.toNat_inj _ _ (h usdcAdminSlot), U256.toNat_inj _ _ (h usdcImplSlot)⟩

/-- **A proxy frame**: it runs the proxy code as `usdc`, entered fresh, where `usdc` holds the
proxy code, under a fork without state gas. -/
structure ProxyAt (F : Frame.Run.Node) : Prop where
  runs : F.start.context.code = Usdc.Proxy.code
  entered : F.start.Entered
  recipient : F.start.context.recipient = usdc
  stored : F.start.state.world.state.getCode usdc = Usdc.Proxy.code
  noStateGas : F.start.context.block.rules.stateGas = none

theorem ProxyAt.spine_stored {F : Frame.Run.Node} (p : ProxyAt F) :
    ∀ n ∈ Frame.Run.spine F.run, n.start.state.world.state.getCode usdc = code :=
  (spine_keep_code F.run code_size_ne p.stored).1

theorem ProxyAt.spine_coded {F : Frame.Run.Node} (p : ProxyAt F) {n : Frame.Run.Node}
    (hn : n ∈ Frame.Run.spine F.run) : (n.start.state.world.state.get usdc).code.size ≠ 0 := by
  change (n.start.state.world.state.getCode usdc).size ≠ 0
  rw [p.spine_stored n hn]
  exact code_size_ne

/-- **Every committed child of `F` keeps both slots**, from where it is entered to its exit. -/
def KidsKeep (F : Frame.Run.Node) (sel : Option Op → Prop) : Prop :=
  ∀ i (c : RanAt F i), sel c.r.getOp → succeeded c.made.result = true → ∀ e, c.raw = .ok e →
    admAt e.state.world = admAt c.cr.state.world ∧ implAt e.state.world = implAt c.cr.state.world

/-- **One level**: a committed proxy frame whose committed children keep both slots moves them
only as `SlotsMove` allows. -/
theorem proxy_slots_of_children {F : Frame.Run.Node} (p : ProxyAt F)
    (hkids : ∀ i (c : RanAt F i), SlotsMove F.start.context F.start.state.world c.r.state.world →
      succeeded c.made.result = true → ∀ e, c.raw = .ok e →
      admAt e.state.world = admAt c.cr.state.world ∧ implAt e.state.world = implAt c.cr.state.world) :
    ∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true →
      SlotsMove F.start.context F.start.state.world e.state.world := by
  have start : SlotsMove F.start.context F.start.state.world F.start.state.world :=
    ⟨.inl rfl, .inl rfl⟩
  refine (spine_flat_carry F start ?_ ?_ ?_ ?_).2
  · intro i c upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have inv := upTo i (Nat.le_refl i) node c.onSpine
    have ctxEq : c.r.context = F.start.context := spine_context F.run node member
    have hrec : c.r.context.recipient = usdc := ctxEq ▸ p.recipient
    have coded := p.spine_coded member
    have g := proxy_frame p.runs p.entered node member
    have store : ∀ k, IsSStoreNode node → SStoreKey node = k →
        AdminPath F.start.context F.start.state.world ∧ ∃ k', k = k' ∧ SStoreVal node = argW F.start.context ∧
          ((k' = usdcAdminSlot.toU256 ∧ selW F.start.context = selChangeAdmin) ∨
            (k' = usdcImplSlot.toU256 ∧ (selW F.start.context = selUpgradeTo ∨
              selW F.start.context = selUpgradeToAndCall))) := by
      intro k st key
      obtain ⟨hcall, k', rest, hstack, hcases⟩ := g.2.2.1 st.1
      have hk : SStoreKey node = k' := by unfold SStoreKey; rw [hstack]; rfl
      have hv : SStoreVal node = argW F.start.context := by unfold SStoreVal; rw [hstack]; rfl
      refine ⟨?_, k', key.symm.trans hk, hv, hcases⟩
      unfold AdminPath
      rw [← admW_usdc p.recipient]
      exact hcall
    refine ⟨?_, ?_⟩
    · rcases nextAt_word c coded hrec usdcAdminSlot.toU256 with same | ⟨st, key, val⟩
      · change admAt c.state.world = admAt c.r.state.world at same
        rw [same]
        exact inv.1
      · obtain ⟨path, k', rfl, hv, hcases⟩ := store _ st key
        refine .inr ⟨path, ?_, val.trans hv⟩
        rcases hcases with ⟨-, sel⟩ | ⟨e, -⟩
        · exact sel
        · exact absurd e slots_ne
    · rcases nextAt_word c coded hrec usdcImplSlot.toU256 with same | ⟨st, key, val⟩
      · change implAt c.state.world = implAt c.r.state.world at same
        rw [same]
        exact inv.2
      · obtain ⟨path, k', rfl, hv, hcases⟩ := store _ st key
        refine .inr ⟨path, ?_, val.trans hv⟩
        rcases hcases with ⟨e, -⟩ | ⟨-, sel⟩
        · exact absurd e.symm slots_ne
        · exact sel
  · intro i c upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have inv := upTo i (Nat.le_refl i) node c.onSpine
    exact inv.of_storage (c.kept.2 usdc (protected_of_code (p.spine_coded member))).storage
  · intro i c upTo
    have inv := upTo i (Nat.le_refl i) c.node c.onSpine
    have coded := p.spine_coded c.node_mem
    by_cases kept : succeeded c.made.result = true
    · obtain ⟨e, rawEq, acc⟩ := ranAt_returned_kept c coded kept
      obtain ⟨ha, hi⟩ := hkids i c inv kept e rawEq
      obtain ⟨ha', hi'⟩ := words_of_sload (callRan_entry_words (n := c.node) rfl coded).1
      have back : SlotsMove F.start.context F.start.state.world e.state.world :=
        inv.of_words (ha.trans ha') (hi.trans hi')
      exact back.of_storage acc.storage
    · obtain ⟨-, accounts⟩ := c.rollback_words (Bool.eq_false_iff.mpr kept)
      exact inv.of_storage (accounts usdc).1
  · intro i c upTo e out finished
    let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have inv := upTo i (Nat.le_refl i) node c.onSpine
    have g := proxy_frame p.runs p.entered node member
    exact inv.of_storage (haltAt_storage_kept c (protected_of_code (p.spine_coded member)) (.inr g.1)
      e out finished)

/-! ## 4. The children of a proxy frame -/

private theorem spine_event_exists {F w : Frame.Run.Node} (found : w ∈ Frame.Run.spine F.run) :
    ∃ v : Frame.Run.Visit, v.node = w ∧ Frame.Run.Event.visit v ∈ Frame.Run.events F.run := by
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp found
  have inSpine : i < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp atIndex).1
  have inOffsets : i < (spinePos F.run).length := by rwa [spinePos_length]
  have atOffset := List.getElem?_eq_getElem inOffsets
  have atEvent := (spine_events F.run [] true true [] 0 i w _ atIndex atOffset).1
  exact ⟨spineVisit w [] true true [] i, rfl, List.mem_of_getElem? atEvent⟩

/-- A spine node of an entered frame is within the gas bound. -/
theorem spine_gas {F w : Frame.Run.Node} (hent : F.start.Entered) (found : w ∈ Frame.Run.spine F.run) :
    w.start.state.machine.gasMeasure < 2 ^ 63 := by
  obtain ⟨v, rfl, event⟩ := spine_event_exists found
  exact Frame.Run.visits_gasMeasure_lt F.run hent (List.mem_filterMap.mpr ⟨.visit v, event, rfl⟩)

/-- **The `CALL` child of a proxy frame** is a proxy frame whose caller is `usdc`, entered where
the slot words are those of the call site. -/
theorem call_child {F : Frame.Run.Node} (p : ProxyAt F) {i : Nat} (c : RanAt F i)
    (hop : c.r.getOp = some (.next (.message .call))) :
    ProxyAt c.childNode ∧ c.childNode.start.context.caller = usdc ∧
      admAt c.cr.state.world = admAt c.r.state.world ∧ implAt c.cr.state.world = implAt c.r.state.world ∧
      AdminPath F.start.context F.start.state.world ∧ selW F.start.context = selUpgradeToAndCall := by
  have member := c.node_mem
  have ctxEq : c.r.context = F.start.context := spine_context F.run c.node member
  have hrec : c.r.context.recipient = usdc := ctxEq ▸ p.recipient
  have hn : c.r.context.block.rules.stateGas = none := ctxEq ▸ p.noStateGas
  have coded := p.spine_coded member
  have g := proxy_frame p.runs p.entered c.node member
  obtain ⟨hcall, hsel, g', rest, hstack⟩ := g.2.2.2.1 hop
  obtain ⟨op, hop', ho⟩ := spawn_opcode c.stepped
  rw [hop] at hop'
  cases hop'
  obtain ⟨g0, target, value, ii, size, oi, os, rest', h7⟩ := call_spawn_stack hn ho
  obtain ⟨-, -, hrecv, hcaller, -⟩ := call_spawn_message h7 hn ho
  have htarget : target = F.start.context.recipient.toU256 := by
    have := h7.symm.trans hstack
    simp only [List.cons.injEq] at this
    exact this.2.1
  have ha : c.f.message.context.recipient = usdc := by
    rw [hrecv, htarget, toAddress_toU256, p.recipient]
  have hcode : c.f.message.context.code = Usdc.Proxy.code :=
    spawn_code_at_recipient c.stepped hn ha code_size_ne (p.spine_stored c.node member)
      code_not_designator (fun _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h)
  have hctx : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  obtain ⟨_, hm⟩ := step_spawn_message c.stepped
  have hblock : c.f.message.context.block = c.r.context.block := (MessageOp.step_spawn_context hm).1
  have words := words_of_sload (callRan_entry_words (n := c.node) rfl coded).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, words.1, words.2, ?_, hsel⟩
  · change c.cr.context.code = _
    rw [hctx, hcode]
  · exact step_spawn_enter_entered c.stepped c.entered (spine_gas p.entered member)
  · change c.cr.context.recipient = _
    rw [hctx, ha]
  · change (c.cr.state.world.state.get usdc).code = Usdc.Proxy.code
    rw [(enter_code c.stepped coded).1 c.cr c.entered]
    exact p.spine_stored c.node member
  · change c.cr.context.block.rules.stateGas = none
    rw [hctx, hblock, hn]
  · change c.cr.context.caller = usdc
    rw [hctx, hcaller, hrec]
  · unfold AdminPath
    rw [← admW_usdc p.recipient]
    exact hcall

/-- **Every committed `DELEGATECALL` child of `F` keeps both slots**, from where it is entered to
its exit: what the implementation side's (E) gives at each child. -/
def DelegateKids (F : Frame.Run.Node) : Prop :=
  ∀ i (c : RanAt F i), c.r.getOp = some (.next (.message .delegatecall)) →
    succeeded c.made.result = true → ∀ e, c.raw = .ok e →
      admAt e.state.world = admAt c.cr.state.world ∧ implAt e.state.world = implAt c.cr.state.world

/-- **A committed proxy frame off the admin path keeps both slots**, given that its committed
`DELEGATECALL` children do (it makes no other kept call that ran code: a `CALL` needs the admin
path). -/
theorem proxy_slots_nonadmin {F : Frame.Run.Node} (p : ProxyAt F)
    (hpath : ¬ AdminPath F.start.context F.start.state.world) (hDel : DelegateKids F) :
    ∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true →
      admAt e.state.world = admAt F.start.state.world ∧ implAt e.state.world = implAt F.start.state.world := by
  intro e out finished
  refine (proxy_slots_of_children p (fun i c _ kept e' raw => ?_) e out finished).kept hpath
  obtain ⟨op, hop, -⟩ := spawn_opcode c.stepped
  rcases (proxy_frame p.runs p.entered c.node c.node_mem).2.1 op hop with rfl | rfl
  · exact absurd (call_child p c hop).2.2.2.2.1 hpath
  · exact hDel i c hop kept e' raw

/-- **The proxy-slot carry of a whole proxy frame (step 1).** A committed frame running the proxy
code as `usdc`, entered where the admin is not `usdc` itself: if its committed `DELEGATECALL`
children keep both slots, and so do those of the proxy frame its `upgradeToAndCall` calls, then it
keeps both slots unless its caller is the admin; on the admin path `changeAdmin` writes only the
admin slot and `upgradeTo`/`upgradeToAndCall` only the implementation slot, with the call's
address argument (`SlotsMove`). The `DELEGATECALL` children are implementation frames: the
implementation side's `UsdcFrameKeeps` (E) discharges `DelegateKids` at each. -/
theorem proxy_frame_slots {F : Frame.Run.Node} (p : ProxyAt F)
    (hadm : admAt F.start.state.world &&& mask160 ≠ usdc.toU256) (hDel : DelegateKids F)
    (hCallDel : ∀ i (c : RanAt F i), c.r.getOp = some (.next (.message .call)) →
      succeeded c.made.result = true → DelegateKids c.childNode) :
    ∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true →
      SlotsMove F.start.context F.start.state.world e.state.world := by
  refine proxy_slots_of_children p fun i c inv kept e raw => ?_
  obtain ⟨op, hop, -⟩ := spawn_opcode c.stepped
  rcases (proxy_frame p.runs p.entered c.node c.node_mem).2.1 op hop with rfl | rfl
  · obtain ⟨pc, caller, ha, -, -, sel⟩ := call_child p c hop
    have same : admAt c.r.state.world = admAt F.start.state.world := by
      rcases inv.1 with h | ⟨-, h, -⟩
      · exact h
      · rw [sel] at h
        exact absurd h (by decide +kernel)
    have hpath : ¬ AdminPath c.childNode.start.context c.childNode.start.state.world := by
      intro h
      unfold AdminPath at h
      change c.childNode.start.context.caller.toU256 = admAt c.cr.state.world &&& mask160 at h
      rw [caller, ha, same] at h
      exact hadm h.symm
    have finished : Frame.rawFinished c.raw = true :=
      Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)
    exact proxy_slots_nonadmin pc hpath (hCallDel i c hop kept) e raw finished
  · exact hDel i c hop kept e raw

end Blanc.V4.Usdc.ProxyCarry
