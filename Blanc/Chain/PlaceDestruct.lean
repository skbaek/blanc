import Blanc.Chain.PlaceVisits

/-!
# `SELFDESTRUCT` keeps storage until settlement

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC proxy's upgraders, which self-destruct).
Under forks without state gas (every historical fork), a `SELFDESTRUCT` step moves balances and
schedules a deletion in the substate; it writes no storage. So a frame's last instruction keeps
every protected account's storage, whatever it is (`HaltAt.storage_kept_of_noStateGas`), which is
`HaltAt.storage_kept` without its no-`SELFDESTRUCT` side condition. The deletion itself happens only
at the transaction's settlement.
-/

namespace Blanc.Chain.PlaceCarry

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

/-- The walk relation: `a` protected, with storage `S0`. -/
def StoreAt (a : Address) (S0 : Storage) (st : State) (_τ : TransientStorage) : Prop :=
  st.Protected a ∧ (st.get a).storage = S0

private theorem storeAt_of_get {a : Address} {S0 : Storage} {st st' : State} {τ τ' : TransientStorage}
    (hs : (st'.get a).storage = (st.get a).storage) (hc : (st'.get a).code = (st.get a).code)
    (hn : (st'.get a).nonce = (st.get a).nonce) (h : StoreAt a S0 st τ) : StoreAt a S0 st' τ' := by
  refine ⟨?_, hs.trans h.2⟩
  unfold State.Protected
  rw [hc, hn]
  exact h.1

/-- `StoreAt a` is closed under the writes of a non-static frame running as another account. -/
theorem storeAt_closed {a : Address} {S0 : Storage} {ctx : CallContext} (hr : ctx.recipient ≠ a) :
    Closed (StoreAt a S0) ctx where
  storage _ st τ k v h := by
    have hg := State.setStorageValue_get_ne st hr k v
    exact storeAt_of_get (by rw [hg]) (by rw [hg]) (by rw [hg]) h
  transient _ _ _ _ _ h := h
  nonce _ st τ h := by
    have hg : (st.incrementNonce ctx.recipient).get a = st.get a := State.get_writeAccount_ne _ _ hr _
    exact storeAt_of_get (by rw [hg]) (by rw [hg]) (by rw [hg]) h
  balance _ st τ b v h := by
    have hb := State.setBalance_get_protected h.1 b v
    exact storeAt_of_get hb.1 hb.2.1 hb.2.2 h
  present _ st τ b v h := by
    by_cases hb : b = a
    · subst hb
      have hg := State.get_setPresent_self st b ((st.get b).withBalance v)
      exact storeAt_of_get (by rw [hg]; rfl) (by rw [hg]; rfl) (by rw [hg]; rfl) h
    · have hg := State.get_setPresent_ne st hb ((st.get b).withBalance v)
      exact storeAt_of_get (by rw [hg]) (by rw [hg]) (by rw [hg]) h

private theorem other_address (a : Address) : ∃ b : Address, b ≠ a := by
  by_cases h : a = 0
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨0, fun e => h e.symm⟩

/-- **A `SELFDESTRUCT` writes no storage** (forks without state gas): every protected account
keeps its storage, the frame's own included. -/
theorem selfdestruct_storeAt (ctx : CallContext) (hn : ctx.block.rules.stateGas = none) {a : Address}
    {S0 : Storage} {s : Frame.State} (h : WK (StoreAt a S0) s) :
    ExitWK (StoreAt a S0) (HaltOp.step ctx s .selfdestruct) := by
  obtain ⟨b, hb⟩ := other_address a
  let ctx' : CallContext := { ctx with recipient := b, isStatic := false }
  have hR : Closed (StoreAt a S0) ctx' := storeAt_closed hb
  have hns : ctx'.isStatic = false := rfl
  simp only [HaltOp.step, hn]
  apply catchHalt_wk
  refine Walk.bind (wk_liftMachineValue h _) ?_
  rintro ⟨donee, t⟩ ht
  cases ctx.block.rules.access <;> simp only
  all_goals repeat' split
  all_goals
    refine Walk.bind (wk_liftMachine (by exact ht) _) ?_
    intro u hu
    refine Walk.bind (wk_assertDynamic ctx hu) ?_
    intro _ _
    unfold Frame.State.subtractBalance
    cases hsb : u.world.subtractBalance ctx.recipient _ with
    | none => trivial
    | some w =>
      simp only [Option.map]
      have hw : WK (StoreAt a S0) (u.withWorld w) := wk_subtractBalance hR hns hu hsb
      split
      · exact selfdestructRefund_wk
          (wk_setBalance hR hns (wk_creditBeneficiary hR hns hw _ _ _) _ _) _ _ _
      · exact wk_creditBeneficiary hR hns hw _ _ _

/-- **A frame's last instruction keeps a protected account's storage** under forks without state
gas, `SELFDESTRUCT` included. -/
theorem _root_.Blanc.Chain.CallView.HaltAt.storage_kept_of_noStateGas {F : Frame.Run.Node} {i : Nat}
    (c : HaltAt F i) {a : Address} (prot : c.r.state.world.state.Protected a)
    (hn : c.r.context.block.rules.stateGas = none) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true →
      (e.state.world.state.get a).storage = (c.r.state.world.state.get a).storage := by
  intro e out finished
  by_cases hsd : c.r.getOp = some (.halt .selfdestruct)
  · have stepped : step c.r = .ok (.exit e) := by
      rw [c.stepped, out]
      rfl
    rw [step_of_halt (l := .selfdestruct) hsd] at stepped
    have hw := selfdestruct_storeAt c.r.context hn (S0 := (c.r.state.world.state.get a).storage)
      (s := c.r.state) ⟨prot, rfl⟩
    cases hr : HaltOp.step c.r.context c.r.state .selfdestruct with
    | error f => rw [hr] at stepped; cases stepped
    | ok e' =>
      rw [hr] at stepped hw
      cases stepped
      exact hw.2
  · exact c.storage_kept prot (.inr hsd) e out finished


/-! ## The place rules without the no-`SELFDESTRUCT` obligation -/

/-- **`PlaceRules` without `noDestruct`**, for frames under forks without state gas: a
`SELFDESTRUCT` writes no storage (`HaltAt.storage_kept_of_noStateGas`), so a frame running as `a`
may end at one. -/
structure PlaceRulesD (a : Address) (Inv : (U256 → U256) → Prop) (Frm : Frame.Run.Node → Prop) :
    Prop where
  sstore : ∀ {F : Frame.Run.Node} {i : Nat} (c : NextAt F i), Frm F →
    SpineUpTo (fun w => Inv (wordsOf a w)) F i → c.r.context.recipient = a → Blanc.Lift.IsSStoreNode (nextNode c) →
    Inv (Function.update (wordsOf a c.r.state.world) (Blanc.Lift.SStoreKey (nextNode c)) (Blanc.Lift.SStoreVal (nextNode c)))
  noStateGas : ∀ {F : Frame.Run.Node}, Frm F → F.start.context.block.rules.stateGas = none
  descend : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), Frm F →
    SpineUpTo (fun w => Inv (wordsOf a w)) F i → Inv (wordsOf a c.cr.state.world) →
    succeeded c.made.result = true → Frm c.childNode

variable {a : Address} {Inv : (U256 → U256) → Prop} {Frm : Frame.Run.Node → Prop} {C : ByteArray}

/-- The frames the carry admits: `Frm`, with `a` holding `C` where the frame starts. -/
def AdmittedD (a : Address) (C : ByteArray) (Frm : Frame.Run.Node → Prop) (F : Frame.Run.Node) : Prop :=
  Frm F ∧ F.start.state.world.state.getCode a = C

private theorem spine_codedD (hC : C.size ≠ 0) {F n : Frame.Run.Node} (adm : AdmittedD a C Frm F)
    (hn : n ∈ Frame.Run.spine F.run) : (n.start.state.world.state.get a).code.size ≠ 0 := by
  change (n.start.state.world.state.getCode a).size ≠ 0
  rw [(spine_keep_code F.run hC adm.2).1 n hn]
  exact hC

/-- **The rules as a `SpineCarry`.** -/
theorem PlaceRulesD.spineCarry (rules : PlaceRulesD a Inv Frm) (hC : C.size ≠ 0) :
    SpineCarry (AdmittedD a C Frm) (fun _ => False) (fun w => Inv (wordsOf a w)) (StepSeen a Inv) where
  instruction := by
    intro F i n _ at_ upTo
    exact upTo i (Nat.le_refl i) n at_
  next := by
    intro F i c adm upTo
    have member : (nextNode c) ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have coded := spine_codedD hC adm member
    have before := upTo i (Nat.le_refl i) (nextNode c) c.onSpine
    by_cases hrec : c.r.context.recipient = a
    · by_cases st : IsSStoreNode (nextNode c)
      · have post := sstore_post_world st rfl hrec
        have eq : wordsOf a c.state.world =
            Function.update (wordsOf a c.r.state.world) (SStoreKey (nextNode c)) (SStoreVal (nextNode c)) := by
          funext k
          by_cases hk : k = SStoreKey (nextNode c)
          · subst hk
            rw [Function.update_self]
            exact post.1
          · rw [Function.update_of_ne hk]
            exact post.2 k hk
        rw [eq]
        exact rules.sstore c adm.1 upTo hrec st
      · have eq : wordsOf a c.state.world = wordsOf a c.r.state.world := by
          funext k
          rcases nextAt_word c coded hrec k with same | ⟨isStore, -, -⟩
          · exact same
          · exact absurd isStore st
        rw [eq]
        exact before
    · have k := step_keeps a c.r (.next c.pc c.state) hrec (protected_of_code coded) c.stepped
      rw [words_eq_of_storage k.storage]
      exact before
  halt := by
    intro F i c adm upTo e out finished
    let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have coded := spine_codedD hC adm member
    have before := upTo i (Nat.le_refl i) node c.onSpine
    have hn : c.r.context.block.rules.stateGas = none := by
      rw [spine_context F.run node member]
      exact rules.noStateGas adm.1
    rw [words_eq_of_storage (c.storage_kept_of_noStateGas (protected_of_code coded) hn e out finished)]
    exact before
  callDone := by
    intro F i c adm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have coded := spine_codedD hC adm member
    have before := upTo i (Nat.le_refl i) node c.onSpine
    refine ⟨?_, trivial⟩
    rw [words_eq_of_storage (c.kept.2 a (protected_of_code coded)).storage]
    exact before
  enter := by
    intro F i c adm upTo
    have coded := spine_codedD hC adm c.node_mem
    have before := upTo i (Nat.le_refl i) c.node c.onSpine
    obtain ⟨-, accounts⟩ := spawn_checkpoint_accounts c.stepped
    obtain ⟨hstorage, hcode, -⟩ := accounts a
    have hp := protected_of_code (hcode ▸ coded)
    have kept := (enter_keeps a _ hp (create_recipient_ne c.stepped coded)).1 _ c.entered
    rw [words_eq_of_storage (kept.storage.trans hstorage)]
    exact before
  rollback := by
    intro F i c _ upTo failed
    refine RanAt.rollback_of_words (Inv := fun w => Inv (wordsOf a w)) ?_ c failed
      (upTo i (Nat.le_refl i) c.node c.onSpine)
    intro w w' _ accounts hw
    rw [words_eq_of_storage (accounts a)]
    exact hw
  jumped := by
    intro F made inside after _ _ jump
    exact absurd jump id
  descend := by
    intro F i c adm upTo entry kept _
    have coded := spine_codedD hC adm c.node_mem
    refine ⟨rules.descend c adm.1 upTo entry kept, ?_⟩
    change c.cr.state.world.state.getCode a = C
    unfold State.getCode
    rw [(enter_code c.stepped coded).1 c.cr c.entered]
    exact (spine_keep_code F.run hC adm.2).1 c.node c.node_mem
  returned := by
    intro F i c adm _ kept _ exits
    obtain ⟨e, raw, acc⟩ := c.returned_kept (spine_codedD hC adm c.node_mem) kept
    rw [words_eq_of_storage acc.storage]
    exact exits e raw
  callSeen := by
    intro F i c _ _ _ _
    trivial

/-- **`Inv` of `a`'s words at every point of a frame**, frames running as `a` that self-destruct
included (`place_carry_frame` for `PlaceRulesD`). -/
theorem place_carry_frameD (rules : PlaceRulesD a Inv Frm) (hC : C.size ≠ 0) (F : Frame.Run.Node)
    (frm : Frm F) (code : F.start.state.world.state.getCode a = C)
    (start : Inv (wordsOf a F.start.state.world)) :
    (∀ n ∈ Frame.Run.spine F.run, Inv (wordsOf a n.start.state.world)) ∧
      (∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true → Inv (wordsOf a e.state.world)) ∧
      ∀ r, Item.step r ∈ everywhere (did F.run) → Inv (wordsOf a r.state.world) := by
  obtain ⟨spine, exits, seen⟩ := (rules.spineCarry hC).frame F ⟨frm, code⟩ start
  exact ⟨spine, exits, fun r h => seen _ h⟩

end Blanc.Chain.PlaceCarry
