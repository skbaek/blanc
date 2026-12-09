import Blanc.Uniswap.V4.Proof.SolvencyCallCore
import Blanc.Chain.EtherHistoryFrames
import Blanc.Chain.EtherHistoryTerminal

/-!
# Native call-view proof of `Blanc.V4.Headline.v4_solvent_ether_headline`

Proves `Blanc.V4.Headline.v4_solvent_ether_headline_native : Blanc.V4.Headline.v4_solvent_ether_headline`
directly on Jaune's `Frame.Run` and `Blanc.Chain.CallView` (no points list, no `Scan`, no
`StackLocks`), using fixed-seed `S := managerHashed hist ++ (listedPre 0 holders positions).toList`,
`Frame.Run.Node.strongRec`, segment-by-segment spine walking on manager frames, and the existing
total-ether headroom lemmas (`Blanc.Chain.Ether*`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

open Classical

/-! ## 1. Small helpers for ether accounting along `Frame.Run` -/

private theorem etherBalance_eq_bal (w : World) : etherBalance w = bal w.state manager := rfl

private theorem managerCode_size_gt_designator_eth : 23 < managerCode.size := by
  rw [managerCode_eq_returned]
  show 23 < returnedRuntime.length
  unfold returnedRuntime
  rw [List.length_append, List.length_append, show (addrWord manager).length = 32 from U256.length_toBytes _]
  exact Nat.lt_of_lt_of_le (by decide : 23 < 32) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

private theorem sender_ne_of_code {s : State} {a sender : Address} {code : ByteArray}
    (hsize : 23 < code.size) (hcode : s.getCode a = code)
    (helig : (s.getCode sender).isEmpty ∨ isValidDelegation (s.getCode sender)) :
    sender ≠ a := by
  intro heq
  rw [heq, hcode] at helig
  rcases helig with hempty | hdel
  · have hz : code.size = 0 := beq_iff_eq.mp hempty
    omega
  · have h23 : code.size = 23 := hdel.1
    omega

private theorem systemAddress_ne_manager : systemAddress ≠ manager := by decide +kernel

private theorem succeeded_settle_eth (f : Frame) (raw : Except Fault Frame.Exit) :
    succeeded (raw >>= settle f) = Frame.settlementCommits f raw := by
  unfold Frame.settlementCommits succeeded
  cases raw >>= settle f with
  | error => rfl
  | ok r => cases r <;> rfl

private theorem finished_form_eth {out : Except Fault Frame.Exit} (h : Frame.rawFinished out = true) :
    ∃ bytes s, out = .ok (.finished bytes s) := by
  rcases out with f | ⟨o, s⟩ | ⟨o, s⟩ | ⟨rsn, s⟩
  · cases h
  · exact ⟨o, s, rfl⟩
  · cases h
  · cases h

private def AtCallsEth (P : World → Prop) (items : List Item) : Prop :=
  ∀ c inside after, Item.call c inside after ∈ everywhere items →
    c.ranCode = true → succeeded c.result = true → P c.start

private theorem atCallsEth_nil {P : World → Prop} : AtCallsEth P [] := by
  intro c i a h
  rw [everywhere] at h
  cases h

private theorem atCallsEth_step {P : World → Prop} {b : Frame.Running} {rest : List Item}
    (h : AtCallsEth P rest) : AtCallsEth P (.step b :: rest) := by
  intro c i a hm
  rw [everywhere] at hm
  rcases List.mem_cons.mp hm with h' | h'
  · cases h'
  · exact h c i a h'

private theorem atCallsEth_call {P : World → Prop} {c : Call} {inside : List Item} {after : World}
    {rest : List Item} (hc : c.ranCode = true → succeeded c.result = true → P c.start)
    (hi : AtCallsEth P inside) (hr : AtCallsEth P rest) : AtCallsEth P (.call c inside after :: rest) := by
  intro c' i a hm
  rw [everywhere] at hm
  rcases List.mem_cons.mp hm with h' | h'
  · cases h'; exact hc
  · rcases List.mem_append.mp h' with h' | h'
    · exact hi c' i a h'
    · exact hr c' i a h'

private theorem everywhere_append_eth : ∀ (xs ys : List Item),
    everywhere (xs ++ ys) = everywhere xs ++ everywhere ys
  | [], _ => by simp only [List.nil_append, everywhere]
  | .step b :: xs, ys => by
    simp only [List.cons_append, everywhere, everywhere_append_eth xs ys]
  | .call c inside after :: xs, ys => by
    simp only [List.cons_append, everywhere, List.append_assoc, everywhere_append_eth xs ys]

private theorem atCallsEth_append {P : World → Prop} {xs ys : List Item}
    (hx : AtCallsEth P xs) (hy : AtCallsEth P ys) : AtCallsEth P (xs ++ ys) := by
  intro c i a h
  rw [everywhere_append_eth, List.mem_append] at h
  exact h.elim (hx c i a) (hy c i a)

private theorem enterWith_running_world_eth {f : Frame} {s : Frame.State} {r : Frame.Running}
    (h : enterWith f s = .run r) : f.message.transfer f.enteredWorld = .ok r.state.world := by
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at h
  · cases h
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at h
    · cases h; rfl
    · split at h
      · cases h
      · cases h; rfl

private theorem enterWith_done_balance_eth {f : Frame} {s : Frame.State} {out : Bytes}
    {gas : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (h : enterWith f s = .done (.ok (.success out gas meter w sub trail))) (a : Address) :
    ∃ t, f.message.transfer f.enteredWorld = .ok t ∧ bal w.state a = bal t.state a := by
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at h
  · cases h
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at h
    · cases h
    · split at h
      · obtain ⟨_, hr, hs⟩ := Except.bind_eq_ok (Frame.Entry.done.inj h)
        exact ⟨world, rfl, (settle_success_balance hs a).trans
          (congrArg (fun ww : World => bal ww.state a) (runPrecompile_world _ hr))⟩
      · cases h

private theorem spawn_checkpoint_balance_eth {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (h : step r = .ok (.spawn f p pc)) (a : Address) :
    bal f.checkpoint.world.state a = bal r.state.world.state a := by
  obtain ⟨op, hget, _⟩ := spawn_opcode h
  exact congrArg U256.toNat (step_balance a r (.spawn f p pc) h (by rw [hget]; intro hc; cases hc))

/-- An instant call (`callDone`) from any account can lower `a`'s balance by at most
`messageEther f.message` (when `a` is the calling account). -/
private theorem callDone_balance_bound {r : Frame.Running} {f : Frame} {p : Pending}
    {pc : Nat} {s : Frame.State} {res : Except Fault Frame.Result}
    (hs : step r = .ok (.spawn f p pc)) (he : enter f = .done res)
    (hr : resumeCaller r.context.block.rules f p res = .ok s)
    (hn : r.context.block.rules.stateGas = none) (hB : totalEther r.state.world.state < 2 ^ 256)
    (a : Address) :
    bal r.state.world.state a ≤ bal s.world.state a +
      (if r.context.recipient = a then messageEther f.message else 0) := by
  obtain ⟨result, hres, hw⟩ := resumeCaller_ok_world hr
  rw [hres] at he
  have hcp := spawn_checkpoint_balance_eth hs a
  cases result with
  | halt | revert =>
    rw [hw]
    change bal r.state.world.state a ≤ bal f.checkpoint.world.state a + _
    rw [hcp]
    exact Nat.le_add_right _ _
  | success out gas meter w sub trail =>
    obtain ⟨t, ht, hbt⟩ := enterWith_done_balance_eth he a
    have hcpF : totalEther f.checkpoint.world.state ≤ totalEther r.state.world.state :=
      step_fle (le_refl (totalEther r.state.world.state)) hB hs
    have hentB : totalEther f.enteredWorld.state < 2 ^ 256 := by
      rw [totalEther_enteredWorld]; omega
    have hled := transfer_balance_ledger (a := a) ht hentB
    have hbal : bal f.enteredWorld.state a = bal f.checkpoint.world.state a :=
      congrArg U256.toNat (enteredWorld_balance a f)
    rw [hbal, hcp] at hled
    obtain ⟨_, _, hroute⟩ := step_spawn_etherRoute hs hn
    have hout : (if f.message.context.caller = a then messageEther f.message else 0) =
        (if r.context.recipient = a then messageEther f.message else 0) := by
      cases hp : f.message.transfersValue
      · simp only [messageEther, hp, Bool.false_eq_true, ↓reduceIte, ite_self]
      · rw [hroute.1 hp]
    rw [hout] at hled
    rw [hw]
    change bal r.state.world.state a ≤ bal w.state a + _
    rw [hbt]
    omega

private theorem segEndN_step_ne_eth {n n₁ m : Frame.Run.Node}
    (hse : SegEndN n m) (hne : n ≠ m) (hnext : n.parentNext = some n₁) (h1m : n₁ ≠ m) :
    SegEndN n₁ m := by
  have hsp : Frame.Run.spine n.run = n :: Frame.Run.spine n₁.run :=
    Blanc.Lift.spine_of_parentNext_some hnext
  have hm₁ : m ∈ Frame.Run.spine n₁.run := by
    have hm := hse.1
    rw [hsp, List.mem_cons] at hm
    exact hm.resolve_left (Ne.symm hne)
  have hn_not : n ∉ Frame.Run.spine n₁.run := not_mem_next hnext
  refine ⟨hm₁, hse.2.1, fun heq => absurd heq.symm h1m, fun x hx hmx hxm => ?_⟩
  have hxn : x ∈ Frame.Run.spine n.run := by rw [hsp]; exact List.mem_cons_of_mem _ hx
  rcases hse.2.2.2 x hxn hmx hxm with hq | ⟨rfl, _⟩
  · exact Or.inl hq
  · exact absurd hx hn_not

/-- Crossing a quiet segment `SegEndN n m` for ether: preserves `FLe B`, keeps `etherBalance`
except for an initial `callDone` node (which may spend at most `openedAllow 0 ...`), and lifts
`AtCallsEth`. -/
private theorem ether_of_segEndN {B : Nat} (hB : B < 2 ^ 256) :
    ∀ (len : Nat) {n m : Frame.Run.Node},
      (Frame.Run.spine n.run).length = len →
      SegEndN n m → Frame.rawFinished n.exit = true →
      n.start.context.block.rules.stateGas = none →
      FLe B n.start.state →
      FLe B m.start.state ∧
        etherBalance (nodeWorldN n) ≤ etherBalance (nodeWorldN m) +
          (if IsDoneCall n = true then openedAllow 0 n.start.context (nodeSpawn n) else 0) ∧
        (∀ P, AtCallsEth P (did m.run) → AtCallsEth P (did n.run)) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro n m hlen hse hfin hnoGas hfle
    by_cases hnm : n = m
    · subst hnm
      exact ⟨hfle, Nat.le_add_right _ _, fun _ h => h⟩
    · have hn_mid := hse.2.2.2 n (Blanc.Lift.spine_self_mem n) hse.1 hnm
      rcases n with ⟨r, out, run⟩
      cases run with
      | halt hs =>
        have hfin_node : IsFinishNode ⟨r, out, .halt hs⟩ = true := by
          rcases out with f | ⟨o, s⟩ | ⟨o, s⟩ | ⟨rsn, s⟩
          · cases hfin
          · rfl
          · cases hfin
          · cases hfin
        rw [hfin_node, Bool.or_true] at hn_mid
        rcases hn_mid with h | ⟨-, h⟩ <;> cases h
      | callDoneEnd hs hen hres | callRanEnd hs hen _ hres =>
        change Frame.rawFinished _ = true at hfin
        rw [resumeCaller_error_raw hres] at hfin
        cases hfin
      | callRan hs hen child hres rest =>
        rcases hn_mid with h | ⟨-, h⟩ <;> cases h
      | @next _ pc state _ hs rest =>
        let n₀ : Frame.Run.Node := ⟨r, out, .next hs rest⟩
        let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
        have hnext : n₀.parentNext = some n₁ := rfl
        have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
          rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
          exact Nat.lt_succ_self _
        have hfle₁ : FLe B n₁.start.state := step_fle hfle hB hs
        have hbalEq : etherBalance (nodeWorldN n₁) = etherBalance (nodeWorldN n₀) :=
          next_node_balance (n := n₀) rfl manager
        by_cases h1m : n₁ = m
        · subst h1m
          refine ⟨hfle₁, ?_, fun P hP => by rw [did]; exact atCallsEth_step hP⟩
          show etherBalance (nodeWorldN n₀) ≤ etherBalance (nodeWorldN n₁) + _
          rw [hbalEq]
          exact Nat.le_add_right _ _
        · have hse₁ := segEndN_step_ne_eth hse hnm hnext h1m
          have hnotDone₁ : IsDoneCall n₁ = false := by
            have hmid₁ := hse₁.2.2.2 n₁ (Blanc.Lift.spine_self_mem n₁) hse₁.1 h1m
            rcases hmid₁ with hq | ⟨-, hd⟩
            · cases hd₁ : IsDoneCall n₁
              · rfl
              · rw [isDoneCall_isCall hd₁, Bool.true_or] at hq; cases hq
            · have hsp : Frame.Run.spine n₀.run = n₀ :: Frame.Run.spine n₁.run :=
                Blanc.Lift.spine_of_parentNext_some hnext
              have hm₀ := hse.2.2.2 n₁ (by rw [hsp]; exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem n₁))
                hse₁.1 h1m
              rcases hm₀ with hq | ⟨heq, _⟩
              · rw [isDoneCall_isCall hd, Bool.true_or] at hq; cases hq
              · exact absurd (heq ▸ Blanc.Lift.spine_self_mem n₁) (not_mem_next hnext)
          obtain ⟨hfleM, hbalM, hlift⟩ := ih _ hlen₁ rfl hse₁ hfin hnoGas hfle₁
          rw [hnotDone₁] at hbalM
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbalM
          refine ⟨hfleM, ?_, fun P hP => by rw [did]; exact atCallsEth_step (hlift P hP)⟩
          show etherBalance (nodeWorldN n₀) ≤ etherBalance (nodeWorldN m) + _
          rw [← hbalEq]
          exact hbalM.trans (Nat.le_add_right _ _)
      | @callDone _ child pending pc result state _ hs hen hres rest =>
        let n₀ : Frame.Run.Node := ⟨r, out, .callDone hs hen hres rest⟩
        let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
        have hnext : n₀.parentNext = some n₁ := rfl
        have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
          rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
          exact Nat.lt_succ_self _
        have hckFle : FLe B child.checkpoint := step_fle hfle hB hs
        have hfle₁ : FLe B n₁.start.state :=
          (resumeCaller_fle hckFle (done_fle hB hckFle hen)).1 state hres
        have hbalStep : etherBalance (nodeWorldN n₀) ≤ etherBalance (nodeWorldN n₁) +
            (if r.context.recipient = manager then messageEther child.message else 0) :=
          callDone_balance_bound hs hen hres hnoGas (lt_of_le_of_lt hfle hB) manager
        have hmsgLe : (if r.context.recipient = manager then messageEther child.message else 0) ≤
            openedAllow 0 r.context (nodeSpawn n₀) := by
          have hop : openedAllow 0 r.context (nodeSpawn n₀) = messageEther child.message := rfl
          rw [hop]
          split <;> omega
        have hdone₀ : IsDoneCall n₀ = true := rfl
        have liftCall : ∀ P, AtCallsEth P (did rest) → AtCallsEth P (did n₀.run) := fun P hP => by
          rw [did]
          exact atCallsEth_step (atCallsEth_call (fun h => by cases h) atCallsEth_nil hP)
        by_cases h1m : n₁ = m
        · subst h1m
          refine ⟨hfle₁, ?_, liftCall⟩
          show etherBalance (nodeWorldN n₀) ≤ etherBalance (nodeWorldN n₁) +
            (if IsDoneCall n₀ = true then openedAllow 0 r.context (nodeSpawn n₀) else 0)
          rw [ite_eq_left hdone₀]
          omega
        · have hse₁ := segEndN_step_ne_eth hse hnm hnext h1m
          have hnotDone₁ : IsDoneCall n₁ = false := by
            have hsp : Frame.Run.spine n₀.run = n₀ :: Frame.Run.spine n₁.run :=
              Blanc.Lift.spine_of_parentNext_some hnext
            have hm₀ := hse.2.2.2 n₁ (by rw [hsp]; exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem n₁))
              hse₁.1 h1m
            rcases hm₀ with hq | ⟨heq, _⟩
            · cases hd₁ : IsDoneCall n₁
              · rfl
              · rw [isDoneCall_isCall hd₁, Bool.true_or] at hq; cases hq
            · exact absurd (heq ▸ Blanc.Lift.spine_self_mem n₁) (not_mem_next hnext)
          obtain ⟨hfleM, hbalM, hlift⟩ := ih _ hlen₁ rfl hse₁ hfin hnoGas hfle₁
          rw [hnotDone₁] at hbalM
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hbalM
          refine ⟨hfleM, ?_, fun P hP => liftCall P (hlift P hP)⟩
          show etherBalance (nodeWorldN n₀) ≤ etherBalance (nodeWorldN m) +
            (if IsDoneCall n₀ = true then openedAllow 0 r.context (nodeSpawn n₀) else 0)
          rw [ite_eq_left hdone₀]
          omega

/-! ## 2. Ether solvency state invariant and frame induction -/

/-- Native call-view ether solvency invariant over fixed seeds `S`, with outer after-hook pending
amount `U` and reserved ether margin `M` (in-flight payment plus entry slack). -/
def EtherState (S : List Bytes) (U : Int) (w : World) (M : Nat) : Prop :=
  LockFactsOn S w ∧ (Locked w → U = 0) ∧
    ∃ G, RelOn S w G ∧ book S w G 0 + (U : ℚ) + (M : ℚ) ≤ (etherBalance w : ℚ)

theorem EtherState.of_words {S : List Bytes} {U : Int} {w w' : World} {M M' : Nat}
    (h : EtherState S U w M) (hw : WordsEq w w')
    (hbal : etherBalance w + M' ≤ etherBalance w' + M) :
    EtherState S U w' M' := by
  obtain ⟨hlf, hlu, G, hrel, h1⟩ := h
  refine ⟨hlf.of_words hw, fun hl => hlu ((locked_words hw).mp hl), G, relOn_words hw hrel, ?_⟩
  rw [book_words hw]
  have hbal' : (etherBalance w : ℚ) + (M' : ℚ) ≤ (etherBalance w' : ℚ) + (M : ℚ) := by
    exact_mod_cast hbal
  linarith

private abbrev entrySlack (ctx : CallContext) : Nat :=
  if ctx.recipient = manager then ctx.value.toNat else 0

private theorem nonManager_spine_ether {hist : History} {block : Block.Run hist.cfg}
    {listed : List Bytes} {B : Nat} (hB : B < 2 ^ 256) {F : Frame.Run.Node}
    (facts : FrameEntryFacts F) (other : F.start.context.recipient ≠ manager)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (descend : ∀ ch : Frame.Run.Node, Frame.Run.Node.lt ch F → FrameEntryFacts ch →
      Frame.rawFinished ch.exit = true →
      (∀ item ∈ everywhere (did ch.run), item ∈ everywhere (blockDid block)) →
      FLe B ch.start.state →
      ∀ (U : Int),
        EtherState (managerHashed hist ++ listed) U ch.start.state.world (entrySlack ch.start.context) →
        (∀ bytes st, ch.exit = .ok (.finished bytes st) →
          EtherState (managerHashed hist ++ listed) U st.world 0 ∧
            KeepsPoolPrices (managerHashed hist ++ listed) ch.start.state.world st.world) ∧
          AtCallsEth (fun w => ∃ U' M', EtherState (managerHashed hist ++ listed) U' w M') (did ch.run)) :
    let S := managerHashed hist ++ listed
    ∀ (len : Nat) (n : Frame.Run.Node),
      (Frame.Run.spine n.run).length = len →
      n ∈ Frame.Run.spine F.run → Frame.rawFinished n.exit = true →
      FLe B n.start.state →
      ∀ (U : Int),
        EtherState S U (nodeWorldN n) 0 →
        (∀ bytes st, n.exit = .ok (.finished bytes st) →
          EtherState S U st.world 0 ∧ KeepsPoolPrices S (nodeWorldN n) st.world) ∧
          AtCallsEth (fun w => ∃ U' M', EtherState S U' w M') (did n.run) := by
  intro S len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro n hlen nMem nFin hfle U heth
    have nCode := facts.spineHasCode_core nMem
    have nOther : n.start.context.recipient ≠ manager := by
      rw [spine_context F.run n nMem]
      exact other
    have nNoGas : n.start.context.block.rules.stateGas = none := by
      rw [spine_context F.run n nMem]
      exact facts.noStateGas
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt hs =>
      let n₀ : Frame.Run.Node := ⟨r, out, .halt hs⟩
      refine ⟨?_, by rw [did]; exact atCallsEth_step atCallsEth_nil⟩
      intro bytes st hex
      cases hex
      have hfin_node : IsFinishNode n₀ = true := rfl
      obtain ⟨_, eqExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F n₀).mpr nMem
      have kept := finishNode_managerKept_core facts nMem hfin_node eqExit.symm
      have hbalMono : etherBalance (nodeWorldN n₀) ≤ etherBalance st.world :=
        finished_node_balance_mono (n := n₀) nNoGas (lt_of_le_of_lt hfle hB)
          (fun h => absurd h nOther) rfl
      exact ⟨heth.of_words (.of_kept kept) (by omega), keepsPoolPrices_of_sload kept.sload_eq⟩
    | callDoneEnd hs hen hres | callRanEnd hs hen _ hres =>
      change Frame.rawFinished _ = true at nFin
      rw [resumeCaller_error_raw hres] at nFin
      cases nFin
    | @next _ pc state _ hs rest =>
      let n₀ : Frame.Run.Node := ⟨r, out, .next hs rest⟩
      let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
      have hnext : n₀.parentNext = some n₁ := rfl
      have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
        rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
        exact Nat.lt_succ_self _
      have n₁Mem : n₁ ∈ Frame.Run.spine F.run :=
        mem_spine_trans nMem (by rw [Blanc.Lift.spine_of_parentNext_some hnext]; exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem n₁))
      have hfle₁ : FLe B n₁.start.state := step_fle hfle hB hs
      have hkept : AccountKept manager r.state.world n₁.start.state.world :=
        head_keeps manager n₀ nOther (protected_of_code nCode)
      have hbalEq : etherBalance (nodeWorldN n₁) = etherBalance (nodeWorldN n₀) :=
        next_node_balance (n := n₀) rfl manager
      have heth₁ : EtherState S U (nodeWorldN n₁) 0 :=
        heth.of_words (.of_kept hkept) (by show etherBalance (nodeWorldN n₀) + 0 ≤ etherBalance (nodeWorldN n₁) + 0; omega)
      obtain ⟨g1, g2⟩ := ih _ hlen₁ n₁ rfl n₁Mem nFin hfle₁ U heth₁
      refine ⟨fun bytes st hex => ?_, by rw [did]; exact atCallsEth_step g2⟩
      obtain ⟨g1e, g1p⟩ := g1 bytes st hex
      exact ⟨g1e, keepsPoolPrices_trans (keepsPoolPrices_of_sload hkept.sload_eq) g1p⟩
    | @callDone _ child pending pc result state _ hs hen hres rest =>
      let n₀ : Frame.Run.Node := ⟨r, out, .callDone hs hen hres rest⟩
      let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
      have hnext : n₀.parentNext = some n₁ := rfl
      have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
        rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
        exact Nat.lt_succ_self _
      have n₁Mem : n₁ ∈ Frame.Run.spine F.run :=
        mem_spine_trans nMem (by rw [Blanc.Lift.spine_of_parentNext_some hnext]; exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem n₁))
      have hckFle : FLe B child.checkpoint := step_fle hfle hB hs
      have hfle₁ : FLe B n₁.start.state :=
        (resumeCaller_fle hckFle (done_fle hB hckFle hen)).1 state hres
      have hkept : AccountKept manager r.state.world state.world :=
        parentNext_done_keeps (n := n₀) rfl rfl (protected_of_code nCode)
      have hbalMono : etherBalance (nodeWorldN n₀) ≤ etherBalance (nodeWorldN n₁) :=
        callDone_balance_mono (n := n₀) rfl nNoGas (lt_of_le_of_lt hfle hB) nOther
      have heth₁ : EtherState S U (nodeWorldN n₁) 0 :=
        heth.of_words (.of_kept hkept) (by show etherBalance (nodeWorldN n₀) + 0 ≤ etherBalance (nodeWorldN n₁) + 0; omega)
      obtain ⟨g1, g2⟩ := ih _ hlen₁ n₁ rfl n₁Mem nFin hfle₁ U heth₁
      refine ⟨fun bytes st hex => ?_, by
        rw [did]
        exact atCallsEth_step (atCallsEth_call (fun h => by cases h) atCallsEth_nil g2)⟩
      obtain ⟨g1e, g1p⟩ := g1 bytes st hex
      exact ⟨g1e, keepsPoolPrices_trans (keepsPoolPrices_of_sload hkept.sload_eq) g1p⟩
    | @callRan _ child pending pc cr raw state _ hs hen childRun hres rest =>
      let n₀ : Frame.Run.Node := ⟨r, out, .callRan hs hen childRun hres rest⟩
      let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
      let ch : Frame.Run.Node := ⟨cr, raw, childRun⟩
      have hnext : n₀.parentNext = some n₁ := rfl
      have hhead : n₀.head = .callRan child cr raw pc state := rfl
      have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
        rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
        exact Nat.lt_succ_self _
      have n₁Mem : n₁ ∈ Frame.Run.spine F.run :=
        mem_spine_trans nMem (by rw [Blanc.Lift.spine_of_parentNext_some hnext]; exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem n₁))
      have hckFle : FLe B child.checkpoint := step_fle hfle hB hs
      have hchFle : FLe B cr.state := run_start_fle hB hckFle hen
      have hfle₁ : FLe B n₁.start.state :=
        (resumeCaller_fle hckFle (settled_fle (run_fle hB childRun hchFle))).1 state hres
      have entry := callRan_entry_words (a := manager) hhead nCode
      have hled := spawn_entry_balance_ledger (a := manager) hs hen nNoGas (lt_of_le_of_lt hfle hB)
        (fun h => absurd h nOther)
      rw [ite_eq_right nOther, Nat.add_zero] at hled
      have hstart : EtherState S U cr.state.world (entrySlack cr.context) :=
        heth.of_words ⟨entry.1, entry.2.1⟩ (by
          show bal r.state.world.state manager + entrySlack cr.context ≤ bal cr.state.world.state manager + 0
          unfold entrySlack
          omega)
      have hafter : EtherState S U state.world 0 ∧
          KeepsPoolPrices S r.state.world state.world ∧
          AtCallsEth (fun w => ∃ U' M', EtherState S U' w M')
            (if succeeded (raw >>= settle child) then did childRun else []) := by
        by_cases hsucc : succeeded (raw >>= settle child) = true
        · rw [ite_eq_left hsucc]
          have hcom : Frame.settlementCommits child raw = true := by
            rw [← succeeded_settle_eth]; exact hsucc
          have chFin := Frame.finished_of_settlementCommits hcom
          obtain ⟨bytes, st, rfl⟩ := finished_form_eth chFin
          have smaller : Frame.Run.Node.lt ch F := by
            have childOf : Frame.Run.Node.Sub ch n₀ := List.mem_cons_self
            by_cases same : n₀ = F
            · exact .single (same ▸ childOf)
            · exact Relation.TransGen.trans (.single childOf)
                (((Frame.Run.Node.prefix_iff_mem_spine F n₀).mpr nMem).lt same)
          have chRetained : ∀ item ∈ everywhere (did childRun), item ∈ everywhere (blockDid block) := by
            intro item seen
            exact retained _ (everywhere_of_spine F.run nMem item
              (everywhere_of_keptChild hs hen childRun hres rest hsucc item seen))
          obtain ⟨c1, c2⟩ := descend ch smaller (facts.childAt nMem childRun hs hen) chFin
            chRetained hchFle U hstart
          obtain ⟨c1e, c1p⟩ := c1 bytes st rfl
          have hret := (return_keeps manager n₀ child cr _ pc state hhead).1 _ rfl hcom
            (create_recipient_ne hs nCode)
          have hretBal : etherBalance state.world = etherBalance st.world :=
            callRan_return_balance (n := n₀) hhead hcom manager
          refine ⟨c1e.of_words (.of_kept hret) (by omega), ?_, c2⟩
          exact keepsPoolPrices_trans (keepsPoolPrices_of_sload entry.1)
            (keepsPoolPrices_trans c1p (keepsPoolPrices_of_sload hret.sload_eq))
        · rw [ite_eq_right hsucc]
          have hcom : Frame.settlementCommits child raw = false := by
            rw [← succeeded_settle_eth]; exact Bool.eq_false_iff.mpr hsucc
          obtain ⟨htr, hall⟩ := undo_world_all n₀ child cr raw pc state hhead hcom
          have hwords : WordsEq r.state.world state.world :=
            ⟨fun k => by unfold sload; rw [(hall manager).1], fun k => by unfold tload; rw [htr]⟩
          have hbalEq : etherBalance state.world = etherBalance r.state.world :=
            congrArg U256.toNat (hall manager).2
          exact ⟨heth.of_words hwords (by
            show etherBalance r.state.world + 0 ≤ etherBalance state.world + 0; omega),
            keepsPoolPrices_of_sload hwords.1, atCallsEth_nil⟩
      obtain ⟨heth₁, hpr, hatC⟩ := hafter
      obtain ⟨g1, g2⟩ := ih _ hlen₁ n₁ rfl n₁Mem nFin hfle₁ U heth₁
      refine ⟨fun bytes st hex => ?_, by
        rw [did]
        exact atCallsEth_step (atCallsEth_call (fun _ _ => ⟨U, entrySlack cr.context, hstart⟩) hatC g2)⟩
      obtain ⟨g1e, g1p⟩ := g1 bytes st hex
      exact ⟨g1e, keepsPoolPrices_trans hpr g1p⟩

private theorem manager_spine_ether {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {B : Nat} (hB : B < 2 ^ 256) {F : Frame.Run.Node}
    (facts : FrameEntryFacts F) (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true)
    (retained : ∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block))
    (descend : ∀ ch : Frame.Run.Node, Frame.Run.Node.lt ch F → FrameEntryFacts ch →
      Frame.rawFinished ch.exit = true →
      (∀ item ∈ everywhere (did ch.run), item ∈ everywhere (blockDid block)) →
      FLe B ch.start.state →
      ∀ (U : Int),
        EtherState (managerHashed hist ++ listed) U ch.start.state.world (entrySlack ch.start.context) →
        (∀ bytes st, ch.exit = .ok (.finished bytes st) →
          EtherState (managerHashed hist ++ listed) U st.world 0 ∧
            KeepsPoolPrices (managerHashed hist ++ listed) ch.start.state.world st.world) ∧
          AtCallsEth (fun w => ∃ U' M', EtherState (managerHashed hist ++ listed) U' w M') (did ch.run))
    (U₀ : Int) (hLockF : Locked F.start.state.world → U₀ = 0) :
    let S := managerHashed hist ++ listed
    ∀ (len : Nat) (n : Frame.Run.Node) (prev : Option Frame.Run.Node),
      (Frame.Run.spine n.run).length = len →
      SegStartDone F prev n →
      FLe B n.start.state →
      EtherState S (U₀ + pendingOf 0 F.start.context (startSpawnN prev)) (nodeWorldN n)
        ((if IsDoneCall n = true then openedAllow 0 F.start.context (nodeSpawn n) else 0) +
          (if prev = none ∧ n = F then F.start.context.value.toNat else 0)) →
      (Locked (nodeWorldN n) → U₀ = 0) →
      KeepsPoolPrices S F.start.state.world (nodeWorldN n) →
      (∀ prevX x, SegStartDone F prevX x → n ∈ Frame.Run.spine x.run →
        ∃ G, KeepsPoolPrices S F.start.state.world (nodeWorldN x) ∧ RelOn S (nodeWorldN x) G) →
      (∀ bytes st, F.exit = .ok (.finished bytes st) →
        EtherState S U₀ st.world 0 ∧ KeepsPoolPrices S F.start.state.world st.world) ∧
        AtCallsEth (fun w => ∃ U' M', EtherState S U' w M') (did n.run) := by
  intro S
  have apartS : PreApart S := separated.preApart fun pre mem => by
    simp only [S, List.mem_append, Finset.mem_toList, List.mem_toFinset] at mem ⊢
    exact Or.inl mem
  intro len
  induction len using Nat.strong_induction_on with
  | h len ihSeg =>
    intro n prev hlen start hfleN hethN hLockN hPriceN carried
    obtain ⟨hlfN, _, Gn, hrelN, h1N⟩ := hethN
    obtain ⟨m, endAt⟩ := retainedSegment_hasEnd finished start
    obtain ⟨_, eqExitN, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F n).mpr start.mem
    have nFin : Frame.rawFinished n.exit = true := eqExitN ▸ finished
    have nCtx : n.start.context = F.start.context := spine_context F.run n start.mem
    have nNoGas : n.start.context.block.rules.stateGas = none := by
      rw [nCtx]; exact facts.noStateGas
    obtain ⟨hfleM, hbalSeg, hAtLift⟩ := ether_of_segEndN hB _ rfl endAt nFin nNoGas hfleN
    rw [nCtx] at hbalSeg
    have priorStarts : PriorStartsRelated F n :=
      priorStartsRelated_of_fixedBooks
        (fun _ => priorFrameHashes_of_retained inHistory retained frame.runsAs listed)
        (fun prevX x startX reaches => by
          obtain ⟨GX, priceX, booksX⟩ := carried prevX x startX reaches
          exact ⟨GX, priceX _, booksX⟩)
    have priorUnlock := retainedSegment_priorUnlock inHistory separated facts finished retained start
    obtain ⟨Gm, hrelM, eff⟩ := retainedSegment_poolBooks inHistory retained separated frame finished
      (allStaticProtectedKept F) facts.frameSized_core start endAt priorUnlock
      (hPriceN _) priorStarts facts.recipient (facts.spineHasCode_core start.mem) hrelN
    have htracked : ∀ x ∈ segPreN n m, x ∈ S :=
      segPreN_mem_fixed inHistory retained frame.runsAs start
    have hlfM : LockFactsOn S (nodeWorldN m) := hlfN.of_segment apartS htracked eff
    have hPriceM : KeepsPoolPrices S F.start.state.world (nodeWorldN m) :=
      fun key hkey hnz => eff.priceKept key hkey (hPriceN key hkey hnz)
    have hLockM := segment_pending_lock (c := 0) eff hLockF hLockN
    have hbookM := eff.book 0
    rw [book_congr (mem_fixed_append_segPreN htracked)] at hbookM
    let flA := if IsDoneCall n = true then openedAllow 0 F.start.context (nodeSpawn n) else 0
    let slA := if prev = none ∧ n = F then F.start.context.value.toNat else 0
    have hcr : creditStatic F prev n (nodeWorldN n) (nodeWorldN m) 0 ≤ (slA : ℚ) := by
      unfold creditStatic slA
      simp only [true_and, ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
      split <;> simp only [Nat.cast_zero, le_refl]
    have h1N' : book S (nodeWorldN n) Gn 0 +
        ((U₀ + pendingOf 0 F.start.context (startSpawnN prev) : Int) : ℚ) +
        (flA : ℚ) + (slA : ℚ) ≤ (etherBalance (nodeWorldN n) : ℚ) := by
      have hcast : ((flA + slA : Nat) : ℚ) = (flA : ℚ) + (slA : ℚ) := Nat.cast_add _ _
      linarith
    have hback := segment_backed_ether (F := F) (prev := prev) (n := n) (m := m)
      (bookA := book S (nodeWorldN n) Gn 0) (bookB := book S (nodeWorldN m) Gm 0)
      (uA := U₀ + pendingOf 0 F.start.context (startSpawnN prev))
      (uB := U₀ + pendingOf 0 F.start.context (nodeSpawn m))
      (flA := flA) (slA := slA)
      (flB := openedAllow 0 F.start.context (nodeSpawn m)) (slB := 0)
      (balA := etherBalance (nodeWorldN n)) (balB := etherBalance (nodeWorldN m))
      hbookM (by omega) (by omega) hcr hbalSeg h1N'
    rw [Nat.cast_zero, add_zero] at hback
    have hethM : EtherState S (U₀ + pendingOf 0 F.start.context (nodeSpawn m))
        (nodeWorldN m) (openedAllow 0 F.start.context (nodeSpawn m)) :=
      ⟨hlfM, fun hLm => by rw [(hLockM hLm).1, (hLockM hLm).2]; rfl, Gm, hrelM, hback⟩
    have mMem : m ∈ Frame.Run.spine F.run := mem_spine_trans start.mem endAt.1
    by_cases call : IsCallNode m = true
    · obtain ⟨u, startU, advance, smaller⟩ := retainedSegment_nextStart finished start endAt call
      rcases advance with ⟨hum, done⟩ | ⟨resumes, ran⟩
      · subst u
        have hethU : EtherState S (U₀ + pendingOf 0 F.start.context (startSpawnN (some m)))
            (nodeWorldN m)
            ((if IsDoneCall m = true then openedAllow 0 F.start.context (nodeSpawn m) else 0) +
              (if some m = none ∧ m = F then F.start.context.value.toNat else 0)) := by
          simp only [done, ↓reduceIte, reduceCtorEq, false_and, Nat.add_zero]
          exact hethM
        have nextCarried : ∀ prevX x, SegStartDone F prevX x → m ∈ Frame.Run.spine x.run →
            ∃ G, KeepsPoolPrices S F.start.state.world (nodeWorldN x) ∧ RelOn S (nodeWorldN x) G := by
          intro prevX x startX reaches
          rcases retainedSegment_priorStart start endAt (Or.inl ⟨rfl, done⟩) startX reaches with before | rfl
          · exact carried prevX x startX before
          · exact ⟨Gm, hPriceM, hrelM⟩
        obtain ⟨g1, g2⟩ := ihSeg _ (hlen ▸ smaller) m (some m) rfl startU hfleM hethU
          (fun hLm => (hLockM hLm).1) hPriceM nextCarried
        exact ⟨g1, hAtLift _ g2⟩
      · have mCode := facts.spineHasCode_core mMem
        have mCtx : m.start.context = F.start.context := spine_context F.run m mMem
        have mNoGas : m.start.context.block.rules.stateGas = none := by
          rw [mCtx]; exact facts.noStateGas
        have mSafe := code_spine_safe facts.entered.pc facts.executes m mMem
        have hLockU : Locked (nodeWorldN u) → U₀ = 0 := fun hLu =>
          (hLockM (callRan_locked_back inHistory separated facts finished retained mMem ran resumes hLu)).1
        have uNotDone : IsDoneCall u = false := by
          have hnc := managerFrame_resume_not_call frame m mMem call u resumes
          cases hd : IsDoneCall u
          · rfl
          · rw [isDoneCall_isCall hd] at hnc; cases hnc
        rcases m with ⟨rm, outm, runm⟩
        cases runm with
        | halt | next | callDone | callDoneEnd | callRanEnd => cases ran
        | @callRan _ child pending pc cr raw state _ hs hen childRun hres rest =>
          let m₀ : Frame.Run.Node := ⟨rm, outm, .callRan hs hen childRun hres rest⟩
          let ch : Frame.Run.Node := ⟨cr, raw, childRun⟩
          simp only [Frame.Run.Node.parentNext, Option.some.injEq] at resumes
          subst u
          let u₀ : Frame.Run.Node := ⟨_, outm, rest⟩
          have hhead : m₀.head = .callRan child cr raw pc state := rfl
          have hckFle : FLe B child.checkpoint := step_fle hfleM hB hs
          have hchFle : FLe B cr.state := run_start_fle hB hckFle hen
          have hfleU : FLe B u₀.start.state :=
            (resumeCaller_fle hckFle (settled_fle (run_fle hB childRun hchFle))).1 state hres
          let uB : Int := U₀ + pendingOf 0 F.start.context (nodeSpawn m₀)
          have entry := callRan_entry_words (a := manager) hhead mCode
          have rmRec : rm.context.recipient = manager := by
            have h : RunsAs manager rm.context = true := by rw [mCtx]; exact frame.runsAs
            exact beq_iff_eq.mp h
          have hled := spawn_entry_balance_ledger (a := manager) hs hen mNoGas (lt_of_le_of_lt hfleM hB)
            (fun h => (mSafe h).2.1)
          rw [ite_eq_left rmRec] at hled
          have hopenEq : openedAllow 0 F.start.context (nodeSpawn m₀) = messageEther child.message := rfl
          have hstart : EtherState S uB cr.state.world (entrySlack cr.context) := by
            rw [hopenEq] at hethM
            refine hethM.of_words ⟨entry.1, entry.2.1⟩ ?_
            show bal rm.state.world.state manager + entrySlack cr.context ≤
              bal cr.state.world.state manager + messageEther child.message
            unfold entrySlack
            omega
          have hafter : EtherState S uB state.world 0 ∧
              KeepsPoolPrices S rm.state.world state.world ∧
              AtCallsEth (fun w => ∃ U' M', EtherState S U' w M')
                (if succeeded (raw >>= settle child) then did childRun else []) := by
            by_cases hsucc : succeeded (raw >>= settle child) = true
            · rw [ite_eq_left hsucc]
              have hcom : Frame.settlementCommits child raw = true := by
                rw [← succeeded_settle_eth]; exact hsucc
              have chFin := Frame.finished_of_settlementCommits hcom
              obtain ⟨bytes, st, rfl⟩ := finished_form_eth chFin
              have smallerCh : Frame.Run.Node.lt ch F := by
                have childOf : Frame.Run.Node.Sub ch m₀ := List.mem_cons_self
                by_cases same : m₀ = F
                · exact .single (same ▸ childOf)
                · exact Relation.TransGen.trans (.single childOf)
                    (((Frame.Run.Node.prefix_iff_mem_spine F m₀).mpr mMem).lt same)
              have chRetained : ∀ item ∈ everywhere (did childRun), item ∈ everywhere (blockDid block) := by
                intro item seen
                exact retained _ (everywhere_of_spine F.run mMem item
                  (everywhere_of_keptChild hs hen childRun hres rest hsucc item seen))
              obtain ⟨c1, c2⟩ := descend ch smallerCh (facts.childAt mMem childRun hs hen) chFin
                chRetained hchFle uB hstart
              obtain ⟨c1e, c1p⟩ := c1 bytes st rfl
              have hret := (return_keeps manager m₀ child cr _ pc state hhead).1 _ rfl hcom
                (create_recipient_ne hs mCode)
              have hretBal : etherBalance state.world = etherBalance st.world :=
                callRan_return_balance (n := m₀) hhead hcom manager
              refine ⟨c1e.of_words (.of_kept hret) (by omega), ?_, c2⟩
              exact keepsPoolPrices_trans (keepsPoolPrices_of_sload entry.1)
                (keepsPoolPrices_trans c1p (keepsPoolPrices_of_sload hret.sload_eq))
            · rw [ite_eq_right hsucc]
              have hcom : Frame.settlementCommits child raw = false := by
                rw [← succeeded_settle_eth]; exact Bool.eq_false_iff.mpr hsucc
              obtain ⟨htr, hall⟩ := undo_world_all m₀ child cr raw pc state hhead hcom
              have hwords : WordsEq rm.state.world state.world :=
                ⟨fun k => by unfold sload; rw [(hall manager).1], fun k => by unfold tload; rw [htr]⟩
              have hbalEq : etherBalance state.world = etherBalance rm.state.world :=
                congrArg U256.toNat (hall manager).2
              exact ⟨hethM.of_words hwords (by
                show etherBalance rm.state.world + 0 ≤
                  etherBalance state.world + openedAllow 0 F.start.context (nodeSpawn m₀); omega),
                keepsPoolPrices_of_sload hwords.1, atCallsEth_nil⟩
          obtain ⟨hethRes, hprM, hatC⟩ := hafter
          have uNotDone' : IsDoneCall u₀ = false := uNotDone
          have hethU : EtherState S (U₀ + pendingOf 0 F.start.context (startSpawnN (some m₀)))
              (nodeWorldN u₀)
              ((if IsDoneCall u₀ = true then openedAllow 0 F.start.context (nodeSpawn u₀) else 0) +
                (if some m₀ = none ∧ u₀ = F then F.start.context.value.toNat else 0)) := by
            simp only [uNotDone', Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, Nat.add_zero]
            exact hethRes
          have hPriceU : KeepsPoolPrices S F.start.state.world (nodeWorldN u₀) :=
            keepsPoolPrices_trans hPriceM hprM
          have nextCarried : ∀ prevX x, SegStartDone F prevX x → u₀ ∈ Frame.Run.spine x.run →
              ∃ G, KeepsPoolPrices S F.start.state.world (nodeWorldN x) ∧ RelOn S (nodeWorldN x) G := by
            intro prevX x startX reaches
            rcases retainedSegment_priorStart start endAt (Or.inr ⟨rfl, ran⟩) startX reaches with before | rfl
            · exact carried prevX x startX before
            · obtain ⟨_, _, GU, hrelU, -⟩ := hethRes
              exact ⟨GU, hPriceU, hrelU⟩
          obtain ⟨g1, g2⟩ := ihSeg _ (hlen ▸ smaller) u₀ (some m₀) rfl startU hfleU hethU
            hLockU hPriceU nextCarried
          exact ⟨g1, hAtLift _ (by
            rw [did]
            exact atCallsEth_step (atCallsEth_call (fun _ _ => ⟨uB, entrySlack cr.context, hstart⟩) hatC g2))⟩
    · have hfinM : IsFinishNode m = true := by
        have h := endAt.2.1
        rw [Bool.eq_false_iff.mpr call, Bool.false_or] at h
        exact h
      rw [pendingOf_finishNode hfinM, Int.add_zero, openedAllow_finishNode hfinM] at hethM
      have mNoGas : m.start.context.block.rules.stateGas = none := by
        rw [spine_context F.run m mMem]; exact facts.noStateGas
      have mSafe := code_spine_safe facts.entered.pc facts.executes m mMem
      have hatM : AtCallsEth (fun w => ∃ U' M', EtherState S U' w M') (did m.run) := by
        rcases m with ⟨rm, outm, runm⟩
        cases runm with
        | halt hs => rw [did]; exact atCallsEth_step atCallsEth_nil
        | next | callDone | callRan | callDoneEnd | callRanEnd =>
          simp only [IsFinishNode, Frame.Run.Node.head, reduceCtorEq] at hfinM
      refine ⟨fun bytes st hex => ?_, hAtLift _ hatM⟩
      have kept := finishNode_managerKept_core facts mMem hfinM hex
      have hbalMono : etherBalance (nodeWorldN m) ≤ etherBalance st.world := by
        obtain ⟨_, eqExitM, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F m).mpr mMem
        have mExit : m.exit = .ok (.finished bytes st) := eqExitM.trans hex
        rcases m with ⟨rm, outm, runm⟩
        cases runm with
        | halt hs =>
          change outm = .ok (.finished bytes st) at mExit
          subst mExit
          exact finished_node_balance_mono (n := ⟨rm, _, .halt hs⟩) mNoGas (lt_of_le_of_lt hfleM hB)
            (fun h => (mSafe h).1) rfl
        | next | callDone | callRan | callDoneEnd | callRanEnd =>
          simp only [IsFinishNode, Frame.Run.Node.head, reduceCtorEq] at hfinM
      exact ⟨hethM.of_words (.of_kept kept) (by omega),
        keepsPoolPrices_trans hPriceM (keepsPoolPrices_of_sload kept.sload_eq)⟩

/-- Main frame induction for native ether solvency. -/
theorem retainedFrame_ether {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {B : Nat} (hB : B < 2 ^ 256) :
    let S := managerHashed hist ++ listed
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block)) →
      FLe B F.start.state →
      ∀ (U : Int),
        EtherState S U F.start.state.world (entrySlack F.start.context) →
        (∀ bytes st, F.exit = .ok (.finished bytes st) →
          EtherState S U st.world 0 ∧ KeepsPoolPrices S F.start.state.world st.world) ∧
          AtCallsEth (fun w => ∃ U' M', EtherState S U' w M') (did F.run) := by
  intro S F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished retained hfle U₀ heth₀
    by_cases asManager : F.start.context.recipient = manager
    · have runsAs : RunsAs manager F.start.context = true := beq_iff_eq.mpr asManager
      have frame : ManagerFrame F := ⟨runsAs, facts.executes asManager, facts.entered, facts.noStateGas⟩
      have hnotDoneF : IsDoneCall F = false := by
        have hnc := managerFrame_entry_not_call frame
        cases hd : IsDoneCall F
        · rfl
        · rw [isDoneCall_isCall hd] at hnc; cases hnc
      refine manager_spine_ether inHistory separated hB facts frame finished retained ih
        U₀ heth₀.2.1 _ F none rfl (Or.inl ⟨rfl, rfl⟩) hfle ?_ heth₀.2.1 (fun _ _ h => h) ?_
      · simp only [hnotDoneF, Bool.false_eq_true, ↓reduceIte, and_self, Nat.zero_add]
        show EtherState S (U₀ + 0) F.start.state.world F.start.context.value.toNat
        rw [Int.add_zero]
        simpa only [entrySlack, ite_eq_left asManager] using heth₀
      · intro prevX x startX reaches
        have same := spine_mem_antisymm startX.mem reaches
        subst x
        obtain ⟨_, _, G₀, hrel₀, -⟩ := heth₀
        exact ⟨G₀, fun _ _ h => h, hrel₀⟩
    · have h0 : entrySlack F.start.context = 0 := by unfold entrySlack; rw [ite_eq_right asManager]
      rw [h0] at heth₀
      exact nonManager_spine_ether hB facts asManager retained ih _ F rfl
        (Blanc.Lift.spine_self_mem F) finished hfle U₀ heth₀

/-! ## 3. Top-level messages, block operations, and histories -/

private def BlockEtherAt (S : List Bytes) (s : State) : Prop :=
  s.getCode manager = managerCode ∧
    ∃ G, RelOn S (stateWorld s) G ∧ book S (stateWorld s) G 0 ≤ (etherBalance (stateWorld s) : ℚ)

private theorem blockEtherAt_storage_bal {S : List Bytes} {s s' : State}
    (h : BlockEtherAt S s) (hcode : s'.getCode manager = managerCode)
    (hsto : StorageUnchanged manager s s') (hbal : bal s manager ≤ bal s' manager) :
    BlockEtherAt S s' := by
  obtain ⟨_, G, hrel, hle⟩ := h
  have hsl : ∀ k, sload manager (stateWorld s') k = sload manager (stateWorld s) k := fun k => by
    unfold sload stateWorld; dsimp only; rw [hsto]
  have hbk : book S (stateWorld s') G 0 = book S (stateWorld s) G 0 :=
    book_drop hsl (tload_stateWorld_zero s') (fun x _ => tload_stateWorld_zero s _) G 0
  have hbal' : (etherBalance (stateWorld s) : ℚ) ≤ (etherBalance (stateWorld s') : ℚ) := by
    exact_mod_cast hbal
  exact ⟨hcode, G, relOn_sload hsl hrel, by rw [hbk]; linarith⟩

private theorem recordedMessage_ether {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {B : Nat} (hB : B < 2 ^ 256)
    {input : TopLevel.Input} {run : TopLevel.Result}
    (noGas : input.message.context.block.rules.stateGas = none) (inputCode : InputCodeOK input)
    (coded : input.checkpoint.world.state.getCode manager = managerCode)
    (htrIn : input.checkpoint.world.transientStorage = .empty)
    (hcaller : input.message.context.caller ≠ manager)
    (hpay : input.message.transfersValue = false → input.message.context.value = 0)
    (hfleIn : FLe B input.checkpoint)
    (accepted : TopLevel.run input = .ok run)
    (recorded : ∀ root, run.execution? = some root → root ∈ block.body.executions)
    (noDeletionAtInput : manager ∉ input.checkpoint.selfDestructs)
    (hAt : BlockEtherAt (managerHashed hist ++ listed) input.checkpoint.world.state) :
    let S := managerHashed hist ++ listed
    BlockEtherAt S (run.settlement input).state ∧
      manager ∉ (run.settlement input).accountsToDelete ∧
      AtCallsEth (fun w => ∃ U' M', EtherState S U' w M')
        (match run.execution? with | some r => [executionDid r] | none => []) := by
  intro S
  have contract : HoldsContractCode input.checkpoint.world manager := by
    change (input.checkpoint.world.state.getCode manager).size ≠ 0 ∧
      ¬ isValidDelegation (input.checkpoint.world.state.getCode manager)
    rw [coded]
    exact ⟨managerCode_size_ne, Owed.managerCode_not_designator⟩
  have rootCode (root) (entered : run.execution? = some root) : RootCodeAt root manager managerCode :=
    topLevel_root_code_noStateGas managerCode_size_ne Owed.managerCode_not_designator noGas inputCode coded accepted entered
  obtain ⟨codeAfter, noDeletion⟩ := topLevel_settlement_code_noDeletion managerCode_size_ne
    Owed.managerCode_not_designator noGas inputCode coded
    noDeletionAtInput accepted
    (fun root entered v seen recipient =>
      (code_in_root (rootCode root entered) seen (beq_iff_eq.mpr recipient)).2.1)
  have hrun := accepted
  unfold TopLevel.run at hrun
  obtain ⟨prepared, hprep, hrun⟩ := Except.bind_eq_ok hrun
  cases prepared with
  | refused refusal =>
    cases hrun
    have hnoRoot : (TopLevel.Result.refused refusal).execution? = none := rfl
    have hst : ((TopLevel.Result.refused refusal).settlement input).state =
        input.checkpoint.world.state := by cases refusal <;> rfl
    refine ⟨?_, noDeletion, ?_⟩
    · rw [hst]; exact hAt
    · simp only [hnoRoot]; exact atCallsEth_nil
  | frame message checkpoint refund =>
    let f : Frame := ⟨message, checkpoint⟩
    have hck := prepare_accountKept contract noGas hprep
    have hckFle : FLe B f.checkpoint := prepare_fle noGas hfleIn hprep
    obtain ⟨hbalPrep, _, hcallPrep, hvalPrep, htrPrep⟩ :=
      topPrepare_etherCuts noGas hprep manager managerCode_size_gt_designator_eth
    have hcallF : message.context.caller ≠ manager := by rw [hcallPrep]; exact hcaller
    have hpayF : message.transfersValue = false → message.context.value = 0 := by
      rw [htrPrep, hvalPrep]; exact hpay
    have hckCode : (f.checkpoint.world.state.get manager).code.size ≠ 0 := by
      rw [show (f.checkpoint.world.state.get manager).code =
        (input.checkpoint.world.state.get manager).code from hck.code]
      exact contract.1
    have hckCodeEq : f.checkpoint.world.state.getCode manager = managerCode := by
      change (f.checkpoint.world.state.get manager).code = managerCode
      rw [show (f.checkpoint.world.state.get manager).code =
        (input.checkpoint.world.state.get manager).code from hck.code]
      exact coded
    have target := prepared_deposit_other hckCode hprep
    have protectedAccount := protected_of_code hckCode
    have hAtCk : BlockEtherAt S f.checkpoint.world.state :=
      blockEtherAt_storage_bal hAt hckCodeEq hck.storage (le_of_eq hbalPrep.symm)
    change f.runTop.map (.frame f refund) = .ok run at hrun
    obtain ⟨top, frameRan, rfl⟩ := map_ok_source hrun
    cases entry : enterWith f f.checkpoint with
    | done result =>
      have unwrapped := frameRan
      unfold Frame.runTop at unwrapped
      rw [entry] at unwrapped
      obtain ⟨result, hsuc, rfl⟩ := map_ok_source unwrapped
      have hnoRoot : (TopLevel.Result.frame f refund ⟨none, result⟩).execution? = none := rfl
      refine ⟨?_, noDeletion, by simp only [hnoRoot]; exact atCallsEth_nil⟩
      cases result with
      | halt _ _ _ | revert _ _ _ _ =>
        simp only [TopLevel.Result.settlement, noGas]
        exact hAtCk
      | success bytes gas meter world sub trail =>
        rw [hsuc] at entry
        have hst : ((TopLevel.Result.frame f refund ⟨none, .success bytes gas meter world sub trail⟩).settlement input).state =
            world.state := by
          simp only [TopLevel.Result.settlement, noGas]
        have kept := (enterWith_keeps_account manager f f.checkpoint protectedAccount target).2
          bytes gas meter world sub trail entry
        obtain ⟨t, ht, hbt⟩ := enterWith_done_balance_eth entry manager
        have hentB : totalEther f.enteredWorld.state < 2 ^ 256 := by
          rw [totalEther_enteredWorld]; exact lt_of_le_of_lt hckFle hB
        have hinc := transfer_balance_incoming ht hentB hcallF hpayF
        have hbalEnt : bal f.enteredWorld.state manager = bal f.checkpoint.world.state manager :=
          congrArg U256.toNat (enteredWorld_balance manager f)
        have hbalMono : bal f.checkpoint.world.state manager ≤ bal world.state manager := by
          rw [hbt, hinc, hbalEnt]; exact Nat.le_add_right _ _
        rw [hst]
        exact blockEtherAt_storage_bal hAtCk (by rw [← hst]; exact codeAfter) kept.storage hbalMono
    | run running =>
      have topEntry := (Frame.runTop_root frameRan).trans (by rw [entry])
      let root := TopLevel.Execution.ofEntry f running
      have hEntRoot : (TopLevel.Result.frame f refund top).execution? = some root := by
        simp only [TopLevel.Result.execution?, topEntry, Option.map_some, root]
      have topSettled : root.settled = .ok top.result := Frame.runTop_settled frameRan topEntry
      have hSettledState : ((TopLevel.Result.frame f refund top).settlement input).state =
          (settledWorld root).state := by
        unfold settledWorld
        rw [topSettled]
        cases hr : top.result <;> simp only [TopLevel.Result.settlement, hr, noGas] <;> rfl
      have rCode := rootCode root hEntRoot
      have htrCk : ∀ k, tload manager f.checkpoint.world k = 0 := fun k =>
        (hck.tload_eq k).trans (tload_of_emptyTransient manager htrIn k)
      have entryKept := (enterWith_keeps_account manager f f.checkpoint protectedAccount target).1
        running entry
      have htRun := enterWith_running_world_eth entry
      have hentB : totalEther f.enteredWorld.state < 2 ^ 256 := by
        rw [totalEther_enteredWorld]; exact lt_of_le_of_lt hckFle hB
      have hinc := transfer_balance_incoming htRun hentB hcallF hpayF
      have hbalEnt : bal f.enteredWorld.state manager = bal f.checkpoint.world.state manager :=
        congrArg U256.toNat (enteredWorld_balance manager f)
      obtain ⟨_, hctxRun, _⟩ := Frame.enterWith_run entry
      have hStartBal : etherBalance running.state.world =
          etherBalance f.checkpoint.world + entrySlack running.context := by
        change bal running.state.world.state manager = bal f.checkpoint.world.state manager + _
        rw [hinc, hbalEnt]
        unfold entrySlack
        rw [hctxRun]
      have ⟨_, G, hrelCkS, hleCkS⟩ := hAtCk
      have hslCk : ∀ k, sload manager f.checkpoint.world k = sload manager (stateWorld f.checkpoint.world.state) k :=
        fun _ => rfl
      have hbkCk : book S f.checkpoint.world G 0 = book S (stateWorld f.checkpoint.world.state) G 0 :=
        book_drop hslCk htrCk (fun x _ => tload_stateWorld_zero _ _) G 0
      have hlfCk : LockFactsOn S f.checkpoint.world := LockFactsOn.of_emptyTransient htrCk
      have hethStart : EtherState S 0 running.state.world (entrySlack running.context) := by
        refine ⟨hlfCk.of_words (.of_kept entryKept), fun _ => rfl, G,
          relOn_words (.of_kept entryKept) (relOn_sload hslCk hrelCkS), ?_⟩
        rw [book_words (.of_kept entryKept), hbkCk, hStartBal, Int.cast_zero, add_zero, Nat.cast_add]
        have hle' : book S (stateWorld f.checkpoint.world.state) G 0 ≤ (etherBalance f.checkpoint.world : ℚ) := hleCkS
        linarith
      have hRunFle : FLe B running.state := by
        have h := enterWith_fle hckFle hB f.checkpoint
        rw [entry] at h
        exact h
      by_cases hsucc : succeeded root.settled = true
      · have hcom : Frame.settlementCommits root.frame root.outcome = true := by
          rw [← succeeded_settle_eth]; exact hsucc
        obtain ⟨out, gas, sg, world, sub, trail, hset⟩ := Frame.settlementCommits_iff.mp hcom
        obtain ⟨ex, rawExit, settledOk⟩ := Except.bind_eq_ok hset
        have hfin := Frame.finished_of_settlementCommits hcom
        obtain ⟨bytes, st, hstEq⟩ := finished_form_eth hfin
        rw [rawExit, Except.ok.injEq] at hstEq
        subst hstEq
        have hfacts := FrameEntryFacts.ofRoot inHistory (recorded root hEntRoot) rCode
        obtain ⟨g1, g2⟩ := retainedFrame_ether inHistory separated hB
          ⟨root.running, root.outcome, root.run⟩ hfacts hfin
          (everywhere_of_keptRoot (recorded root hEntRoot) hsucc) hRunFle 0 hethStart
        obtain ⟨g1e, -⟩ := g1 bytes st rawExit
        have hEntryLocked : Locked root.running.state.world := by
          change tload manager running.state.world unlockedSlot = 0
          rw [entryKept.tload_eq unlockedSlot]
          exact htrCk unlockedSlot
        have hExLocked : Locked (Frame.Exit.finished bytes st).state.world :=
          retainedFrame_locked ⟨root.running, root.outcome, root.run⟩ hfacts hfin hEntryLocked
            (.finished bytes st) rawExit
        have exitKept := (settle_world settledOk).2 manager rCode.depositOther
        have hSetBal : etherBalance world = etherBalance st.world :=
          settle_success_balance settledOk manager
        have hwEq : settledWorld root = world := by
          unfold settledWorld TopLevel.Execution.settled
          rw [hset]
        have hWorldLocked : Locked world := by
          unfold Locked
          rw [exitKept.tload_eq unlockedSlot]
          exact hExLocked
        have hethW : EtherState S 0 world 0 := g1e.of_words (.of_kept exitKept) (by omega)
        obtain ⟨hlfW, _, G', hrelW, hleW⟩ := hethW
        have hsl : ∀ k, sload manager (stateWorld world.state) k = sload manager world k := fun _ => rfl
        have hbkDrop : book S (stateWorld world.state) G' 0 = book S world G' 0 :=
          book_drop hsl (tload_stateWorld_zero world.state) (hlfW.lockedZero hWorldLocked) G' 0
        refine ⟨?_, noDeletion, ?_⟩
        · refine ⟨codeAfter, G', ?_, ?_⟩
          · rw [hSettledState, hwEq]; exact relOn_sload hsl hrelW
          · rw [hSettledState, hwEq, hbkDrop]
            rw [Int.cast_zero, Nat.cast_zero, add_zero, add_zero] at hleW
            exact hleW
        · simp only [hEntRoot, executionDid, ite_eq_left hsucc]
          exact atCallsEth_call (fun _ _ => ⟨0, entrySlack running.context, hethStart⟩) g2 atCallsEth_nil
      · have hcom : Frame.settlementCommits root.frame root.outcome = false := by
          rw [← succeeded_settle_eth]; exact Bool.eq_false_iff.mpr hsucc
        have hwEq : settledWorld root = f.checkpoint.world := settledWorld_of_not_commits hcom
        refine ⟨?_, noDeletion, ?_⟩
        · rw [hSettledState, hwEq]; exact hAtCk
        · simp only [hEntRoot, executionDid, ite_eq_right hsucc]
          exact atCallsEth_call (fun _ h => absurd h hsucc) atCallsEth_nil atCallsEth_nil

private theorem txSettledState_balance_mono {B0 : Nat} {run : Transaction.Result}
    (hb : TxBound B0 run) (noGas : run.entry.message.context.block.rules.stateGas = none)
    (coded : (run.messageResult.settlement run.entry).state.getCode manager = managerCode)
    (noDeletion : manager ∉ (run.messageResult.settlement run.entry).accountsToDelete) :
    bal (run.messageResult.settlement run.entry).state manager ≤ bal (txSettledState run) manager := by
  let block := run.entry.message.context.block
  let effects := run.messageResult.settlement run.entry
  let deleted := (effects.accountsToDelete.toList.scanl (selfDestructStep block.rules) (tipState run)).getLast?.getD (tipState run)
  have h1 := hb.refund_balance_mono manager
  have h2 := hb.tip_balance_mono manager
  have hcreditCode : (tipState run).getCode manager = managerCode :=
    code_addBalance managerCode_size_ne (code_addBalance managerCode_size_ne coded _ _) _ _
  have notListed : manager ∉ effects.accountsToDelete.toList :=
    fun h => noDeletion (Std.HashSet.mem_toList.mp h)
  have h3 : bal (tipState run) manager ≤ bal deleted manager ∧ deleted.getCode manager = managerCode := by
    unfold deleted
    rw [scanl_getLast]
    refine List.foldlRecOn (motive := fun s => bal (tipState run) manager ≤ bal s manager ∧ s.getCode manager = managerCode)
      effects.accountsToDelete.toList (selfDestructStep block.rules) ⟨le_refl _, hcreditCode⟩ ?_
    intro s hs addr hmem
    have hne : addr ≠ manager := fun eq => notListed (eq ▸ hmem)
    have hcodeNext : (selfDestructStep block.rules s addr).getCode manager = managerCode := by
      have hc := hs.2
      unfold selfDestructStep State.getCode destroyAccount
      rw [noGas]
      change (State.get (s.erase addr) manager).code = managerCode
      rw [erase_get_ne s (Ne.symm hne)]
      exact hc
    have hbalNext : bal (selfDestructStep block.rules s addr) manager = bal s manager :=
      selfDestructStep_balance_of_code noGas (by rw [hcodeNext]; exact managerCode_size_ne)
    exact ⟨by rw [hbalNext]; exact hs.1, hcodeNext⟩
  have h4 : bal deleted manager ≤ bal (txSettledState run) manager := by
    change bal deleted manager ≤
      bal ((effects.touchedAccounts.toList.scanl (sweepStep block.rules) deleted).getLast?.getD deleted) manager
    rw [scanl_getLast]
    refine List.foldlRecOn (motive := fun s => bal deleted manager ≤ bal s manager)
      effects.touchedAccounts.toList (sweepStep block.rules) (le_refl _) ?_
    intro s hs addr _
    rw [sweepStep_balance]
    exact hs
  exact h1.trans (h2.trans (h3.1.trans h4))

private theorem recordedBody_ether {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) (noGas : block.fork.ruleSet.stateGas = none)
    {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {ops : List BodyOperation} {before after : Body.InterimResult} {records : List Body.OperationResult}
    (noRew : ∀ op ∈ ops, NotReward op)
    (hBudget : totalEther before.state + (ops.map opW).sum < 2 ^ 256)
    (executed : Body.runRecorded (initBlockContext block.fork block.parent block.block.header) before ops =
      .ok ⟨records, after⟩)
    (inBody : ∀ r ∈ records, r ∈ block.body.operationResults)
    (hAt : BlockEtherAt (managerHashed hist ++ listed) before.state) :
    let S := managerHashed hist ++ listed
    BlockEtherAt S after.state ∧
      AtCallsEth (fun w => ∃ U' M', EtherState S U' w M')
        ((records.filterMap Body.OperationResult.execution?).map executionDid) := by
  intro S
  let ctx := initBlockContext block.fork block.parent block.block.header
  have ctxNoGas : ctx.rules.stateGas = none := noGas
  induction ops generalizing before records with
  | nil =>
    rw [Body.runRecorded] at executed
    cases executed
    exact ⟨hAt, atCallsEth_nil⟩
  | cons op remaining ih =>
    rw [Body.runRecorded] at executed
    obtain ⟨⟨record, next⟩, accepted, following⟩ := Except.bind_eq_ok executed
    obtain ⟨⟨later, final⟩, followed, result⟩ := Except.bind_eq_ok following
    cases result
    rw [List.map_cons, List.sum_cons] at hBudget
    have hOpB : totalEther before.state + opW op < 2 ^ 256 := by omega
    have hBeforeB : totalEther before.state < 2 ^ 256 := by omega
    have recInBody : record ∈ block.body.operationResults := inBody record List.mem_cons_self
    have recordedRoot (root : TopLevel.Execution) (entered : record.execution? = some root) :
        root ∈ block.body.executions :=
      List.mem_filterMap.mpr ⟨record, recInBody, entered⟩
    let restItems := (later.filterMap Body.OperationResult.execution?).map executionDid
    let opItems := match record.execution? with | some r => [executionDid r] | none => []
    have hItemsEq : ((record :: later).filterMap Body.OperationResult.execution?).map executionDid =
        opItems ++ restItems := by
      cases he : record.execution? with
      | none =>
        simp only [opItems, restItems, List.filterMap_cons, he, List.nil_append]
      | some root =>
        simp only [opItems, restItems, List.filterMap_cons, he, List.map_cons, List.singleton_append]
    rw [hItemsEq]
    have hstep : totalEther next.state ≤ totalEther before.state + opW op ∧
        BlockEtherAt S next.state ∧
        AtCallsEth (fun w => ∃ U' M', EtherState S U' w M') opItems := by
      cases op with
      | transaction tx index =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        obtain ⟨⟨run, bout⟩, acceptedTx, hEq⟩ := Except.bind_eq_ok accepted
        cases hEq
        have hb := transaction_bound ctxNoGas hBeforeB acceptedTx
        have htxBlock := transaction_block acceptedTx
        have htxNoGas : run.entry.message.context.block.rules.stateGas = none := by
          rw [htxBlock]; exact ctxNoGas
        obtain ⟨B1, hB1Fle, _, hB1Sum⟩ := hb.frames
        have hB1Lt : B1 < 2 ^ 256 := by have := hb.lt; omega
        have hex := acceptedTx
        unfold Transaction.run at hex
        obtain ⟨admitted, had, hex⟩ := Except.bind_eq_ok hex
        obtain ⟨prepared, acceptedPrep, hex⟩ := Except.bind_eq_ok hex
        obtain ⟨msg, hmsg, hex⟩ := Except.bind_eq_ok hex
        unfold Transaction.settle at hex
        obtain ⟨_, _, hex⟩ := Except.bind_eq_ok hex
        have entryEq : run.entry = prepared.input := by cases hex; rfl
        have messageRan : TopLevel.run run.entry = .ok run.messageResult := by
          cases hex; exact Except.mapError_eq_ok_iff.mp hmsg
        obtain ⟨inputCode, inputBlock, codeAtInput⟩ := transaction_prepare_code managerCode_size_ne hAt.1 acceptedPrep
        obtain ⟨_, _, _, noDelete⟩ := transaction_prepare_start acceptedPrep
        obtain ⟨hcaller, hpay, _, hbalPrep⟩ := transaction_prepare_etherCuts acceptedPrep
        have hpayer : admitted.sender ≠ manager :=
          sender_ne_of_code managerCode_size_gt_designator_eth hAt.1 (transaction_admitted_sender_code had)
        have preparedWords := transaction_prepare_storageUnchanged (a := manager)
          (by rw [hAt.1]; exact managerCode_size_ne) acceptedPrep
        have htrPrep : run.entry.checkpoint.world.transientStorage = .empty := by
          rw [entryEq]; exact transaction_prepare_transient_empty acceptedPrep
        have hAtIn : BlockEtherAt S run.entry.checkpoint.world.state :=
          blockEtherAt_storage_bal hAt (entryEq.symm ▸ codeAtInput) (entryEq.symm ▸ preparedWords)
            (le_of_eq (by rw [entryEq, hbalPrep manager hpayer]))
        have hcallerIn : run.entry.message.context.caller ≠ manager := by
          rw [entryEq, hcaller]; exact hpayer
        have hpayIn : run.entry.message.transfersValue = false → run.entry.message.context.value = 0 := by
          rw [entryEq, hpay]; intro hf; cases hf
        have rootsTx (root : TopLevel.Execution) (h : run.messageResult.execution? = some root) :
            root ∈ block.body.executions := recordedRoot root h
        obtain ⟨hAtSet, noDel, hatOp⟩ := recordedMessage_ether inHistory separated hB1Lt
          htxNoGas (entryEq.symm ▸ inputCode) (entryEq.symm ▸ codeAtInput) htrPrep
          hcallerIn hpayIn hB1Fle messageRan rootsTx (by rw [entryEq]; exact noDelete manager) hAtIn
        have hcodeFin : run.state.getCode manager = managerCode := by
          rw [← txSettledState_of_run acceptedTx]
          exact txSettledState_keep_code managerCode_size_ne hAtSet.1 noDel
        have hstoFin : StorageUnchanged manager (run.messageResult.settlement run.entry).state run.state := by
          rw [← txSettledState_of_run acceptedTx]
          exact txSettledState_storageUnchanged managerCode_size_ne htxNoGas hAtSet.1 noDel
        have hbalFin : bal (run.messageResult.settlement run.entry).state manager ≤ bal run.state manager := by
          rw [← txSettledState_of_run acceptedTx]
          exact txSettledState_balance_mono hb htxNoGas hAtSet.1 noDel
        exact ⟨(hb.final_le htxNoGas).trans (Nat.le_add_right _ _),
          blockEtherAt_storage_bal hAtSet hcodeFin hstoFin hbalFin, hatOp⟩
      | systemCall address data index =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        obtain ⟨bytes, _, accepted⟩ := Except.bind_eq_ok accepted
        obtain ⟨run, hrun, hEq⟩ := Except.bind_eq_ok accepted
        cases hEq
        have acceptedSys := Except.mapError_eq_ok_iff.mp hrun
        obtain ⟨hckEq, htopOk⟩ := systemRun_bound ctxNoGas hBeforeB acceptedSys
        obtain ⟨stateEq, inputBlock, inputCode, noDelete, messageRan⟩ := systemRun_input acceptedSys
        have htrSys := systemRun_transient_empty acceptedSys
        have hcallerSys : run.input.message.context.caller ≠ manager := by
          unfold SystemCall.run at acceptedSys
          obtain ⟨_, _, h1⟩ := Except.bind_eq_ok acceptedSys
          obtain ⟨_, _, h2⟩ := Except.bind_eq_ok h1
          cases h2
          exact systemAddress_ne_manager
        have hpaySys : run.input.message.transfersValue = false → run.input.message.context.value = 0 := by
          unfold SystemCall.run at acceptedSys
          obtain ⟨_, _, h1⟩ := Except.bind_eq_ok acceptedSys
          obtain ⟨_, _, h2⟩ := Except.bind_eq_ok h1
          cases h2
          intro _; rfl
        have hAtIn : BlockEtherAt S run.input.checkpoint.world.state := by
          rw [stateEq]; exact hAt
        have rootsSys (root : TopLevel.Execution) (h : run.messageResult.execution? = some root) :
            root ∈ block.body.executions := recordedRoot root h
        obtain ⟨hAtSet, _, hatOp⟩ := recordedMessage_ether inHistory separated hBeforeB
          (by rw [inputBlock, ctxNoGas]) inputCode (by rw [stateEq, hAt.1]) htrSys
          hcallerSys hpaySys (le_of_eq hckEq) messageRan rootsSys (noDelete manager) hAtIn
        have hTotFin : totalEther run.settlement.state ≤ totalEther before.state :=
          settlement_le (le_of_eq hckEq) htopOk
        exact ⟨hTotFin.trans (Nat.le_add_right _ _), hAtSet, hatOp⟩
      | requestCall ty address index =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        obtain ⟨run, hrun, hEq⟩ := Except.bind_eq_ok accepted
        cases hEq
        have acceptedSys := requestCall_native hrun
        obtain ⟨hckEq, htopOk⟩ := systemRun_bound ctxNoGas hBeforeB acceptedSys
        obtain ⟨stateEq, inputBlock, inputCode, noDelete, messageRan⟩ := systemRun_input acceptedSys
        have htrSys := systemRun_transient_empty acceptedSys
        have hcallerSys : run.input.message.context.caller ≠ manager := by
          unfold SystemCall.run at acceptedSys
          obtain ⟨_, _, h1⟩ := Except.bind_eq_ok acceptedSys
          obtain ⟨_, _, h2⟩ := Except.bind_eq_ok h1
          cases h2
          exact systemAddress_ne_manager
        have hpaySys : run.input.message.transfersValue = false → run.input.message.context.value = 0 := by
          unfold SystemCall.run at acceptedSys
          obtain ⟨_, _, h1⟩ := Except.bind_eq_ok acceptedSys
          obtain ⟨_, _, h2⟩ := Except.bind_eq_ok h1
          cases h2
          intro _; rfl
        have hAtIn : BlockEtherAt S run.input.checkpoint.world.state := by
          rw [stateEq]; exact hAt
        have rootsSys (root : TopLevel.Execution) (h : run.messageResult.execution? = some root) :
            root ∈ block.body.executions := recordedRoot root h
        obtain ⟨hAtSet, _, hatOp⟩ := recordedMessage_ether inHistory separated hBeforeB
          (by rw [inputBlock, ctxNoGas]) inputCode (by rw [stateEq, hAt.1]) htrSys
          hcallerSys hpaySys (le_of_eq hckEq) messageRan rootsSys (noDelete manager) hAtIn
        have hTotFin : totalEther run.settlement.state ≤ totalEther before.state :=
          settlement_le (le_of_eq hckEq) htopOk
        exact ⟨hTotFin.trans (Nat.le_add_right _ _), hAtSet, hatOp⟩
      | withdrawals ws index =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        cases accepted
        have hW : totalEther before.state + withdrawalTotal ws < 2 ^ 256 := hOpB
        have hwExact := withdrawals_exact ws before.state hW
        have hfold : ∀ (l : List Withdrawal) (s : State),
            totalEther s + withdrawalTotal l < 2 ^ 256 →
            BlockEtherAt S s → BlockEtherAt S (processWithdrawalsState s l) := by
          intro l
          induction l with
          | nil => intro s _ hs; exact hs
          | cons wd restW ihW =>
            intro s hls hs
            have hwd : withdrawalTotal (wd :: restW) = wd.amount.toNat * 10 ^ 9 + withdrawalTotal restW := by
              unfold withdrawalTotal; rw [List.map_cons, List.sum_cons]
            rw [hwd] at hls
            have hprot : s.Protected manager :=
              Or.inr (by change (s.getCode manager).size ≠ 0; rw [hs.1]; exact managerCode_size_ne)
            have hStepLt : totalEther s + wd.amount.toNat * 10 ^ 9 < 2 ^ 256 :=
              Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; exact hls)
            have hNext : BlockEtherAt S (withdrawalStep s wd) :=
              blockEtherAt_storage_bal hs (code_addBalance managerCode_size_ne hs.1 wd.address _)
                (addBalance_storageUnchanged manager hprot wd.address _)
                (withdrawalStep_balance_mono s wd manager hStepLt)
            have htotNext : totalEther (withdrawalStep s wd) = totalEther s + wd.amount.toNat * 10 ^ 9 := by
              have hv := withdrawal_amount_toNat wd (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hStepLt)
              have hst := (totalEther_addBalance_of_lt (w := s) (a := wd.address)
                (v := wd.amount * (10 ^ 9 : Nat).toU256) (by rw [hv]; exact hStepLt)).1
              rw [hv] at hst
              exact hst
            exact ihW (withdrawalStep s wd) (by rw [htotNext, Nat.add_assoc]; exact hls) hNext
        exact ⟨le_of_eq hwExact.1, hfold ws before.state hW hAt, atCallsEth_nil⟩
      | rewards cb reward credits =>
        exact (noRew _ List.mem_cons_self).elim
      | depositRequests =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        obtain ⟨_, _, hEq⟩ := Except.bind_eq_ok accepted
        cases hEq
        exact ⟨Nat.le_add_right _ _, hAt, atCallsEth_nil⟩
      | buildAccessList =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        cases accepted
        exact ⟨Nat.le_add_right _ _, hAt, atCallsEth_nil⟩
      | checkAccessListLimit =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        obtain ⟨_, _, hEq⟩ := Except.bind_eq_ok accepted
        cases hEq
        exact ⟨Nat.le_add_right _ _, hAt, atCallsEth_nil⟩
    obtain ⟨hTotNext, hAtNext, hatOp⟩ := hstep
    obtain ⟨hAtFin, hatRest⟩ := ih (fun o ho => noRew o (List.mem_cons_of_mem _ ho))
      (by omega) followed (fun r hr => inBody r (List.mem_cons_of_mem _ hr)) hAtNext
    exact ⟨hAtFin, atCallsEth_append hatOp hatRest⟩

private theorem recordedBlock_ether {hist : History} (forks : UnderManagerForks hist)
    {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs)
    (hFits : totalEther block.parent.state + withdrawalTotal block.block.withdrawals < 2 ^ 256)
    (initial : BlockEtherAt (managerHashed hist ++ listed) block.parent.state) :
    let S := managerHashed hist ++ listed
    BlockEtherAt S block.post.state ∧
      AtCallsEth (fun w => ∃ U' M', EtherState S U' w M') (blockDid block) := by
  intro S
  obtain ⟨noGas, noPow⟩ := managerForks_rules (forks block inHistory)
  have accepted := block.run_eq
  unfold Block.runBodyRecorded at accepted
  obtain ⟨decoded, _, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨⟨records, final⟩, executed, accepted⟩ := Except.bind_eq_ok accepted
  have bodyEq := (Except.ok.inj accepted).symm
  have postEq := block.post_state
  rw [bodyEq] at postEq
  change final.state = block.post.state at postEq
  obtain ⟨noRew, hsum⟩ := operations_facts (block := initBlockContext block.fork block.parent block.block.header)
    noPow decoded block.block.ommers block.block.withdrawals
  have hdidEq : blockDid block = (records.filterMap Body.OperationResult.execution?).map executionDid := by
    rw [blockDid, Block.BodyRecord.executions, bodyEq]
  rw [hdidEq]
  obtain ⟨hAtFin, hat⟩ := recordedBody_ether inHistory noGas separated noRew
    (lt_of_le_of_lt (Nat.add_le_add_left hsum _) hFits) executed
    (fun r hr => by rw [bodyEq]; exact hr) initial
  rw [postEq] at hAtFin
  exact ⟨hAtFin, hat⟩

/-! ## 4. The ether headline theorem -/

/-- Native call-view proof of `Blanc.V4.Headline.v4_solvent_ether_headline`. -/
theorem v4_solvent_ether_headline_native : Blanc.V4.Headline.v4_solvent_ether_headline := by
  intro hist forks k n w fresh hkn hobs hlock hfits holders positions hsep
  let L := listedPre 0 holders positions
  let S := managerHashed hist ++ L.toList
  have hLset : L.toList.toFinset = L := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_toList]
  have hsepL : NoSlotCollision hist L.toList.toFinset := by
    rwa [hLset]
  have hApart : PreApart S := preApart_of_noSlotCollision hsep
  have hLS : ∀ x ∈ L, x ∈ S := fun x hx => List.mem_append_right _ (Finset.mem_toList.mpr hx)
  obtain ⟨kIn, freshK⟩ := fresh
  have hBase : BlockEtherAt S hist.runs[k].post.state := by
    refine ⟨freshK.1, emptyGhost, relOn_freshManager freshK hApart, ?_⟩
    rw [book_freshManager_zero freshK hApart 0]
    exact Nat.cast_nonneg _
  have hChain : ∀ m (hm : m < hist.runs.length), k ≤ m →
      BlockEtherAt S hist.runs[m].post.state ∧
        (k < m → AtCallsEth (fun w' => ∃ U' M', EtherState S U' w' M') (blockDid hist.runs[m])) := by
    intro m hm hkm
    induction m, hkm using Nat.le_induction with
    | base => exact ⟨hBase, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
    | succ j hkj ih =>
      have hjIn : j < hist.runs.length := by omega
      obtain ⟨hPrev, -⟩ := ih hjIn
      have hBdy := consecutive_block_boundary hist.isHistory j hm
      have hParent : BlockEtherAt S hist.runs[j + 1].parent.state := by
        rw [← hBdy]
        exact hPrev
      have hFitsJ := hfits (j + 1) hm (by omega)
      obtain ⟨hPost, hat⟩ := recordedBlock_ether forks hsepL (List.getElem_mem hm) hFitsJ hParent
      exact ⟨hPost, fun _ => hat⟩
  cases hobs with
  | blockEnd inHist =>
    obtain ⟨⟨_, G, hrel, hle⟩, -⟩ := hChain n inHist (Nat.le_of_lt hkn)
    have hob := obligations_le_book_on hLS hrel (fun x _ => tload_stateWorld_zero _ _)
    have hq : (Blanc.V4.obligations (stateWorld hist.runs[n].post.state) 0 holders positions : ℚ) ≤
        (etherBalance (stateWorld hist.runs[n].post.state) : ℚ) := le_trans hob hle
    exact_mod_cast hq
  | callStart inHist call inside after inBlock ranCode succ =>
    obtain ⟨-, hat⟩ := hChain n inHist (Nat.le_of_lt hkn)
    obtain ⟨U, M, hlf, hlu, G, hrel, hle⟩ := hat hkn call inside after inBlock ranCode succ
    have hob := obligations_le_book_on hLS hrel (hlf.lockedZero hlock)
    rw [hlu hlock, Int.cast_zero, add_zero] at hle
    have hM0 : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg _
    have hq : (Blanc.V4.obligations call.start 0 holders positions : ℚ) ≤
        (etherBalance call.start : ℚ) := by linarith
    exact_mod_cast hq

end Blanc.V4.Headline
