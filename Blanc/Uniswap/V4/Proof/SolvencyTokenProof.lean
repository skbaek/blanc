import Blanc.Uniswap.V4.Proof.SolvencyCallCore
import Blanc.Uniswap.V4.Proof.SolvencyShared
import Blanc.Chain.StaticSubtree
import Blanc.Chain.TopLevelFacts

/-!
# Native call-view proof of `Blanc.V4.Headline.v4_solvent_given_honesty`

Proves `Blanc.V4.Headline.v4_solvent_given_honesty_native : Blanc.V4.Headline.v4_solvent_given_honesty`
directly on Jaune's `Frame.Run` and `Blanc.Chain.CallView` (no points list, no `Scan`, no
`StackLocks`), using fixed-seed `S := managerHashed hist ++ (listedPre c.addr holders positions).toList`,
`Frame.Run.Node.strongRec`, and segment-by-segment spine walking on manager frames.

The induction carries `TokenState` to the start of every call that ran code, inside calls that
succeeded, whether or not it succeeded itself, with the
amount the after-hook calls enclosing it leave unposted and, at a `transfer` the manager sends,
with that transfer's amount still allowed (`TokenAlong`). The headline reads it where the manager
is locked; `v4_token_along_calls` gives it for any listed preimages, so that it can be read inside
a session as well.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

open Classical

/-! ## 1. Unfolding `within` and crossing quiet segments -/

/-- A fall within the allowance leaves the balance, with what is left, no lower than before. -/
theorem fallTo_some {bal : World → Nat} {left l' : Nat} {w w' : World}
    (h : fallTo bal left w w' = some l') : bal w + l' ≤ bal w' + left ∧ l' ≤ left := by
  unfold fallTo at h
  split at h
  · cases h; omega
  · cases h

private theorem fallTo_self (bal : World → Nat) (left : Nat) (w : World) :
    fallTo bal left w w = some left := by
  unfold fallTo
  rw [Nat.sub_self, ite_eq_left (Nat.zero_le _), Nat.sub_zero]

/-- Following nothing leaves the allowance and the world as they were. -/
theorem within_nil {m tok : Address} {bal : World → Nat} {left l' : Nat} {w w' : World}
    (h : within m tok bal left w [] = some (l', w')) : l' = left ∧ w' = w := by
  rw [within] at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem within_le {m tok : Address} {bal : World → Nat} :
    ∀ {items : List Item} {left l' : Nat} {w w' : World},
      within m tok bal left w items = some (l', w') → l' ≤ left
  | [], _, _, _, _, h => (within_nil h).1.le
  | .step b :: rest, left, l', w, w', h => by
    rw [within] at h
    cases hf : fallTo bal left w b.state.world with
    | none => rw [hf] at h; cases h
    | some l₁ =>
      rw [hf] at h
      exact (within_le h).trans (fallTo_some hf).2
  | .call c inside after :: rest, left, l', w, w', h => by
    rw [within] at h
    cases hf : fallTo bal left w c.start with
    | none => rw [hf] at h; cases h
    | some l₁ =>
      rw [hf] at h
      dsimp only [bind, Option.bind] at h
      cases ht : transferBy? m tok c with
      | some a =>
        rw [ht] at h
        dsimp only at h
        cases hi : within m tok bal a c.start inside with
        | none => rw [hi] at h; cases h
        | some p =>
          rw [hi] at h
          dsimp only [bind, Option.bind] at h
          cases hx : fallTo bal p.1 p.2 after with
          | none => rw [hx] at h; cases h
          | some x =>
            rw [hx] at h
            dsimp only [bind, Option.bind] at h
            exact (within_le h).trans (fallTo_some hf).2
      | none =>
        rw [ht] at h
        dsimp only at h
        cases hi : within m tok bal l₁ c.start inside with
        | none => rw [hi] at h; cases h
        | some p =>
          rw [hi] at h
          dsimp only [bind, Option.bind] at h
          cases hx : fallTo bal p.1 p.2 after with
          | none => rw [hx] at h; cases h
          | some l₃ =>
            rw [hx] at h
            dsimp only [bind, Option.bind] at h
            exact (within_le h).trans ((fallTo_some hx).2.trans ((within_le hi).trans (fallTo_some hf).2))

/-- Following a step: the fall to the step's world, then the rest. -/
theorem within_step {m tok : Address} {bal : World → Nat} {left l' : Nat} {w w' : World}
    {b : Frame.Running} {rest : List Item}
    (h : within m tok bal left w (.step b :: rest) = some (l', w')) :
    ∃ l₁, fallTo bal left w b.state.world = some l₁ ∧
      within m tok bal l₁ b.state.world rest = some (l', w') := by
  rw [within] at h
  cases hf : fallTo bal left w b.state.world with
  | none => rw [hf] at h; cases h
  | some l₁ => rw [hf] at h; exact ⟨l₁, rfl, h⟩

/-- Following a call: the fall to its start, then inside it with the transfer's own amount or with
what is left, then the fall to the world after it, then the rest. -/
theorem within_call {m tok : Address} {bal : World → Nat} {left l' : Nat} {w w' : World}
    {c : Call} {inside : List Item} {after : World} {rest : List Item}
    (h : within m tok bal left w (.call c inside after :: rest) = some (l', w')) :
    ∃ l₁, fallTo bal left w c.start = some l₁ ∧
      ((∃ a inner last x, transferBy? m tok c = some a ∧
          within m tok bal a c.start inside = some (inner, last) ∧
          fallTo bal inner last after = some x ∧ within m tok bal l₁ after rest = some (l', w')) ∨
        (transferBy? m tok c = none ∧ ∃ l₂ last l₃,
          within m tok bal l₁ c.start inside = some (l₂, last) ∧
          fallTo bal l₂ last after = some l₃ ∧ within m tok bal l₃ after rest = some (l', w'))) := by
  rw [within] at h
  cases hf : fallTo bal left w c.start with
  | none => rw [hf] at h; cases h
  | some l₁ =>
    rw [hf] at h
    dsimp only [bind, Option.bind] at h
    refine ⟨l₁, rfl, ?_⟩
    cases ht : transferBy? m tok c with
    | some a =>
      rw [ht] at h
      dsimp only at h
      cases hi : within m tok bal a c.start inside with
      | none =>
        rw [hi] at h
        cases h
      | some p =>
        obtain ⟨inner, last⟩ := p
        rw [hi] at h
        dsimp only [bind, Option.bind] at h
        cases hx : fallTo bal inner last after with
        | none =>
          rw [hx] at h
          cases h
        | some x =>
          rw [hx] at h
          dsimp only [bind, Option.bind] at h
          exact Or.inl ⟨a, inner, last, x, rfl, hi, hx, h⟩
    | none =>
      rw [ht] at h
      dsimp only at h
      cases hi : within m tok bal l₁ c.start inside with
      | none =>
        rw [hi] at h
        cases h
      | some p =>
        obtain ⟨l₂, last⟩ := p
        rw [hi] at h
        dsimp only [bind, Option.bind] at h
        cases hx : fallTo bal l₂ last after with
        | none =>
          rw [hx] at h
          cases h
        | some l₃ =>
          rw [hx] at h
          dsimp only [bind, Option.bind] at h
          exact Or.inr ⟨rfl, l₂, last, l₃, rfl, hx, h⟩

/-- A call not made by the holder's code, or whose callee ran no code, is no transfer of the
holder's. -/
theorem transferBy?_none_of {m tok : Address} {c : Call}
    (h : (∀ ctx, c.caller = some ctx → RunsAs m ctx = false) ∨ c.ranCode = false) :
    transferBy? m tok c = none := by
  rcases c with ⟨caller, message, ranCode, start, result⟩
  unfold transferBy?
  dsimp only at h ⊢
  cases caller with
  | none => rfl
  | some ctx =>
    cases message.kind with
    | create => rfl
    | call =>
      dsimp only
      rw [ite_eq_right]
      rintro ⟨h1, h2, -⟩
      rcases h with h | h
      · rw [h ctx rfl] at h1; cases h1
      · rw [h] at h2; cases h2

private theorem transferBy?_eq_transferAmount? {tok : Address} {ctx : CallContext}
    {f : Frame} {w : World} {res : Except Fault Frame.Result} {atEntry committed : Bool} :
    transferBy? manager tok ⟨some ctx, f.message, true, w, res⟩ =
      transferAmount? manager tok ctx ⟨f, res, atEntry, committed⟩ := by
  unfold transferBy? transferAmount?
  cases hk : f.message.kind with
  | create =>
    simp only [hk]
  | call =>
    simp only [hk, true_and]

private theorem did_head_step_within {m tok : Address} {bal : World → Nat} {left left' : Nat}
    {w₀ w' : World} {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (fin : Frame.rawFinished out = true)
    (hw : within m tok bal left w₀ (did t) = some (left', w')) :
    ∃ L, fallTo bal left w₀ r.state.world = some L ∧
      within m tok bal L r.state.world (did t) = some (left', w') := by
  cases t with
  | halt hs =>
    rw [did] at hw ⊢
    obtain ⟨L, h1, h2⟩ := within_step hw
    refine ⟨L, h1, ?_⟩
    rw [within, fallTo_self]
    exact h2
  | next hs rest =>
    rw [did] at hw ⊢
    obtain ⟨L, h1, h2⟩ := within_step hw
    refine ⟨L, h1, ?_⟩
    rw [within, fallTo_self]
    exact h2
  | callDone hs hen hres rest =>
    rw [did] at hw ⊢
    obtain ⟨L, h1, h2⟩ := within_step hw
    refine ⟨L, h1, ?_⟩
    rw [within, fallTo_self]
    exact h2
  | callRan hs hen child hres rest =>
    rw [did] at hw ⊢
    obtain ⟨L, h1, h2⟩ := within_step hw
    refine ⟨L, h1, ?_⟩
    rw [within, fallTo_self]
    exact h2
  | callDoneEnd hs hen hres =>
    rw [resumeCaller_error_raw hres] at fin
    cases fin
  | callRanEnd hs hen child hres =>
    rw [resumeCaller_error_raw hres] at fin
    cases fin

private theorem within_of_segEndN {tok : Address} {bal : World → Nat} :
    ∀ (len : Nat) {n m : Frame.Run.Node} {left left' : Nat} {w' : World},
      (Frame.Run.spine n.run).length = len →
      SegEndN n m → Frame.rawFinished n.exit = true →
      within manager tok bal left (nodeWorldN n) (did n.run) = some (left', w') →
      ∃ L, bal (nodeWorldN n) + L ≤ bal (nodeWorldN m) + left ∧ L ≤ left ∧
        within manager tok bal L (nodeWorldN m) (did m.run) = some (left', w') ∧
        (∀ (P : Int → Call → Prop) (pend : Call → Int) (U : Int),
          AlongCalls P pend U (did m.run) → AlongCalls P pend U (did n.run)) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro n m left left' w' hlen hse hfin hw
    by_cases hnm : n = m
    · subst hnm
      exact ⟨left, Nat.le_refl _, Nat.le_refl _, hw, fun _ _ _ h => h⟩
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
      | next hs rest =>
        let n₀ : Frame.Run.Node := ⟨r, out, .next hs rest⟩
        let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
        have hnext : n₀.parentNext = some n₁ := rfl
        have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
          rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
          exact Nat.lt_succ_self _
        change within manager tok bal left r.state.world (did (Frame.Run.next hs rest)) = some (left', w') at hw
        rw [did] at hw
        obtain ⟨L₀, h0, hrest⟩ := within_step hw
        rw [fallTo_self, Option.some.injEq] at h0
        subst L₀
        obtain ⟨L₁, h1, hrest₁⟩ := did_head_step_within rest hfin hrest
        obtain ⟨hb1, hl1⟩ := fallTo_some h1
        have hb1' : bal (nodeWorldN ⟨r, out, .next hs rest⟩) + L₁ ≤ bal (nodeWorldN n₁) + left := hb1
        by_cases h1m : n₁ = m
        · subst h1m
          exact ⟨L₁, hb1', hl1, hrest₁, fun P pend U hP => by rw [did]; exact alongCalls_step hP⟩
        · have hse₁ := segEndN_step_ne hse hnm hnext h1m
          obtain ⟨L, hb2, hl2, hwm, hlift⟩ := ih _ hlen₁ rfl hse₁ hfin hrest₁
          exact ⟨L, by omega, by omega, hwm, fun P pend U hP => by
            rw [did]; exact alongCalls_step (hlift P pend U hP)⟩
      | @callDone _ child pending pc result state _ hs hen hres rest =>
        let n₀ : Frame.Run.Node := ⟨r, out, .callDone hs hen hres rest⟩
        let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
        have hnext : n₀.parentNext = some n₁ := rfl
        have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
          rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
          exact Nat.lt_succ_self _
        change within manager tok bal left r.state.world (did (Frame.Run.callDone hs hen hres rest)) = some (left', w') at hw
        rw [did] at hw
        obtain ⟨L₀, h0, hcall⟩ := within_step hw
        rw [fallTo_self, Option.some.injEq] at h0
        subst L₀
        obtain ⟨L₁, h1, h2⟩ := within_call hcall
        have hnt : transferBy? manager tok
            ⟨some r.context, child.message, false, child.enteredWorld, result⟩ = none :=
          transferBy?_none_of (Or.inr rfl)
        rcases h2 with ⟨a, _, _, _, ha, -⟩ | ⟨-, L₂, last, L₃, hnil, h3, hrest⟩
        · rw [hnt] at ha; cases ha
        obtain ⟨rfl, rfl⟩ := within_nil hnil
        obtain ⟨hb1, hl1⟩ := fallTo_some h1
        obtain ⟨hb3, hl3⟩ := fallTo_some h3
        have hb1' : bal (nodeWorldN ⟨r, out, .callDone hs hen hres rest⟩) + L₂ ≤
            bal child.enteredWorld + left := hb1
        have hb3' : bal child.enteredWorld + L₃ ≤ bal (nodeWorldN n₁) + L₂ := hb3
        obtain ⟨L₄, h4, hrest₄⟩ := did_head_step_within rest hfin hrest
        rw [fallTo_self, Option.some.injEq] at h4
        subst L₄
        have liftCall : ∀ (P : Int → Call → Prop) (pend : Call → Int) (U : Int),
            AlongCalls P pend U (did rest) → AlongCalls P pend U (did n₀.run) := fun P pend U hP => by
          rw [did]
          exact alongCalls_step (alongCalls_call rfl (fun h => by cases h) alongCalls_nil hP)
        by_cases h1m : n₁ = m
        · subst h1m
          exact ⟨L₃, by omega, by omega, hrest₄, liftCall⟩
        · have hse₁ := segEndN_step_ne hse hnm hnext h1m
          obtain ⟨L, hb2, hl2, hwm, hlift⟩ := ih _ hlen₁ rfl hse₁ hfin hrest₄
          exact ⟨L, by omega, by omega, hwm, fun P pend U hP => liftCall P pend U (hlift P pend U hP)⟩

/-! ## 2. Static balance queries return the resumed world's balance -/

/-- **What the token induction asks of one thing code did**, wherever it was recorded: if the
manager hashed there, the input is among the seeds `S₀`; and if it is a `balanceOf` the manager
asks about itself, it is answered with the manager's balance in the world the call starts in. -/
def TokenRecorded (S₀ : List Bytes) (c : Token) (item : Item) : Prop :=
  (∀ pre, managerHash? item = some pre → pre ∈ S₀) ∧
    ∀ call inside after, item = .call call inside after → IsBalanceQueryBy manager c.addr call →
      ∀ x, decodedWord? call.result = some x → x = c.balance call.start manager

/-- What a block of a history did is recorded, for seeds that hold what the manager hashed in the
history, when the token is honest in the block. -/
theorem tokenRecorded_of_block {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {c : Token} (honest : HonestInBlock manager c block)
    {S₀ : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀) {item : Item}
    (seen : item ∈ everywhere (blockDid block)) : TokenRecorded S₀ c item := by
  refine ⟨fun pre hashed => seeds pre ?_, fun call inside after eq => ?_⟩
  · unfold managerHashed
    exact List.mem_flatMap_of_mem inHistory (List.mem_filterMap.mpr ⟨item, seen, hashed⟩)
  · subst eq
    exact honest.2 call inside after seen

private theorem decodedWord?_some_success {res : Except Fault Frame.Result} {x : Nat}
    (h : decodedWord? res = some x) :
    ∃ out gas sg world sub trail, res = .ok (.success out gas sg world sub trail) := by
  cases res with
  | error => cases h
  | ok r =>
    cases r with
    | revert | halt => cases h
    | success out gas sg world sub trail =>
      exact ⟨out, gas, sg, world, sub, trail, rfl⟩

private theorem settle_call_world {f : Frame} {ex : Frame.Exit} {out : Bytes} {gas : Nat}
    {sg : StateGasMeter} {world : World} {sub : Substate} {trail : Trail}
    (hk : f.message.kind = .call)
    (hs : settle f ex = .ok (.success out gas sg world sub trail)) :
    world = ex.state.world := by
  cases ex with
  | halted | reverted => cases hs
  | finished bytes s =>
    simp only [settle, hk] at hs
    cases hs
    rfl

/-- A static `balanceOf(manager)` call decoded at a segment start returns the token's balance
of the manager in the segment start's world. -/
private theorem staticQuery_reply_eq {S₀ : List Bytes} {c : Token}
    {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (facts : FrameEntryFacts F) (runsAs : RunsAs manager F.start.context = true)
    (retained : ∀ item ∈ everywhere (did F.run), TokenRecorded S₀ c item)
    (start : SegStartDone F prev n)
    {s : Spawn} {x : Nat}
    (hsp : startSpawnN prev = some s)
    (hq : IsStaticBalanceQuery F.start.context c.addr s)
    (hx : decodedWord? s.result = some x) :
    x = c.balance (nodeWorldN n) manager := by
  rcases start with ⟨rfl, rfl⟩ | ⟨w, rfl, wMem, ran, resumes⟩ | ⟨rfl, nMem, done⟩
  · cases hsp
  · have wCtx : w.start.context = F.start.context := spine_context F.run w wMem
    have wCode := facts.spineHasCode_core wMem
    rcases w with ⟨r, out, run⟩
    cases run with
    | halt | next | callDone | callDoneEnd | callRanEnd => cases ran
    | @callRan _ child pending pc cr raw state _ stepped entered childRun returned rest =>
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at resumes
      subst n
      unfold startSpawnN nodeSpawn spawnOf bare at hsp
      simp only [Frame.Run.Node.head, Option.bind_some, Option.some.injEq] at hsp
      subst s
      let call : Call := ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩
      have inDidW : Item.call call (if succeeded (raw >>= settle child) then did childRun else [])
          state.world ∈ everywhere (did (Frame.Run.callRan stepped entered childRun returned rest)) := by
        rw [did, everywhere]
        exact List.mem_cons_of_mem _ (by rw [everywhere]; exact List.mem_cons_self)
      have inBlock := retained _ (everywhere_of_spine F.run wMem _ inDidW)
      have hqBy : IsBalanceQueryBy manager c.addr call :=
        ⟨r.context, rfl, by rw [wCtx]; exact hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.1, hq.1.2.2.2.2⟩
      have hreply : x = c.balance cr.state.world manager :=
        inBlock.2 call _ state.world rfl hqBy x hx
      dsimp only at hx
      obtain ⟨bytes, gas, sg, world, sub, trail, hsucc⟩ := decodedWord?_some_success hx
      obtain ⟨ex, rawExit, settledOk⟩ := Except.bind_eq_ok hsucc
      obtain ⟨res, hres, hwRes⟩ := resumeCaller_ok_world returned
      have hwEq : state.world = world := by
        rw [hsucc] at hres
        cases hres
        exact hwRes
      have hrRec : r.context.recipient = manager := by
        have h : RunsAs manager r.context = true := by rw [wCtx]; exact runsAs
        exact beq_iff_eq.mp h
      have hStaticOK : StaticOK r := fun hst =>
        ⟨hst, Or.inr (by rw [hrRec]; exact protected_of_code wCode)⟩
      have hsk := static_run_storage cr raw childRun
        (static_child_start stepped hStaticOK hq.2 entered) ex rawExit
      have hsw := settle_call_world hq.1.2.1 settledOk
      have hbalEq : c.balance cr.state.world manager = c.balance state.world manager := by
        have hfun := c.balance_local cr.state.world state.world (fun a _ k => by
          rw [hwEq, hsw, hsk.2 a])
        exact congrFun hfun manager
      rw [hreply, hbalEq]
      rfl
  · have nCtx : n.start.context = F.start.context := spine_context F.run n nMem
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt | next | callRan | callDoneEnd | callRanEnd => cases done
    | @callDone _ child pending pc result state _ stepped entered returned rest =>
      unfold startSpawnN nodeSpawn spawnOf bare at hsp
      simp only [Frame.Run.Node.head, Option.bind_some, Option.some.injEq] at hsp
      subst s
      let call : Call := ⟨some r.context, child.message, false, child.enteredWorld, result⟩
      have inDidN : Item.call call [] state.world ∈
          everywhere (did (Frame.Run.callDone stepped entered returned rest)) := by
        rw [did, everywhere]
        exact List.mem_cons_of_mem _ (by rw [everywhere]; exact List.mem_cons_self)
      have inBlock := retained _ (everywhere_of_spine F.run nMem _ inDidN)
      have hqBy : IsBalanceQueryBy manager c.addr call :=
        ⟨r.context, rfl, by rw [nCtx]; exact hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.1, hq.1.2.2.2.2⟩
      have hreply : x = c.balance child.enteredWorld manager :=
        inBlock.2 call [] state.world rfl hqBy x hx
      have hent : child.enteredWorld = child.checkpoint.world := by
        unfold Frame.enteredWorld
        rw [hq.1.2.1]
      have hacc := (spawn_checkpoint_accounts stepped).2
      have hbalEq : c.balance child.enteredWorld manager = c.balance r.state.world manager := by
        have hfun := c.balance_local child.enteredWorld r.state.world (fun a _ k => by
          rw [hent, (hacc a).1])
        exact congrFun hfun manager
      rw [hreply, hbalEq]
      rfl

/-! ## 3. Token solvency state invariant and frame induction -/

/-- Native call-view token solvency invariant over fixed seeds `S`, with outer after-hook pending
amount `U` and remaining transfer allowance `K`. -/
def TokenState (S : List Bytes) (c : Token) (U : Int) (w : World) (K : Nat) : Prop :=
  LockFactsOn S w ∧ (Locked w → U = 0) ∧
    ∃ G, RelOn S w G ∧
      book S w G c.addr + (U : ℚ) + (K : ℚ) ≤ (c.balance w manager : ℚ) ∧
      (syncedCurrency w = c.addr →
        book S w G c.addr + (U : ℚ) + (K : ℚ) ≤ (syncedReserve w : ℚ))

theorem TokenState.of_words {S : List Bytes} {c : Token} {U : Int} {w w' : World} {K K' : Nat}
    (h : TokenState S c U w K) (hw : WordsEq w w')
    (hbal : c.balance w manager + K' ≤ c.balance w' manager + K) (hle : K' ≤ K) :
    TokenState S c U w' K' := by
  obtain ⟨hlf, hlu, G, hrel, h1, h2⟩ := h
  refine ⟨hlf.of_words hw, fun hl => hlu ((locked_words hw).mp hl), G, relOn_words hw hrel, ?_, ?_⟩
  · rw [book_words hw]
    have hbal' : (c.balance w manager : ℚ) + (K' : ℚ) ≤ (c.balance w' manager : ℚ) + (K : ℚ) := by
      exact_mod_cast hbal
    linarith
  · intro hs
    rw [syncedCurrency_words hw] at hs
    rw [book_words hw, syncedReserve_words hw]
    have hle' : (K' : ℚ) ≤ (K : ℚ) := by exact_mod_cast hle
    have := h2 hs
    linarith

/-- **The token invariant at every call that ran code, inside a session too.**
Reading what code did with the amount `U` that the after-hook calls enclosing it leave unposted in
the token (`AlongCalls` with `callPending c.addr`): each such call starts in a world that satisfies
`TokenState`, for the amount at that call and an allowance that still holds the call's own amount
when it is a `transfer` the manager sends. -/
abbrev TokenAlong (S : List Bytes) (c : Token) : Int → List Item → Prop :=
  AlongCalls (fun U made => ∃ K, TokenState S c U made.start K ∧
    (transferBy? manager c.addr made).getD 0 ≤ K) (callPending c.addr)

private theorem nonManager_spine_token {S₀ : List Bytes}
    {c : Token} {listed : List Bytes} {F : Frame.Run.Node}
    (facts : FrameEntryFacts F) (other : F.start.context.recipient ≠ manager)
    (retained : ∀ item ∈ everywhere (did F.run), TokenRecorded S₀ c item)
    (descend : ∀ ch : Frame.Run.Node, Frame.Run.Node.lt ch F → FrameEntryFacts ch →
      Frame.rawFinished ch.exit = true →
      (∀ item ∈ everywhere (did ch.run), TokenRecorded S₀ c item) →
      ∀ (U : Int) (left C left' : Nat) (w' : World),
        within manager c.addr (fun w => c.balance w manager) left ch.start.state.world (did ch.run) =
          some (left', w') →
        TokenState (S₀ ++ listed) c U ch.start.state.world (left + C) →
        TokenState (S₀ ++ listed) c U w' (left' + C) ∧
          (∀ bytes st, ch.exit = .ok (.finished bytes st) →
            WordsEq w' st.world ∧ KeepsPoolPrices (S₀ ++ listed) ch.start.state.world st.world) ∧
          TokenAlong (S₀ ++ listed) c U (did ch.run)) :
    let S := S₀ ++ listed
    let bal := fun w => c.balance w manager
    ∀ (len : Nat) (n : Frame.Run.Node),
      (Frame.Run.spine n.run).length = len →
      n ∈ Frame.Run.spine F.run → Frame.rawFinished n.exit = true →
      ∀ (U : Int) (left C left' : Nat) (w' : World),
        within manager c.addr bal left (nodeWorldN n) (did n.run) = some (left', w') →
        TokenState S c U (nodeWorldN n) (left + C) →
        TokenState S c U w' (left' + C) ∧
          (∀ bytes st, n.exit = .ok (.finished bytes st) →
            WordsEq w' st.world ∧ KeepsPoolPrices S (nodeWorldN n) st.world) ∧
          TokenAlong S c U (did n.run) := by
  intro S bal len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro n hlen nMem nFin U left C left' w' hw htok
    have nCode := facts.spineHasCode_core nMem
    have nOther : n.start.context.recipient ≠ manager := by
      rw [spine_context F.run n nMem]
      exact other
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt hs =>
      let n₀ : Frame.Run.Node := ⟨r, out, .halt hs⟩
      change within manager c.addr bal left r.state.world (did (Frame.Run.halt hs)) = some (left', w') at hw
      rw [did] at hw
      obtain ⟨L₀, h0, hnil⟩ := within_step hw
      rw [fallTo_self, Option.some.injEq] at h0
      subst L₀
      obtain ⟨rfl, rfl⟩ := within_nil hnil
      refine ⟨htok, ?_, by rw [did]; exact alongCalls_step alongCalls_nil⟩
      intro bytes st hex
      cases hex
      have hfin_node : IsFinishNode n₀ = true := rfl
      obtain ⟨_, eqExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F n₀).mpr nMem
      have kept := finishNode_managerKept_core facts nMem hfin_node eqExit.symm
      exact ⟨.of_kept kept, keepsPoolPrices_of_sload kept.sload_eq⟩
    | callDoneEnd hs hen hres | callRanEnd hs hen _ hres =>
      change Frame.rawFinished _ = true at nFin
      rw [resumeCaller_error_raw hres] at nFin
      cases nFin
    | next hs rest =>
      let n₀ : Frame.Run.Node := ⟨r, out, .next hs rest⟩
      let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
      have hnext : n₀.parentNext = some n₁ := rfl
      have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
        rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
        exact Nat.lt_succ_self _
      have n₁Mem : n₁ ∈ Frame.Run.spine F.run :=
        mem_spine_trans nMem (by rw [Blanc.Lift.spine_of_parentNext_some hnext]; exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem n₁))
      change within manager c.addr bal left r.state.world (did (Frame.Run.next hs rest)) = some (left', w') at hw
      rw [did] at hw
      obtain ⟨L₀, h0, hrest⟩ := within_step hw
      rw [fallTo_self, Option.some.injEq] at h0
      subst L₀
      obtain ⟨L₁, h1, hrest₁⟩ := did_head_step_within rest nFin hrest
      obtain ⟨hb1, hl1⟩ := fallTo_some h1
      have hb1' : c.balance (nodeWorldN ⟨r, out, .next hs rest⟩) manager + L₁ ≤
          c.balance (nodeWorldN n₁) manager + left := hb1
      have hkept : AccountKept manager r.state.world n₁.start.state.world :=
        head_keeps manager n₀ nOther (protected_of_code nCode)
      have htok₁ : TokenState S c U (nodeWorldN n₁) (L₁ + C) :=
        htok.of_words (.of_kept hkept) (by omega) (by omega)
      obtain ⟨g1, g2, g3⟩ := ih _ hlen₁ n₁ rfl n₁Mem nFin U L₁ C left' w' hrest₁ htok₁
      refine ⟨g1, fun bytes st hex => ?_, by rw [did]; exact alongCalls_step g3⟩
      obtain ⟨g2w, g2p⟩ := g2 bytes st hex
      exact ⟨g2w, keepsPoolPrices_trans (keepsPoolPrices_of_sload hkept.sload_eq) g2p⟩
    | @callDone _ child pending pc result state _ hs hen hres rest =>
      let n₀ : Frame.Run.Node := ⟨r, out, .callDone hs hen hres rest⟩
      let n₁ : Frame.Run.Node := ⟨_, out, rest⟩
      have hnext : n₀.parentNext = some n₁ := rfl
      have hlen₁ : (Frame.Run.spine n₁.run).length < len := by
        rw [← hlen, Blanc.Lift.spine_of_parentNext_some hnext, List.length_cons]
        exact Nat.lt_succ_self _
      have n₁Mem : n₁ ∈ Frame.Run.spine F.run :=
        mem_spine_trans nMem (by rw [Blanc.Lift.spine_of_parentNext_some hnext]; exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem n₁))
      change within manager c.addr bal left r.state.world (did (Frame.Run.callDone hs hen hres rest)) = some (left', w') at hw
      rw [did] at hw
      obtain ⟨L₀, h0, hcall⟩ := within_step hw
      rw [fallTo_self, Option.some.injEq] at h0
      subst L₀
      obtain ⟨L₁, h1, h2⟩ := within_call hcall
      have hnt : transferBy? manager c.addr
          ⟨some r.context, child.message, false, child.enteredWorld, result⟩ = none :=
        transferBy?_none_of (Or.inr rfl)
      rcases h2 with ⟨a, _, _, _, ha, -⟩ | ⟨-, L₂, last, L₃, hnil, h3, hrest⟩
      · rw [hnt] at ha; cases ha
      obtain ⟨rfl, rfl⟩ := within_nil hnil
      obtain ⟨hb1, hl1⟩ := fallTo_some h1
      obtain ⟨hb3, hl3⟩ := fallTo_some h3
      have hb1' : c.balance (nodeWorldN ⟨r, out, .callDone hs hen hres rest⟩) manager + L₂ ≤
          c.balance child.enteredWorld manager + left := hb1
      have hb3' : c.balance child.enteredWorld manager + L₃ ≤
          c.balance (nodeWorldN n₁) manager + L₂ := hb3
      obtain ⟨L₄, h4, hrest₄⟩ := did_head_step_within rest nFin hrest
      rw [fallTo_self, Option.some.injEq] at h4
      subst L₄
      have hkept : AccountKept manager r.state.world state.world :=
        parentNext_done_keeps (n := n₀) rfl rfl (protected_of_code nCode)
      have htok₁ : TokenState S c U (nodeWorldN n₁) (L₃ + C) :=
        htok.of_words (.of_kept hkept) (by omega) (by omega)
      obtain ⟨g1, g2, g3⟩ := ih _ hlen₁ n₁ rfl n₁Mem nFin U L₃ C left' w' hrest₄ htok₁
      refine ⟨g1, fun bytes st hex => ?_, by
        rw [did]
        exact alongCalls_step (alongCalls_call rfl (fun h => by cases h) alongCalls_nil g3)⟩
      obtain ⟨g2w, g2p⟩ := g2 bytes st hex
      exact ⟨g2w, keepsPoolPrices_trans (keepsPoolPrices_of_sload hkept.sload_eq) g2p⟩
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
      change within manager c.addr bal left r.state.world (did (Frame.Run.callRan hs hen childRun hres rest)) = some (left', w') at hw
      rw [did] at hw
      obtain ⟨L₀, h0, hcall⟩ := within_step hw
      rw [fallTo_self, Option.some.injEq] at h0
      subst L₀
      obtain ⟨L₁, h1, h2⟩ := within_call hcall
      have hnt : transferBy? manager c.addr
          ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩ = none :=
        transferBy?_none_of (Or.inl fun ctx hctx => by cases hctx; exact beq_false_of_ne nOther)
      rcases h2 with ⟨a, _, _, _, ha, -⟩ | ⟨-, L₂, last, L₃, hin, h3, hrest⟩
      · rw [hnt] at ha; cases ha
      obtain ⟨hb1, hl1⟩ := fallTo_some h1
      obtain ⟨hb3, hl3⟩ := fallTo_some h3
      have hb1' : c.balance (nodeWorldN ⟨r, out, .callRan hs hen childRun hres rest⟩) manager + L₁ ≤
          c.balance cr.state.world manager + left := hb1
      have hb3' : c.balance last manager + L₃ ≤ c.balance state.world manager + L₂ := hb3
      have entry := callRan_entry_words (a := manager) hhead nCode
      have hstart : TokenState S c U cr.state.world (L₁ + C) :=
        htok.of_words ⟨entry.1, entry.2.1⟩ (by omega) (by omega)
      have hafter : TokenState S c U state.world (L₃ + C) ∧
          KeepsPoolPrices S r.state.world state.world ∧
          TokenAlong S c U (if succeeded (raw >>= settle child) then did childRun else []) := by
        by_cases hsucc : succeeded (raw >>= settle child) = true
        · rw [ite_eq_left hsucc] at hin ⊢
          have hcom : Frame.settlementCommits child raw = true := by
            rw [← succeeded_settle]; exact hsucc
          have chFin := Frame.finished_of_settlementCommits hcom
          obtain ⟨bytes, st, rfl⟩ := finished_form chFin
          have smaller : Frame.Run.Node.lt ch F := by
            have childOf : Frame.Run.Node.Sub ch n₀ := List.mem_cons_self
            by_cases same : n₀ = F
            · exact .single (same ▸ childOf)
            · exact Relation.TransGen.trans (.single childOf)
                (((Frame.Run.Node.prefix_iff_mem_spine F n₀).mpr nMem).lt same)
          have chRetained : ∀ item ∈ everywhere (did childRun), TokenRecorded S₀ c item := by
            intro item seen
            exact retained _ (everywhere_of_spine F.run nMem item
              (everywhere_of_keptChild hs hen childRun hres rest hsucc item seen))
          obtain ⟨c1, c2, c3⟩ := descend ch smaller (facts.childAt nMem childRun hs hen) chFin
            chRetained U L₁ C L₂ last hin hstart
          obtain ⟨c2w, c2p⟩ := c2 bytes st rfl
          have hret := (return_keeps manager n₀ child cr _ pc state hhead).1 _ rfl hcom
            (create_recipient_ne hs nCode)
          refine ⟨c1.of_words (c2w.trans (.of_kept hret)) (by omega) (by omega), ?_, c3⟩
          exact keepsPoolPrices_trans (keepsPoolPrices_of_sload entry.1)
            (keepsPoolPrices_trans c2p (keepsPoolPrices_of_sload hret.sload_eq))
        · rw [ite_eq_right hsucc] at hin ⊢
          obtain ⟨rfl, rfl⟩ := within_nil hin
          have hcom : Frame.settlementCommits child raw = false := by
            rw [← succeeded_settle]; exact Bool.eq_false_iff.mpr hsucc
          obtain ⟨htr, hall⟩ := undo_world_all n₀ child cr raw pc state hhead hcom
          have hwords : WordsEq r.state.world state.world :=
            ⟨fun k => by unfold sload; rw [(hall manager).1], fun k => by unfold tload; rw [htr]⟩
          have hbalEq : c.balance state.world manager =
              c.balance (nodeWorldN ⟨r, out, .callRan hs hen childRun hres rest⟩) manager := by
            have hfun := c.balance_local state.world r.state.world (fun a _ k => by rw [(hall a).1])
            exact congrFun hfun manager
          exact ⟨htok.of_words hwords (by omega) (by omega),
            keepsPoolPrices_of_sload hwords.1, alongCalls_nil⟩
      obtain ⟨htok₁, hpr, hatC⟩ := hafter
      obtain ⟨L₄, h4, hrest₄⟩ := did_head_step_within rest nFin hrest
      rw [fallTo_self, Option.some.injEq] at h4
      subst L₄
      obtain ⟨g1, g2, g3⟩ := ih _ hlen₁ n₁ rfl n₁Mem nFin U L₃ C left' w' hrest₄ htok₁
      have hpend : U + callPending c.addr
          ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩ = U := by
        rw [callPending_of_not_manager (fun ctx h => by cases h; exact beq_false_of_ne nOther),
          Int.add_zero]
      refine ⟨g1, fun bytes st hex => ?_, by
        rw [did]
        exact alongCalls_step (alongCalls_call hpend (fun _ => ⟨L₁ + C, hstart,
          le_of_eq_of_le (congrArg (fun o : Option Nat => o.getD 0) hnt) (Nat.zero_le _)⟩) hatC g3)⟩
      obtain ⟨g2w, g2p⟩ := g2 bytes st hex
      exact ⟨g2w, keepsPoolPrices_trans hpr g2p⟩

private theorem manager_spine_token {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {c : Token}
    {F : Frame.Run.Node} (facts : FrameEntryFacts F) (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true)
    (retained : ∀ item ∈ everywhere (did F.run), TokenRecorded S₀ c item)
    (descend : ∀ ch : Frame.Run.Node, Frame.Run.Node.lt ch F → FrameEntryFacts ch →
      Frame.rawFinished ch.exit = true →
      (∀ item ∈ everywhere (did ch.run), TokenRecorded S₀ c item) →
      ∀ (U : Int) (left C left' : Nat) (w' : World),
        within manager c.addr (fun w => c.balance w manager) left ch.start.state.world (did ch.run) =
          some (left', w') →
        TokenState (S₀ ++ listed) c U ch.start.state.world (left + C) →
        TokenState (S₀ ++ listed) c U w' (left' + C) ∧
          (∀ bytes st, ch.exit = .ok (.finished bytes st) →
            WordsEq w' st.world ∧ KeepsPoolPrices (S₀ ++ listed) ch.start.state.world st.world) ∧
          TokenAlong (S₀ ++ listed) c U (did ch.run))
    (U₀ : Int) (C left' : Nat) (w' : World) (hLockF : Locked F.start.state.world → U₀ = 0) :
    let S := S₀ ++ listed
    let bal := fun w => c.balance w manager
    ∀ (len : Nat) (n : Frame.Run.Node) (prev : Option Frame.Run.Node) (left_n : Nat),
      (Frame.Run.spine n.run).length = len →
      SegStartDone F prev n →
      within manager c.addr bal left_n (nodeWorldN n) (did n.run) = some (left', w') →
      TokenState S c (U₀ + pendingOf c.addr F.start.context (startSpawnN prev))
        (nodeWorldN n) (left_n + C) →
      (Locked (nodeWorldN n) → U₀ = 0) →
      KeepsPoolPrices S F.start.state.world (nodeWorldN n) →
      (∀ prevX x, SegStartDone F prevX x → n ∈ Frame.Run.spine x.run →
        ∃ G, KeepsPoolPrices S F.start.state.world (nodeWorldN x) ∧ RelOn S (nodeWorldN x) G) →
      TokenState S c U₀ w' (left' + C) ∧
        (∀ bytes st, F.exit = .ok (.finished bytes st) →
          WordsEq w' st.world ∧ KeepsPoolPrices S F.start.state.world st.world) ∧
        TokenAlong S c U₀ (did n.run) := by
  intro S bal
  have apartS : PreApart S := preApart_sub apart fun pre mem => List.mem_append_left _ mem
  have hashedF : HashedAmong S₀ (did F.run) := fun item seen => (retained item seen).1
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ihSeg =>
    intro n prev left_n hlen start hw htokN hLockN hPriceN carried
    obtain ⟨hlfN, _, Gn, hrelN, h1N, h2N⟩ := htokN
    obtain ⟨m, endAt⟩ := retainedSegment_hasEnd finished start
    obtain ⟨_, eqExitN, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F n).mpr start.mem
    have nFin : Frame.rawFinished n.exit = true := eqExitN ▸ finished
    obtain ⟨L_m, hbalSeg, hLle, hwm, hAtLift⟩ := within_of_segEndN (bal := bal) _ rfl endAt nFin hw
    have priorStarts : PriorStartsRelated F n :=
      priorStartsRelated_of_fixedBooks
        (fun _ => priorFrameHashes_of_seeds hashedF frame.runsAs listed)
        (fun prevX x startX reaches => by
          obtain ⟨GX, priceX, booksX⟩ := carried prevX x startX reaches
          exact ⟨GX, priceX _, booksX⟩)
    have priorUnlock := seededSegment_priorUnlock apart facts finished hashedF start
    obtain ⟨Gm, hrelM, eff⟩ := seededSegment_poolBooks apart hashedF frame finished
      (allStaticProtectedKept F) facts.frameSized_core start endAt priorUnlock
      (hPriceN _) priorStarts facts.recipient (facts.spineHasCode_core start.mem) hrelN
    have htracked : ∀ x ∈ segPreN n m, x ∈ S :=
      segPreN_mem_seeds hashedF frame.runsAs start
    have hlfM : LockFactsOn S (nodeWorldN m) := hlfN.of_segment apartS htracked eff
    have hPriceM : KeepsPoolPrices S F.start.state.world (nodeWorldN m) :=
      fun key hkey hnz => eff.priceKept key hkey (hPriceN key hkey hnz)
    have hLockM := segment_pending_lock (c := c.addr) eff hLockF hLockN
    have hbookM := eff.book c.addr
    rw [book_congr (mem_fixed_append_segPreN htracked)] at hbookM
    have hreply : ∀ s x, startSpawnN prev = some s → IsStaticBalanceQuery F.start.context c.addr s →
        decodedWord? s.result = some x → x = bal (nodeWorldN n) :=
      fun s x hsp hq hx => staticQuery_reply_eq facts frame.runsAs retained start hsp hq hx
    have hback := segment_backed_token c.addr_ne_zero hbookM (eff.synced c.addr)
      (uA := U₀ + pendingOf c.addr F.start.context (startSpawnN prev))
      (uB := U₀ + pendingOf c.addr F.start.context (nodeSpawn m))
      (tA := left_n + C) (tB := L_m + C + openedAllow c.addr F.start.context (nodeSpawn m))
      (balA := bal (nodeWorldN n)) (balB := bal (nodeWorldN m)) (f := left_n - L_m)
      (by omega) (by omega) (by omega) hreply h1N h2N
    have htokM : TokenState S c (U₀ + pendingOf c.addr F.start.context (nodeSpawn m))
        (nodeWorldN m) (L_m + C + openedAllow c.addr F.start.context (nodeSpawn m)) :=
      ⟨hlfM, fun hLm => by rw [(hLockM hLm).1, (hLockM hLm).2]; rfl, Gm, hrelM, hback.1, hback.2⟩
    have mMem : m ∈ Frame.Run.spine F.run := mem_spine_trans start.mem endAt.1
    by_cases call : IsCallNode m = true
    · obtain ⟨u, startU, advance, smaller⟩ := retainedSegment_nextStart finished start endAt call
      rcases advance with ⟨hum, done⟩ | ⟨resumes, ran⟩
      · subst u
        have htokU : TokenState S c (U₀ + pendingOf c.addr F.start.context (startSpawnN (some m)))
            (nodeWorldN m) (L_m + C) :=
          htokM.of_words (WordsEq.refl _) (by omega) (by omega)
        have nextCarried : ∀ prevX x, SegStartDone F prevX x → m ∈ Frame.Run.spine x.run →
            ∃ G, KeepsPoolPrices S F.start.state.world (nodeWorldN x) ∧ RelOn S (nodeWorldN x) G := by
          intro prevX x startX reaches
          rcases retainedSegment_priorStart start endAt (Or.inl ⟨rfl, done⟩) startX reaches with before | rfl
          · exact carried prevX x startX before
          · exact ⟨Gm, hPriceM, hrelM⟩
        obtain ⟨g1, g2, g3⟩ := ihSeg _ (hlen ▸ smaller) m (some m) L_m rfl startU hwm htokU
          (fun hLm => (hLockM hLm).1) hPriceM nextCarried
        exact ⟨g1, g2, hAtLift _ _ _ g3⟩
      · have mCode := facts.spineHasCode_core mMem
        have mCtx : m.start.context = F.start.context := spine_context F.run m mMem
        have hLockU : Locked (nodeWorldN u) → U₀ = 0 := fun hLu =>
          (hLockM (callRan_locked_back_seeded apart facts finished hashedF mMem ran resumes hLu)).1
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
          have hspM : nodeSpawn m₀ = some ⟨child, raw >>= settle child, false, Frame.settlementCommits child raw⟩ := rfl
          let uB : Int := U₀ + pendingOf c.addr F.start.context (nodeSpawn m₀)
          have hpendM : U₀ + callPending c.addr
              ⟨some rm.context, child.message, true, cr.state.world, raw >>= settle child⟩ = uB := by
            rw [show rm.context = F.start.context from mCtx]
            rfl
          change within manager c.addr bal L_m rm.state.world
            (did (Frame.Run.callRan hs hen childRun hres rest)) = some (left', w') at hwm
          rw [did] at hwm
          obtain ⟨L₀, h0, hcall⟩ := within_step hwm
          rw [fallTo_self, Option.some.injEq] at h0
          subst L₀
          obtain ⟨L₁, h1, h2⟩ := within_call hcall
          obtain ⟨hb1, hl1⟩ := fallTo_some h1
          have hb1' : c.balance (nodeWorldN ⟨rm, outm, .callRan hs hen childRun hres rest⟩) manager + L₁ ≤
              c.balance cr.state.world manager + L_m := hb1
          have entry := callRan_entry_words (a := manager) hhead mCode
          have hopenEq : openedAllow c.addr F.start.context (nodeSpawn m₀) =
              (transferBy? manager c.addr
                ⟨some rm.context, child.message, true, cr.state.world, raw >>= settle child⟩).getD 0 := by
            rw [hspM]
            unfold openedAllow
            dsimp only
            rw [ite_eq_right c.addr_ne_zero, ← mCtx, transferBy?_eq_transferAmount?]
          have childStep : ∀ (B D B' B'' : Nat) (last : World),
              TokenState S c uB cr.state.world (B + D) →
              within manager c.addr bal B cr.state.world
                (if succeeded (raw >>= settle child) then did childRun else []) = some (B', last) →
              fallTo bal B' last state.world = some B'' →
              TokenState S c uB state.world (B'' + D) ∧
                KeepsPoolPrices S rm.state.world state.world ∧
                TokenAlong S c uB (if succeeded (raw >>= settle child) then did childRun else []) := by
            intro B D B' B'' last hstart hin hout
            obtain ⟨hbo, hlo⟩ := fallTo_some hout
            change c.balance last manager + B'' ≤ c.balance state.world manager + B' at hbo
            by_cases hsucc : succeeded (raw >>= settle child) = true
            · rw [ite_eq_left hsucc] at hin ⊢
              have hcom : Frame.settlementCommits child raw = true := by
                rw [← succeeded_settle]; exact hsucc
              have chFin := Frame.finished_of_settlementCommits hcom
              obtain ⟨bytes, st, rfl⟩ := finished_form chFin
              have smallerCh : Frame.Run.Node.lt ch F := by
                have childOf : Frame.Run.Node.Sub ch m₀ := List.mem_cons_self
                by_cases same : m₀ = F
                · exact .single (same ▸ childOf)
                · exact Relation.TransGen.trans (.single childOf)
                    (((Frame.Run.Node.prefix_iff_mem_spine F m₀).mpr mMem).lt same)
              have chRetained : ∀ item ∈ everywhere (did childRun), TokenRecorded S₀ c item := by
                intro item seen
                exact retained _ (everywhere_of_spine F.run mMem item
                  (everywhere_of_keptChild hs hen childRun hres rest hsucc item seen))
              obtain ⟨c1, c2, c3⟩ := descend ch smallerCh (facts.childAt mMem childRun hs hen) chFin
                chRetained uB B D B' last hin hstart
              obtain ⟨c2w, c2p⟩ := c2 bytes st rfl
              have hret := (return_keeps manager m₀ child cr _ pc state hhead).1 _ rfl hcom
                (create_recipient_ne hs mCode)
              refine ⟨c1.of_words (c2w.trans (.of_kept hret)) (by omega) (by omega), ?_, c3⟩
              exact keepsPoolPrices_trans (keepsPoolPrices_of_sload entry.1)
                (keepsPoolPrices_trans c2p (keepsPoolPrices_of_sload hret.sload_eq))
            · rw [ite_eq_right hsucc] at hin ⊢
              obtain ⟨rfl, rfl⟩ := within_nil hin
              have hcom : Frame.settlementCommits child raw = false := by
                rw [← succeeded_settle]; exact Bool.eq_false_iff.mpr hsucc
              obtain ⟨htr, hall⟩ := undo_world_all m₀ child cr raw pc state hhead hcom
              have hwords : WordsEq cr.state.world state.world :=
                (wordsEq_symm ⟨entry.1, entry.2.1⟩).trans
                  ⟨fun k => by unfold sload; rw [(hall manager).1],
                   fun k => by unfold tload; rw [htr]⟩
              have hpr : KeepsPoolPrices S rm.state.world state.world :=
                keepsPoolPrices_of_sload (fun k => by unfold sload; rw [(hall manager).1])
              exact ⟨hstart.of_words hwords (by omega) (by omega), hpr, alongCalls_nil⟩
          obtain ⟨_, eqExitU, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F u₀).mpr startU.mem
          have uFin : Frame.rawFinished u₀.exit = true := eqExitU ▸ finished
          rcases h2 with ⟨a, inner, last, y, ha, hin, hout, hrest⟩ | ⟨hnone, L₂, last, L₃, hin, hout, hrest⟩
          · rw [ha] at hopenEq
            have hopenA : openedAllow c.addr F.start.context (nodeSpawn m₀) = a := hopenEq
            rw [hopenA] at htokM
            have hstart : TokenState S c uB cr.state.world (a + (L₁ + C)) :=
              htokM.of_words ⟨entry.1, entry.2.1⟩ (by omega) (by omega)
            obtain ⟨hresTok, hprM, hatC⟩ := childStep a (L₁ + C) inner y last hstart hin hout
            have htokU : TokenState S c (U₀ + pendingOf c.addr F.start.context (startSpawnN (some m₀)))
                (nodeWorldN u₀) (L₁ + C) :=
              hresTok.of_words (WordsEq.refl _)
                (show c.balance state.world manager + (L₁ + C) ≤
                  c.balance state.world manager + (y + (L₁ + C)) by omega) (by omega)
            have hPriceU : KeepsPoolPrices S F.start.state.world (nodeWorldN u₀) :=
              keepsPoolPrices_trans hPriceM hprM
            have nextCarried : ∀ prevX x, SegStartDone F prevX x → u₀ ∈ Frame.Run.spine x.run →
                ∃ G, KeepsPoolPrices S F.start.state.world (nodeWorldN x) ∧ RelOn S (nodeWorldN x) G := by
              intro prevX x startX reaches
              rcases retainedSegment_priorStart start endAt (Or.inr ⟨rfl, ran⟩) startX reaches with before | rfl
              · exact carried prevX x startX before
              · obtain ⟨_, _, GU, hrelU, -⟩ := htokU
                exact ⟨GU, hPriceU, hrelU⟩
            obtain ⟨L₄, h4, hrest₄⟩ := did_head_step_within rest uFin hrest
            rw [fallTo_self, Option.some.injEq] at h4
            subst L₄
            obtain ⟨g1, g2, g3⟩ := ihSeg _ (hlen ▸ smaller) u₀ (some m₀) L₁ rfl startU hrest₄
              htokU hLockU hPriceU nextCarried
            exact ⟨g1, g2, hAtLift _ _ _ (by
              rw [did]
              exact alongCalls_step (alongCalls_call hpendM (fun _ => ⟨a + (L₁ + C), hstart,
                le_of_eq_of_le (congrArg (fun o : Option Nat => o.getD 0) ha) (Nat.le_add_right _ _)⟩)
                hatC g3))⟩
          · rw [hnone] at hopenEq
            have hopen0 : openedAllow c.addr F.start.context (nodeSpawn m₀) = 0 := hopenEq
            rw [hopen0, Nat.add_zero] at htokM
            have hstart : TokenState S c uB cr.state.world (L₁ + C) :=
              htokM.of_words ⟨entry.1, entry.2.1⟩ (by omega) (by omega)
            obtain ⟨hresTok, hprM, hatC⟩ := childStep L₁ C L₂ L₃ last hstart hin hout
            have htokU : TokenState S c (U₀ + pendingOf c.addr F.start.context (startSpawnN (some m₀)))
                (nodeWorldN u₀) (L₃ + C) := hresTok
            have hPriceU : KeepsPoolPrices S F.start.state.world (nodeWorldN u₀) :=
              keepsPoolPrices_trans hPriceM hprM
            have nextCarried : ∀ prevX x, SegStartDone F prevX x → u₀ ∈ Frame.Run.spine x.run →
                ∃ G, KeepsPoolPrices S F.start.state.world (nodeWorldN x) ∧ RelOn S (nodeWorldN x) G := by
              intro prevX x startX reaches
              rcases retainedSegment_priorStart start endAt (Or.inr ⟨rfl, ran⟩) startX reaches with before | rfl
              · exact carried prevX x startX before
              · obtain ⟨_, _, GU, hrelU, -⟩ := htokU
                exact ⟨GU, hPriceU, hrelU⟩
            obtain ⟨L₄, h4, hrest₄⟩ := did_head_step_within rest uFin hrest
            rw [fallTo_self, Option.some.injEq] at h4
            subst L₄
            obtain ⟨g1, g2, g3⟩ := ihSeg _ (hlen ▸ smaller) u₀ (some m₀) L₃ rfl startU hrest₄
              htokU hLockU hPriceU nextCarried
            exact ⟨g1, g2, hAtLift _ _ _ (by
              rw [did]
              exact alongCalls_step (alongCalls_call hpendM (fun _ => ⟨L₁ + C, hstart,
                le_of_eq_of_le (congrArg (fun o : Option Nat => o.getD 0) hnone) (Nat.zero_le _)⟩)
                hatC g3))⟩
    · have hfinM : IsFinishNode m = true := by
        have h := endAt.2.1
        rw [Bool.eq_false_iff.mpr call, Bool.false_or] at h
        exact h
      rw [pendingOf_finishNode hfinM, Int.add_zero, openedAllow_finishNode hfinM, Nat.add_zero] at htokM
      have hmw : L_m = left' ∧ w' = nodeWorldN m ∧ TokenAlong S c U₀ (did m.run) := by
        rcases m with ⟨rm, outm, runm⟩
        cases runm with
        | halt hs =>
          change within manager c.addr bal L_m rm.state.world (did (Frame.Run.halt hs)) = some (left', w') at hwm
          rw [did] at hwm
          obtain ⟨L₀, h0, hnil⟩ := within_step hwm
          rw [fallTo_self, Option.some.injEq] at h0
          subst L₀
          obtain ⟨rfl, rfl⟩ := within_nil hnil
          exact ⟨rfl, rfl, by rw [did]; exact alongCalls_step alongCalls_nil⟩
        | next | callDone | callRan | callDoneEnd | callRanEnd =>
          simp only [IsFinishNode, Frame.Run.Node.head, reduceCtorEq] at hfinM
      obtain ⟨rfl, rfl, hatM⟩ := hmw
      refine ⟨htokM, fun bytes st hex => ?_, hAtLift _ _ _ hatM⟩
      have kept := finishNode_managerKept_core facts mMem hfinM hex
      exact ⟨.of_kept kept, keepsPoolPrices_trans hPriceM (keepsPoolPrices_of_sload kept.sload_eq)⟩

/-- Main frame induction for token solvency: carries `TokenState` along every finished frame
whose items are recorded over the seeds `S₀` (`TokenRecorded`), wherever the frame ran, handling
manager frames segment-by-segment via `manager_spine_token` and non-manager frames step-by-step via
`nonManager_spine_token`. -/
theorem seededFrame_token {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {c : Token} :
    let S := S₀ ++ listed
    let bal := fun w => c.balance w manager
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), TokenRecorded S₀ c item) →
      ∀ (U : Int) (left C left' : Nat) (w' : World),
        within manager c.addr bal left F.start.state.world (did F.run) = some (left', w') →
        TokenState S c U F.start.state.world (left + C) →
        TokenState S c U w' (left' + C) ∧
          (∀ bytes st, F.exit = .ok (.finished bytes st) →
            WordsEq w' st.world ∧ KeepsPoolPrices S F.start.state.world st.world) ∧
          TokenAlong S c U (did F.run) := by
  intro S bal F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished retained U₀ left₀ C left' w' hw₀ htok₀
    by_cases asManager : F.start.context.recipient = manager
    · have runsAs : RunsAs manager F.start.context = true := beq_iff_eq.mpr asManager
      have frame : ManagerFrame F := ⟨runsAs, facts.executes asManager, facts.entered, facts.noStateGas⟩
      refine manager_spine_token apart facts frame finished retained ih
        U₀ C left' w' htok₀.2.1 _ F none left₀ rfl (Or.inl ⟨rfl, rfl⟩) hw₀ ?_ htok₀.2.1
        (fun _ _ h => h) ?_
      · show TokenState S c (U₀ + 0) F.start.state.world (left₀ + C)
        rw [Int.add_zero]
        exact htok₀
      · intro prevX x startX reaches
        have same := spine_mem_antisymm startX.mem reaches
        subst x
        obtain ⟨_, _, G₀, hrel₀, -⟩ := htok₀
        exact ⟨G₀, fun _ _ h => h, hrel₀⟩
    · refine nonManager_spine_token facts asManager retained ih _ F rfl
        (Blanc.Lift.spine_self_mem F) finished U₀ left₀ C left' w' hw₀ htok₀

/-- `seededFrame_token` for a frame of a block of a history, over what the manager hashed in the
history. -/
theorem retainedFrame_token {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {c : Token} (honest : HonestInBlock manager c block)
    {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset) :
    let S := managerHashed hist ++ listed
    let bal := fun w => c.balance w manager
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block)) →
      ∀ (U : Int) (left C left' : Nat) (w' : World),
        within manager c.addr bal left F.start.state.world (did F.run) = some (left', w') →
        TokenState S c U F.start.state.world (left + C) →
        TokenState S c U w' (left' + C) ∧
          (∀ bytes st, F.exit = .ok (.finished bytes st) →
            WordsEq w' st.world ∧ KeepsPoolPrices S F.start.state.world st.world) ∧
          TokenAlong S c U (did F.run) := by
  intro S bal F facts finished retained
  have apart : PreApart (managerHashed hist ++ listed ++ constantPres) := by
    apply separated.preApart
    intro pre member
    simp only [List.mem_append, Finset.mem_toList, List.mem_toFinset] at member ⊢
    exact member
  exact seededFrame_token apart F facts finished fun item seen =>
    tokenRecorded_of_block inHistory honest (fun _ h => h) (retained item seen)

/-! ## 4. Top-level runs, blocks, and histories -/

/-- Like `topLevel_settlement_storage`, also recording `AccountKept` (including transient words)
up to the entered root's checkpoint. -/
theorem topLevel_settlement_words {a : Address} {input : TopLevel.Input}
    {run : TopLevel.Result} (contract : HoldsContractCode input.checkpoint.world a)
    (noGas : input.message.context.block.rules.stateGas = none)
    (ran : TopLevel.run input = .ok run) :
    (run.execution? = none ∧
      StorageUnchanged a input.checkpoint.world.state (run.settlement input).state) ∨
    ∃ root, run.execution? = some root ∧
      enterWith root.frame root.frame.checkpoint = .run root.running ∧
      AccountKept a input.checkpoint.world root.frame.checkpoint.world ∧
      (run.settlement input).state = (settledWorld root).state := by
  unfold TopLevel.run at ran
  obtain ⟨prepared, accepted, ran⟩ := Except.bind_eq_ok ran
  cases prepared with
  | refused refusal =>
    cases ran
    cases refusal <;> exact Or.inl ⟨rfl, rfl⟩
  | frame message checkpoint refund =>
    let f : Frame := ⟨message, checkpoint⟩
    have hck := prepare_accountKept contract noGas accepted
    have checkpointCode : (f.checkpoint.world.state.get a).code.size ≠ 0 := by
      rw [show (f.checkpoint.world.state.get a).code = (input.checkpoint.world.state.get a).code from hck.code]
      exact contract.1
    have target := prepared_deposit_other checkpointCode accepted
    have protectedAccount := protected_of_code checkpointCode
    change f.runTop.map (.frame f refund) = .ok run at ran
    obtain ⟨top, frameRan, rfl⟩ := map_ok_source ran
    cases noCode : f.topLevelExecution? with
    | none =>
      have entry := runTop_done_of_no_execution frameRan noCode
      refine Or.inl ⟨noCode, ?_⟩
      have hsto : StorageUnchanged a input.checkpoint.world.state f.checkpoint.world.state :=
        hck.storage
      cases top with
      | halt | revert =>
        simpa only [TopLevel.Result.settlement, noGas] using hsto
      | success bytes gas meter world sub trail =>
        have kept := (enterWith_keeps_account a f f.checkpoint protectedAccount target).2
          bytes gas meter world sub trail entry
        simpa only [TopLevel.Result.settlement, noGas] using hsto.trans kept.storage
    | some root =>
      have topSettled : root.settled = .ok top := Frame.runTop_settled frameRan noCode
      obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some noCode
      refine Or.inr ⟨_, noCode, entry, hck, ?_⟩
      unfold settledWorld
      rw [topSettled]
      cases top <;> simp only [TopLevel.Result.settlement, noGas] <;> rfl

/-- Persistent book state at a block/operation boundary, compared against the current `within`
world `wCur`: the state holds the manager's code, and for some ghost its stored pools refine and
the book in the token is covered by the manager's balance in `wCur`. -/
def BlockTokenAt (S : List Bytes) (c : Token) (s : State) (wCur : World) : Prop :=
  s.getCode manager = managerCode ∧
    ∃ G, RelOn S (stateWorld s) G ∧ book S (stateWorld s) G c.addr ≤ (c.balance wCur manager : ℚ)

/-- A change of state that keeps the manager's code and storage keeps the book covered. -/
theorem blockTokenAt_storage {S : List Bytes} {c : Token} {s s' : State} {wCur : World}
    (h : BlockTokenAt S c s wCur) (hcode : s'.getCode manager = managerCode)
    (hsto : StorageUnchanged manager s s') : BlockTokenAt S c s' wCur := by
  obtain ⟨_, G, hrel, hle⟩ := h
  have hsl : ∀ k, sload manager (stateWorld s') k = sload manager (stateWorld s) k := fun k => by
    unfold sload stateWorld; dsimp only; rw [hsto]
  have hbk : book S (stateWorld s') G c.addr = book S (stateWorld s) G c.addr :=
    book_drop hsl (tload_stateWorld_zero s') (fun x _ => tload_stateWorld_zero s _) G c.addr
  exact ⟨hcode, G, relOn_sload hsl hrel, by rw [hbk]; exact hle⟩

private theorem recordedRoot_token {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {c : Token}
    {root : TopLevel.Execution} (rootOK : RootEntry root)
    (retained : ∀ item ∈ everywhere [executionDid root], TokenRecorded S₀ c item)
    (code : RootCodeAt root manager managerCode)
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running)
    (htr : ∀ k, tload manager root.frame.checkpoint.world k = 0)
    {wCur : World} {rest : List Item} {last : World} {left' : Nat}
    (hw : within manager c.addr (fun w => c.balance w manager) 0 wCur (executionDid root :: rest) =
      some (left', last))
    {G : Ghost} (hrel : RelOn (S₀ ++ listed) root.frame.checkpoint.world G)
    (hle : book (S₀ ++ listed) root.frame.checkpoint.world G c.addr ≤
      (c.balance wCur manager : ℚ)) :
    let S := S₀ ++ listed
    within manager c.addr (fun w => c.balance w manager) 0 (settledWorld root) rest = some (left', last) ∧
      (∃ G', RelOn S (stateWorld (settledWorld root).state) G' ∧
        book S (stateWorld (settledWorld root).state) G' c.addr ≤ (c.balance (settledWorld root) manager : ℚ)) ∧
      TokenAlong S c 0 [executionDid root] := by
  intro S
  unfold executionDid at hw ⊢
  obtain ⟨L₁, h1, h2⟩ := within_call hw
  have hnt : transferBy? manager c.addr
      ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩ = none := rfl
  rcases h2 with ⟨a, _, _, _, ha, -⟩ | ⟨-, L₂, lastR, L₃, hin, h3, hrest⟩
  · rw [hnt] at ha; cases ha
  obtain ⟨hb1, hl1⟩ := fallTo_some h1
  have hL1 : L₁ = 0 := Nat.eq_zero_of_le_zero hl1
  subst hL1
  obtain ⟨hb3, hl3⟩ := fallTo_some h3
  have codeSize : (root.frame.checkpoint.world.state.get manager).code.size ≠ 0 := by
    change (root.frame.checkpoint.world.state.getCode manager).size ≠ 0
    rw [code.checkpoint]
    exact managerCode_size_ne
  have entryKept := (enterWith_keeps_account manager root.frame root.frame.checkpoint
    (protected_of_code codeSize) code.depositOther).1 root.running entry
  have hlfCk : LockFactsOn S root.frame.checkpoint.world := LockFactsOn.of_emptyTransient htr
  have htokStart : TokenState S c 0 root.running.state.world (0 + 0) := by
    refine ⟨hlfCk.of_words (.of_kept entryKept), fun _ => rfl, G,
      relOn_words (.of_kept entryKept) hrel, ?_, ?_⟩
    · rw [book_words (.of_kept entryKept), Int.cast_zero, Nat.cast_zero, add_zero, add_zero]
      have hb1' : (c.balance wCur manager : ℚ) ≤ (c.balance root.running.state.world manager : ℚ) := by
        exact_mod_cast (show c.balance wCur manager ≤ c.balance root.running.state.world manager by omega)
      linarith
    · intro hsy
      rw [syncedCurrency_words (.of_kept entryKept), syncedCurrency_drop htr] at hsy
      exact absurd hsy.symm c.addr_ne_zero
  by_cases hsucc : succeeded root.settled = true
  · rw [ite_eq_left hsucc] at hin ⊢
    have hcom : Frame.settlementCommits root.frame root.outcome = true := by
      rw [← succeeded_settle]; exact hsucc
    obtain ⟨out, gas, sg, world, sub, trail, hset⟩ := Frame.settlementCommits_iff.mp hcom
    obtain ⟨ex, rawExit, settledOk⟩ := Except.bind_eq_ok hset
    have hfin := Frame.finished_of_settlementCommits hcom
    obtain ⟨bytes, st, hstEq⟩ := finished_form hfin
    rw [rawExit, Except.ok.injEq] at hstEq
    subst hstEq
    have hfacts := rootOK.facts code
    obtain ⟨g1, g2, g3⟩ := seededFrame_token apart
      ⟨root.running, root.outcome, root.run⟩ hfacts hfin
      (fun item seen => retained item (mem_everywhere_executionDid hsucc seen))
      0 0 0 L₂ lastR hin htokStart
    have hL2 : L₂ = 0 := Nat.eq_zero_of_le_zero (within_le hin)
    subst hL2
    have hL3 : L₃ = 0 := Nat.eq_zero_of_le_zero hl3
    subst hL3
    have hEntryLocked : Locked root.running.state.world := by
      unfold Locked
      rw [entryKept.tload_eq unlockedSlot]
      exact htr unlockedSlot
    have hExLocked : Locked (Frame.Exit.finished bytes st).state.world :=
      retainedFrame_locked ⟨root.running, root.outcome, root.run⟩ hfacts hfin hEntryLocked
        (.finished bytes st) rawExit
    have exitKept := (settle_world settledOk).2 manager code.depositOther
    have hwEq : settledWorld root = world := by
      unfold settledWorld TopLevel.Execution.settled
      rw [hset]
    have hWorldLocked : Locked world := by
      unfold Locked
      rw [exitKept.tload_eq unlockedSlot]
      exact hExLocked
    obtain ⟨g2w, -⟩ := g2 bytes st rawExit
    have htokW : TokenState S c 0 world 0 :=
      g1.of_words (g2w.trans (.of_kept exitKept)) (by rw [← hwEq]; omega) (Nat.le_refl _)
    obtain ⟨hlfW, _, G', hrelW, hleW, -⟩ := htokW
    have hsl : ∀ k, sload manager (stateWorld world.state) k = sload manager world k := fun _ => rfl
    have hbkDrop : book S (stateWorld world.state) G' c.addr = book S world G' c.addr :=
      book_drop hsl (tload_stateWorld_zero world.state) (hlfW.lockedZero hWorldLocked) G' c.addr
    refine ⟨hrest, ⟨G', ?_, ?_⟩, alongCalls_call (V := 0) rfl (fun _ => ⟨0 + 0, htokStart,
      le_of_eq_of_le (congrArg (fun o : Option Nat => o.getD 0) hnt) (Nat.zero_le _)⟩) g3
      alongCalls_nil⟩
    · rw [hwEq]; exact relOn_sload hsl hrelW
    · rw [hwEq, hbkDrop]
      rw [Int.cast_zero, Nat.cast_zero, add_zero, add_zero] at hleW
      exact hleW
  · rw [ite_eq_right hsucc] at hin ⊢
    obtain ⟨rfl, rfl⟩ := within_nil hin
    have hL3 : L₃ = 0 := Nat.eq_zero_of_le_zero hl3
    subst hL3
    have hcom : Frame.settlementCommits root.frame root.outcome = false := by
      rw [← succeeded_settle]; exact Bool.eq_false_iff.mpr hsucc
    have hwEq : settledWorld root = root.frame.checkpoint.world :=
      settledWorld_of_not_commits hcom
    have hsl : ∀ k, sload manager (stateWorld root.frame.checkpoint.world.state) k =
        sload manager root.frame.checkpoint.world k := fun _ => rfl
    have hbkDrop : book S (stateWorld root.frame.checkpoint.world.state) G c.addr =
        book S root.frame.checkpoint.world G c.addr :=
      book_drop hsl (tload_stateWorld_zero _) (fun x _ => htr _) G c.addr
    refine ⟨hrest, ⟨G, ?_, ?_⟩,
      alongCalls_call (V := 0) rfl (fun _ => ⟨0 + 0, htokStart,
        le_of_eq_of_le (congrArg (fun o : Option Nat => o.getD 0) hnt) (Nat.zero_le _)⟩)
        alongCalls_nil alongCalls_nil⟩
    · rw [hwEq]; exact relOn_sload hsl hrel
    · rw [hwEq, hbkDrop]
      have hb : (c.balance wCur manager : ℚ) ≤ (c.balance (settledWorld root) manager : ℚ) := by
        exact_mod_cast (show c.balance wCur manager ≤ c.balance (settledWorld root) manager by omega)
      rw [hwEq] at hb
      linarith

private theorem recordedMessage_token {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {c : Token}
    {input : TopLevel.Input} {run : TopLevel.Result}
    (noGas : input.message.context.block.rules.stateGas = none) (inputCode : InputCodeOK input)
    (coded : input.checkpoint.world.state.getCode manager = managerCode)
    (htrIn : input.checkpoint.world.transientStorage = .empty)
    (accepted : TopLevel.run input = .ok run)
    (recorded : ∀ root, run.execution? = some root → RootEntry root ∧
      ∀ item ∈ everywhere [executionDid root], TokenRecorded S₀ c item)
    (noDeletionAtInput : manager ∉ input.checkpoint.selfDestructs)
    {wCur last : World} {rest : List Item} {left' : Nat}
    (hw : within manager c.addr (fun w => c.balance w manager) 0 wCur
      ((match run.execution? with | some r => [executionDid r] | none => []) ++ rest) = some (left', last))
    (hAt : BlockTokenAt (S₀ ++ listed) c input.checkpoint.world.state wCur) :
    let S := S₀ ++ listed
    let wNext := match run.execution? with | some r => settledWorld r | none => wCur
    within manager c.addr (fun w => c.balance w manager) 0 wNext rest = some (left', last) ∧
      BlockTokenAt S c (run.settlement input).state wNext ∧
      manager ∉ (run.settlement input).accountsToDelete ∧
      TokenAlong S c 0
        (match run.execution? with | some r => [executionDid r] | none => []) := by
  intro S wNext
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
  rcases topLevel_settlement_words contract noGas accepted with ⟨noRoot, words⟩ |
      ⟨root, entered, entry, hck, settledState⟩
  · have hw' : within manager c.addr (fun w => c.balance w manager) 0 wCur rest = some (left', last) := by
      simpa only [noRoot, List.nil_append] using hw
    refine ⟨?_, ?_, noDeletion, ?_⟩
    · simpa only [wNext, noRoot] using hw'
    · simpa only [wNext, noRoot] using blockTokenAt_storage hAt codeAfter words
    · simp only [noRoot]; exact alongCalls_nil
  · have hw' : within manager c.addr (fun w => c.balance w manager) 0 wCur (executionDid root :: rest) =
        some (left', last) := by
      simpa only [entered, List.singleton_append] using hw
    obtain ⟨_, G, hrelIn, hleIn⟩ := hAt
    have hslCk : ∀ k, sload manager root.frame.checkpoint.world k =
        sload manager (stateWorld input.checkpoint.world.state) k := fun k => hck.sload_eq k
    have htrCk : ∀ k, tload manager root.frame.checkpoint.world k = 0 := fun k =>
      (hck.tload_eq k).trans (tload_of_emptyTransient manager htrIn k)
    have hbkCk : book S root.frame.checkpoint.world G c.addr =
        book S (stateWorld input.checkpoint.world.state) G c.addr :=
      book_drop hslCk htrCk (fun x _ => tload_stateWorld_zero _ _) G c.addr
    have hrelCk : RelOn S root.frame.checkpoint.world G := relOn_sload hslCk hrelIn
    obtain ⟨hrest, ⟨G', hrelS, hleS⟩, hatR⟩ := recordedRoot_token apart
      (recorded root entered).1 (recorded root entered).2 (rootCode root entered) entry htrCk hw' hrelCk (by rw [hbkCk]; exact hleIn)
    have hAtAfter : BlockTokenAt S c (run.settlement input).state (settledWorld root) := by
      refine ⟨codeAfter, G', ?_, ?_⟩
      · rw [settledState]; exact hrelS
      · rw [settledState]; exact hleS
    refine ⟨?_, ?_, noDeletion, ?_⟩
    · simpa only [wNext, entered] using hrest
    · simpa only [wNext, entered] using hAtAfter
    · simpa only [entered] using hatR

/-- **The token invariant across operations of a block's body, in any block context without
state gas**, in a history or not: where the book is covered when the operations start, and the
token is honest along what they did, the book is covered when they end, and the token invariant
holds along the calls they made. What they did is recorded over the seeds `S₀`
(`TokenRecorded`), and each top-level call enters as `RootEntry` says. -/
theorem seededBody_token {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {c : Token}
    {ctx : BlockContext} (ctxNoGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {before after : Body.InterimResult} {records : List Body.OperationResult}
    (executed : Body.runRecorded ctx before ops = .ok ⟨records, after⟩)
    (rootsOK : ∀ r ∈ records, ∀ root, r.execution? = some root → RootEntry root)
    (retained : ∀ item ∈ everywhere
      ((records.filterMap Body.OperationResult.execution?).map executionDid), TokenRecorded S₀ c item)
    {wCur last : World} {left' : Nat}
    (hw : within manager c.addr (fun w => c.balance w manager) 0 wCur
      ((records.filterMap Body.OperationResult.execution?).map executionDid) = some (left', last))
    (hAt : BlockTokenAt (S₀ ++ listed) c before.state wCur) :
    let S := S₀ ++ listed
    BlockTokenAt S c after.state last ∧
      TokenAlong S c 0 ((records.filterMap Body.OperationResult.execution?).map executionDid) := by
  intro S
  induction ops generalizing before records wCur with
  | nil =>
    rw [Body.runRecorded] at executed
    cases executed
    simp only [List.filterMap_nil, List.map_nil] at hw ⊢
    obtain ⟨_, rfl⟩ := within_nil hw
    exact ⟨hAt, alongCalls_nil⟩
  | cons op remaining ih =>
    rw [Body.runRecorded] at executed
    obtain ⟨⟨record, next⟩, accepted, following⟩ := Except.bind_eq_ok executed
    obtain ⟨⟨later, final⟩, followed, result⟩ := Except.bind_eq_ok following
    cases result
    let restItems := (later.filterMap Body.OperationResult.execution?).map executionDid
    let opItems := match record.execution? with | some r => [executionDid r] | none => []
    have hItemsEq : ((record :: later).filterMap Body.OperationResult.execution?).map executionDid =
        opItems ++ restItems := by
      cases he : record.execution? with
      | none =>
        simp only [opItems, restItems, List.filterMap_cons, he, List.nil_append]
      | some root =>
        simp only [opItems, restItems, List.filterMap_cons, he, List.map_cons, List.singleton_append]
    rw [hItemsEq] at hw ⊢
    have recordedRoot (root : TopLevel.Execution) (entered : record.execution? = some root) :
        RootEntry root ∧ ∀ item ∈ everywhere [executionDid root], TokenRecorded S₀ c item := by
      refine ⟨rootsOK record List.mem_cons_self root entered, fun item seen => retained item ?_⟩
      have opEq : opItems = [executionDid root] := by simp only [opItems, entered]
      rw [hItemsEq, opEq]
      exact mem_everywhere_append.mpr (Or.inl seen)
    let wNext := match record.execution? with | some r => settledWorld r | none => wCur
    have hstep : within manager c.addr (fun w => c.balance w manager) 0 wNext restItems = some (left', last) ∧
        BlockTokenAt S c next.state wNext ∧
        TokenAlong S c 0 opItems := by
      cases op with
      | transaction tx index =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        obtain ⟨⟨run, bout⟩, acceptedTx, hEq⟩ := Except.bind_eq_ok accepted
        cases hEq
        obtain ⟨admitted, prepared, acceptedPrep, entryEq, messageRan⟩ := transaction_run_input acceptedTx
        obtain ⟨inputCode, inputBlock, codeAtInput⟩ := transaction_prepare_code managerCode_size_ne hAt.1 acceptedPrep
        obtain ⟨_, _, _, noDelete⟩ := transaction_prepare_start acceptedPrep
        have inputNoGas : run.entry.message.context.block.rules.stateGas = none := by
          rw [entryEq, inputBlock, ctxNoGas]
        have preparedWords := transaction_prepare_storageUnchanged (a := manager)
          (by rw [hAt.1]; exact managerCode_size_ne) acceptedPrep
        have htrPrep : run.entry.checkpoint.world.transientStorage = .empty := by
          rw [entryEq]; exact transaction_prepare_transient_empty acceptedPrep
        have hAtIn : BlockTokenAt S c run.entry.checkpoint.world.state wCur :=
          blockTokenAt_storage hAt (entryEq.symm ▸ codeAtInput) (entryEq.symm ▸ preparedWords)
        have rootsTx (root : TopLevel.Execution) (h : run.messageResult.execution? = some root) :
            RootEntry root ∧ ∀ item ∈ everywhere [executionDid root], TokenRecorded S₀ c item :=
          recordedRoot root h
        obtain ⟨hrest, hAtSet, noDel, hatOp⟩ := recordedMessage_token apart
          inputNoGas (entryEq.symm ▸ inputCode) (entryEq.symm ▸ codeAtInput) htrPrep messageRan
          rootsTx (by rw [entryEq]; exact noDelete manager) hw hAtIn
        have hcodeFin : run.state.getCode manager = managerCode := by
          rw [← txSettledState_of_run acceptedTx]
          exact txSettledState_keep_code managerCode_size_ne hAtSet.1 noDel
        have hstoFin : StorageUnchanged manager (run.messageResult.settlement run.entry).state run.state := by
          rw [← txSettledState_of_run acceptedTx]
          exact txSettledState_storageUnchanged managerCode_size_ne inputNoGas hAtSet.1 noDel
        exact ⟨hrest, blockTokenAt_storage hAtSet hcodeFin hstoFin, hatOp⟩
      | systemCall address data index =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        obtain ⟨bytes, _, accepted⟩ := Except.bind_eq_ok accepted
        obtain ⟨run, hrun, hEq⟩ := Except.bind_eq_ok accepted
        cases hEq
        have acceptedSys := Except.mapError_eq_ok_iff.mp hrun
        obtain ⟨stateEq, inputBlock, inputCode, noDelete, messageRan⟩ := systemRun_input acceptedSys
        have htrSys := systemRun_transient_empty acceptedSys
        have hAtIn : BlockTokenAt S c run.input.checkpoint.world.state wCur := by
          rw [stateEq]; exact hAt
        have rootsSys (root : TopLevel.Execution) (h : run.messageResult.execution? = some root) :
            RootEntry root ∧ ∀ item ∈ everywhere [executionDid root], TokenRecorded S₀ c item :=
          recordedRoot root h
        obtain ⟨hrest, hAtSet, _, hatOp⟩ := recordedMessage_token apart
          (by rw [inputBlock, ctxNoGas]) inputCode (by rw [stateEq, hAt.1]) htrSys messageRan
          rootsSys (noDelete manager) hw hAtIn
        exact ⟨hrest, hAtSet, hatOp⟩
      | requestCall ty address index =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        obtain ⟨run, hrun, hEq⟩ := Except.bind_eq_ok accepted
        cases hEq
        have acceptedSys := requestCall_native hrun
        obtain ⟨stateEq, inputBlock, inputCode, noDelete, messageRan⟩ := systemRun_input acceptedSys
        have htrSys := systemRun_transient_empty acceptedSys
        have hAtIn : BlockTokenAt S c run.input.checkpoint.world.state wCur := by
          rw [stateEq]; exact hAt
        have rootsSys (root : TopLevel.Execution) (h : run.messageResult.execution? = some root) :
            RootEntry root ∧ ∀ item ∈ everywhere [executionDid root], TokenRecorded S₀ c item :=
          recordedRoot root h
        obtain ⟨hrest, hAtSet, _, hatOp⟩ := recordedMessage_token apart
          (by rw [inputBlock, ctxNoGas]) inputCode (by rw [stateEq, hAt.1]) htrSys messageRan
          rootsSys (noDelete manager) hw hAtIn
        exact ⟨hrest, hAtSet, hatOp⟩
      | withdrawals ws index =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        cases accepted
        have hfold : BlockTokenAt S c (ws.foldl withdrawalStep before.state) wCur := by
          refine List.foldlRecOn (motive := fun s => BlockTokenAt S c s wCur) ws withdrawalStep hAt ?_
          intro s hs wd _
          have hprot : s.Protected manager := Or.inr (by change (s.getCode manager).size ≠ 0; rw [hs.1]; exact managerCode_size_ne)
          exact blockTokenAt_storage hs (code_addBalance managerCode_size_ne hs.1 wd.address _)
            (addBalance_storageUnchanged manager hprot wd.address _)
        exact ⟨hw, hfold, alongCalls_nil⟩
      | rewards cb reward credits =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        cases accepted
        have hprot0 : before.state.Protected manager :=
          Or.inr (by change (before.state.getCode manager).size ≠ 0; rw [hAt.1]; exact managerCode_size_ne)
        have h0 : BlockTokenAt S c (before.state.addBalance cb reward.toU256) wCur :=
          blockTokenAt_storage hAt (code_addBalance managerCode_size_ne hAt.1 cb _)
            (addBalance_storageUnchanged manager hprot0 cb _)
        have hfold : BlockTokenAt S c (creditAll credits (before.state.addBalance cb reward.toU256)) wCur := by
          unfold creditAll
          refine List.foldlRecOn (motive := fun s => BlockTokenAt S c s wCur) credits
            (fun s credit => s.addBalance credit.1 credit.2.toU256) h0 ?_
          intro s hs credit _
          have hprot : s.Protected manager := Or.inr (by change (s.getCode manager).size ≠ 0; rw [hs.1]; exact managerCode_size_ne)
          exact blockTokenAt_storage hs (code_addBalance managerCode_size_ne hs.1 credit.1 _)
            (addBalance_storageUnchanged manager hprot credit.1 _)
        exact ⟨hw, hfold, alongCalls_nil⟩
      | depositRequests =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        obtain ⟨_, _, hEq⟩ := Except.bind_eq_ok accepted
        cases hEq
        exact ⟨hw, hAt, alongCalls_nil⟩
      | buildAccessList =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        cases accepted
        exact ⟨hw, hAt, alongCalls_nil⟩
      | checkAccessListLimit =>
        simp only [Body.stepRecorded, Body.stepWith] at accepted
        obtain ⟨_, _, hEq⟩ := Except.bind_eq_ok accepted
        cases hEq
        exact ⟨hw, hAt, alongCalls_nil⟩
    obtain ⟨hrest, hAtNext, hatOp⟩ := hstep
    obtain ⟨hAtFin, hatRest⟩ := ih followed (fun r hr => rootsOK r (List.mem_cons_of_mem _ hr))
      (fun item seen => retained item (by
        rw [hItemsEq]
        exact mem_everywhere_append.mpr (Or.inr seen))) hrest hAtNext
    exact ⟨hAtFin, alongCalls_append hatOp hatRest⟩

private theorem recordedBlock_token {hist : History} (forks : UnderManagerForks hist)
    {c : Token} {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs)
    (honest : HonestInBlock manager c block)
    (initial : BlockTokenAt (S₀ ++ listed) c block.parent.state (stateWorld block.parent.state)) :
    let S := S₀ ++ listed
    BlockTokenAt S c block.post.state (stateWorld block.post.state) ∧
      TokenAlong S c 0 (blockDid block) := by
  intro S
  have ⟨⟨left', last, hwithin, hbalEnd⟩, _⟩ := honest
  have accepted := block.run_eq
  unfold Block.runBodyRecorded at accepted
  obtain ⟨decoded, _, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨⟨records, final⟩, executed, accepted⟩ := Except.bind_eq_ok accepted
  have bodyEq := (Except.ok.inj accepted).symm
  have postEq := block.post_state
  rw [bodyEq] at postEq
  change final.state = block.post.state at postEq
  have hdidEq : blockDid block = (records.filterMap Body.OperationResult.execution?).map executionDid := by
    rw [blockDid, Block.BodyRecord.executions, bodyEq]
  rw [hdidEq] at hwithin ⊢
  have noGas : (initBlockContext block.fork block.parent block.block.header).rules.stateGas = none :=
    forks.noStateGas block inHistory
  obtain ⟨hAtFin, hat⟩ := seededBody_token apart noGas executed
    (fun r hr root entered => RootEntry.ofBlock inHistory
      (List.mem_filterMap.mpr ⟨r, by rw [bodyEq]; exact hr, entered⟩))
    (fun item seen => tokenRecorded_of_block inHistory honest seeds (by rw [hdidEq]; exact seen))
    hwithin initial
  rw [postEq] at hAtFin
  obtain ⟨hcode, G, hrel, hle⟩ := hAtFin
  have hbalEnd' : (c.balance last manager : ℚ) ≤ (c.balance (stateWorld block.post.state) manager : ℚ) := by
    exact_mod_cast hbalEnd
  exact ⟨⟨hcode, G, hrel, le_trans hle hbalEnd'⟩, hat⟩

/-! ## 5. The invariant through the blocks, and the headline theorem -/

/-- Through the blocks after one at whose end the manager is fresh, while the token is honest: the
book is covered at each block's end, and the token invariant holds along the calls of each later
block. The seeds `S₀` hold what the manager hashed in the history, and may hold more: what it
hashes in a block in progress. -/
theorem blocks_token {hist : History} (forks : UnderManagerForks hist) {c : Token}
    {k n : Nat} (fresh : FreshAtBlockEnd hist k) (hhon : TokenHonest c hist (k + 1) n)
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres)) :
    let S := S₀ ++ listed
    ∀ m (hm : m < hist.runs.length), k ≤ m → m ≤ n →
      BlockTokenAt S c hist.runs[m].post.state (stateWorld hist.runs[m].post.state) ∧
        (k < m → TokenAlong S c 0 (blockDid hist.runs[m])) := by
  intro S
  have hApart : PreApart S := preApart_sub apart fun pre mem => List.mem_append_left _ mem
  obtain ⟨kIn, freshK⟩ := fresh
  have hBase : BlockTokenAt S c hist.runs[k].post.state (stateWorld hist.runs[k].post.state) := by
    refine ⟨freshK.1, emptyGhost, relOn_freshManager freshK hApart, ?_⟩
    rw [book_freshManager_zero freshK hApart c.addr]
    exact Nat.cast_nonneg _
  intro m hm hkm hmn
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨hBase, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
  | succ j hkj ih =>
    have hjIn : j < hist.runs.length := by omega
    obtain ⟨hPrev, -⟩ := ih hjIn (by omega)
    have hBdy := consecutive_block_boundary hist.isHistory j hm
    have hParent : BlockTokenAt S c hist.runs[j + 1].parent.state
        (stateWorld hist.runs[j + 1].parent.state) := by
      rw [← hBdy]
      exact hPrev
    have hHonJ : HonestInBlock manager c hist.runs[j + 1] := hhon (j + 1) hm (by omega) hmn
    obtain ⟨hPost, hat⟩ := recordedBlock_token forks seeds apart (List.getElem_mem hm) hHonJ hParent
    exact ⟨hPost, fun _ => hat⟩

/-- **The token invariant along the calls of a later block.** Under the history premises of
`v4_solvent_given_honesty` (the manager's forks, the manager fresh at the end of block `freshAt`,
the token honest towards the manager afterwards) and its hash premise for any listed preimages: in
a later block, every call that ran code, at any depth inside calls that succeeded, starts in a
world that satisfies `TokenState` for the amount its enclosing after-hook calls leave unposted, and with its
own amount still allowed when it is a `transfer` the manager sends. The headline reads this where
the manager is locked; inside a session it is read through `AlongCalls.of_mem_everywhere` and
`AlongCalls.of_mem`. -/
theorem v4_token_along_calls {hist : History} (forks : UnderManagerForks hist) {token : Token}
    {freshAt later : Nat} (fresh : FreshAtBlockEnd hist freshAt) (after : freshAt < later)
    (inHist : later < hist.runs.length) (honest : TokenHonest token hist (freshAt + 1) later)
    {listed : Finset Bytes} (apart : NoSlotCollision hist listed) :
    TokenAlong (managerHashed hist ++ listed.toList) token 0 (blockDid hist.runs[later]) :=
  (blocks_token forks fresh honest (fun _ h => h) (apart.preApart fun _ h => h) later inHist
    (Nat.le_of_lt after) (Nat.le_refl _)).2 after

/-- Native call-view proof of `Blanc.V4.Headline.v4_solvent_given_honesty`. -/
theorem v4_solvent_given_honesty_native : Blanc.V4.Headline.v4_solvent_given_honesty := by
  intro hist forks c k n w fresh hkn hobs hlock hhon holders positions hsep
  let L := listedPre c.addr holders positions
  let S := managerHashed hist ++ L.toList
  have hLS : ∀ x ∈ L, x ∈ S := fun x hx => List.mem_append_right _ (Finset.mem_toList.mpr hx)
  have hChain := blocks_token forks fresh hhon (fun _ h => h) (hsep.preApart fun _ h => h)
  cases hobs with
  | blockEnd inHist =>
    obtain ⟨⟨_, G, hrel, hle⟩, -⟩ := hChain n inHist (Nat.le_of_lt hkn) (Nat.le_refl _)
    have hob := obligations_le_book_on hLS hrel (fun x _ => tload_stateWorld_zero _ _)
    have hq : (Blanc.V4.obligations (stateWorld hist.runs[n].post.state) c.addr holders positions : ℚ) ≤
        (c.balance (stateWorld hist.runs[n].post.state) manager : ℚ) := le_trans hob hle
    exact_mod_cast hq
  | callStart inHist call inside after inBlock ranCode _ =>
    obtain ⟨-, hat⟩ := hChain n inHist (Nat.le_of_lt hkn) (Nat.le_refl _)
    obtain ⟨U, hcall, -⟩ := AlongCalls.of_mem_everywhere _ _ (hat hkn) call inside after inBlock
    obtain ⟨K, ⟨hlf, hlu, G, hrel, hle, -⟩, -⟩ := hcall ranCode
    have hob := obligations_le_book_on hLS hrel (hlf.lockedZero hlock)
    rw [hlu hlock, Int.cast_zero, add_zero] at hle
    have hK0 : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg _
    have hq : (Blanc.V4.obligations call.start c.addr holders positions : ℚ) ≤
        (c.balance call.start manager : ℚ) := by linarith
    exact_mod_cast hq

end Blanc.V4.Headline

