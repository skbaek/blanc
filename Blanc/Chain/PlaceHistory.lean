import Blanc.Chain.StorageCarry
import Blanc.Chain.PlaceCarry

/-!
# A property of one account's storage words through a history, from per-point obligations

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC proxy's slots). The history lift of
`PlaceCarry.place_carry_root`: a conditional copy of `StorageCarry`'s `op_carry`, `body_carry`,
`block_carry` and `isHistory_carry` in which the guard and the frame condition on each root may
use the property at the root's checkpoint. `StorageCarry` asks every committed frame of the
account to carry the property by itself; here the property is only known to hold at a frame's
start because it held at the root's checkpoint and at every earlier point (the place rules), so
each root's facts are taken given the property where the root is entered.

Two layers:

* `RootStep`: for a root entered with the members' codes and the property `P` of `b`'s storage at
  its checkpoint, the guard holds and `P` holds where the root settles. `history_root_carry`
  carries `P` from a seed through the history under `RootStep` for every root, and gives, for
  every root of the blocks from the seed on, the members' codes there and `P` at its checkpoint.
* `history_place_carry`: `RootStep` discharged by `place_carry_root` from `PlaceRules` and a
  frame predicate `Frm` admitted at every root given `Inv` at its checkpoint. The conclusion adds
  `Inv` before every committed instruction of each root's view.
-/

namespace Blanc.Chain.PlaceCarry

open Jaune Blanc.Chain Blanc.Chain.CallView

variable {A : List Address} {codeOf : Address → ByteArray} {b : Address} {P : Storage → Prop}

/-! ## 1. Where a root is entered -/

/-- **A root's checkpoint holds the operation's starting storage** of every account holding
contract code there. -/
theorem stepRun_root_checkpoint_storage {block : BlockContext} {code : ByteArray}
    {q next : Jaune.Body.InterimResult} {op : BodyOperation} {rec : Body.OperationResult}
    {root : TopLevel.Execution} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none) (hcode : q.state.getCode b = code)
    (h : Body.stepRecorded block q op = .ok (rec, next)) (hr : rec.execution? = some root) :
    (root.frame.checkpoint.world.state.get b).storage = (q.state.get b).storage := by
  have at_input : ∀ {input : TopLevel.Input} {run : TopLevel.Result},
      input.message.context.block.rules.stateGas = none →
      input.checkpoint.world.state.getCode b = code → TopLevel.run input = .ok run →
      run.execution? = some root →
      (root.frame.checkpoint.world.state.get b).storage = (input.checkpoint.world.state.get b).storage := by
    intro input run hn' hck htop hr'
    have contract : HoldsContractCode input.checkpoint.world b :=
      ⟨by change (input.checkpoint.world.state.getCode b).size ≠ 0; rw [hck]; exact hsize,
        by change ¬ isValidDelegation (input.checkpoint.world.state.getCode b); rw [hck]; exact hnd⟩
    rcases topLevel_settlement_storage contract hn' htop with ⟨hnone, _⟩ | ⟨root', hr'', _, hu, _⟩
    · rw [hnone] at hr'
      cases hr'
    · rw [hr'] at hr''
      cases hr''
      exact hu
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨_, prepared, hp, hentry, htop⟩ := transaction_run_input hrun
    obtain ⟨_, hb', hin, hinit⟩ := transaction_prepare_start hp
    have hck := (transaction_prepare_code hsize hcode hp).2.2
    have hpre := transaction_prepare_storageUnchanged (by rw [hcode]; exact hsize) hp
    rw [← hentry] at hb' hin hinit hck hpre
    have hn' : run.entry.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    rw [at_input hn' hck htop hr]
    exact hpre
  | systemCall addr d i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨data, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hstate, hb', hin, _, htop⟩ := systemRun_input (Except.mapError_eq_ok_iff.mp hsr)
    have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    have hck : sr.input.checkpoint.world.state.getCode b = code := by rw [hstate]; exact hcode
    rw [at_input hn' hck htop hr, hstate]
  | requestCall kind addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hstate, hb', hin, _, htop⟩ := systemRun_input (requestCall_native hsr)
    have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    have hck : sr.input.checkpoint.world.state.getCode b = code := by rw [hstate]; exact hcode
    rw [at_input hn' hck htop hr, hstate]
  | withdrawals ws i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    cases hr
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    cases hr
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    cases hr
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    cases hr
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    cases hr

/-! ## 2. The conditional carry -/

/-- **A root's step, given `P` where it is entered**: entered with the members' codes and `P` of
`b`'s storage at its checkpoint, the root is guarded and `P` holds where it settles. -/
def RootStep (A : List Address) (codeOf : Address → ByteArray) (b : Address) (P : Storage → Prop)
    (root : TopLevel.Execution) : Prop :=
  CodesAtRoot A codeOf root → P (root.frame.checkpoint.world.state.get b).storage →
    MemberGuarded A codeOf root.run.visits ∧ P ((settledWorld root).state.get b).storage

/-- What the carry says of a root: entered with the members' codes and `P` at its checkpoint. -/
def RootSeen (A : List Address) (codeOf : Address → ByteArray) (b : Address) (P : Storage → Prop)
    (root : TopLevel.Execution) : Prop :=
  CodesAtRoot A codeOf root ∧ P (root.frame.checkpoint.world.state.get b).storage

private theorem top_carry_of {input : TopLevel.Input} {run : TopLevel.Result} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : input.message.context.block.rules.stateGas = none)
    (hck : input.checkpoint.world.state.getCode b = code) (h : TopLevel.run input = .ok run)
    (hR : ∀ root, run.execution? = some root → P (root.frame.checkpoint.world.state.get b).storage →
      P ((settledWorld root).state.get b).storage) :
    P (input.checkpoint.world.state.get b).storage → P ((run.settlement input).state.get b).storage := by
  have contract : HoldsContractCode input.checkpoint.world b :=
    ⟨by change (input.checkpoint.world.state.getCode b).size ≠ 0; rw [hck]; exact hsize,
      by change ¬ isValidDelegation (input.checkpoint.world.state.getCode b); rw [hck]; exact hnd⟩
  intro hp
  rcases topLevel_settlement_storage contract hn h with ⟨_, hu⟩ | ⟨root, hr, _, hu, hset⟩
  · change ((run.settlement input).state.get b).storage = (input.checkpoint.world.state.get b).storage at hu
    rw [hu]
    exact hp
  · rw [hset]
    change (root.frame.checkpoint.world.state.get b).storage =
      (input.checkpoint.world.state.get b).storage at hu
    exact hR root hr (by rw [hu]; exact hp)

private theorem foldl_credit_storage' {α : Type} (f : α → Address) (v : α → U256) {code : ByteArray}
    (hsize : code.size ≠ 0) :
    ∀ (xs : List α) (s : State), s.getCode b = code →
      (xs.foldl (fun acc x => acc.addBalance (f x) (v x)) s).getCode b = code ∧
        StorageUnchanged b s (xs.foldl (fun acc x => acc.addBalance (f x) (v x)) s)
  | [], s, hc => ⟨hc, StorageUnchanged.refl b s⟩
  | x :: xs, s, hc => by
    have h1 := code_addBalance hsize hc (f x) (v x)
    have hs1 := addBalance_storageUnchanged b
      (Or.inr (by change (s.getCode b).size ≠ 0; rw [hc]; exact hsize)) (f x) (v x)
    obtain ⟨h2, hs2⟩ := foldl_credit_storage' f v hsize xs _ h1
    exact ⟨h2, hs1.trans hs2⟩

/-- **A body operation carries `P`**, given `RootStep` on its root; its root is seen. -/
theorem op_carry_of (hm : MemberCodes A codeOf) (hb : b ∈ A) {block : BlockContext}
    {q next : Jaune.Body.InterimResult} {op : BodyOperation} {rec : Body.OperationResult}
    (hn : block.rules.stateGas = none) (hc : CodesHeld A codeOf q.state)
    (h : Body.stepRecorded block q op = .ok (rec, next))
    (hR : ∀ root, rec.execution? = some root → RootStep A codeOf b P root)
    (hp0 : P (q.state.get b).storage) :
    CodesHeld A codeOf next.state ∧ P (next.state.get b).storage ∧
      ∀ root, rec.execution? = some root → RootSeen A codeOf b P root := by
  have hsize := hm.size_ne b hb
  have hnd := hm.not_designator b hb
  have hroots : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root :=
    fun root hr c hcA => stepRun_root_code (hm.size_ne c hcA) (hm.not_designator c hcA) hn (hc c hcA) h hr
  have hroot : ∀ root, rec.execution? = some root → RootCodeAt root b (codeOf b) :=
    fun root hr => hroots root hr b hb
  have hseen : ∀ root, rec.execution? = some root → RootSeen A codeOf b P root := fun root hr =>
    ⟨hroots root hr, by
      rw [stepRun_root_checkpoint_storage hsize hnd hn (hc b hb) h hr]
      exact hp0⟩
  have hg : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits := fun root hr hca =>
    (hR root hr hca (hseen root hr).2).1
  have hR' : ∀ root, rec.execution? = some root → P (root.frame.checkpoint.world.state.get b).storage →
      P ((settledWorld root).state.get b).storage := fun root hr hp =>
    (hR root hr (hroots root hr) hp).2
  refine ⟨(stepRun_member_codes hm hn hc h hg).1, ?_, hseen⟩
  rw [stepRecorded_opAfter h]
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨_, prepared, hp, hentry, htop⟩ := transaction_run_input hrun
    obtain ⟨_, hb', hin, hinit⟩ := transaction_prepare_start hp
    have hck := (transaction_prepare_code hsize (hc b hb) hp).2.2
    have hpre := transaction_prepare_storageUnchanged (by rw [hc b hb]; exact hsize) hp
    rw [← hentry] at hb' hin hinit hck hpre
    have hn' : run.entry.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    obtain ⟨hset, hdel⟩ := topLevel_settlement_code_noDeletion hsize hnd hn' hin hck (hinit b) htop
      (fun root hr => root_noSelfdestruct hm (hroots root hr) (hg root hr (hroots root hr)) hb)
    have hfin := txSettledState_storageUnchanged hsize hn' hset hdel
    change P (run.state.get b).storage
    rw [← txSettledState_of_run hrun]
    change ((txSettledState run).get b).storage =
      ((run.messageResult.settlement run.entry).state.get b).storage at hfin
    rw [hfin]
    exact top_carry_of hsize hnd hn' hck htop hR' (by
      change (run.entry.checkpoint.world.state.get b).storage = (q.state.get b).storage at hpre
      rw [hpre]
      exact hp0)
  | systemCall addr d i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨data, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hstate, hb', hin, _, htop⟩ := systemRun_input (Except.mapError_eq_ok_iff.mp hr)
    have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    have hck : sr.input.checkpoint.world.state.getCode b = codeOf b := by rw [hstate]; exact hc b hb
    exact top_carry_of hsize hnd hn' hck htop hR' (by rw [hstate]; exact hp0)
  | requestCall kind addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hstate, hb', hin, _, htop⟩ := systemRun_input (requestCall_native hr)
    have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    have hck : sr.input.checkpoint.world.state.getCode b = codeOf b := by rw [hstate]; exact hc b hb
    exact top_carry_of hsize hnd hn' hck htop hR' (by rw [hstate]; exact hp0)
  | withdrawals ws i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    have hu := (foldl_credit_storage' (fun wd : Withdrawal => wd.address)
      (fun wd => wd.amount * (10 ^ 9).toU256) hsize ws q.state (hc b hb)).2
    change ((processWithdrawalsState q.state ws).get b).storage = (q.state.get b).storage at hu
    change P ((processWithdrawalsState q.state ws).get b).storage
    rw [hu]
    exact hp0
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    have h1 := code_addBalance hsize (hc b hb) cb reward.toU256
    have hs1 := addBalance_storageUnchanged b
      (Or.inr (by change (q.state.getCode b).size ≠ 0; rw [hc b hb]; exact hsize)) cb reward.toU256
    have hu := (foldl_credit_storage' (fun c : Address × Nat => c.1) (fun c => c.2.toU256) hsize
      credits _ h1).2
    change ((creditAll credits (q.state.addBalance cb reward.toU256)).get b).storage =
      ((q.state.addBalance cb reward.toU256).get b).storage at hu
    change P ((creditAll credits (q.state.addBalance cb reward.toU256)).get b).storage
    change ((q.state.addBalance cb reward.toU256).get b).storage = (q.state.get b).storage at hs1
    rw [hu, hs1]
    exact hp0
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact hp0
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact hp0
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact hp0

/-- **A body carries `P`**, given `RootStep` on its roots; each root is seen. -/
theorem body_carry_of (hm : MemberCodes A codeOf) (hb : b ∈ A) {block : BlockContext}
    {q : Jaune.Body.InterimResult} {ops : List BodyOperation} {res : Body.RecordedResult}
    (hn : block.rules.stateGas = none) (hc : CodesHeld A codeOf q.state)
    (h : Body.runRecorded block q ops = .ok res)
    (hR : ∀ root ∈ res.records.filterMap Body.OperationResult.execution?, RootStep A codeOf b P root)
    (hp0 : P (q.state.get b).storage) :
    CodesHeld A codeOf res.final.state ∧ P (res.final.state.get b).storage ∧
      ∀ root ∈ res.records.filterMap Body.OperationResult.execution?, RootSeen A codeOf b P root := by
  induction ops generalizing q res with
  | nil =>
    cases h
    exact ⟨hc, hp0, fun _ hr => (nomatch hr)⟩
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    have hhead := List.mem_cons_self (a := rec) (l := tail)
    have tailOf {root : TopLevel.Execution}
        (hr : root ∈ tail.filterMap Body.OperationResult.execution?) :
        root ∈ (rec :: tail).filterMap Body.OperationResult.execution? := by
      obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.mp hr
      exact List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxr⟩
    obtain ⟨hc1, hp1, hs1⟩ := op_carry_of hm hb hn hc hstep
      (fun root hr => hR root (List.mem_filterMap.mpr ⟨rec, hhead, hr⟩)) hp0
    obtain ⟨hc2, hp2, hs2⟩ := ih (res := ⟨tail, endPrefix⟩) hc1 hbody
      (fun root hr => hR root (tailOf hr)) hp1
    refine ⟨hc2, hp2, fun root hr => ?_⟩
    obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.mp hr
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs1 root hxr
    · exact hs2 root (List.mem_filterMap.mpr ⟨x, hx, hxr⟩)

/-- **A block carries `P`**, given `RootStep` on its roots; each root is seen. -/
theorem block_carry_of (hm : MemberCodes A codeOf) (hb : b ∈ A) {cfg : ChainConfig} (r : Block.Run cfg)
    (hf : HistoryFork r.fork) (hc : CodesHeld A codeOf r.parent.state)
    (hR : ∀ root ∈ r.body.executions, RootStep A codeOf b P root)
    (hp0 : P (r.parent.state.get b).storage) :
    CodesHeld A codeOf r.post.state ∧ P (r.post.state.get b).storage ∧
      ∀ root ∈ r.body.executions, RootSeen A codeOf b P root := by
  have hb' := r.run_eq
  unfold Block.runBodyRecorded at hb'
  obtain ⟨_, _, hb'⟩ := Except.bind_eq_ok hb'
  obtain ⟨⟨records, final⟩, hbody, hb'⟩ := Except.bind_eq_ok hb'
  have hr := (Except.ok.inj hb').symm
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf
  have hstate := r.post_state
  have hR' : ∀ root ∈ r.body.executions, RootStep A codeOf b P root := hR
  change CodesHeld A codeOf r.post.state ∧ P (r.post.state.get b).storage ∧
      ∀ root ∈ r.body.executions, RootSeen A codeOf b P root
  rw [hr] at hstate hR' ⊢
  rw [← hstate]
  exact body_carry_of (res := ⟨records, final⟩) hm hb hn hc hbody hR' hp0

private theorem isHistory_carry_of (hm : MemberCodes A codeOf) (hb : b ∈ A) {cfg : ChainConfig}
    {start now : BlockChain} {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now)
    (covered : ∀ r ∈ runs, HistoryFork r.fork) (k : Nat)
    (hR : ∀ i r, runs[i]? = some r → k ≤ i → ∀ root ∈ r.body.executions, RootStep A codeOf b P root)
    (h0 : k = 0 → CodesHeld A codeOf start.state ∧ P (start.state.get b).storage)
    (hs : ∀ i r, runs[i]? = some r → i + 1 = k →
      CodesHeld A codeOf r.post.state ∧ P (r.post.state.get b).storage) :
    (∀ i r, runs[i]? = some r → k ≤ i → P (r.post.state.get b).storage ∧
        ∀ root ∈ r.body.executions, RootSeen A codeOf b P root) ∧
      (k ≤ runs.length → CodesHeld A codeOf now.state ∧ P (now.state.get b).storage) := by
  induction h with
  | refl =>
    refine ⟨fun _ _ h => (by rw [List.getElem?_nil] at h; cases h), fun hk => h0 ?_⟩
    rw [List.length_nil] at hk
    omega
  | @step runs last hpre ih =>
    have lift : ∀ i r, runs[i]? = some r → (runs ++ [last])[i]? = some r := fun i r hi => by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
      exact hi
    have hlastIdx : (runs ++ [last])[runs.length]? = some last := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have hlast := List.mem_append_right runs (List.mem_singleton_self last)
    obtain ⟨hposts, hnow⟩ := ih (fun r hr => covered r (List.mem_append_left _ hr))
      (fun i r hi hk => hR i r (lift i r hi) hk) (fun i r hi hk => hs i r (lift i r hi) hk)
    have hblock : k ≤ runs.length → CodesHeld A codeOf last.post.state ∧
        P (last.post.state.get b).storage ∧ ∀ root ∈ last.body.executions, RootSeen A codeOf b P root :=
      fun hle => by
        obtain ⟨hc, hp⟩ := hnow hle
        exact block_carry_of hm hb last (covered last hlast) hc (hR runs.length last hlastIdx hle) hp
    have hpost : k ≤ runs.length + 1 →
        CodesHeld A codeOf last.post.state ∧ P (last.post.state.get b).storage := fun hk => by
      rcases Nat.lt_or_ge runs.length k with hlt | hle
      · exact hs runs.length last hlastIdx (by omega)
      · exact ⟨(hblock hle).1, (hblock hle).2.1⟩
    refine ⟨fun i r hi hk => ?_,
      fun hk => hpost (by rw [List.length_append, List.length_singleton] at hk; exact hk)⟩
    rcases Nat.lt_or_ge i runs.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hi
      exact hposts i r hi hk
    · rw [List.getElem?_append_right hge] at hi
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · rw [← heq, Nat.sub_self] at hi
        cases hi
        exact (hblock (by omega)).2
      · rw [List.getElem?_eq_none (by rw [List.length_singleton]; omega)] at hi
        cases hi

/-- **`P` of a member's storage through a history, root by root.** Under the forks without state
gas, with the members' codes and `P` of `b`'s storage at the seed (the history's start, `k = 0`, or
the end of block `k - 1`), and `RootStep` for every root of the blocks from `k` on (given the
members' codes and `P` where it is entered: guarded, and `P` where it settles): `P` holds at the
end of every block from `k` on, each of their roots is entered with the members' codes and `P`
at its checkpoint, and `P` holds where the history ends. -/
theorem history_root_carry (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hb : b ∈ A) (k : Nat)
    (hR : ∀ i r, hist.runs[i]? = some r → k ≤ i → ∀ root ∈ r.body.executions,
      RootStep A codeOf b P root)
    (h0 : k = 0 → CodesHeld A codeOf hist.start.state ∧ P (hist.start.state.get b).storage)
    (hs : ∀ i r, hist.runs[i]? = some r → i + 1 = k →
      CodesHeld A codeOf r.post.state ∧ P (r.post.state.get b).storage) :
    (∀ i r, hist.runs[i]? = some r → k ≤ i → P (r.post.state.get b).storage ∧
        ∀ root ∈ r.body.executions, RootSeen A codeOf b P root) ∧
      (k ≤ hist.runs.length → P (hist.now.state.get b).storage) := by
  obtain ⟨h1, h2⟩ := isHistory_carry_of hm hb hist.isHistory hcov k hR h0 hs
  exact ⟨h1, fun hk => (h2 hk).2⟩

/-! ## 3. From the place rules -/

/-- The property of `b`'s storage that `Inv` of its words gives. -/
def WordsHold (Inv : (U256 → U256) → Prop) (s : Storage) : Prop := Inv fun k => s.get k

theorem wordsHold_iff {Inv : (U256 → U256) → Prop} (w : World) :
    WordsHold Inv (w.state.get b).storage ↔ Inv (wordsOf b w) := Iff.rfl

/-- **`Inv` of a member's words through a history, from per-point obligations.** Under the forks
without state gas, with the members' codes and `Inv` of `b`'s words at the seed: if, for every
root of the blocks from `k` on entered with the members' codes and `Inv` at its checkpoint, the
root is guarded (`MemberGuarded`), its frame is admitted by `Frm`, and the place rules hold for
`Frm` (every `SSTORE` into `b` keeps `Inv` given `Inv` so far, no frame running as `b`
self-destructs, `Frm` passes to committed children), then `Inv` holds at the end of every block
from `k` on, at every such root's checkpoint and before every committed instruction of its view,
and where the history ends. The rules and `Frm` may depend on the root. -/
theorem history_place_carry (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hb : b ∈ A) {Inv : (U256 → U256) → Prop} (k : Nat)
    (Frm : TopLevel.Execution → Frame.Run.Node → Prop)
    (hroot : ∀ i r, hist.runs[i]? = some r → k ≤ i → ∀ root ∈ r.body.executions,
      CodesAtRoot A codeOf root → Inv (wordsOf b root.frame.checkpoint.world) →
      MemberGuarded A codeOf root.run.visits ∧ PlaceRules b Inv (Frm root) ∧
        Frm root (rootNode root))
    (h0 : k = 0 → CodesHeld A codeOf hist.start.state ∧ WordsHold Inv (hist.start.state.get b).storage)
    (hs : ∀ i r, hist.runs[i]? = some r → i + 1 = k →
      CodesHeld A codeOf r.post.state ∧ WordsHold Inv (r.post.state.get b).storage) :
    (∀ i r, hist.runs[i]? = some r → k ≤ i → WordsHold Inv (r.post.state.get b).storage ∧
        ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root ∧
          Inv (wordsOf b root.frame.checkpoint.world) ∧
          ∀ x, Item.step x ∈ everywhere [executionDid root] → Inv (wordsOf b x.state.world)) ∧
      (k ≤ hist.runs.length → WordsHold Inv (hist.now.state.get b).storage) := by
  have hC := hm.size_ne b hb
  have step : ∀ i r, hist.runs[i]? = some r → k ≤ i → ∀ root ∈ r.body.executions,
      CodesAtRoot A codeOf root → Inv (wordsOf b root.frame.checkpoint.world) →
      MemberGuarded A codeOf root.run.visits ∧ Inv (wordsOf b (settledWorld root)) ∧
        ∀ x, Item.step x ∈ everywhere [executionDid root] → Inv (wordsOf b x.state.world) :=
    fun i r hr hk root hrt hca hinv => by
      obtain ⟨hg, rules, frm⟩ := hroot i r hr hk root hrt hca hinv
      obtain ⟨settled, seen⟩ := place_carry_root rules hC root (hca b hb) frm hinv
      exact ⟨hg, settled, seen⟩
  obtain ⟨h1, h2⟩ := history_root_carry (P := WordsHold Inv) hist hcov hm hb k
    (fun i r hr hk root hrt hca hp => ⟨(step i r hr hk root hrt hca hp).1, (step i r hr hk root hrt hca hp).2.1⟩)
    h0 hs
  refine ⟨fun i r hr hk => ⟨(h1 i r hr hk).1, fun root hrt => ?_⟩, h2⟩
  obtain ⟨hca, hp⟩ := (h1 i r hr hk).2 root hrt
  exact ⟨hca, hp, (step i r hr hk root hrt hca hp).2.2⟩

end Blanc.Chain.PlaceCarry
