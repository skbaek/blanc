import Blanc.Composition.Lift.UniswapV4.PositionManager.GasUnsubscribe

/-!
# How `unsubscribe(uint256)` ends: its final world and its gas

`GasUnsubscribe.unsubscribe_run` says the frame of `unsubscribe(t)` stops with empty output. This
module names what it stops with, branch by branch:

* without code at the subscriber, or when the bounded `notifyUnsubscribe(t)` call fails (revert or
  exceptional halt, out of gas included), the frame ends in `world2`: the subscriber flag cleared
  in `positionInfo[t]` and the subscriber's address cleared in `_subscriber[t]`
  (`world2_subscriber`, `world2_info`), nothing else written;
* when the notification succeeds, the frame ends in the world the subscriber's frame returned,
  which started from `world2` (`NotifyAfter`);
* either way the frame spends at most `230000` gas (`unsubscribe_runEnds`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie managerWord)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {v : Vals}

/-! ### The cleared words -/

/-- In `world2` the subscriber slot `_subscriber[t]` holds the read word with its address
cleared. -/
theorem world2_subscriber (W : World) (ctx : CallContext) (v : Vals) :
    (Jaune.State.get (world2 W ctx v).state ctx.recipient).storage.get (keccakTwoWords v.t 0x7) =
      U256.and 0xffffffffffffffffffffffff0000000000000000000000000000000000000000 v.sw2 := by
  unfold world2 sstoreWorld
  dsimp only
  rw [State.setStorageValue_get_self]
  exact Storage.get_set_self _ _ _

/-- In `world2` the position's info word `positionInfo[t]` holds the read word with its low byte
(the subscriber flag) cleared, when the two slots differ. -/
theorem world2_info (W : World) (ctx : CallContext) (v : Vals)
    (apart : keccakTwoWords v.t 0x9 ≠ keccakTwoWords v.t 0x7) :
    (Jaune.State.get (world2 W ctx v).state ctx.recipient).storage.get (keccakTwoWords v.t 0x9) =
      U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 v.info := by
  unfold world2 world1 sstoreWorld
  dsimp only
  rw [State.setStorageValue_get_self, Storage.get_set_ne _ (Ne.symm apart),
    State.setStorageValue_get_self]
  exact Storage.get_set_self _ _ _

/-! ### The notification's after-world -/

/-- **How the notification leaves the world.** The world `Wf` the position manager continues in
after the code test and the notification, started from `W2`: `W2` itself (no code at the
subscriber, or the notification failed and its writes were undone), or the world a successful
frame at the subscriber's address returned, a frame sent by `sender` to the subscriber and
started from `W2`. -/
def NotifyAfter (W2 : World) (sender a : Address) (Wf : World) : Prop :=
  Wf = W2 ∨ ∃ (f : Frame) (output : Bytes) (gas : Nat) (meter : StateGasMeter) (sub : Substate)
    (trail : Trail), f.message.target = some a ∧ f.message.context.caller = sender ∧
      f.message.context.recipient = a ∧ f.checkpoint.world = W2 ∧
      Frame.ChildResult f (.ok (.success output gas meter Wf sub trail))

/-- A successful notification resumes the position manager in the world the subscriber's frame
returned, with a `1`. -/
theorem notify_successWorld {s : Frame.State} {W2 : World} {m1 : Memory} {Gr grant access : Nat}
    {output : Bytes} {childGas : Nat} {meter : StateGasMeter} {after : World} {sub : Substate}
    {trail : Trail} (fork : WalkRules ctx.block.fork) (size1 : m1.size = 192)
    (h : Sh W2 s (callStack v) (tm8 m1 v) Gr 0) :
    ∃ resumed, resumeCaller ctx.block.rules (notifyChild ctx s v m1 grant access)
      ⟨.call (0xa0 : U256).toNat (0 : U256).toNat, false⟩
        (.ok (.success output childGas meter after sub trail)) = .ok resumed ∧
      Sh after resumed [0x1, 0xa0, v.t, v.subWord, 0x20, 0xad0b27fb] (tm8 m1 v)
        (Gr - (grant + access) + childGas) 0 := by
  let child := notifyChild ctx s v m1 grant access
  let pending : Pending := ⟨.call (0xa0 : U256).toNat (0 : U256).toNat, false⟩
  let saved := child.checkpoint
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : saved.machine.stack.length < 1024 := by
    change ([0xa0, v.t, v.subWord, 0x20, 0xad0b27fb] : List U256).length < 1024
    simp only [List.length_cons, List.length_nil]
    omega
  have savedMemory : saved.machine.memory = tm8 m1 v := by
    change s.machine.memory.extends _ = _
    rw [h.memory]
    exact extends_of_inside (by rw [tm8_size m1 v size1]; decide)
  have savedGas : saved.machine.gasLeft = Gr - (grant + access) := by
    change s.machine.gasLeft - (grant + access) = _
    rw [h.gas, Nat.sub_zero]
  have resumedOK := resume_success ctx.block.rules pending saved output childGas meter after sub
    trail fits (by rw [noStateGas]; intro impossible; cases impossible)
  refine ⟨resumedState ctx.block.rules pending saved
    (.success output childGas meter after sub trail), ?_, ?_⟩
  · show resumeCaller ctx.block.rules child pending
      (.ok (.success output childGas meter after sub trail)) = _
    simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint
      (.success output childGas meter after sub trail) = _ from resumedOK]
    rfl
  · dsimp only [resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    refine ⟨rfl, ?_, ?_, Nat.zero_le _, rfl⟩
    · exact savedMemory
    · change saved.machine.gasLeft + childGas = _
      rw [savedGas, Nat.sub_zero]

/-- **A call that returned, then a stretch keeping `Q`, with the world after the call**: as
`reachKeeps_spawn`, the call comes first, as the child's item (`ChildCall`), listed with the world
`s'` the caller resumed in. -/
theorem reachKeeps_spawnAfter {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {x : Except Fault Frame.Result} {res : Frame.Result} {s' : Frame.State}
    {Q : List Blanc.Chain.CallView.Item → Prop}
    (hs : step r = .ok (.spawn child pending pc)) (hres : Frame.ChildResult child x)
    (hx : x = .ok res)
    (resumed : resumeCaller r.context.block.rules child pending (.ok res) = .ok s')
    (rest : ReachKeeps ⟨pc, r.context, s'⟩ Q P) :
    ReachKeeps r (fun L => ∃ made inside L', L = .call made inside s'.world :: L' ∧
      ChildCall r.context child made inside ∧ Q L') P := by
  cases hres with
  | done he' =>
    subst hx
    exact (ReachKeeps.done hs he' resumed rest).mono (fun _ ⟨L', hL, hq⟩ =>
      ⟨_, _, L', hL, ⟨rfl, rfl, .inl ⟨rfl, he', rfl, rfl⟩⟩, hq⟩) fun _ h => h
  | @ran cr he' =>
    obtain ⟨run⟩ := Frame.Run.nonempty cr
    exact (ReachKeeps.ran hs he' run (by rw [hx]; exact resumed) rest).mono (fun _ ⟨L', hL, hq⟩ =>
      ⟨_, _, L', hL, ⟨rfl, rfl, .inr ⟨rfl, cr, _, run, he', rfl, rfl, rfl⟩⟩, hq⟩) fun _ h => h

/-- **The notification starts where the `CALL` stands**: its item's world is the caller's, the
call carrying no value. -/
theorem notify_start {s : Frame.State} {W2 : World} {m1 : Memory} {grant access : Nat}
    {made : Blanc.Chain.CallView.Call} {inside : List Blanc.Chain.CallView.Item}
    (hw : s.world = W2) (c : ChildCall ctx (notifyChild ctx s v m1 grant access) made inside) :
    made.start = W2 := by
  let f := notifyChild ctx s v m1 grant access
  have entered : f.enteredWorld = f.checkpoint.world := by
    unfold Frame.enteredWorld
    rfl
  have transfer : f.message.transfer f.checkpoint.world = .ok f.checkpoint.world := by
    unfold Message.transfer
    exact ite_eq_right fun h => h.2 rfl
  have checkpoint : f.checkpoint.world = W2 := hw
  obtain ⟨_, _, item⟩ := c
  rcases item with ⟨_, _, start, _⟩ | ⟨_, cr, _, _, ent, start, _, _⟩
  · exact start.trans (entered.trans checkpoint)
  · have moved := (Blanc.Chain.enter_call_world (f := f) rfl).1 cr ent
    rw [transfer] at moved
    exact start.trans ((Except.ok.inj moved).symm.trans checkpoint)

/-- **From the notification to the stop, with the world and the gas.** As `notify_toStop`: the
position manager reaches the `STOP` at `0x21` in a world `Wf` that `NotifyAfter` names, having
spent at most `157000` gas from the `CALL` on; the one call made on the way is the notification
(`NotifyMade`), starting in `W2` and listed with `Wf` as the world after it. -/
theorem notify_toStopEnds {s : Frame.State} {W2 : World} {m1 : Memory} {Gr : Nat}
    (R : Req ctx v) (notStatic : ctx.isStatic = false) (size1 : m1.size = 192)
    (h : Sh W2 s (callStack v) (tm8 m1 v) Gr 0)
    (depth : ctx.depthLeft ≠ 0) (returns : ∀ a, SubscriberReturns a)
    (gas : 157000 ≤ Gr) :
    ∃ Wf, NotifyAfter W2 ctx.recipient v.subWord.toAddress Wf ∧
      ReachKeeps ⟨0x326a, ctx, s⟩ (fun L => ∃ made inside, L = [.call made inside Wf] ∧
          NotifyMade ctx v made inside ∧ made.start = W2)
        fun r => r.pc = 0x21 ∧ r.context = ctx ∧
          ∃ m Gf, Gr ≤ Gf + 157000 ∧ Sh Wf r.state [0xad0b27fb] m Gf 0 := by
  have hc := R.code
  have fork := R.fork
  obtain ⟨access, grant, bounded, capped, fits, spawn⟩ :=
    notify_step hc fork h size1 depth (by omega)
  obtain ⟨x, hx⟩ : ∃ x, Frame.ChildResult (notifyChild ctx s v m1 grant access) x := by
    cases he : enter (notifyChild ctx s v m1 grant access) with
    | done res => exact ⟨res, .done he⟩
    | run cr => exact ⟨_, .ran he⟩
  obtain ⟨res, hres⟩ := returns _ _ _ _ _ x spawn rfl (forks_gas _ fork).2 hx
  have listed : ∀ (s' : Frame.State) (Wf : World), s'.world = Wf → ∀ L,
      (∃ made inside L', L = .call made inside s'.world :: L' ∧
        ChildCall ctx (notifyChild ctx s v m1 grant access) made inside ∧
        Blanc.Chain.CallView.CallsAre L' []) →
      ∃ made inside, L = [.call made inside Wf] ∧ NotifyMade ctx v made inside ∧
        made.start = W2 := by
    rintro s' Wf rfl L ⟨made, inside, L', rfl, c, free⟩
    cases L' with
    | nil => exact ⟨made, inside, rfl, ⟨s, m1, grant, access, c⟩, notify_start h.world c⟩
    | cons i L' => cases i <;> exact free.elim
  cases hf : res.failed
  · cases res with
    | success output childGas meter after sub trail =>
      obtain ⟨resumed, returned, hr⟩ := notify_successWorld (grant := grant) (access := access)
        (output := output) (childGas := childGas) (meter := meter) (after := after) (sub := sub)
        (trail := trail) fork size1 h
      refine ⟨after, Or.inr ⟨notifyChild ctx s v m1 grant access, output, childGas, meter, sub,
        trail, rfl, rfl, rfl, h.world, ?_⟩, ?_⟩
      · rw [← hres]
        exact hx
      refine (reachKeeps_spawnAfter spawn hx hres returned (Reach.keeps ?_)).mono
        (listed resumed after hr.world) fun _ k => k
      refine notifyOk_walk R size1 hr (by omega) fun s1 h1 => ?_
      refine (logStop hc notStatic (h1.regas (G' := Gr - (grant + access) + childGas - 197)
        (c' := 0) (by omega) (by omega)) (by omega)).mono fun r ⟨a, b, c⟩ => ⟨a, b, ?_⟩
      exact ⟨_, Gr - (grant + access) + childGas - 197 - 1509, by omega,
        c.regas (by omega) (by omega)⟩
    | revert => exact absurd hf (by simp only [Frame.Result.failed]; decide)
    | halt => exact absurd hf (by simp only [Frame.Result.failed]; decide)
  · obtain ⟨resumed, returned, hr⟩ := notify_failure (grant := grant) (access := access)
      fork size1 h hf
    refine ⟨W2, Or.inl rfl, ?_⟩
    refine (reachKeeps_spawnAfter spawn hx hres returned (Reach.keeps ?_)).mono
      (listed resumed W2 hr.world) fun _ k => k
    refine notifyFail_walk R hr (by omega) fun s1 h1 => ?_
    refine (logStop hc notStatic (h1.regas (G' := Gr - (grant + access) + res.gasLeft - 36)
      (c' := 0) (by omega) (by omega)) (by omega)).mono fun r ⟨a, b, c⟩ => ⟨a, b, ?_⟩
    exact ⟨_, Gr - (grant + access) + res.gasLeft - 36 - 1509, by omega,
      c.regas (by omega) (by omega)⟩

/-- **What `unsubscribe(t)`'s frame called**, at its own level: the PoolManager's lock query
(`LockQuery`), then, when the subscriber has code, its `notifyUnsubscribe` (`NotifyMade`). -/
def UnsubscribeCalls (ctx : CallContext) (v : Vals) (L : List Blanc.Chain.CallView.Item) : Prop :=
  Blanc.Chain.CallView.CallsAre L [LockQuery ctx, NotifyMade ctx v] ∨
    Blanc.Chain.CallView.CallsAre L [LockQuery ctx]

/-- **`unsubscribe(t)` runs to its `STOP`, in the world `NotifyAfter` names.** Under the
premises of `unsubscribe_run`, the frame stops with empty output, having spent at most `230000`
gas, in a world that is `world2` (both words cleared) or the world a successful notification of
the subscriber returned from `world2`; what its run called is `UnsubscribeCalls`. The world it
stops in is `world2` itself, or the world listed after the notification it made, which started in
`world2`. -/
theorem unsubscribe_runEnds {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v)
    (F : Facts v) (A : IsHolder v ∨ IsApproved v ∨ IsOperator v)
    (Re : Reads1 (world1 W ctx v) ctx v) (notStatic : ctx.isStatic = false)
    (hcd : ctx.calldata.length = 36) (hsel : SelectorIs ctx.calldata)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0)
    (lock : (W.transientStorage.getD managerWord.toAddress .empty).get lockSlot = v.unl)
    (returns : ∀ a, SubscriberReturns a)
    (h : Sh W s [] Memory.empty G 0) (gas : 230000 ≤ G) (width : G < 2 ^ 256) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      UnsubscribeCalls ctx v (Blanc.Chain.CallView.calls (Blanc.Chain.CallView.tried run)) ∧
      G ≤ out.machine.gasLeft + 230000 ∧
      NotifyAfter (world2 W ctx v) ctx.recipient v.subWord.toAddress out.world ∧
      (out.world = world2 W ctx v ∨ ∃ made inside,
        .call made inside out.world ∈ Blanc.Chain.CallView.calls (Blanc.Chain.CallView.tried run) ∧
        NotifyMade ctx v made inside ∧ made.start = world2 W ctx v) := by
  have hc := R.code
  -- What the stretch from the approval check to the `STOP` calls, given the world it stops in.
  let Q2 (Wf : World) (L : List Blanc.Chain.CallView.Item) : Prop :=
    (∃ made inside, L = [.call made inside Wf] ∧ NotifyMade ctx v made inside ∧
      made.start = world2 W ctx v) ∨ (L = [] ∧ Wf = world2 W ctx v)
  let P2 (Wf : World) (r : Frame.Running) : Prop :=
    r.pc = 0x21 ∧ r.context = ctx ∧ G ≤ r.state.machine.gasLeft + 230000 ∧
      NotifyAfter (world2 W ctx v) ctx.recipient v.subWord.toAddress r.state.world ∧
      r.state.world = Wf
  obtain ⟨m, p, hp, hm⟩ := toApproved R Rd F A hcd hsel installed depth lock h (by omega) width
  have second : ∃ Wf, ReachKeeps m (Q2 Wf) (P2 Wf) := by
    obtain ⟨pc, context, s1⟩ := m
    obtain ⟨hpc, hctx, m1, Gr, size1, free1, lo, up, h1⟩ := hm
    change pc = 0x1c70 at hpc
    change context = ctx at hctx
    subst pc context
    suffices mid : Reach ⟨0x1c70, ctx, s1⟩ fun q => ∃ Wf, ReachKeeps q (Q2 Wf) (P2 Wf) by
      obtain ⟨q, ⟨path⟩, Wf, hq⟩ := mid
      exact ⟨Wf, ReachKeeps.prefix path hq⟩
    refine (toCodeCheck R Rd F Re notStatic size1 h1 (by omega)).trans ?_
    rintro ⟨pc, context, s2⟩ ⟨hpc, hctx, Gq, lo2, up2, h2⟩
    change pc = 0x31ce at hpc
    change context = ctx at hctx
    subst pc context
    refine toNotify R size1 free1 h2 (by omega) (by omega) ?_ ?_
    · intro s3 Gr3 lo3 _ _ h3
      refine Reach.here ?_
      obtain ⟨Wf, after, walk⟩ := notify_toStopEnds R notStatic size1 h3 depth returns (by omega)
      refine ⟨Wf, walk.mono (fun _ n => .inl n) fun r ⟨a, b, m, Gf, spent, hf⟩ =>
        ⟨a, b, ?_, ?_, hf.world⟩⟩
      · rw [hf.gas, Nat.sub_zero]
        omega
      · rw [hf.world]
        exact after
    · intro s3 Gr3 lo3 _ _ h3
      refine Reach.here ⟨world2 W ctx v,
        Reach.keeps ?_ |>.mono (fun L n => .inr ⟨?_, rfl⟩) fun _ k => k⟩
      · refine (logStop hc notStatic h3 (by omega)).mono fun r ⟨a, b, hf⟩ => ⟨a, b, ?_, ?_, hf.world⟩
        · rw [hf.gas]
          omega
        · rw [hf.world]
          exact Or.inl rfl
      · cases L with
        | nil => rfl
        | cons i L => cases i <;> exact n.elim
  obtain ⟨Wf, ⟨pc, actual, out⟩, q, calls2, atStop, sameContext, spent, after, atWf⟩ := second
  change pc = 0x21 at atStop
  change actual = ctx at sameContext
  subst pc actual
  have decoded : HaltOp.At ctx.code 0x21 .stop := by
    rw [HaltOp.At, hc, ← getOpT_eq codeTrie]
    rfl
  have halted : step ⟨0x21, ctx, out⟩ = .ok (.exit (.finished [] out)) := by
    rw [step_of_halt (r := ⟨0x21, ctx, out⟩) decoded]; rfl
  let fin : Frame.Run ⟨0x21, ctx, out⟩ (.exit (.ok (.finished [] out))) := .halt halted
  have last : Blanc.Chain.CallView.calls (Blanc.Chain.CallView.tried fin) = [] := by
    unfold Blanc.Chain.CallView.tried
    rfl
  have callsEq : Blanc.Chain.CallView.calls (Blanc.Chain.CallView.tried
      (Frame.Run.append (Frame.Run.append p q) fin)) =
      Blanc.Chain.CallView.calls (Blanc.Chain.CallView.tried p) ++
        Blanc.Chain.CallView.calls (Blanc.Chain.CallView.tried q) := by
    rw [Blanc.Chain.CallView.tried_append, Blanc.Chain.CallView.calls_append, last, List.append_nil,
      Blanc.Chain.CallView.tried_append, Blanc.Chain.CallView.calls_append]
  refine ⟨out, Frame.Run.append (Frame.Run.append p q) fin, ?_, spent, after, ?_⟩
  · rw [callsEq]
    rcases calls2 with ⟨made, inside, hL, n, -⟩ | ⟨hL, -⟩
    · rw [hL]
      exact .inl (hp.append (by exact ⟨n, trivial⟩))
    · rw [hL, List.append_nil]
      exact .inr hp
  · rcases calls2 with ⟨made, inside, hL, n, start⟩ | ⟨-, hW⟩
    · refine .inr ⟨made, inside, ?_, n, start⟩
      rw [callsEq, hL, atWf]
      exact List.mem_append_right _ List.mem_cons_self
    · exact .inl (atWf.trans hW)

/-- **The notification's call data**: the 36 bytes the `CALL` at `0x326a` sends are
`notifyUnsubscribe(uint256)`'s selector `0xaf45dd14` and the token id. -/
theorem notify_packet (m1 : Memory) (v : Vals) :
    Array.sliceD (tm8 m1 v).data (0xa0 : U256).toNat (0x24 : U256).toNat 0 =
      [0xaf, 0x45, 0xdd, 0x14] ++ U256.toBytes v.t := by
  rw [← read_fst, show (0x24 : U256).toNat = 4 + 32 by decide +kernel, Memory.read_append]
  unfold tm8
  rw [read_write_ne (tm7 m1 v) (U256.toNat 0xa0) 4 (U256.toNat 0xa4) (U256.toBytes v.t)
      (Or.inr (by decide +kernel)),
    show (0xa0 : U256).toNat + 4 = U256.toNat 0xa4 by decide +kernel]
  have exact := Memory.read_write_exact (tm7 m1 v) (U256.toNat 0xa4) (U256.toBytes v.t)
  rw [U256.length_toBytes] at exact
  rw [exact, read_prefix_of_wordAt (tm7 m1 v) _ 4 _ (by decide)
    (by unfold tm7; exact wordAt_mstore _ _ _)]
  rfl

end Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe
