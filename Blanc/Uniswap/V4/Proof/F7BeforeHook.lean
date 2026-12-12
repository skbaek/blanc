import Blanc.Chain.AddrWords
import Blanc.Uniswap.V4.Proof.F7SkipCore
import Blanc.Lift.UniswapV4.PoolManager.CallSites

/-!
# F7 for a frame whose before hook runs

`f7Core_beforeHook` proves `F7Core` and the output's two conjuncts for a frame whose before hook
runs, from `f7Core_ofJoin` at the node `resumed` the frame resumes at after the hook's call: the
position body runs from there to the delta join (`LiquidityBodyAt.ofEntry`), the update node is
`resumed`, and the update segment starts there.

The segment could start at the call instead only when the call finished at entry. That cannot
happen here: a call that finishes at entry and lets its caller resume ran a precompile Jaune runs
(`enterWith` hands back `.done (.ok _)` only for a listed precompile whose run succeeds, and
`Precompile.run` faults on every address but `1 .. 17` and `0x100`), and unless precompiles are
disabled (a delegated callee) a `CALL` or `STATICCALL` runs the code of its recipient
(`call_spawn_codeAddress`, `staticcall_spawn_codeAddress`). So the before hook's address would be
below `0x200` and would have neither before-liquidity bit (`1 << 9`, `1 << 11`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## A call that finishes at entry runs a precompile below `0x200` -/

/-- A precompile run that does not fault is at an address below `0x200`. -/
theorem runPrecompile_ok_small {r : Frame.Running} {a : Address} {e : Frame.Exit}
    (h : runPrecompile r a = .ok e) : a.toU256.toNat < 0x200 := by
  unfold runPrecompile Precompile.run at h
  split at h
  all_goals first | decide | (simp only [Frame.Exit.ofPrecompileResult, reduceCtorEq] at h)

/-- With precompiles not disabled, nested code access reads the callee's own code address. -/
theorem accessDelegation_direct (rules : ForkRules) (s : Frame.State) (a : Address)
    (h : (ForkRules.accessDelegation rules s a).1 = false) : (ForkRules.accessDelegation rules s a).2.1 = a := by
  unfold ForkRules.accessDelegation at h ⊢
  split
  · rename_i hd
    rw [ite_eq_left hd] at h
    unfold GasSchedule.accessDelegation at h ⊢
    cases hg : getDelegatedCodeAddress (s.code a) with
    | none => simp only [hg]
    | some b => simp only [hg] at h; cases h
  · rfl

/-- A child entered to a successful result at once, whose code address is its recipient unless
precompiles are disabled, has a recipient below `0x200`. -/
theorem enter_done_small {f : Frame} {res : Frame.Result}
    (route : f.message.disablePrecompiles = false → f.message.codeAddress = some f.message.context.recipient)
    (he : enter f = .done (.ok res)) : f.message.context.recipient.toU256.toNat < 0x200 := by
  unfold enter enterWith at he
  dsimp only at he
  split at he
  · cases he
  · split at he
    · rename_i a ha
      split at he
      · rename_i on
        have dis : f.message.disablePrecompiles = false := by
          cases hd : f.message.disablePrecompiles
          · rfl
          · rw [hd] at on; cases on
        have same : a = f.message.context.recipient := Option.some.inj (ha.symm.trans (route dis))
        injection he with he'
        cases hp : runPrecompile (f.entered f.startState _) a with
        | error e => rw [hp] at he'; cases he'
        | ok e => exact same ▸ runPrecompile_ok_small hp
      · cases he
    · cases he

/-- **A `CALL`'s code address is its recipient** unless precompiles are disabled, on a fork without
state gas. -/
theorem call_spawn_codeAddress {ctx : CallContext} {s : Frame.State} {child : Frame} {pending : Pending}
    (hn : ctx.block.rules.stateGas = none) (hsp : MessageOp.step ctx s .call = .spawn child pending) :
    child.message.disablePrecompiles = false → child.message.codeAddress = some child.message.context.recipient := by
  obtain ⟨gas, target, value, ii, size, oi, os, rest, hs⟩ := call_spawn_stack hn hsp
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hsp
  split at hsp
  · cases hsp
  · split at hsp
    · cases hsp
    · split at hsp
      · exact absurd hsp (ofExcept_bind_ne_spawn fun _ => by intro h; cases h)
      · simp only [prepareCall.step] at hsp
        split at hsp
        · exact absurd hsp (ofExcept_bind_ne_spawn fun _ => by intro h; cases h)
        · cases hsp
          intro on
          simp only [callMessage] at on ⊢
          exact congrArg some (accessDelegation_direct _ _ _ on)

/-- **A `STATICCALL`'s code address is its recipient** unless precompiles are disabled, on a fork
without state gas. -/
theorem staticcall_spawn_codeAddress {ctx : CallContext} {s : Frame.State} {child : Frame} {pending : Pending}
    (hn : ctx.block.rules.stateGas = none) (hsp : MessageOp.step ctx s .staticcall = .spawn child pending) :
    child.message.disablePrecompiles = false → child.message.codeAddress = some child.message.context.recipient := by
  obtain ⟨gas, target, ii, size, oi, os, rest, hs⟩ := staticcall_spawn_stack hn hsp
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hsp
  split at hsp
  · cases hsp
  · simp only [prepareCall.step] at hsp
    split at hsp
    · exact absurd hsp (ofExcept_bind_ne_spawn fun _ => by intro h; cases h)
    · cases hsp
      intro on
      simp only [callMessage] at on ⊢
      exact congrArg some (accessDelegation_direct _ _ _ on)

/-- A call that finished at entry and let its caller resume, with its code address its recipient
unless precompiles are disabled, called a precompile Jaune runs: an address below `0x200`. -/
theorem doneCall_recipient_small {c next : Frame.Run.Node} {sp : Spawn}
    (notRan : IsRanCall c = false) (hnext : c.parentNext = some next) (spawn : nodeSpawn c = some sp)
    (route : sp.child.message.disablePrecompiles = false →
      sp.child.message.codeAddress = some sp.child.message.context.recipient) :
    sp.child.message.context.recipient.toU256.toNat < 0x200 := by
  rcases c with ⟨r, out, run⟩
  cases run with
  | callDone hs he hres rest =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at spawn
    subst spawn
    obtain ⟨res, rfl, -⟩ := resumeCaller_ok_world hres
    exact enter_done_small route he
  | callRan => simp only [IsRanCall, Frame.Run.Node.head] at notRan; cases notRan
  | halt | callDoneEnd | callRanEnd => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hnext
  | next => simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at spawn

/-- An address below `0x200` has no bit from `9` up. -/
theorem small_no_bits {a : Address} (h : a.toU256.toNat < 0x200) (k : Nat) (hk : 9 ≤ k) :
    Blanc.Chain.bits a.toU256.toNat k 1 = 0 := by
  unfold Blanc.Chain.bits
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le h (by
    calc 0x200 = 2 ^ 9 := by decide
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk)), Nat.zero_mod]

/-- Every child a manager frame spawns runs its recipient's code unless precompiles are disabled:
the frame's message sites are `CALL`s and one `STATICCALL`. -/
theorem managerFrame_spawn_route {F x : Frame.Run.Node} {sp : Spawn} (frame : ManagerFrame F)
    (hx : x ∈ Frame.Run.spine F.run) (hsp : nodeSpawn x = some sp) :
    sp.child.message.disablePrecompiles = false →
      sp.child.message.codeAddress = some sp.child.message.context.recipient := by
  have hctx : x.start.context = F.start.context := spine_context_of_mem hx
  have hxc : x.start.context.code = Blanc.V4.managerCode := by rw [hctx]; exact frame.code
  have hxn : x.start.context.block.rules.stateGas = none := by rw [hctx]; exact frame.noStateGas
  have callAt (p : Nat) (hp : x.start.pc = p)
      (hop : Blanc.V4.managerCode.getOp p = some (.next (.message .call))) :
      sp.child.message.disablePrecompiles = false →
        sp.child.message.codeAddress = some sp.child.message.context.recipient := by
    obtain ⟨_, step⟩ := message_spawn_of_nodeSpawn (by rw [hxc, hp]; exact hop) hsp
    exact call_spawn_codeAddress hxn step
  rcases managerFrame_spawn_site frame.code frame.entered.pc hx hsp with hp | hp | hp | hp | hp
  · exact callAt _ hp op_234b
  · exact callAt _ hp op_3222
  · exact callAt _ hp op_3341
  · obtain ⟨_, step⟩ := message_spawn_of_nodeSpawn (by rw [hxc, hp]; exact op_3ae9) hsp
    exact staticcall_spawn_codeAddress hxn step
  · exact callAt _ hp op_3f37

/-- A before hook's call that resumes its caller ran code. -/
theorem beforeHook_ran {F site resumed : Frame.Run.Node} {sp : Spawn} (frame : ManagerFrame F)
    (siteF : site ∈ Frame.Run.spine F.run) (next : site.parentNext = some resumed) (spawn : nodeSpawn site = some sp)
    (recipient : sp.child.message.context.recipient = (frameKey F).hooks) (runs : hookRunsBefore F) :
    IsRanCall site = true := by
  cases ran : IsRanCall site with
  | true => rfl
  | false =>
    exfalso
    have small := doneCall_recipient_small ran next spawn (managerFrame_spawn_route frame siteF spawn)
    rw [recipient] at small
    have bit := runs.2
    unfold hookHas at bit
    rw [← addressWord_toNat, small_no_bits small _ (by split <;> decide)] at bit
    cases bit

/-! ## The core from the resumed node -/

/-- **The delta join from the node resuming after the before hook**, for a frame whose before
hook runs, with update segment `n … m`: the before call `site` is a call of the frame's spine that
resumes at `n`, `n` runs no call in the frame's context and is the update node, the after-callback
is found from `n`, and the delta join is reached from `n`. -/
theorem beforeHook_join {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (start : IsUpdateStart F (liquidityBeforeSel F) prev n) (ahead : m ∈ Frame.Run.spine n.run)
    (bound : (IsCallNode m || IsFinishNode m) = true) (runs : hookRunsBefore F) :
    ∃ site, site ∈ Frame.Run.spine F.run ∧ (IsCallNode site || IsFinishNode site) = true ∧
      site.parentNext = some n ∧ n ∈ Frame.Run.spine F.run ∧ n.start.context = F.start.context ∧
      IsCallNode n = false ∧ liquidityUpdateNode F = some n ∧
      (Frame.Run.spine F.run).find? (afterCallTest F) = (Frame.Run.spine n.run).find? (afterCallTest F) ∧
      ∃ (ne nf nj : Frame.Run.Node) (r : Nat) (off len liq c0 c1 x y z pd : U256) (Wf Wc : World),
        LiquidityJoinAtB n ne nf nj (frameKey F) (liquidityInputParams F.start.context.calldata) r off len liq
          c0 c1 x y z pd Wf Wc := by
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans (isUpdateStart_mem start) ahead
  obtain ⟨addr, -, -, -, -⟩ := manager_modifyLiquidity_before frame finished sized sel mF bound
  obtain ⟨other, enabled⟩ := (hookRunsBefore_iff addr).mp runs
  obtain ⟨_, _, _, skipped | ⟨_, _, child⟩⟩ :=
    manager_modifyLiquidity_firstChild frame finished sized sel mF bound
  · exact (skipped.1.elim other enabled).elim
  obtain ⟨site, sp, first, toSite, siteCall, -, spawn, -, -, recipient, -, selector⟩ := child
  obtain ⟨resumed, next, rcx, n1, x1, y1, len1, off1, keyMem, q1, run1, cx1, w1, small1, st1, decoded, pool1,
      free1⟩ := manager_modifyLiquidity_resume frame finished sized sel other enabled first
  have siteF : site ∈ Frame.Run.spine F.run := toSite.suffix.subset (spine_self_mem site)
  have siteBound : (IsCallNode site || IsFinishNode site) = true := by rw [siteCall, Bool.true_or]
  have resumedF : resumed ∈ Frame.Run.spine F.run := mem_spine_trans siteF (by
    rw [spine_of_parentNext_some next]
    exact List.mem_cons_of_mem _ (spine_self_mem _))
  have recipientF : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  -- the before call is the frame's first call, with the direction's before selector
  have isBefore : calldataSelector sp.child.message.context.calldata = liquidityBeforeSel F := by
    rw [selector]
    unfold liquidityBeforeSel liquidityAsked
    by_cases pos : 0 < (liquidityInputParams F.start.context.calldata).liquidityDelta.toInt
    · rw [ite_eq_left pos, decide_eq_true pos]; rfl
    · rw [ite_eq_right pos, decide_eq_false pos]; rfl
  have beforeIs : beforeCall F (liquidityBeforeSel F) = some site := by
    unfold beforeCall
    rw [first]
    dsimp only
    rw [spawn]
    dsimp only
    rw [ite_eq_left isBefore]
  have ran := beforeHook_ran frame siteF next spawn recipient runs
  unfold IsUpdateStart at start
  rw [beforeIs] at start
  dsimp only at start
  rw [ite_eq_left ran] at start
  obtain ⟨-, nextN⟩ := start
  cases Option.some.inj (nextN.symm.trans next)
  -- the resumed node runs no call
  have resumedQuiet : IsCallNode n = false := by
    obtain ⟨pre, eq, quiet⟩ := id q1
    cases pre with
    | nil =>
      have same : n1 = n := by
        have a := Blanc.Chain.spine_zero n.run
        rw [← eq, List.nil_append, Blanc.Chain.spine_zero] at a
        exact Option.some.inj a
      subst same
      dsimp only [t_1587_c16] at run1
      cases run1 with
      | dest op _ _ _ =>
        cases call : IsCallNode n1 with
        | false => rfl
        | true =>
          obtain ⟨_, hx⟩ := isCallNode_getOp call
          rw [op] at hx
          cases hx
    | cons a rest =>
      have same : a = n := by
        have z := Blanc.Chain.spine_zero n.run
        rw [← eq, List.cons_append] at z
        exact Option.some.inj z
      subst same
      have q := quiet a List.mem_cons_self
      cases call : IsCallNode a with
      | false => rfl
      | true => rw [call, Bool.true_or] at q; cases q
  -- the walk from the resumed node to the delta join
  obtain ⟨_, lo, hi, _⟩ := manager_modifyLiquidity_parameters frame finished sized sel
  have ck : frameKey n = frameKey F := by unfold frameKey; rw [rcx]
  obtain ⟨n0, off, len, B⟩ := LiquidityBodyAt.ofEntry (F := n) (m := m) q1 run1 (cx1.trans rcx.symm) w1
    small1 (by rw [ck]; exact st1) (by rw [rcx]; exact decoded) (by rw [rcx]; exact pool1) free1
    (by rw [rcx]; exact recipientF) (by rw [rcx]; exact lo) (by rw [rcx]; exact hi) ahead bound
  obtain ⟨ne, nf, nj, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ := B.join ahead bound
  rw [ck, rcx] at J
  have updU : liquidityUpdateNode F = some n := by
    unfold liquidityUpdateNode updateNode
    rw [beforeIs]
    exact next
  have siteMiss : afterCallTest F site = false := by
    unfold afterCallTest
    rw [spawn, siteCall, Bool.true_and, decide_eq_false_iff_not, isBefore]
    unfold liquidityBeforeSel liquidityAfterSel
    split <;> decide +kernel
  refine ⟨site, siteF, siteBound, next, resumedF, rcx, resumedQuiet, updU, ?_, ne, nf, nj, _, off, len, liq, c0,
    c1, x, y, z, pd, Wf, Wc, J⟩
  rw [toSite.find_of_call (q := afterCallTest F) (afterCallTest_call F), spine_of_parentNext_some next,
    List.find?_cons_of_neg (by rw [siteMiss]; decide)]

/-- **F7's core and output for a frame whose before hook runs.** -/
theorem f7Core_beforeHook {F : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {n m last : Frame.Run.Node} {G : Ghost}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (start : IsUpdateStart F (liquidityBeforeSel F) prev n) (finish : SegEndN n m) (final : finalNode F = some last)
    (prior : PriorFrameHashes F n S) (keepPrice : PriorKeepsPrice F n S)
    (apart : PreApart (S ++ segPreN n last ++ f7Cells F ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (rel : RelOn S (nodeWorldN n) G)
    (runs : hookRunsBefore F) :
    F7Core F m ∧ (∀ i, callerPosted F i = liquidityReturned F 0 i) ∧
      ∀ u, liquidityUpdateNode F = some u → ∀ i,
        liquidityReturned F 1 i = (feesOwedToPosition (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int) := by
  obtain ⟨site, siteF, siteBound, next, resumedF, rcx, resumedQuiet, updU, afterFrom, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, J⟩ := beforeHook_join frame finished sized sel start finish.1 finish.2.1 runs
  -- the pool is listed and initialised before the hook call
  obtain ⟨-, idSite, baseSite, -, -⟩ := manager_modifyLiquidity_before frame finished sized sel siteF siteBound
  have beforeS : ∀ x ∈ segPreN F site, x ∈ S := PriorFrameHashes.segPreN_of_call siteF next prior
  refine f7Core_ofJoin frame finished sized sel resumedF rcx
    (Or.inr ⟨site, siteF, siteBound, next⟩) resumedQuiet J updU rfl (fun nr => absurd runs nr)
    (fun b path bb => ?_) afterFrom finish final prior keepPrice apart fresh parse rel
    (mem_poolKeysOf_iff.mpr ⟨List.mem_append_left _ (beforeS _ idSite), List.mem_append_left _ (beforeS _ baseSite)⟩)
    (fun nz => keepPrice (beforeS _ baseSite) nz)
  unfold liquidityUpdatedNode firstBoundary
  rw [updU, Option.bind_some, path.find_of_call (fun _ h => h)]
  obtain ⟨t, ht⟩ := spine_cons_self b
  rw [ht]
  exact List.find?_cons_of_pos bb

/-- **The walk fact (a1) for a frame whose before hook runs** (`beforeHook_join`, `afterLast_ofJoin`). -/
theorem afterLast_beforeHook {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (start : IsUpdateStart F (liquidityBeforeSel F) prev n) (ahead : m ∈ Frame.Run.spine n.run)
    (bound : (IsCallNode m || IsFinishNode m) = true) (runs : hookRunsBefore F) : F7AfterLast F m := by
  obtain ⟨-, -, -, -, resumedF, rcx, -, -, afterFrom, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, J⟩ :=
    beforeHook_join frame finished sized sel start ahead bound runs
  exact afterLast_ofJoin frame finished resumedF rcx J afterFrom ahead bound

end Blanc.V4.Proof
