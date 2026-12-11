import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.GasUnlock
import Blanc.Lift.AbsSound
import Blanc.Lift.CallBoundary
import Blanc.Lift.SpinePred
import Blanc.Lift.SpineTransient
import Blanc.Chain.SpawnFinished
import Blanc.Chain.SegmentBridgeEnd

/-!
# The manager's `exttload(slot)` reply, at any gas

`GasUnlock.exttload_callKeeps` settles a lookup frame given at least `859` gas. Below that bound it
says nothing, and a caller's `STATICCALL` may grant any gas. This file closes the gap without
counting gas: **every successful exit of a deployed pool-manager frame entered on the call data of
`exttload(slot)` returns exactly the 32-byte transient word of the frame's recipient at `slot`**,
in the world the frame was entered on. A frame with too little gas halts out of gas, which settles
as a halt and is never a success, so the success case pins the output whatever the grant.

The route is gas-free. A finished frame stops (`Stops`), so its run is a whole certified run of the
manager's certificate (`lift_sound_spine`); the certified dispatcher routes the selector
`0xf135baaa` to entry `234` (`manager_dispatch_spine`), whose tree is the lookup: a `CALLVALUE` and a
size check, each reverting on failure, then `CALLDATALOAD 4`, `TLOAD`, `MSTORE 0`, `RETURN 0 32`. The
walk carries a hashed-prefix obligation (`replyOb`) whose finish clause says the output is the
transient word, read in the node's own world, at the call data's word at `4`; the obligation also
forbids `SSTORE`, `TSTORE` and messages, so every node of the frame's spine keeps the recipient's
transient storage (`spine_transient`), and the finishing node's world agrees with the entry world.

* `exttload_finished`: a frame node of the manager's code, entered at pc `0` with an empty stack on
  `exttload(key)`'s call data, that finished with output `data`, returned the word.
* `exttload_success`: a value-free call frame on that call data whose run settled to a success
  returned the word read in the frame's checkpoint world.
* `exttload_spawn_success`: the same for the child of a spawning node (`nodeSpawn`), whichever way
  its run was recorded (entered at once or run).
-/

namespace Blanc.Lift.UniswapV4.PoolManager.ExttloadReply

open Jaune Blanc.Lift Blanc.Chain

/-! ### Spine steps that also carry the world -/

section Steps

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
  {mem : Memory} {W : World}

/-- `cpsH_push`, keeping the world. -/
theorem cpsH_push_world {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_push hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hst] at hst'
    have quiet : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet quiet hpn
      (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem) (hw'.trans hw))

/-- `cpsH_mstore`, keeping the world. -/
theorem cpsH_mstore_world {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world = W → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_mstore hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have quiet : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet quiet hpn
      (k _ hs' hc' hst' (byteEq_of_eq hmem' (byteEq_write hmem i.toNat x.toBytes)) (hw'.trans hw))

/-- `cpsH_tload`, naming the word read: the recipient's transient word at the key, in the world. -/
theorem cpsH_tload_world {tkey : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .tload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = tkey :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (W.transientStorage.getD ctx.recipient .empty).get tkey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_tload hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hw, hctx] at hst'
    have quiet : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet quiet hpn
      (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem) (hw'.trans hw))

end Steps

/-! ### A spine that stores nothing and calls nothing keeps transient storage -/

/-- **Every node of a spine whose obligations forbid `TSTORE` and messages** has the frame's entry
transient storage. -/
theorem spine_transient {O : NodeOb} {H : List Bytes} {F m : Frame.Run.Node}
    (hist : SpineHist O H F) (noTStore : ∀ H w, O.tstore H w → False)
    (noCall : ∀ H w, O.call H w → False) (hm : m ∈ Frame.Run.spine F.run) :
    m.start.state.world.transientStorage = F.start.state.world.transientStorage := by
  have atIndex : ∀ (i : Nat) (n : Frame.Run.Node), (Frame.Run.spine F.run)[i]? = some n →
      n.start.state.world.transientStorage = F.start.state.world.transientStorage := by
    intro i
    induction i with
    | zero =>
      intro n hn
      rcases F with ⟨r, out, run⟩
      rw [spine_zero run, Option.some.injEq] at hn
      cases hn
      rfl
    | succ i ih =>
      intro n hn
      let prev := (Frame.Run.spine F.run)[i]'(Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp hn).1)
      have hprev : (Frame.Run.spine F.run)[i]? = some prev := List.getElem?_eq_getElem _
      have ob := HistOk.getElem hist hprev
      have quiet : IsCallNode prev = false := Bool.eq_false_iff.mpr fun h => noCall _ _ (ob.2.2.1 h)
      have noStore : prev.start.context.code.getOp prev.start.pc ≠ some (.next (.plain .tstore)) :=
        fun h => noTStore _ _ (ob.2.1 h)
      exact (quiet_parentNext_transient quiet (spine_next F.run i prev n hprev hn) noStore).trans
        (ih prev hprev)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  exact atIndex i m hi

/-! ### The lookup's obligation and its walk -/

/-- The word `exttload` reads: the call data's word at `4`. -/
def keyWord (ctx : CallContext) : U256 := Bytes.toU256 (ctx.calldata.sliceD 4 32 0)

/-- The recipient's transient word at a key, in a world. -/
def transientWord (W : World) (a : Address) (key : U256) : U256 :=
  (W.transientStorage.getD a .empty).get key

/-- **The reply obligation**: no `SSTORE`, `TSTORE` or message, and a finishing node's output is
the transient word of its recipient, in its own world, at the call data's word at `4`. -/
def replyOb : NodeOb where
  sstore := fun _ _ => False
  tstore := fun _ _ => False
  call := fun _ _ => False
  finish := fun _ w => ∀ data s, w.exit = .ok (.finished data s) →
    data = (transientWord w.start.state.world w.start.context.recipient (keyWord w.start.context)).toBytes

/-- The `RETURN 0 32` leaf, after the word was stored at `0`. -/
private theorem reply_last {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World}
    {sel : U256} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd (.last .return_) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [] :: Bytes.toU256 [0x20] :: [sel])
    (hm : nd.start.state.memory.ByteEq
      (mem.write (Bytes.toU256 []).toNat (transientWord W ctx.recipient (keyWord ctx)).toBytes))
    (hw : nd.start.state.world = W) :
    SpineSegH replyOb (fun _ _ => False) H nd none := by
  refine cpsH_last hs ?_
  intro data s hexit
  cases hs with
  | last _ hrun _ hex =>
    rw [hexit] at hex
    cases hex
    obtain ⟨hout, -⟩ := Abs.halt_return hst hrun data s rfl
    rw [hout, Memory.read_eq_of_agreeOn (hm.agreeOn _ _), hw, hc,
      show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [0x20]).toNat = 32 from rfl,
      ← U256.length_toBytes (transientWord W ctx.recipient (keyWord ctx))]
    exact Memory.read_write_exact _ 0 _

/-- The revert leaf at `0x0330`. -/
private theorem reply_revert {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    {st : List U256} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_0330_c234 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH replyOb (fun _ _ => False) H nd none := by
  dsimp only [t_0330_c234] at hs
  step_clear_spine_all
  exact cpsH_last_revert hs

/-- **The lookup's tree** (entry `234`): every run of it meets the reply obligation. -/
private theorem reply_body {nx : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {sel : U256}
    {H : List Bytes}
    (run : SFunc.RunSpine cert nx t_08f4_c234 none) (hctx : nx.start.context = ctx)
    (hstack : nx.start.state.stack = [sel]) (hmem : nx.start.state.memory.ByteEq mem) :
    SpineSegH replyOb (fun _ _ => False) H nx none := by
  have hs := run
  have hc := hctx
  have hst := hstack
  have hm := hmem
  clear run hctx hstack hmem
  dsimp only [t_08f4_c234] at hs
  step_clear_spine_all
  apply cpsH_branch hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_08fa_c234] at hs
    step_clear_spine_all
    apply cpsH_branch hs hc hst hm
    · intro nd _ hs hc hst hm
      dsimp only [t_0924_c234] at hs
      step_clear_spine_all
      refine cpsH_tload_world hs hc hst hm rfl ?_
      intro nd hs hc hst hm hw
      refine cpsH_push_world hs hc hst hm hw ?_
      intro nd hs hc hst hm hw
      refine cpsH_mstore_world hs hc hst hm hw ?_
      intro nd hs hc hst hm hw
      refine cpsH_push_world hs hc hst hm hw ?_
      intro nd hs hc hst hm hw
      refine cpsH_push_world hs hc hst hm hw ?_
      intro nd hs hc hst hm hw
      exact reply_last hs hc hst hm hw
    · intro nd _ hs hc hst hm
      exact reply_revert hs hc hst hm
  · intro nd _ hs hc hst hm
    exact reply_revert hs hc hst hm

/-! ### The reply of a finished lookup frame -/

/-- The packet's selector word, as the dispatcher reads it. -/
private theorem packet_selector {cd : Bytes} {key : U256}
    (packet : cd = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes) :
    Bytes.toU256 (cd.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = Nat.toU256 0xf135baaa := by
  have selNat : Blanc.Chain.calldataSelector cd = 0xf135baaa := by
    unfold Blanc.Chain.calldataSelector
    rw [packet]
    have first : (([0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes) ++
        List.replicate 4 (0 : UInt8)).take 4 = [0xf1, 0x35, 0xba, 0xaa] := by
      rw [List.append_assoc, List.take_append_of_le_length (by decide)]
      rfl
    rw [first]
    decide +kernel
  exact calldataWord_shr_of_selector selNat (by decide)

/-- The packet's word at `4` is the key. -/
theorem keyWord_packet {ctx : CallContext} {key : U256}
    (packet : ctx.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes) : keyWord ctx = key := by
  have rest : ([0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes).drop 4 = key.toBytes := by
    rw [List.drop_append_of_le_length (by decide)]
    rfl
  unfold keyWord
  rw [packet, List.sliceD, rest, List.takeD_eq_self 0 (U256.length_toBytes _).symm,
    U256.toU256_toBytes]

/-- **The reply of a finished lookup frame**: a frame of the deployed manager's code, entered at pc
`0` with an empty stack on `exttload(key)`'s call data, that finished with output `data`, returned
its recipient's transient word at `key` in the world it was entered on. -/
theorem exttload_finished {F : Frame.Run.Node} {key : U256} {data : Bytes} {s : Frame.State}
    (hc : F.start.context.code = code) (pc0 : F.start.pc = 0) (stack0 : F.start.state.stack = [])
    (packet : F.start.context.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    (exit : F.exit = .ok (.finished data s)) :
    data = (transientWord F.start.state.world F.start.context.recipient key).toBytes := by
  rcases F with ⟨r, out, run⟩
  obtain rfl : out = .ok (.finished data s) := exit
  obtain ⟨f, found, spine⟩ := lift_sound_spine cert_check (cert_law _) hc pc0 (show Stops (.finished data s) from trivial) run
  rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at found
  subst f
  have seg : SpineSegH replyOb (fun _ _ => False) [] ⟨r, _, run⟩ none :=
    manager_dispatch_spine (packet_selector packet) (by decide) (index := 234) (fuel := 32)
      (by decide +kernel) spine rfl stack0 (Memory.ByteEq.refl _)
      (fun nx g found run hc hst hm => by
        rw [show cert.prog[234]? = some t_08f4_c234 from rfl, Option.some.injEq] at found
        subst g
        exact reply_body run hc hst hm)
  have hist := seg.spineHist
  obtain ⟨n, last, fin⟩ := spine_last_finish run rfl
  have mem : n ∈ Frame.Run.spine run := List.mem_of_getLast? last
  obtain ⟨_, _, ob⟩ := hist.mem mem
  have reply := ob.2.2.2 fin data s (CallView.spine_exit_eq (F := ⟨r, _, run⟩) mem)
  have sameCtx : n.start.context = r.context := spine_context_of_mem (y := ⟨r, _, run⟩) mem
  have sameTransient := spine_transient hist (fun _ _ h => h) (fun _ _ h => h) mem
  refine reply.trans ?_
  rw [sameCtx, keyWord_packet packet]
  unfold transientWord
  rw [sameTransient]

/-! ### The settled reply of a lookup call -/

/-- **The settled reply of a lookup call**: a value-free call frame of the deployed manager's code,
on `exttload(key)`'s call data, whose run settled to a success, returned its recipient's transient
word at `key` in its checkpoint world, whatever gas it was granted. -/
theorem exttload_success {f : Frame} {a : Address} {key : U256}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code) (noValue : f.message.context.value = 0)
    (packet : f.message.context.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} (entered : enter f = .run cr)
    (run : Frame.Run cr (.exit raw)) {out : Bytes} {g : Nat} {meter : StateGasMeter} {w : World}
    {sub : Substate} {trail : Trail}
    (success : (raw >>= settle f) = .ok (.success out g meter w sub trail)) :
    out = (transientWord f.checkpoint.world f.message.context.recipient key).toBytes := by
  obtain ⟨cr', entered', pc0, ctx0, initial⟩ := enter_call_fresh kind noValue callee notPrecompile
  rw [entered] at entered'
  cases entered'
  rcases raw with fault | ex
  · cases success
  · change settle f ex = _ at success
    rcases ex with ⟨data, s⟩ | ⟨data, s⟩ | ⟨reason, s⟩
    · rw [MessageExecution.settle_ok_call f data s kind] at success
      cases success
      have reply := exttload_finished (F := ⟨cr, _, run⟩) (by rw [ctx0]; exact hc) pc0
        initial.stack (by rw [ctx0]; exact packet) rfl
      rw [reply, initial.world, ctx0]
    · cases success
    · cases success

/-- **The settled reply of a spawned lookup**: the child a spawning node opened, a value-free call
of the deployed manager's code on `exttload(key)`'s call data, whose recorded result is a success,
returned its recipient's transient word at `key` in its checkpoint world. A child that finished at
entry cannot occur: a value-free call to a code address that is not a precompile runs. -/
theorem exttload_spawn_success {nd : Frame.Run.Node} {sp : Spawn} {a : Address} {key : U256}
    (hsp : nodeSpawn nd = some sp)
    (kind : sp.child.message.kind = .call) (callee : sp.child.message.codeAddress = some a)
    (notPrecompile : ¬ sp.child.message.context.block.rules.isPrecompile a)
    (hc : sp.child.message.context.code = code) (noValue : sp.child.message.context.value = 0)
    (packet : sp.child.message.context.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    {out : Bytes} {g : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (success : sp.result = .ok (.success out g meter w sub trail)) :
    out = (transientWord sp.child.checkpoint.world sp.child.message.context.recipient key).toBytes := by
  have runs := enter_call kind noValue callee notPrecompile
  rcases nd with ⟨start, o, run⟩
  cases run with
  | halt _ => cases hsp
  | next _ _ => cases hsp
  | callDone _ he _ _ =>
    obtain ⟨rfl⟩ := Option.some.inj hsp
    rw [runs] at he
    cases he
  | callDoneEnd _ he _ =>
    obtain ⟨rfl⟩ := Option.some.inj hsp
    rw [runs] at he
    cases he
  | callRan _ he child _ _ =>
    obtain ⟨rfl⟩ := Option.some.inj hsp
    exact exttload_success kind callee notPrecompile hc noValue packet he child success
  | callRanEnd _ he child _ =>
    obtain ⟨rfl⟩ := Option.some.inj hsp
    exact exttload_success kind callee notPrecompile hc noValue packet he child success

/-- Delegation resolution of an account whose code designates no delegate keeps its address. -/
private theorem accessDelegation_address {rules : ForkRules} {s : Frame.State} {a : Address}
    (h : getDelegatedCodeAddress (s.code a) = none) : (rules.accessDelegation s a).2.1 = a := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · simp only [h]
  · rfl

/-- Delegation resolution of an account whose code designates no delegate reads its code. -/
private theorem accessDelegation_code {rules : ForkRules} {s : Frame.State} {a : Address}
    (h : getDelegatedCodeAddress (s.code a) = none) : (rules.accessDelegation s a).2.2.1 = s.code a := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · simp only [h]
  · rfl

/-- A `STATICCALL` to an account whose code designates no delegate sends its child that account's
address as code address and its code, in the caller's block. -/
theorem staticcall_spawn_direct {ctx : CallContext} {s : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256} {child : Frame} {pending : Pending}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (direct : getDelegatedCodeAddress (s.world.state.get target.toAddress).code = none)
    (hsp : MessageOp.step ctx s .staticcall = .spawn child pending) :
    child.message.codeAddress = some target.toAddress ∧
      child.message.context.code = (s.world.state.get target.toAddress).code ∧
      child.message.context.block = ctx.block := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hsp
  split at hsp
  · cases hsp
  · rename_i v charge
    simp only [prepareCall.step] at hsp
    split at hsp
    · simp only [pure, Except.pure, bind, Except.bind] at hsp
      split at hsp <;> cases hsp
    · cases hsp
      refine ⟨?_, ?_, rfl⟩
      · simp only [callMessage]
        rw [accessDelegation_address]
        cases ctx.block.rules.access <;> exact direct
      · simp only [callMessage]
        rw [accessDelegation_code]
        · cases ctx.block.rules.access <;> rfl
        · cases ctx.block.rules.access <;> exact direct

/-- The deployed manager's code designates no delegate. -/
theorem code_not_delegated : getDelegatedCodeAddress code = none := by
  have sizeDiffers : code.size ≠ eoaDelegatedCodeLength := by decide +kernel
  unfold getDelegatedCodeAddress
  exact ite_eq_right (fun designated => sizeDiffers designated.1)

/-- **The lookup's reply at the caller's `STATICCALL`**: a `STATICCALL` node, on a fork without
state gas, to an account holding the deployed manager's code that is not a precompile, whose child
received `exttload(key)`'s call data and succeeded with output `out`: `out` is that account's
transient word at `key` in the world at the call site, whatever gas the child was granted. -/
theorem exttload_staticcall_reply {nd : Frame.Run.Node} {sp : Spawn}
    {gas target ii size oi os key : U256} {rest : List U256}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)))
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (rules : nd.start.context.block.rules.stateGas = none) (hsp : nodeSpawn nd = some sp)
    (installed : (nd.start.state.world.state.get target.toAddress).code = code)
    (notPrecompile : ¬ nd.start.context.block.rules.isPrecompile target.toAddress)
    (packet : sp.child.message.context.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    {out : Bytes} {g : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (success : sp.result = .ok (.success out g meter w sub trail)) :
    out = (transientWord nd.start.state.world target.toAddress key).toBytes := by
  obtain ⟨pending, hstep⟩ := message_spawn_of_nodeSpawn hop hsp
  obtain ⟨kind, -, noValue, recipient, -, -, cpWorld, -⟩ :=
    message_step_spawn_eq_of_staticcall hst rules hstep
  have direct : getDelegatedCodeAddress (nd.start.state.world.state.get target.toAddress).code = none := by
    rw [installed]
    exact code_not_delegated
  obtain ⟨callee, childCode, block⟩ := staticcall_spawn_direct hst rules direct hstep
  have reply := exttload_spawn_success hsp kind callee (by rw [block]; exact notPrecompile)
    (by rw [childCode, installed]) noValue packet success
  rwa [cpWorld, recipient] at reply

/-- `exttload_staticcall_reply`, as the word the caller decodes from the first 32 bytes. -/
theorem exttload_staticcall_word {nd : Frame.Run.Node} {sp : Spawn}
    {gas target ii size oi os key : U256} {rest : List U256}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)))
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (rules : nd.start.context.block.rules.stateGas = none) (hsp : nodeSpawn nd = some sp)
    (installed : (nd.start.state.world.state.get target.toAddress).code = code)
    (notPrecompile : ¬ nd.start.context.block.rules.isPrecompile target.toAddress)
    (packet : sp.child.message.context.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    {out : Bytes} {g : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (success : sp.result = .ok (.success out g meter w sub trail)) :
    out.length = 32 ∧ Bytes.toU256 (out.take 32) = transientWord nd.start.state.world target.toAddress key := by
  rw [exttload_staticcall_reply hop hst rules hsp installed notPrecompile packet success]
  refine ⟨U256.length_toBytes _, ?_⟩
  rw [List.take_of_length_le (by rw [U256.length_toBytes]), U256.toU256_toBytes]

end Blanc.Lift.UniswapV4.PoolManager.ExttloadReply
