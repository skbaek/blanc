import Blanc.Lift.UniswapV4.PoolManager.DonateEntry
import Blanc.Lift.CallBoundary
import Blanc.Chain.FrameFacts

/-! The actual call instruction inside the inner donation hook helper. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private theorem donate_hook_gas {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd (.next (.plain .gas) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx (g : U256), SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = g :: st → nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', _⟩ := step_gas hrun
    rw [hst] at hst'
    exact SpineSegH.step_quiet (by rw [hop]; rfl) hpn
      (k _ _ hs' ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' (by rw [hm']; exact hm))

/-- Both donation hook encoders use c139. Its first possible call is exactly the zero-value call
of the supplied address with the encoded packet. -/
theorem donate_hook_call_site {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {target dataPtr retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx g f, SFunc.RunSpine cert nx (.next (.message .call) f) endN →
      f.quietH quietMask = true → nx.start.context = ctx → nx.start.state.memory.ByteEq mem →
      nx.start.state.stack = g :: target :: Bytes.toU256 [] :: (dataPtr + Bytes.toU256 [0x20]) ::
        mem.wordAt dataPtr.toNat :: Bytes.toU256 [] :: Bytes.toU256 [] :: dataPtr :: target ::
        retAddr :: (dataPtr + Bytes.toU256 [0x20]) :: rest →
      SpineSegH O Q H nx endN) : SpineSegH O Q H nd endN := by
  dsimp only [t_3f25_c139] at hs
  step_h_all
  norm_stack hst
  apply donate_hook_gas hs hc hst hm
  intro nx g hs hc hst hm
  exact k nx g _ hs (by decide +kernel) hc hm hst

private theorem nodeSpawn_step {nd : Frame.Run.Node} {sp : Spawn} (hsp : nodeSpawn nd = some sp) :
    ∃ pending pc, step nd.start = .ok (.spawn sp.child pending pc) := by
  rcases nd with ⟨start, out, run⟩
  cases run <;> simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at hsp
  all_goals
    obtain ⟨rfl⟩ := Option.some.inj hsp
    exact ⟨_, _, by assumption⟩

/-- The exact child at a donation hook site receives the zero-value call packet in this node's
memory and starts from this node's world. -/
theorem donate_hook_child {nd : Frame.Run.Node} {sp : Spawn}
    {g target input size : U256} {rest : List U256} {mem : Memory}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)))
    (hst : nd.start.state.stack = g :: target :: 0 :: input :: size :: 0 :: 0 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hn : nd.start.context.block.rules.stateGas = none)
    (hsp : nodeSpawn nd = some sp) :
    sp.child.message.context.recipient = target.toAddress ∧
      sp.child.message.context.value = 0 ∧
      sp.child.message.context.calldata = (mem.read input.toNat size.toNat).1 ∧
      sp.child.enteredWorld = nd.start.state.world := by
  obtain ⟨pending, pc, hstep⟩ := nodeSpawn_step hsp
  rw [step_of_next hop] at hstep
  have hout := Except.ok.inj hstep
  dsimp only [NextOp.step] at hout
  have hcall : MessageOp.step nd.start.context nd.start.state .call = .spawn sp.child pending := by
    cases h : MessageOp.step nd.start.context nd.start.state .call with
    | done ex =>
      rw [h] at hout
      cases ex with
      | error e => cases e; cases hout
      | ok post => cases hout
    | spawn child pend =>
      rw [h] at hout
      cases hout
      rfl
  obtain ⟨_, _, _, htarget, hvalue, hcd, hw, _, _, _, _⟩ :=
    message_step_spawn_eq_of_call hst hn hcall
  refine ⟨htarget, hvalue, ?_, hw⟩
  rw [hcd, Memory.read_eq_of_agreeOn (hm.agreeOn _ _)]

/-- A successful donation hook resumes on its actual settled world, for an immediate or a
running child. -/
theorem donate_hook_resumes_success {nd nx : Frame.Run.Node} {sp : Spawn}
    {output : Bytes} {gas : Nat} {meters : StateGasMeter} {world : World}
    {sub : Substate} {trail : Trail}
    (hsp : nodeSpawn nd = some sp) (hn : nd.parentNext = some nx)
    (hresult : sp.result = .ok (.success output gas meters world sub trail)) :
    nx.start.state.world = world := by
  have hresume : ∃ pending,
      resumeCaller nd.start.context.block.rules sp.child pending sp.result = .ok nx.start.state := by
    rcases nd with ⟨start, out, run⟩
    cases run <;> simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hn
    all_goals obtain ⟨rfl⟩ := Option.some.inj hn
    all_goals simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at hsp
    all_goals
      obtain ⟨rfl⟩ := Option.some.inj hsp
      exact ⟨_, by assumption⟩
  obtain ⟨pending, hr⟩ := hresume
  obtain ⟨r, hres, hw⟩ := resumeCaller_ok_world hr
  rw [hresult] at hres
  obtain ⟨rfl⟩ := Except.ok.inj hres
  exact hw

/-- The packet's selector is the first four bytes, including when the next field shares the
first memory word. -/
theorem donate_hook_packet_selector {mem : Memory} {off size : Nat} {sel : Bytes}
    (hsize : 4 ≤ size) (hp : (mem.read off 4).1 = sel) :
    calldataSelector (mem.read off size).1 = (Bytes.toU256 sel).toNat := by
  have hlen := Memory.read_length mem off 4
  have hs : (mem.read off size).1 = (mem.read off 4).1 ++ (mem.read (off + 4) (size - 4)).1 := by
    rw [← Memory.read_append, Nat.add_sub_of_le hsize]
  unfold calldataSelector
  rw [hs, List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
    List.take_of_length_le (Nat.le_of_eq hlen), hp]

private theorem nodeSpawn_of_call {nd : Frame.Run.Node} (h : IsCallNode nd = true) :
    ∃ sp, nodeSpawn nd = some sp := by
  rcases nd with ⟨r, out, run⟩
  cases run <;> simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?,
    Option.isSome_none, Bool.false_eq_true] at h
  all_goals exact ⟨_, rfl⟩

/-- The only call in the inner hook helper has the packet's actual selector. -/
theorem donate_hook_selector_spine {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {O : NodeOb} {H : List Bytes} {target dataPtr retAddr : U256}
    {rest : List U256} {mem : Memory} {selBytes : Bytes}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hno : ctx.block.rules.stateGas = none)
    (hsize : 4 ≤ (mem.wordAt dataPtr.toNat).toNat)
    (hp : (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat 4).1 = selBytes)
    (hcall : ∀ nx sp, nodeSpawn nx = some sp →
      calldataSelector sp.child.message.context.calldata = (Bytes.toU256 selBytes).toNat →
      sp.child.enteredWorld = nx.start.state.world → O.call H nx) :
    SpineSegH O (fun _ _ => True) H nd endN := by
  refine donate_hook_call_site hs hc hst hm ?_
  intro nx gas f hs hf hc hm hst
  cases hs with
  | next hop hrun hpn hstep hs =>
    apply SpineSegH.cons hpn
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have hh := h.1
        rw [hop] at hh
        cases hh
      · unfold IsTStoreNode at h
        rw [hop] at h
        cases h
      · obtain ⟨sp, hsp⟩ := nodeSpawn_of_call h
        obtain ⟨_, _, hcd, hw⟩ := donate_hook_child hop hst hm (by rw [hc]; exact hno) hsp
        exact hcall nx sp hsp (by rw [hcd]; exact donate_hook_packet_selector hsize hp) hw
      · obtain ⟨l, hl⟩ := isFinishNode_getOp h
        rw [hop] at hl
        cases hl
    · rw [nodeHash_of_ne (by rw [hop]; intro h; cases h), List.append_nil]
      exact cpsH_quiet entriesQuietH_ok hf hs (fun _ _ => trivial)

end Blanc.Lift.UniswapV4.PoolManager
