import Blanc.Lift.SpineStep
import Blanc.Lift.UniswapV4.PoolManager.LiquidityAfterPacket
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.SwapPacketCopy

/-! # The after-liquidity argument encoder on the frame spine -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def CopyLengthBound (len : U256) (node : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  (∀ z ∈ Frame.Run.spine node.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) →
  len.toNat < 2 ^ 63

private instance (len : U256) : SpineStep (CopyLengthBound len) where
  step _ _ _ next bound potential :=
    bound (fun z hz => potential z (spine_mem_spine_trans (hookPacketNext_mem next) hz))

private theorem c206_copy_length {nd mid : Frame.Run.Node} {delta fees dst offset len off ret : U256}
    {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3841_c206 (some mid))
    (hst : nd.start.state.stack = delta :: fees :: dst :: offset :: len :: off :: ret :: rest) :
    CopyLengthBound len nd (some mid) := by
  have hc : nd.start.context = nd.start.context := rfl
  have hm := Memory.ByteEq.refl nd.start.state.memory
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_3841_c206] at hs
  step_spine_all
  try norm_stack hst
  refine cpsStep_jump (show cert.prog[44]? = some t_306c_c44 from rfl) hs hc hst hm hw ?_
  intro inner hs _ hst _ _ hpot
  exact (c44_bounds_of_potential hs hst hpot).2

private theorem c204_copy_length {nd mid : Frame.Run.Node}
    {params delta fees dst offset len off retLocal retOuter : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3812_c204 (some mid))
    (hst : nd.start.state.stack = params :: Bytes.toU256 [0x38, 0x41] :: delta :: fees ::
      dst :: offset :: len :: off :: retLocal :: retOuter :: rest) :
    CopyLengthBound len nd (some mid) := by
  have hc : nd.start.context = nd.start.context := rfl
  have hm := Memory.ByteEq.refl nd.start.state.memory
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_3812_c204] at hs
  step_spine_all
  try norm_stack hst
  cases hs with
  | callRet _ _ found _ next popped body _ _ =>
    rw [show cert.prog[206]? = some t_3841_c206 from rfl, Option.some.injEq] at found
    subst found
    have poppedStack := popped.stack_eq
    rw [hst, List.singleton_append] at poppedStack
    intro hpot
    exact c206_copy_length body (List.cons.inj poppedStack).2.symm
      (fun z hz => hpot z (spine_mem_spine_trans (hookPacketNext_mem next) hz))

/-- The actual returning encoder passes the hook-data length to the shared
calldata copy, where the potential bound limits its size. -/
theorem c198_copy_length {nd mid : Frame.Run.Node} {dst caller key params delta fees off len ret : U256}
    {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3793_c198 (some mid))
    (hst : nd.start.state.stack = dst :: caller :: key :: params :: delta :: fees :: off :: len :: ret :: rest)
    (hpot : ∀ z ∈ Frame.Run.spine nd.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    len.toNat < 2 ^ 63 := by
  have hc : nd.start.context = nd.start.context := rfl
  have hm := Memory.ByteEq.refl nd.start.state.memory
  have hw : nd.start.state.world = nd.start.state.world := rfl
  refine (show CopyLengthBound len nd (some mid) from ?_) hpot
  dsimp only [t_3793_c198] at hs
  step_spine_all
  try norm_stack hst
  refine cpsStep_jump (show cert.prog[204]? = some t_3812_c204 from rfl) hs hc hst hm hw ?_
  intro inner hs _ hst _ _
  exact c204_copy_length hs hst

def afterLiquidityEncoderSite (add : Bool) : Nat :=
  if add then 0x38ee else 0x399f

def afterLiquidityAllocatorRet (add : Bool) : Nat :=
  if add then 0x391b else 0x39a0

/-- Recover the selected after-liquidity encoder and its actual returning run.
The allocator return distinguishes the add and remove encoders from both swaps. -/
theorem afterLiquidity_encoder_of_finalizer {F origin : Frame.Run.Node}
    {last ptr allocRet : U256} {tail : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (ho : origin ∈ Frame.Run.spine F.run) (hpOrigin : origin.start.pc = 0x38ef)
    (originStack : origin.start.state.stack = last :: ptr :: allocRet :: tail)
    {add : Bool} (hret : allocRet.toNat = afterLiquidityAllocatorRet add) :
    ∃ call ∈ Frame.Run.spine F.run, call.start.pc = afterLiquidityEncoderSite add ∧
      ∃ inner ∈ Frame.Run.spine call.run, call.parentNext = some inner ∧
        SFunc.RunSpine cert inner t_3793_c198 (some origin) ∧
        ∃ dest dst caller key params delta fees off len localRet,
          call.start.state.stack = dest :: dst :: caller :: key :: params :: delta :: fees ::
            off :: len :: localRet :: ptr :: allocRet :: tail ∧
          inner.start.state.stack = dst :: caller :: key :: params :: delta :: fees ::
            off :: len :: localRet :: ptr :: allocRet :: tail ∧
          inner.start.state.memory = call.start.state.memory ∧ origin ∈ Frame.Run.spine call.run := by
  obtain ⟨call, hc, k, inner, body, site, next, found, run,
    ⟨e, dest, he, _, _, _, popped, ret, words, base, _, stack, matched, result, n, returned⟩, _⟩ :=
    origin_38ef_callee hcode hpc ho hpOrigin
  simp only [origin38efSites, List.mem_cons, List.not_mem_nil, or_false] at site
  have hk : k = 44 ∨ k = 198 := by
    rcases site with h | h | h | h
    · exact .inl (congrArg Prod.snd h)
    · exact .inl (congrArg Prod.snd h)
    · exact .inr (congrArg Prod.snd h)
    · exact .inr (congrArg Prod.snd h)
  have frameInfo := finalizerCallee_meta hk he
  rw [frameInfo.1] at n
  rcases result with _ | ⟨out, _ | _⟩ <;>
    simp only [List.length_cons, List.length_nil] at n <;> try omega
  have baseEq : base = ptr :: allocRet :: tail := (List.cons.inj (returned.symm.trans originStack)).2
  rw [baseEq] at stack
  have getRet := callerFinalizerWord popped stack
  rw [← matched.length, frameInfo.2] at getRet
  have selected : call.start.pc = afterLiquidityEncoderSite add ∧ k = 198 := by
    rcases site with h | h | h | h
    · obtain ⟨pc, entry⟩ := Prod.mk.inj h
      rw [entry, if_pos rfl] at getRet
      have tagged := packetFinalizer_ret_at hcode hpc hc
        (i := 6) (expected := 0x3c60) (by rw [pc]; rfl) getRet
      cases add <;> simp only [afterLiquidityAllocatorRet, Bool.false_eq_true, if_false, if_true] at hret <;> omega
    · obtain ⟨pc, entry⟩ := Prod.mk.inj h
      rw [entry, if_pos rfl] at getRet
      have tagged := packetFinalizer_ret_at hcode hpc hc
        (i := 6) (expected := 0x3efc) (by rw [pc]; rfl) getRet
      cases add <;> simp only [afterLiquidityAllocatorRet, Bool.false_eq_true, if_false, if_true] at hret <;> omega
    · obtain ⟨pc, entry⟩ := Prod.mk.inj h
      rw [entry, if_neg (by decide : 198 ≠ 44)] at getRet
      have tagged := packetFinalizer_ret_at hcode hpc hc
        (i := 11) (expected := 0x391b) (by rw [pc]; rfl) getRet
      cases add
      · simp only [afterLiquidityAllocatorRet, Bool.false_eq_true, if_false] at hret
        omega
      · exact ⟨pc, entry⟩
    · obtain ⟨pc, entry⟩ := Prod.mk.inj h
      rw [entry, if_neg (by decide : 198 ≠ 44)] at getRet
      have tagged := packetFinalizer_ret_at hcode hpc hc
        (i := 11) (expected := 0x39a0) (by rw [pc]; rfl) getRet
      cases add
      · exact ⟨pc, entry⟩
      · simp only [afterLiquidityAllocatorRet, if_true] at hret
        omega
  obtain ⟨callPc, rfl⟩ := selected
  rw [show cert.prog[198]? = some t_3793_c198 from rfl, Option.some.injEq] at found
  subst body
  have count := matched.length.symm.trans frameInfo.2
  change words.length = 9 at count
  rcases words with _ | ⟨dst, _ | ⟨caller, _ | ⟨key, _ | ⟨params, _ | ⟨delta, _ |
    ⟨fees, _ | ⟨off, _ | ⟨len, _ | ⟨localRet, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at count <;> try omega
  exact ⟨call, hc, callPc, inner, hookPacketNext_mem next, next, run, dest, dst, caller, key, params,
    delta, fees, off, len, localRet, by rw [popped.stack_eq, stack]; rfl, stack,
    popped.memory_eq, allocatorReturn_mem next run⟩

end Blanc.Lift.UniswapV4.PoolManager
