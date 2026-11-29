import Blanc.Lift.UniswapV4.PoolManager.ClearSpineTail
import Blanc.Lift.UniswapV4.PoolManager.SwapAfterEvent

/-! The first external-call candidate after a swap that skipped its before hook. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4.Proof

private def afterSwapHelpers (i : Nat) : Bool := [8, 59, 60, 61, 129, 157, 160, 173, 174, 193].contains i

private theorem afterSwap_noMessage {n : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunSpine cert n f endN) (check : noMessageTree .return_ afterSwapHelpers f = true)
    (cont : ∀ mid, endN = some mid → ∀ m ∈ Frame.Run.spine mid.run, NoMessagePoint .return_ m) :
    ∀ m ∈ Frame.Run.spine n.run, NoMessagePoint .return_ m := by
  apply noMessage_spine_ops (entries := afterSwapHelpers) _ hs check cont
  intro i g member eq
  have all : (List.range cert.prog.length).all (fun j => !afterSwapHelpers j ||
    cert.prog[j]?.elim false (noMessageTree .return_ afterSwapHelpers)) = true := by decide +kernel
  have h := List.all_eq_true.mp all i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp eq).1)
  simpa only [member, Bool.not_true, Bool.false_or, eq, Option.elim_some] using h

/-- The actual state at the first instruction encoding an enabled afterSwap callback. The two
words `unspec` and `spec` are the halves of the before-callback's delta. -/
structure AfterSwapEncoderAt (origin encoder : Frame.Run.Node) (endN : Option Frame.Run.Node)
    (ctx : CallContext) (M : Memory) (W : World) (hook key params delta off len unspec spec ret : U256)
    (rest : List U256) : Prop where
  path : QuietPrefix origin encoder
  other : hook.and mask160W ≠ ctx.caller.toU256
  enabled : hook.and 64 ≠ 0
  run : SFunc.RunSpine cert encoder t_3e40_c156 endN
  context : encoder.start.context = ctx
  stack : encoder.start.state.stack = params :: len :: off :: key :: hook :: unspec :: spec :: delta :: ret :: params :: rest
  memory : encoder.start.state.memory.ByteEq M
  world : encoder.start.state.world = W

/-- Either the remaining manager spine contains no call or its first possible call goes through
the enabled afterSwap encoder, which holds the two halves of the before-callback's delta. -/
theorem afterSwap_dispatch {origin nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : World} {hook key params delta off len before ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3d81_c156 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hook :: key :: params :: delta :: off :: len :: before :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (cont : ∀ mid, endN = some mid → ∀ m ∈ Frame.Run.spine mid.run, NoMessagePoint .return_ m)
    (prefixPath : QuietPrefix origin nd) :
    firstCallNode origin = none ∨ ∃ encoder,
      AfterSwapEncoderAt origin encoder endN ctx M W hook key params delta off len
        ((Bytes.toU256 [15]).signextend before) (before.arithmeticShiftRight (Bytes.toU256 [128]).toNat) ret rest := by
  let G := firstCallNode origin = none ∨ ∃ encoder,
      AfterSwapEncoderAt origin encoder endN ctx M W hook key params delta off len
        ((Bytes.toU256 [15]).signextend before) (before.arithmeticShiftRight (Bytes.toU256 [128]).toNat) ret rest
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix origin (fun _ _ => G)
  have skip {n : Frame.Run.Node} {f : SFunc} (run : SFunc.RunSpine cert n f endN)
      (ok : noMessageTree .return_ afterSwapHelpers f = true) : R n endN := by
    intro path
    left
    unfold firstCallNode
    rw [path.findCall]
    apply List.find?_eq_none.mpr
    intro m mem isCall
    rw [(afterSwap_noMessage run ok cont m mem).1] at isCall
    cases isCall
  have walk : R nd endN := by
    dsimp only [t_3d81_c156] at hs
    step_spine_all
    try norm_stack hst
    refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => skip run (by decide +kernel))
    intro nx other hs hc hst hm hw
    dsimp only [t_3da6_c156] at hs
    step_spine_all
    try norm_stack hst
    refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ => skip run (by decide +kernel)) ?_
    intro nx enabled hs hc hst hm hw path
    exact Or.inr ⟨_, path, Ne.symm (U256.eqCheck_eq_zero_iff.mp other), enabled, hs, hc, hst, hm, hw⟩
  exact walk prefixPath

/-- The swap event's caller accounting and ABI return contain no external message.
Following the actual internal call therefore yields exactly the same two alternatives. -/
theorem afterSwap_call_dispatch {origin call : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {d hook key params delta off len before ret : U256} {rest : List U256}
    (run : SFunc.RunSpine cert call (.callNext 156 t_078f_c7) none) (hc : call.start.context = ctx)
    (hst : call.start.state.stack = d :: hook :: key :: params :: delta :: off :: len :: before :: ret :: rest)
    (hm : call.start.state.memory.ByteEq M) (hw : call.start.state.world = W)
    (prefixPath : QuietPrefix origin call) :
    firstCallNode origin = none ∨ ∃ encoder endN,
      AfterSwapEncoderAt origin encoder endN ctx M W hook key params delta off len
        ((Bytes.toU256 [15]).signextend before) (before.arithmeticShiftRight (Bytes.toU256 [128]).toNat) ret rest := by
  have enter {inner : Frame.Run.Node} {endN : Option Frame.Run.Node} {dest : U256}
      (next : call.parentNext = some inner) (pop : PopBurn [dest] call.start.state inner.start.state)
      (op : call.start.getOp = some (.jump .jump)) (body : SFunc.RunSpine cert inner t_3d81_c156 endN)
      (cont : ∀ mid, endN = some mid → ∀ m ∈ Frame.Run.spine mid.run, NoMessagePoint .return_ m) :
      firstCallNode origin = none ∨ ∃ encoder,
      AfterSwapEncoderAt origin encoder endN ctx M W hook key params delta off len
        ((Bytes.toU256 [15]).signextend before) (before.arithmeticShiftRight (Bytes.toU256 [128]).toNat) ret rest := by
    have stack := pop.stack_eq
    rw [hst, List.singleton_append] at stack
    exact afterSwap_dispatch body ((Blanc.Lift.parentNext_context next).1.trans hc) (List.cons.inj stack).2.symm
      (fun j => (congrArg (fun mem => mem.byteAt j) pop.memory_eq).trans (hm j)) (pop.world_eq.trans hw)
      cont (prefixPath.trans (QuietPrefix.step next ((congrArg OpQuiet op).trans rfl)))
  cases run with
  | callHalt _ found op next pop body =>
    cases Option.some.inj (found.symm.trans (show cert.prog[156]? = some t_3d81_c156 from rfl))
    exact (enter next pop op body (fun _ h => by cases h)).imp_right (fun ⟨enc, h⟩ => ⟨enc, none, h⟩)
  | callRet _ _ found op next pop body _ cont =>
    cases Option.some.inj (found.symm.trans (show cert.prog[156]? = some t_3d81_c156 from rfl))
    apply (enter next pop op body ?_).imp_right (fun ⟨enc, h⟩ => ⟨enc, _, h⟩)
    intro mid he
    cases Option.some.inj he
    exact afterSwap_noMessage cont (by decide +kernel) (fun _ h => by cases h)

/-- Follow the swap event, the after-hook permission tests, and the remaining caller
accounting. The enabled arm retains the memory region below the event buffer. -/
theorem swapEvent_afterDispatch {origin event : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {a : SwapCallerResult} {x y free : U256} (run : SFunc.RunSpine cert event t_06e6_c7 none)
    (hc : event.start.context = ctx) (hs : event.start.state.stack = x :: y :: a.eventStack)
    (hm : event.start.state.memory.ByteEq M) (hw : event.start.state.world = W)
    (freeWord : M.wordAt 64 = free) (bound : free.toNat + 192 < 2^256)
    (pre : QuietPrefix origin event) :
    firstCallNode origin = none ∨ ∃ N encoder endN,
      AfterSwapEncoderAt origin encoder endN ctx N W ((N.wordAt a.hookPtr.toNat).and mask160W)
        a.keyPtr a.params a.delta a.dataOff a.dataLen ((Bytes.toU256 [15]).signextend a.beforeDelta)
        (a.beforeDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat) (Bytes.toU256 [0x07,0x8f])
        (a.keyPtr :: Bytes.toU256 [0x07,0xa2] :: a.hookPtr :: Bytes.toU256 [32] :: a.rest) ∧ N.AgreeOn 0 free.toNat M := by
  let G := firstCallNode origin = none ∨ ∃ N encoder endN,
    AfterSwapEncoderAt origin encoder endN ctx N W ((N.wordAt a.hookPtr.toNat).and mask160W)
        a.keyPtr a.params a.delta a.dataOff a.dataLen ((Bytes.toU256 [15]).signextend a.beforeDelta)
        (a.beforeDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat) (Bytes.toU256 [0x07,0x8f])
        (a.keyPtr :: Bytes.toU256 [0x07,0xa2] :: a.hookPtr :: Bytes.toU256 [32] :: a.rest) ∧ N.AgreeOn 0 free.toNat M
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  refine swapEvent_toAfter (R := WithQuietPrefix origin (fun _ _ => G)) run hc hs hm hw freeWord bound ?_ pre
  intro call N cont cx stack mem world kept path
  rcases afterSwap_call_dispatch cont cx stack mem world path with none | ⟨enc, endN, state⟩
  · exact Or.inl none
  · exact Or.inr ⟨N, enc, endN, state, kept⟩

end Blanc.Lift.UniswapV4.PoolManager
