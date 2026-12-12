import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerEntry
import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellLock

/-! # The request shells to the action loop, walked from the frame's first instruction

Row B2f of goal `blanc-uniswap-line-v1`. The two entries that run the action loop in their own
frame, `modifyLiquiditiesWithoutUnlock` and `unlockCallback`, are walked here from the frame's
first instruction in `Ahead F S C`, for any store and spawn obligations `S` and `C` for which the
action loop's walk is given (`ActionSpecs F S C (fun _ => True)`: every code the loop can read is
admitted, so every supported action's walk is needed; any other code reverts in the dispatcher).

* The prologue sets the free-memory pointer to `0x80` (`FmpOk`), the dispatcher follows the
  selector to the entry's wrapper (the short-input side is refuted from the call data's length).
* `withoutUnlockArm`: the decoders `157` and `176` (no store, no message, no memory write), the
  `isNotLocked` check, the `TSTORE` of `CALLER` (`0x157a`), the loop (`177`, `loopWalk`), and the
  release of the lock and `STOP`.
* `callbackArm`: the decoder `157`, the `onlyPoolManager` check (`0x18b5`), the inline validation
  loop over the parameters (`181`, `0x1927`), the action loop, and the reply's encoding and
  `RETURN`.

`NonHandlerSpecs` collects the walks of the nine actions that are not liquidity handlers, in
`ActionSpecs`' field shape; `allSpecs` puts them together with the six handlers' specs.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ShellLoop

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerEntry
open PoolManager (SelectorRoute findSelector)

/-! ### The action specs, put together -/

/-- **The nine actions that are not liquidity handlers**, each as `ActionSpecs` asks of it: a
`BodySpec` of its path in the dispatcher, entered with the code and the parameter slice above the
loop's return address. -/
structure NonHandlerSpecs (F : Frame.Run.Node) (S : Frame.Run.Node → Prop)
    (C : Frame.Run.Node → Spawn → Prop) : Prop where
  settle : BodySpec F S C t_3964_c239 3 fun _ => True
  settlePair : BodySpec F S C t_3920_c239 3 fun _ => True
  take : BodySpec F S C t_3998_c239 3 fun _ => True
  takePair : BodySpec F S C t_393c_c239 3 fun _ => True
  closeCurrency : BodySpec F S C t_39ca_c239 3 fun _ => True
  clearOrTake : BodySpec F S C t_39e5_c239 3 fun _ => True
  sweep : BodySpec F S C t_3a01_c239 3 fun _ => True
  wrap : BodySpec F S C t_3a28_c239 3 fun _ => True
  unwrap : BodySpec F S C t_3a82_c239 3 fun _ => True

/-- **Every action's walk**: the six handlers' specs and the nine others' give `ActionSpecs` for
every code. -/
theorem allSpecs {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    (increase : HandlerSpec F S C t_4b63_c262 6) (decrease : HandlerSpec F S C t_4a0e_c265 6)
    (mint : HandlerSpec F S C t_478a_c268 9) (burn : HandlerSpec F S C t_41c1_c272 5)
    (increaseDeltas : HandlerSpec F S C t_4a79_c264 5) (mintDeltas : HandlerSpec F S C t_4543_c270 8)
    (bodies : NonHandlerSpecs F S C) : ActionSpecs F S C fun _ => True where
  increase _ := increase
  decrease _ := decrease
  mint _ := mint
  burn _ := burn
  increaseDeltas _ := increaseDeltas
  mintDeltas _ := mintDeltas
  settle _ := bodies.settle
  settlePair _ := bodies.settlePair
  take _ := bodies.take
  takePair _ := bodies.takePair
  closeCurrency _ := bodies.closeCurrency
  clearOrTake _ := bodies.clearOrTake
  sweep _ := bodies.sweep
  wrap _ := bodies.wrap
  unwrap _ := bodies.unwrap

/-! ### The shells' helpers -/

/-- The calldata decoders `157` and `176`, the reply's encoders `114` and `180`, and what they
reach: no store, no message. -/
def shellQuiet : List Bool := (List.range cert.prog.length).map [2, 6, 114, 116, 118, 157, 176, 180, 200].contains

theorem shellQuiet_checked : entriesAheadQuiet cert.prog shellQuiet = true := by decide +kernel

/-- The decoders write no memory on their way to a return. -/
def shellMem : List Bool := (List.range cert.prog.length).map [157, 176].contains

theorem shellMem_checked : entriesNoMemWriteOnRet cert.prog shellMem = true := by decide +kernel

/-- The reverting helpers. -/
def shellClosed : List Bool := (List.range cert.prog.length).map [6, 116].contains

theorem shellClosed_checked : entriesAheadClosed cert.prog shellQuiet shellClosed = true := by
  decide +kernel

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **Cross a quiet helper that writes no memory**, for masks given by their checks: the walk goes
on at its return node, in the caller's context and memory, with the helper's results on the
stack. -/
theorem Ahead.callKeepWith {qm mm : List Bool} {nd : Frame.Run.Node} {f g : SFunc}
    {endN : Option Frame.Run.Node} {idx : Nat} {e : Entry} {ctx : CallContext} {M : Memory}
    {d : U256} {rest : List U256} (hq : entriesAheadQuiet cert.prog qm = true)
    (hmc : entriesNoMemWriteOnRet cert.prog mm = true) (found : cert.prog[idx]? = some g)
    (entry : cert.entries[idx]? = some e) (gq : g.aheadQuiet qm = true)
    (hmk : mm.getD idx false = true) (run : SFunc.RunPrefix cert nd (.callNext idx f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = d :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = ctx →
      mid.start.state.stack = out ++ rest.drop e.frame.length → mid.start.state.memory.ByteEq M →
      SFunc.RunPrefix cert mid f endN → Ahead F S C mid endN) :
    Ahead F S C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := Ahead F S C) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    exact SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) next
      (subrun.ahead_of_quiet hq gq (fun _ h => by cases h))
  | @callRet _ nx mid _ e' _ _ _ d he hg hop next burn subrun hstack cont =>
    cases Option.some.inj (hg.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    obtain ⟨out, len, stack⟩ := hstack
    rw [(List.cons.inj st).2.symm] at stack
    have midCtx := subrun.end_context.1.trans ((parentNext_context next).1.trans hc)
    have enterMem : nx.start.state.memory.ByteEq M := byteEq_of_eq burn.memory_eq hm
    have midMem : mid.start.state.memory.ByteEq M := fun j =>
      ((subrun.toSpine.noMemWriteOnRet_of_entry hmc hmk found) j).trans (enterMem j)
    exact SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) next
      (show Ahead F S C nx (some mid) from subrun.ahead_of_quiet hq gq (fun _ h => by
        cases Option.some.inj h
        exact k mid out len midCtx stack midMem cont))

/-- A list of length two. -/
theorem pair_of_length {S : List U256} {n : Nat} (h : S.length = n) (two : n = 2 := by rfl) :
    ∃ x y, S = [x, y] := by
  subst two
  match S, h with
  | [x, y], _ => exact ⟨x, y, rfl⟩

/-- The prologue's free-memory pointer. -/
theorem fmp_entry (mem : Memory) : FmpOk (mem.write 64 (Bytes.toU256 [0x80]).toBytes) := by
  unfold FmpOk
  rw [show (0x40 : Nat) = 64 from rfl, Memory.wordAt_write_self]
  decide

/-- Where `modifyLiquiditiesWithoutUnlock(bytes,bytes[])`'s action bytes begin in the call data:
past the selector, the offset word read at `4`, and the length word. -/
def wuActions (cd : Bytes) : U256 :=
  Bytes.toU256 [4] + Bytes.toU256 (cd.sliceD (Bytes.toU256 [4]).toNat 32 0) + Bytes.toU256 [32]

/-- The number of action bytes `modifyLiquiditiesWithoutUnlock` runs: its first argument's length
word. -/
def wuCount (cd : Bytes) : U256 :=
  Bytes.toU256 (cd.sliceD (Bytes.toU256 [4] + Bytes.toU256 (cd.sliceD (Bytes.toU256 [4]).toNat 32 0)).toNat 32 0)

/-- Where `modifyLiquiditiesWithoutUnlock`'s parameters' offsets table begins: past the offset
word read at `36` and the length word. -/
def wuParams (cd : Bytes) : U256 :=
  Bytes.toU256 [4] + Bytes.toU256 (cd.sliceD (Bytes.toU256 [36]).toNat 32 0) + Bytes.toU256 [32]

/-- `decode157` for any walk relation the loop carries (`LoopWalk`). -/
theorem decode157R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoopWalkF R] {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {W : World} {x0 x1 x2 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_02b7_c157 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD x0.toNat 32 0) ::
        (x0 + Bytes.toU256 [32]) :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → R mid none) :
    R nd ek := by
  dsimp only [t_02b7_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_02c4_c157] at hs
    repeat step_spine_input
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_02d6_c157] at hs
      repeat step_spine_input
      refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        dsimp only [t_02e4_c157] at hs
        refine cpsPre_ret (R := R) hs hc hst hm hw ?_
        intro mid same hc hst hm hw
        simp only [List.set] at hst
        exact LoopWalkF.irr (k mid same hc hst hm hw)
      · intro nx _ hs _ _ _ _
        exact LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel)
    · intro nx _ hs _ _ _ _
      exact LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel)

/-- **The action bytes' decoder `157`** (`0x02b7`, a calldata `bytes` argument), entered with the
pointer `x0` to the argument's length word and the call data's end: it returns the length (the word
at `x0`) and the offset `x0 + 32` of the bytes, or reverts. -/
theorem decode157 {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {W : World} {x0 x1 x2 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_02b7_c157 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD x0.toNat 32 0) ::
        (x0 + Bytes.toU256 [32]) :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decode157R hs hc hst hm hw k

/-- `decode176` for any walk relation the loop carries (`LoopWalk`). -/
theorem decode176R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoopWalkF R] {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {W : World} {x0 x1 x2 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_14a6_c176 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD x0.toNat 32 0) ::
        (x0 + Bytes.toU256 [32]) :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → R mid none) :
    R nd ek := by
  dsimp only [t_14a6_c176] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_14b3_c176] at hs
    repeat step_spine_input
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_14c5_c176] at hs
      repeat step_spine_input
      refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        dsimp only [t_14d6_c176] at hs
        refine cpsPre_ret (R := R) hs hc hst hm hw ?_
        intro mid same hc hst hm hw
        simp only [List.set] at hst
        exact LoopWalkF.irr (k mid same hc hst hm hw)
      · intro nx _ hs _ _ _ _
        exact LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel)
    · intro nx _ hs _ _ _ _
      exact LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel)

/-- **The parameters' decoder `176`** (`0x14a6`, a calldata `bytes[]` argument), entered with the
pointer `x0` to the argument's length word: it returns the length (the word at `x0`) and the
offset `x0 + 32` of the offsets table, or reverts. -/
theorem decode176 {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {W : World} {x0 x1 x2 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_14a6_c176 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD x0.toNat 32 0) ::
        (x0 + Bytes.toU256 [32]) :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decode176R hs hc hst hm hw k

/-- `withoutUnlockArmAtI` for any walk relation the loop carries where the finish matters
(`LoopWalkF`), the region after the loop given (`post`). -/
theorem withoutUnlockArmF {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} {Inv : Memory → Prop} (specs : LoopSpecG F Rs ActOk Inv)
    (ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (wuActions F.start.context.calldata) j)
        (paramOff F.start.context.calldata (wuParams F.start.context.calldata) j))
    (post : ∀ mid (T : SFunc), SFunc.RunPrefix cert mid T none → T.aheadQuiet shellQuiet = true →
      Rs (wuCount F.start.context.calldata).toNat mid none)
    {nd : Frame.Run.Node} {M : Memory} {W : World} {st : List U256} (fmp : Inv M)
    (hs : SFunc.RunPrefix cert nd t_0236_c349 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Rs 0 nd none := by
  dsimp only [t_0236_c349] at hs
  step_spine_all
  refine cpsPre_jump (R := Rs 0) (show cert.prog[90]? = some t_14d7_c90 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_14d7_c90] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ =>
    LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_14e4_c90] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ =>
    LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel))
  intro nx _ hs hc hst hm hw
  clear * - instR post specs ok fmp hs hc hst hm
  dsimp only [t_14f6_c90] at hs
  have hw : nx.start.state.world = nx.start.state.world := rfl
  repeat step_spine_input
  simp only [List.set] at hst
  refine LoopWalkF.enterCall (show cert.prog[157]? = some t_02b7_c157 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  refine decode157R hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Rs 0 mid none
  clear * - instR post specs ok fmp hs hc hst hm hw
  dsimp only [t_1503_c90] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ =>
    LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel))
  intro nx _ hs hc hst hm hw
  clear * - instR post specs ok fmp hs hc hst hm hw
  dsimp only [t_1516_c90] at hs
  repeat step_spine_input
  simp only [List.set] at hst
  refine LoopWalkF.enterCall (show cert.prog[176]? = some t_14a6_c176 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  refine decode176R hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Rs 0 mid none
  clear * - instR post specs ok fmp hs hc hst hm hw
  dsimp only [t_1523_c90] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ =>
    LoopWalkF.closed shellQuiet_checked shellClosed_checked hs (by decide +kernel) (by decide +kernel))
  intro nx _ hs hc hst hm hw
  clear * - instR post specs ok fmp hs hc hst hm hw
  dsimp only [t_1554_c90] at hs
  repeat step_spine_input
  refine cpsPre_tstore (R := Rs 0) hs hc hst hm ?_
  intro nx hs hc hst hm _
  have hw : nx.start.state.world = nx.start.state.world := rfl
  repeat step_spine_input
  refine LoopWalkF.enterCall (show cert.prog[177]? = some t_376b_c177 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm _ cont
  simp only [List.set] at hst
  refine loopWalkG specs ok fmp hs hc hst hm ?_
  intro mid M' same _ _ _ _
  exact post mid _ (cont mid same) (by decide +kernel)

/-- `withoutUnlockArmAtI` for any walk relation the loop carries (`LoopWalk`). -/
theorem withoutUnlockArmR {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalk (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r))
    (ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (wuActions F.start.context.calldata) j)
        (paramOff F.start.context.calldata (wuParams F.start.context.calldata) j))
    {nd : Frame.Run.Node} {M : Memory} {W : World} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_0236_c349 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Rs 0 nd none :=
  withoutUnlockArmF (LoopSpecG.ofR specs) ok (fun _ _ hs hf => LoopWalk.quiet shellQuiet_checked hs hf (fun _ h => by cases h)) fmp hs hc hst hm hw

/-- **The `modifyLiquiditiesWithoutUnlock` arm, from its wrapper, one obligation per round of the
action loop** (`HandlerEntry.loopWalkAtI`): the decoders, the `isNotLocked` check, the `TSTORE` of
`CALLER`, the action loop, the release of the lock. -/
theorem withoutUnlockArmAtI {Cs : Nat → Frame.Run.Node → Spawn → Prop}
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsAtH2 F S (Cs r) (Cs (r + 1)) (ActOk r))
    (ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (wuActions F.start.context.calldata) j)
        (paramOff F.start.context.calldata (wuParams F.start.context.calldata) j))
    {nd : Frame.Run.Node} {M : Memory} {W : World} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_0236_c349 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Ahead F S (Cs 0) nd none :=
  withoutUnlockArmR (Rs := fun r => Ahead F S (Cs r)) (fun r => (specs r).toR) ok fmp hs hc hst hm hw

/-- **The `modifyLiquiditiesWithoutUnlock` arm, from its wrapper**: the decoders, the
`isNotLocked` check, the `TSTORE` of `CALLER`, the action loop, the release of the lock. -/
theorem withoutUnlockArmAt {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAt F S C ActOk)
    (ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      ActOk (actionCode F.start.context.calldata (wuActions F.start.context.calldata) j)
        (paramOff F.start.context.calldata (wuParams F.start.context.calldata) j))
    {nd : Frame.Run.Node} {M : Memory} {W : World} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_0236_c349 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  withoutUnlockArmAtI (Cs := fun _ => C) (ActOk := fun _ => ActOk) (fun _ => specs.toH) ok fmp hs hc
    hst hm hw

/-- **The `modifyLiquiditiesWithoutUnlock` arm, every supported action admitted**
(`withoutUnlockArmAt`). -/
theorem withoutUnlockArm (specs : ActionSpecs F S C fun _ => True) {nd : Frame.Run.Node}
    {M : Memory} {W : World} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_0236_c349 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  withoutUnlockArmAt specs.toAt (fun _ _ => trivial) fmp hs hc hst hm hw

/-- **From the frame's first instruction to a selector's wrapper**: the prologue sets the
free-memory pointer, the call data is at least four bytes long (so the short-input side is not
taken), the first compare misses, and the ladder reaches the wrapper; for any walk relation. -/
theorem fromStart {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R] [SpineCut R]
    {sel : U256} {idx : Nat} {target : SFunc}
    (found : (findSelector sel 60 t_0032_c0).map Subtype.val = some idx)
    (entry : cert.prog[idx]? = some target) (first : sel ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a])
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = sel)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (arm : ∀ nx (M : Memory) (W' : World), FmpOk M →
      SFunc.RunPrefix cert nx target none → nx.start.context = F.start.context →
      nx.start.state.stack = [sel] → nx.start.state.memory.ByteEq M → nx.start.state.world = W' →
      R nx none) : R nd none := by
  obtain ⟨route⟩ : Nonempty (SelectorRoute sel t_0032_c0 idx) := by
    cases routeEq : findSelector sel 60 t_0032_c0 with
    | none => rw [routeEq] at found; cases found
    | some route =>
      rw [routeEq, Option.map_some, Option.some.injEq] at found
      exact ⟨found ▸ route.property⟩
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx short _ _ _ _ _
    refine (U256.eqCheck_eq_zero_iff.mp short (U256.ltCheck_eq_zero_of_toNat_le ?_)).elim
    rw [U256.toNat_toU256_of_lt (by omega)]
    exact long
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0022_c0] at hs
    repeat step_spine_input
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc stack hm hw
      exact route.enterPrefix entry hs hc stack hm hw fun nx hs hc hst hm hw =>
        arm nx _ _ (fmp_entry mem) hs hc hst hm hw
    · intro _ nonzero _ _ _ _ _
      exact (first (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim

/-- `withoutUnlockFrameAtI` for any walk relation the loop carries where the finish matters
(`LoopWalkF`), the region after the loop given (`post`). -/
theorem withoutUnlockFrameF {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} {Inv : Memory → Prop} (specs : LoopSpecG F Rs ActOk Inv) (inv : ∀ M, FmpOk M → Inv M)
    (ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (wuActions F.start.context.calldata) j)
        (paramOff F.start.context.calldata (wuParams F.start.context.calldata) j))
    (post : ∀ mid (T : SFunc), SFunc.RunPrefix cert mid T none → T.aheadQuiet shellQuiet = true →
      Rs (wuCount F.start.context.calldata).toNat mid none)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      ShellLock.Shell.selector .withoutUnlock)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Rs 0 nd none :=
  fromStart (idx := 349) (by decide +kernel) rfl (by decide) selector long sized hs hc hst hm hw
    fun _ _ _ fmp hs hc hst hm hw => withoutUnlockArmF specs ok post (inv _ fmp) hs hc hst hm hw

/-- `withoutUnlockFrameAtI` for any walk relation the loop carries (`LoopWalk`). -/
theorem withoutUnlockFrameR {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalk (Rs r)] 
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r))
    (ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (wuActions F.start.context.calldata) j)
        (paramOff F.start.context.calldata (wuParams F.start.context.calldata) j))
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      ShellLock.Shell.selector .withoutUnlock)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Rs 0 nd none :=
  withoutUnlockFrameF (LoopSpecG.ofR specs) (fun _ h => h) ok (fun _ _ hs hf => LoopWalk.quiet shellQuiet_checked hs hf (fun _ h => by cases h)) selector long sized hs hc hst hm hw

/-- **`modifyLiquiditiesWithoutUnlock`, from the frame's first instruction, one obligation per
round of the action loop**: every store and spawn of the frame satisfies `S` and `Cs 0`, given
every round's walk (round `j.toNat` for the loop index `j`, `HandlerEntry.loopWalkAtI`). -/
theorem withoutUnlockFrameAtI {Cs : Nat → Frame.Run.Node → Spawn → Prop}
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsAtH2 F S (Cs r) (Cs (r + 1)) (ActOk r))
    (ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      ActOk j.toNat (actionCode F.start.context.calldata (wuActions F.start.context.calldata) j)
        (paramOff F.start.context.calldata (wuParams F.start.context.calldata) j))
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      ShellLock.Shell.selector .withoutUnlock)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S (Cs 0) nd none :=
  withoutUnlockFrameR (Rs := fun r => Ahead F S (Cs r)) (fun r => (specs r).toR) ok selector long sized hs hc hst hm hw

/-- **`modifyLiquiditiesWithoutUnlock`, from the frame's first instruction**: every store and
spawn of the frame satisfies `S` and `C`, given every action's walk. -/
theorem withoutUnlockFrameAt {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAt F S C ActOk)
    (ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      ActOk (actionCode F.start.context.calldata (wuActions F.start.context.calldata) j)
        (paramOff F.start.context.calldata (wuParams F.start.context.calldata) j))
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      ShellLock.Shell.selector .withoutUnlock)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  withoutUnlockFrameAtI (Cs := fun _ => C) (ActOk := fun _ => ActOk) (fun _ => specs.toH) ok selector
    long sized hs hc hst hm hw

/-- **`modifyLiquiditiesWithoutUnlock` from the frame's first instruction, every supported action
admitted** (`withoutUnlockFrameAt`). -/
theorem withoutUnlockFrame (specs : ActionSpecs F S C fun _ => True)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      ShellLock.Shell.selector .withoutUnlock)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  withoutUnlockFrameAt specs.toAt (fun _ _ => trivial) selector long sized hs hc hst hm hw

/-- The first round of the parameters' validation loop is the later rounds'. -/
theorem check_head_eq : t_1927_c99 = t_1927_c181 := rfl

/-- The first round's exit is the later rounds'. -/
theorem check_exit_eq : t_1930_c99 = t_1930_c181 := rfl

/-- The first round's body is the later rounds'. -/
theorem check_body_eq : t_196f_c99 = t_196f_c181 := rfl

/-- **The parameters' check passed**: from the loop's exit (`0x1930`), the bound check, the action
loop, the reply's encoding and `RETURN`. -/
theorem checkExit (specs : ActionSpecs F S C fun _ => True) {nd : Frame.Run.Node} {M : Memory}
    {W : World} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_1930_c181 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 ::
      x11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) : Ahead F S C nd none := by
  dsimp only [t_1930_c181] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ =>
    hs.ahead_of_closed shellQuiet_checked shellClosed_checked (by decide +kernel))
  intro nx _ hs hc hst hm hw
  clear * - specs fmp hs hc hst hm hw
  dsimp only [t_1941_c181] at hs
  repeat step_spine_input
  simp only [List.set] at hst
  refine Ahead.enterCall (show cert.prog[177]? = some t_376b_c177 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm _ cont
  refine loopWalk specs (fun _ _ => trivial) fmp hs hc hst hm ?_
  intro mid M' same _ _ _ _
  exact (cont mid same).ahead_of_quiet shellQuiet_checked (by decide +kernel) (fun _ h => by cases h)

/-- **The parameters' validation loop's body** (`0x196f`), to its jump back to the head. -/
theorem checkBody {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R] [SpineCut R]
    {nd : Frame.Run.Node} {M : Memory} {W : World}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_196f_c181 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 ::
      x11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : U256) (rest' : List U256),
      SFunc.RunPrefix cert nx t_1927_c181 none → nx.start.context = F.start.context →
      nx.start.state.stack = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: y8 :: y9 :: y10 :: rest' →
      nx.start.state.memory.ByteEq M → R nx none) : R nd none := by
  dsimp only [t_196f_c181] at hs
  repeat step_spine_input
  simp only [List.set] at hst
  refine cpsPre_jump (R := R) (show cert.prog[181]? = some t_1927_c181 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm _
  exact k nx _ _ _ _ _ _ _ _ _ _ _ _ hs hc hst hm

/-- **The parameters' validation loop** (`181`, `0x1927`), from its head: each round either exits
to `checkExit` or runs the body and jumps back to the head. -/
theorem checkLoop (specs : ActionSpecs F S C fun _ => True) {M : Memory} (fmp : FmpOk M) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : U256)
      (rest : List U256), (Frame.Run.spine nd.run).length < N →
      SFunc.RunPrefix cert nd t_1927_c181 none → nd.start.context = F.start.context →
      nd.start.state.stack = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: y8 :: y9 :: y10 :: rest →
      nd.start.state.memory.ByteEq M → Ahead F S C nd none := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
    intro nd y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 rest hN hs hc hst hm
    dsimp only [t_1927_c181] at hs
    cases hs with
    | cut hop hpn => exact SpineCut.cut (R := Ahead F S C) hop rfl (by intro h; cases h) hpn
    | dest hop hpn hb hs =>
    refine SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) hpn
      (AheadLt.ahead (L := (Frame.Run.spine nd.run).length) ?_ (spine_length_lt_of_parentNext hpn))
    rename_i nx
    have hst : nx.start.state.stack = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: y8 :: y9 :: y10 ::
      rest := (Burn.stack_eq hb).trans hst
    have hm : nx.start.state.memory.ByteEq M :=
      fun j => (congrArg (fun m => m.byteAt j) (Burn.memory_eq hb)).trans (hm j)
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hle : (Frame.Run.spine nd.run).length ≤ N := by omega
    obtain ⟨W, hw⟩ : ∃ W, nx.start.state.world = W := ⟨_, rfl⟩
    clear hop hpn hb hN
    generalize (Frame.Run.spine nd.run).length = L at hle
    clear * - specs fmp IH hs hc hst hm hw hle
    repeat lt_step
    refine cpsPre_branch (R := AheadLt F S C L) hs hc hst hm hw
      (fun nx _ hs hc hst hm hw _ => checkExit specs fmp hs hc hst hm hw) ?_
    intro nx _ hs hc hst hm hw
    exact checkBody (R := AheadLt F S C L) hs hc hst hm hw
      fun nx _ _ _ _ _ _ _ _ _ _ _ _ hs hc hst hm hlt => IH nx _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hs hc hst hm

/-- **The `unlockCallback` arm, from its wrapper**: the call-value and length checks, the decoder
`157`, the `onlyPoolManager` check, the parameters' validation loop, the action loop, the reply. -/
theorem callbackArm (specs : ActionSpecs F S C fun _ => True) {nd : Frame.Run.Node}
    {M : Memory} {W : World} {s0 : U256} {st : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_0209_c358 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = s0 :: st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Ahead F S C nd none := by
  dsimp only [t_0209_c358] at hs
  step_spine_all
  refine cpsPre_jump (R := Ahead F S C) (show cert.prog[99]? = some t_1884_c99 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1884_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ =>
    hs.ahead_of_closed shellQuiet_checked shellClosed_checked (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_188a_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ =>
    hs.ahead_of_closed shellQuiet_checked shellClosed_checked (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_1896_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ =>
    hs.ahead_of_closed shellQuiet_checked shellClosed_checked (by decide +kernel))
  intro nx _ hs hc hst hm hw
  clear * - specs fmp hs hc hst hm
  dsimp only [t_18a8_c99] at hs
  have hw : nx.start.state.world = nx.start.state.world := rfl
  repeat step_spine_input
  simp only [List.set] at hst
  refine Ahead.callKeepWith shellQuiet_checked shellMem_checked rfl rfl (by decide +kernel)
    (by decide +kernel) hs hc hst hm ?_
  intro mid out len hc hst hm hs
  obtain ⟨x, y, rfl⟩ := pair_of_length len
  simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.cons_append,
    List.nil_append] at hst
  clear * - specs fmp hs hc hst hm
  dsimp only [t_18b5_c99] at hs
  have hw : mid.start.state.world = mid.start.state.world := rfl
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ =>
    hs.ahead_of_closed shellQuiet_checked shellClosed_checked (by decide +kernel))
  intro nx _ hs hc hst hm hw
  clear * - specs fmp hs hc hst hm hw
  dsimp only [t_18e7_c99] at hs
  repeat step_spine_input
  clear * - specs fmp hs hc hst hm hw
  simp only [List.set] at hst
  rw [check_exit_eq, check_body_eq] at hs
  refine cpsPre_branch (R := Ahead F S C) hs hc hst hm hw
    (fun nx _ hs hc hst hm hw => checkExit specs fmp hs hc hst hm hw) ?_
  intro nx _ hs hc hst hm hw
  exact checkBody (R := Ahead F S C) hs hc hst hm hw fun nx _ _ _ _ _ _ _ _ _ _ _ _ hs hc hst hm =>
    checkLoop specs fmp _ nx _ _ _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_self _) hs hc hst hm

/-- **`unlockCallback`, from the frame's first instruction**: every store and spawn of the frame
satisfies `S` and `C`, given every action's walk. -/
theorem callbackFrame (specs : ActionSpecs F S C fun _ => True)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x91, 0xdd, 0x73, 0x46])
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : Ahead F S C nd none :=
  fromStart (idx := 358) (by decide +kernel) rfl (by decide) selector long sized hs hc hst hm hw
    fun _ _ _ fmp hs hc hst hm hw => callbackArm specs fmp hs hc hst hm hw

end

end Blanc.Lift.UniswapV4.PositionManager.ShellLoop
