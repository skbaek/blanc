import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerFmp
import Blanc.Lift.ReturnDataStep
import Blanc.Composition.Lift.UniswapV4.PositionManager.TailKit
import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellLock

/-! # The action loop, its dispatch, and what each action handler is handed at its entry

Row B2f of goal `blanc-uniswap-line-v1`. The request shells (`modifyLiquiditiesWithoutUnlock` and
`unlockCallback`) run the action loop `177` (`0x376b`) on the two decoded calldata arrays: the
action bytes `(a0, a1)` (offset, length) and the parameters `(a2, a3)`. The loop checks that both
have one length (else `InputLengthMismatch`), then for each index `i < a1` (`0x3778`, entry `240`
after the first round) decodes the `i`-th parameter slice (`184`), reads the action code (the byte
of the call data at `a0 + i`), and runs the dispatcher `239` (`0x37fc`) on them.

The dispatcher compares the code with the six liquidity handlers' (`0x00` increase, `0x01`
decrease, `0x02` mint, `0x03` burn, `0x04` increase from deltas, `0x05` mint from deltas) and the
nine others the position manager supports (`0x0b` settle, `0x0d` settle pair, `0x0e` take, `0x11`
take pair, `0x12` close currency, `0x13` clear or take, `0x14` sweep, `0x15` wrap, `0x16` unwrap);
any other code reverts (`UnsupportedAction`). A handler's parameters are decoded by one of four
calldata decoders (`261`, `263`, `266`, `269`), whose last result, the hook data's length, is masked
to 32 bits; the two minting handlers also map their recipient (`267`).

The walk is parametric in the handlers' and the actions' own walks:

* `BodySpec F S C body n pre`: a walk of the tree `body` entered with `n` arguments satisfying
  `pre` above a return address, a valid free-memory pointer (`FmpOk`), in `F`'s context; it proves
  `Ahead F S C` up to its return, provided the continuation does, and hands the continuation a
  valid free-memory pointer and the stack below the return address.
* `HandlerSpec F S C body n`: a `BodySpec` whose last argument (the hook data's length) is below
  `2^64`, the decoders' bound. The burn's `HandlerBurnNotify.burnWalk` is one (`HandlerEntryBurn`).

`dispatchWalk` walks `239` for a code `act` satisfying a predicate `ActOk` (a request whose codes
avoid some handlers needs no walk of those), with one hypothesis per code; `loopWalk` walks the loop
from `0x376b`, given `ActOk` of every code the loop reads.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerEntry

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit

/-! ### Walk lengths -/

/-- A step strictly shortens the spine. -/
theorem spine_length_lt_of_parentNext {nd nx : Frame.Run.Node} (h : nd.parentNext = some nx) :
    (Frame.Run.spine nx.run).length < (Frame.Run.spine nd.run).length := by
  rw [spine_of_parentNext_some h, List.length_cons]
  omega

/-- A certified run that returns ends strictly later on the spine. -/
theorem _root_.Blanc.Lift.SFunc.RunPrefix.end_shorter {c : Cert} {nd mid : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunPrefix c nd f (some mid)) :
    (Frame.Run.spine mid.run).length < (Frame.Run.spine nd.run).length := by
  have h := hs.toSpine
  clear hs
  generalize hend : (some mid : Option Frame.Run.Node) = endN at h
  induction h generalizing mid with
  | zero _ _ hpn _ _ ih => exact (ih hend).trans (spine_length_lt_of_parentNext hpn)
  | succ _ _ _ _ hpn _ _ ih => exact (ih hend).trans (spine_length_lt_of_parentNext hpn)
  | toZero _ _ hpn _ _ ih => exact (ih hend).trans (spine_length_lt_of_parentNext hpn)
  | toSucc _ _ _ _ _ hpn _ _ ih => exact (ih hend).trans (spine_length_lt_of_parentNext hpn)
  | last => cases hend
  | next _ _ hpn _ _ ih => exact (ih hend).trans (spine_length_lt_of_parentNext hpn)
  | dest _ hpn _ _ ih => exact (ih hend).trans (spine_length_lt_of_parentNext hpn)
  | jump _ _ _ hpn _ _ ih => exact (ih hend).trans (spine_length_lt_of_parentNext hpn)
  | ret _ _ hpn _ => cases hend; exact spine_length_lt_of_parentNext hpn
  | callHalt => cases hend
  | callRet _ _ _ _ hpn _ _ _ _ ih1 ih2 =>
    exact (ih2 hend).trans ((ih1 rfl).trans (spine_length_lt_of_parentNext hpn))
  | pcAt _ _ hpn _ _ _ ih => exact (ih hend).trans (spine_length_lt_of_parentNext hpn)

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **`Ahead` below a length bound**: `Ahead` at `nd`, given that `nd`'s spine is shorter than `L`.
The loop's walk runs in it, so that a later round's head is known to be strictly later. -/
def AheadLt (F : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (L : Nat) (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  (Frame.Run.spine nd.run).length < L → Ahead F S C nd endN

instance {L : Nat} : SpineStep (AheadLt F S C L) where
  step hop quiet noStore next k := fun h =>
    SpineStep.step (R := Ahead F S C) hop quiet noStore next
      (k ((spine_length_lt_of_parentNext next).trans h))

instance {L : Nat} : SpineCut (AheadLt F S C L) where
  cut hop quiet noStore last := fun _ => SpineCut.cut (R := Ahead F S C) hop quiet noStore last

/-- `Ahead` at a node from `AheadLt` with a bound above its length. -/
theorem AheadLt.ahead {L : Nat} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (h : AheadLt F S C L nd endN) (lt : (Frame.Run.spine nd.run).length < L) : Ahead F S C nd endN :=
  h lt

end

/-! ### The walks the loop carries -/

/-- **What the action loop, its dispatcher and the request shells ask of a walk relation**: it
passes back over a quiet non-store step (`SpineStep`) and holds where the frame stops after one
(`SpineCut`), ignores the walk's declared end (`irr`), holds at a region that halts in the frame
with neither stores nor messages (`closed`), and passes back over a store- and message-free region
to that region's return (`quiet`). `Ahead F S C` is one; so is any such relation below a length
bound (`WalkLt`). -/
class LoopWalk (R : Frame.Run.Node → Option Frame.Run.Node → Prop) : Prop
    extends SpineStep R, SpineCut R where
  irr {nd : Frame.Run.Node} {e e' : Option Frame.Run.Node} : R nd e → R nd e'
  closed {quiet closed : List Bool} {nd : Frame.Run.Node} {f : SFunc} {e : Option Frame.Run.Node} :
    entriesAheadQuiet cert.prog quiet = true → entriesAheadClosed cert.prog quiet closed = true →
    SFunc.RunPrefix cert nd f e → f.aheadClosed quiet closed = true → R nd e
  quiet {mask : List Bool} {nd : Frame.Run.Node} {f : SFunc} {e : Option Frame.Run.Node} :
    entriesAheadQuiet cert.prog mask = true → SFunc.RunPrefix cert nd f e → f.aheadQuiet mask = true →
    (∀ mid, e = some mid → R mid none) → R nd e

instance {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop} :
    LoopWalk (Ahead F S C) where
  irr h := h
  closed hq hent hs hf := hs.ahead_of_closed hq hent hf
  quiet hent hs hf hend := hs.ahead_of_quiet hent hf hend

/-- **A walk relation below a length bound**: `R` at `nd`, given that `nd`'s spine is shorter than
`L` (`AheadLt` for any relation). -/
def WalkLt (R : Frame.Run.Node → Option Frame.Run.Node → Prop) (L : Nat) (nd : Frame.Run.Node)
    (endN : Option Frame.Run.Node) : Prop :=
  (Frame.Run.spine nd.run).length < L → R nd endN

instance {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoopWalk R] {L : Nat} :
    LoopWalk (WalkLt R L) where
  step hop quiet noStore next k := fun h =>
    SpineStep.step (R := R) hop quiet noStore next (k ((spine_length_lt_of_parentNext next).trans h))
  cut hop quiet noStore last := fun _ => SpineCut.cut (R := R) hop quiet noStore last
  irr h := fun lt => LoopWalk.irr (h lt)
  closed hq hent hs hf := fun _ => LoopWalk.closed hq hent hs hf
  quiet hent hs hf hend := fun lt => LoopWalk.quiet hent hs hf fun mid same =>
    hend mid same (by subst same; exact hs.end_shorter.trans lt)

/-- `R` at a node from `WalkLt R` with a bound above its length. -/
theorem WalkLt.run {R : Frame.Run.Node → Option Frame.Run.Node → Prop} {L : Nat} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} (h : WalkLt R L nd endN) (lt : (Frame.Run.spine nd.run).length < L) :
    R nd endN :=
  h lt

/-- **A walk relation the loop carries where the frame's finish matters**: as `LoopWalk`, but a
closed or quiet region is asked for only when its tree is also free of finishing leaves
(`SFunc.noFinish` over `TailKit.finMask`), so that `Ends` is one. Every `LoopWalk` is one. -/
class LoopWalkF (R : Frame.Run.Node → Option Frame.Run.Node → Prop) : Prop
    extends SpineStep R, SpineCut R where
  irr {nd : Frame.Run.Node} {e e' : Option Frame.Run.Node} : R nd e → R nd e'
  closed {quiet closed : List Bool} {nd : Frame.Run.Node} {f : SFunc} {e : Option Frame.Run.Node} :
    entriesAheadQuiet cert.prog quiet = true → entriesAheadClosed cert.prog quiet closed = true →
    SFunc.RunPrefix cert nd f e → f.aheadClosed quiet closed = true →
    f.noFinish true TailKit.finMask = true → R nd e
  quiet {mask : List Bool} {nd : Frame.Run.Node} {f : SFunc} {e : Option Frame.Run.Node} :
    entriesAheadQuiet cert.prog mask = true → SFunc.RunPrefix cert nd f e → f.aheadQuiet mask = true →
    f.noFinish true TailKit.finMask = true → (∀ mid, e = some mid → R mid none) → R nd e

instance {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoopWalk R] : LoopWalkF R where
  irr h := LoopWalk.irr h
  closed hq hent hs hf _ := LoopWalk.closed hq hent hs hf
  quiet hent hs hf _ hend := LoopWalk.quiet hent hs hf hend

instance {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoopWalkF R] {L : Nat} :
    LoopWalkF (WalkLt R L) where
  step hop quiet noStore next k := fun h =>
    SpineStep.step (R := R) hop quiet noStore next (k ((spine_length_lt_of_parentNext next).trans h))
  cut hop quiet noStore last := fun _ => SpineCut.cut (R := R) hop quiet noStore last
  irr h := fun lt => LoopWalkF.irr (h lt)
  closed hq hent hs hf hn := fun _ => LoopWalkF.closed hq hent hs hf hn
  quiet hent hs hf hn hend := fun lt => LoopWalkF.quiet hent hs hf hn fun mid same =>
    hend mid same (by subst same; exact hs.end_shorter.trans lt)

/-- Enter an internal helper, keeping its return continuation (`cpsPre_enterCall` for a
`LoopWalkF`). -/
theorem LoopWalkF.enterCall {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoopWalkF R]
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} {idx : Nat} {g : SFunc}
    {ctx : CallContext} {mem : Memory} {W : World} {d : U256} {rest : List U256}
    (found : cert.prog[idx]? = some g)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunPrefix cert nx g ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunPrefix cert mid f endN) → R nx ek) : R nd endN :=
  cpsPre_enterCall (R := R) (fun _ _ _ h => LoopWalkF.irr h) found run hc hst hm hw k

/-- Enter an internal helper, keeping its return continuation (`cpsPre_enterCall` for a
`LoopWalk`). -/
theorem LoopWalk.enterCall {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoopWalk R]
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} {idx : Nat} {g : SFunc}
    {ctx : CallContext} {mem : Memory} {W : World} {d : U256} {rest : List U256}
    (found : cert.prog[idx]? = some g)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunPrefix cert nx g ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunPrefix cert mid f endN) → R nx ek) : R nd endN :=
  LoopWalkF.enterCall found run hc hst hm hw k

/-! ### The helpers the loop and the dispatcher cross without looking inside -/

/-- The parameter slicer (`184`, with its bounds helper `243`), the recipient map (`267`, with the
revert `2`), and the two reverting helpers (`271`, `288`). -/
def quietMask : List Bool :=
  (List.range cert.prog.length).map [2, 184, 243, 267, 271, 288].contains

theorem quiet_checked : entriesAheadQuiet cert.prog quietMask = true := by decide +kernel

/-- The reverting helper. -/
def closedMask : List Bool := (List.range cert.prog.length).map [271].contains

theorem closed_checked : entriesAheadClosed cert.prog quietMask closedMask = true := by decide +kernel

/-- The helpers that write no memory on their way to a return. -/
def memMask : List Bool := (List.range cert.prog.length).map [2, 184, 243, 267].contains

theorem mem_checked : entriesNoMemWriteOnRet cert.prog memMask = true := by decide +kernel

private theorem entry_quiet {k : Nat} {g : SFunc} (hmk : quietMask.getD k false = true)
    (hg : cert.prog[k]? = some g) : g.aheadQuiet quietMask = true := by
  have hent := quiet_checked
  unfold entriesAheadQuiet at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < cert.prog.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- **Cross a quiet helper that writes no memory**, for a `LoopWalkF`: the walk goes on at its
return node, in the caller's context and memory, with the helper's results on the stack. -/
theorem LoopWalkF.callKeep {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoopWalkF R]
    {idx : Nat} {g : SFunc} {e : Entry} {ctx : CallContext} {M : Memory}
    {d : U256} {rest : List U256} (found : cert.prog[idx]? = some g)
    (entry : cert.entries[idx]? = some e) (hq : quietMask.getD idx false = true)
    (hmk : memMask.getD idx false = true) (hfm : TailKit.finMask.getD idx false = true)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = ctx →
      mid.start.state.stack = out ++ rest.drop e.frame.length → mid.start.state.memory.ByteEq M →
      SFunc.RunPrefix cert mid f endN → R mid endN) :
    R nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := R) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    exact SpineStep.step (R := R) hop rfl (by intro h; cases h) next
      (LoopWalkF.irr (LoopWalkF.quiet quiet_checked subrun (entry_quiet hq found) (entry_noFinish TailKit.fin_checked hfm found) (fun _ h => by cases h)))
  | @callRet _ nx mid _ e' _ _ _ d he hg hop next burn subrun hstack cont =>
    cases Option.some.inj (hg.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack : nx.start.state.stack = rest := (List.cons.inj st).2.symm
    obtain ⟨out, len, stack⟩ := hstack
    rw [enterStack] at stack
    have midCtx := subrun.end_context.1.trans ((parentNext_context next).1.trans hc)
    have enterMem : nx.start.state.memory.ByteEq M := byteEq_of_eq burn.memory_eq hm
    have midMem : mid.start.state.memory.ByteEq M := fun j =>
      ((subrun.toSpine.noMemWriteOnRet_of_entry mem_checked hmk found) j).trans (enterMem j)
    exact SpineStep.step (R := R) hop rfl (by intro h; cases h) next
      (LoopWalkF.irr (LoopWalkF.quiet quiet_checked subrun (entry_quiet hq found) (entry_noFinish TailKit.fin_checked hfm found) (fun _ h => by
        cases Option.some.inj h
        exact LoopWalkF.irr (k mid out len midCtx stack midMem cont))))

/-- The quiet helpers are free of finishing leaves. -/
theorem quiet_fin : (List.range cert.prog.length).all (fun k => !quietMask.getD k false ||
    TailKit.finMask.getD k false) = true := by decide +kernel

theorem quietMask_fin {idx : Nat} (hq : quietMask.getD idx false = true) :
    TailKit.finMask.getD idx false = true := by
  have h := quiet_fin
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  have lt : idx < cert.prog.length := by
    by_contra hge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
      simp only [quietMask, List.length_map, List.length_range]; omega)] at hq
    cases hq
  rcases h idx lt with hf | ht
  · rw [hq] at hf; cases hf
  · exact ht

/-- **Cross a quiet helper that writes no memory**, for a `LoopWalk` (`LoopWalkF.callKeep`). -/
theorem LoopWalk.callKeep {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoopWalk R]
    {idx : Nat} {g : SFunc} {e : Entry} {ctx : CallContext} {M : Memory}
    {d : U256} {rest : List U256} (found : cert.prog[idx]? = some g)
    (entry : cert.entries[idx]? = some e) (hq : quietMask.getD idx false = true)
    (hmk : memMask.getD idx false = true)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = ctx →
      mid.start.state.stack = out ++ rest.drop e.frame.length → mid.start.state.memory.ByteEq M →
      SFunc.RunPrefix cert mid f endN → R mid endN) :
    R nd endN :=
  LoopWalkF.callKeep found entry hq hmk (quietMask_fin hq) run hc hst hm k

/-- Enter an internal helper below a length bound, keeping its return continuation
(`Ahead.enterCall`). -/
theorem AheadLt.enterCall {L idx : Nat} {g : SFunc} {ctx : CallContext} {mem : Memory} {W : World}
    {d : U256} {rest : List U256} (found : cert.prog[idx]? = some g)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunPrefix cert nx g ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunPrefix cert mid f endN) → AheadLt F S C L nx ek) :
    AheadLt F S C L nd endN :=
  LoopWalk.enterCall (R := WalkLt (Ahead F S C) L) found run hc hst hm hw k

/-- **Cross a quiet helper that writes no memory**, below a length bound: the walk goes on at its
return node, in the caller's context and memory, with the helper's results on the stack. -/
theorem AheadLt.callKeep {L idx : Nat} {g : SFunc} {e : Entry} {ctx : CallContext} {M : Memory}
    {d : U256} {rest : List U256} (found : cert.prog[idx]? = some g)
    (entry : cert.entries[idx]? = some e) (hq : quietMask.getD idx false = true)
    (hmk : memMask.getD idx false = true)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = ctx →
      mid.start.state.stack = out ++ rest.drop e.frame.length → mid.start.state.memory.ByteEq M →
      SFunc.RunPrefix cert mid f endN → AheadLt F S C L mid endN) :
    AheadLt F S C L nd endN :=
  LoopWalk.callKeep (R := WalkLt (Ahead F S C) L) found entry hq hmk run hc hst hm k

/-- **Cross a quiet helper that writes no memory** (`LoopWalk.callKeep` for `Ahead`). -/
theorem Ahead.callKeep {idx : Nat} {g : SFunc} {e : Entry} {ctx : CallContext} {M : Memory}
    {d : U256} {rest : List U256} (found : cert.prog[idx]? = some g)
    (entry : cert.entries[idx]? = some e) (hq : quietMask.getD idx false = true)
    (hmk : memMask.getD idx false = true)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = ctx →
      mid.start.state.stack = out ++ rest.drop e.frame.length → mid.start.state.memory.ByteEq M →
      SFunc.RunPrefix cert mid f endN → Ahead F S C mid endN) :
    Ahead F S C nd endN :=
  LoopWalk.callKeep (R := Ahead F S C) found entry hq hmk run hc hst hm k

end

/-! ### What a handler is handed, and what it hands back -/

/-- **A walk of a tree entered with `n` arguments satisfying `pre`, with one obligation ahead of
its return and another from there on.** From a node running `body` in `F`'s context, with
`args ++ ret :: rest` on the stack and a memory with a valid free-memory pointer, every store and
spawn ahead satisfies `S` and `C`, provided every store and spawn from the return node on
satisfies `S` and `C'`; the return node sees `rest` and a memory with a valid free-memory
pointer. -/
def BodySpec2 (F : Frame.Run.Node) (S : Frame.Run.Node → Prop)
    (C C' : Frame.Run.Node → Spawn → Prop) (body : SFunc) (n : Nat) (pre : List U256 → Prop) : Prop :=
  ∀ (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (args : List U256) (ret : U256)
    (rest : List U256), args.length = n → pre args → FmpOk M →
    SFunc.RunPrefix cert nd body ek → nd.start.context = F.start.context →
    nd.start.state.stack = args ++ ret :: rest → nd.start.state.memory.ByteEq M →
    (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C' mid none) →
    Ahead F S C nd ek

/-- **`BodySpec2` for any walk relations**: from a node running `body` in `F`'s context, with
`args ++ ret :: rest` on the stack and a memory with a valid free-memory pointer, `R` holds,
provided `R'` holds from the return node on; the return node sees `rest` and a memory with a valid
free-memory pointer. `BodySpec2 F S C C'` is `BodySpecR F (Ahead F S C) (Ahead F S C')`. -/
def BodySpecR (F : Frame.Run.Node) (R R' : Frame.Run.Node → Option Frame.Run.Node → Prop)
    (body : SFunc) (n : Nat) (pre : List U256 → Prop) : Prop :=
  ∀ (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (args : List U256) (ret : U256)
    (rest : List U256), args.length = n → pre args → FmpOk M →
    SFunc.RunPrefix cert nd body ek → nd.start.context = F.start.context →
    nd.start.state.stack = args ++ ret :: rest → nd.start.state.memory.ByteEq M →
    (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' → R' mid none) →
    R nd ek

/-- **A walk of a tree entered with `n` arguments satisfying `pre`** (`BodySpec2` with one
obligation throughout). From a node running `body` in `F`'s context, with `args ++ ret :: rest` on
the stack and a memory with a valid free-memory pointer, every store and spawn ahead satisfies `S`
and `C`, provided this holds from the return node on; the return node sees `rest` and a memory
with a valid free-memory pointer. -/
def BodySpec (F : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (body : SFunc) (n : Nat) (pre : List U256 → Prop) : Prop :=
  BodySpec2 F S C C body n pre

/-- `Ahead` asks less of a weaker obligation. -/
theorem Ahead.mono_spawn {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C C' : Frame.Run.Node → Spawn → Prop} (hC : ∀ x s, C x s → C' x s) {nd : Frame.Run.Node}
    {e : Option Frame.Run.Node} (h : Ahead F S C nd e) : Ahead F S C' nd e :=
  fun loc x hx => ⟨(h loc x hx).1, fun s sp => hC x s ((h loc x hx).2 s sp)⟩

/-- **A one-obligation walk is a two-obligation walk whose continuation's obligation implies
it.** -/
theorem BodySpec2.mono {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C C' : Frame.Run.Node → Spawn → Prop} {body : SFunc} {n : Nat} {pre : List U256 → Prop}
    (spec : BodySpec F S C body n pre) (hC : ∀ x s, C' x s → C x s) :
    BodySpec2 F S C C' body n pre :=
  fun nd ek M args ret rest len h fmp hs hc hst hm k =>
    spec nd ek M args ret rest len h fmp hs hc hst hm
      fun mid M' same hc hst hm f => Ahead.mono_spawn hC (k mid M' same hc hst hm f)

/-- **The interface of a liquidity handler**: a `BodySpec` of the handler's entry tree whose last
argument, the hook data's length, is below `2^64` (the decoders mask it to 32 bits). -/
def HandlerSpec (F : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (body : SFunc) (n : Nat) : Prop :=
  BodySpec F S C body n fun args => (args.getLastD 0).toNat < 2 ^ 64

/-- A `BodySpec` asks less of a weaker precondition. -/
theorem BodySpec.mono {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    {body : SFunc} {n : Nat} {P Q : List U256 → Prop} (h : ∀ args, P args → Q args)
    (spec : BodySpec F S C body n Q) : BodySpec F S C body n P :=
  fun nd ek M args ret rest len pre => spec nd ek M args ret rest len (h _ pre)

/-! ### What each handler is handed, as words of its parameter slice

The decoders read the parameters of an action from the call data at the slice's offset `p` (the
`bytes` element's first byte): the word at `p + 32 k` is the action's `k`-th parameter. -/

/-- **The arguments the increase and the decrease are handed** (decoder `261`): the parameter
slice's words `0` (the token), `1` (the liquidity), `2` and `3` (the two amounts), then the hook
data's offset and length. -/
def incDecList (cd : Bytes) (p off len : U256) : List U256 :=
  [Bytes.toU256 (cd.sliceD p.toNat 32 0), Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [32]).toNat 32 0),
    Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [64]).toNat 32 0), Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [96]).toNat 32 0), off, len]

/-- **The arguments the burn and the increase from deltas are handed** (decoder `263`): the
parameter slice's words `0` (the token), `1` and `2`, then the hook data's offset and length. -/
def burnList (cd : Bytes) (p off len : U256) : List U256 :=
  [Bytes.toU256 (cd.sliceD p.toNat 32 0), Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [32]).toNat 32 0),
    Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [64]).toNat 32 0), off, len]

/-- **The arguments the mint is handed** (decoder `266`, then the recipient map `267`): the slice's
offset `p` (where its pool key, five words, begins), its words `5` and `6` (the tick range), `7`
(the liquidity), `8` and `9` (the two amounts), the owner `m` as the recipient map gives it
(from word `10`), then the hook data's offset and length. -/
def mintList (cd : Bytes) (p m off len : U256) : List U256 :=
  [p, Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [160]).toNat 32 0), Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [192]).toNat 32 0),
    Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [224]).toNat 32 0), Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [1, 0]).toNat 32 0),
    Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [1, 32]).toNat 32 0), m, off, len]

/-- **The arguments the mint from deltas is handed** (decoder `269`, then `267`): the slice's offset
`p`, its words `5` and `6` (the tick range), `7` and `8` (the two amounts' maxima), the owner `m`
(from word `9`), then the hook data's offset and length. -/
def mintDeltasList (cd : Bytes) (p m off len : U256) : List U256 :=
  [p, Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [160]).toNat 32 0), Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [192]).toNat 32 0),
    Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [224]).toNat 32 0), Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [1, 0]).toNat 32 0), m, off, len]

/-- The increase's and the decrease's arguments for the slice at `p`, the hook data's length below
`2^64`. -/
def IncDecArgs (cd : Bytes) (p : U256) (args : List U256) : Prop :=
  ∃ off len : U256, len.toNat < 2 ^ 64 ∧ args = incDecList cd p off len

/-- The burn's and the increase-from-deltas' arguments for the slice at `p`. -/
def BurnArgs (cd : Bytes) (p : U256) (args : List U256) : Prop :=
  ∃ off len : U256, len.toNat < 2 ^ 64 ∧ args = burnList cd p off len

/-- The mint's arguments for the slice at `p`, for some owner. -/
def MintArgs (cd : Bytes) (p : U256) (args : List U256) : Prop :=
  ∃ m off len : U256, len.toNat < 2 ^ 64 ∧ args = mintList cd p m off len

/-- The mint-from-deltas' arguments for the slice at `p`, for some owner. -/
def MintDeltasArgs (cd : Bytes) (p : U256) (args : List U256) : Prop :=
  ∃ m off len : U256, len.toNat < 2 ^ 64 ∧ args = mintDeltasList cd p m off len

/-! ### The handlers' parameter decoders -/

/-- The decoders' mask of a length word: 32 bits. -/
theorem and32_lt (v : U256) : (U256.and v (Bytes.toU256 [0xff, 0xff, 0xff, 0xff])).toNat < 2 ^ 64 := by
  rw [U256.toNat_and, show (Bytes.toU256 [0xff, 0xff, 0xff, 0xff]).toNat = 2 ^ 32 - 1 from rfl]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The decoders' mask of a length word, operands swapped. -/
theorem and32_lt' (v : U256) : (U256.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff]) v).toNat < 2 ^ 64 := by
  rw [U256.toNat_and, show (Bytes.toU256 [0xff, 0xff, 0xff, 0xff]).toNat = 2 ^ 32 - 1 from rfl]
  exact lt_of_le_of_lt Nat.and_le_left (by decide)

/-! ### The hook data as the parameters' own `bytes` field

Each decoder reads the parameters' last field, the hook data (a `bytes`), the ABI way: the word at
`p + w` is the field's offset relative to `p`, masked to 32 bits (`hookRel`); the word there is the
length, masked to 32 bits (`hookLen`); the bytes follow it (`hookOff`). The field's word `w` is
`128` for the increase and the decrease, `96` for the burn and the increase from deltas, `352` for
the mint and `320` for the mint from deltas. -/

/-- The 32-bit mask the decoders apply. -/
def mask32 : U256 := Bytes.toU256 [0xff, 0xff, 0xff, 0xff]

/-- The hook data's offset relative to the slice `p`, from the parameters' word at `p + w`. -/
def hookRel (cd : Bytes) (p w : U256) : U256 :=
  U256.and (Bytes.toU256 (cd.sliceD (p + w).toNat 32 0)) mask32

/-- Where the hook data's bytes begin in the call data: past its length word. -/
def hookOff (cd : Bytes) (p w : U256) : U256 := p + hookRel cd p w + Bytes.toU256 [32]

/-- The hook data's length, the word at its relative offset. -/
def hookLen (cd : Bytes) (p w : U256) : U256 :=
  U256.and (Bytes.toU256 (cd.sliceD (p + hookRel cd p w).toNat 32 0)) mask32

/-- The hook data's length is below `2^64`. -/
theorem hookLen_lt (cd : Bytes) (p w : U256) : (hookLen cd p w).toNat < 2 ^ 64 := and32_lt _

/-- The increase's and the decrease's arguments for the slice at `p`, the hook data being the
parameters' own `bytes` field (word `4`). -/
def IncDecArgsH (cd : Bytes) (p : U256) (args : List U256) : Prop :=
  args = incDecList cd p (hookOff cd p (Bytes.toU256 [128])) (hookLen cd p (Bytes.toU256 [128]))

/-- The burn's and the increase-from-deltas' arguments, the hook data being the parameters' own
`bytes` field (word `3`). -/
def BurnArgsH (cd : Bytes) (p : U256) (args : List U256) : Prop :=
  args = burnList cd p (hookOff cd p (Bytes.toU256 [96])) (hookLen cd p (Bytes.toU256 [96]))

/-- The mint's arguments for some owner, the hook data being the parameters' own `bytes` field
(word `11`). -/
def MintArgsH (cd : Bytes) (p : U256) (args : List U256) : Prop :=
  ∃ m, args = mintList cd p m (hookOff cd p (Bytes.toU256 [1, 96])) (hookLen cd p (Bytes.toU256 [1, 96]))

/-- The mint-from-deltas' arguments for some owner, the hook data being the parameters' own `bytes`
field (word `10`). -/
def MintDeltasArgsH (cd : Bytes) (p : U256) (args : List U256) : Prop :=
  ∃ m, args = mintDeltasList cd p m (hookOff cd p (Bytes.toU256 [1, 64]))
    (hookLen cd p (Bytes.toU256 [1, 64]))

theorem IncDecArgsH.weak {cd : Bytes} {p : U256} {args : List U256} (h : IncDecArgsH cd p args) :
    IncDecArgs cd p args := ⟨_, _, hookLen_lt _ _ _, h⟩

theorem BurnArgsH.weak {cd : Bytes} {p : U256} {args : List U256} (h : BurnArgsH cd p args) :
    BurnArgs cd p args := ⟨_, _, hookLen_lt _ _ _, h⟩

theorem MintArgsH.weak {cd : Bytes} {p : U256} {args : List U256} (h : MintArgsH cd p args) :
    MintArgs cd p args := let ⟨m, e⟩ := h; ⟨m, _, _, hookLen_lt _ _ _, e⟩

theorem MintDeltasArgsH.weak {cd : Bytes} {p : U256} {args : List U256}
    (h : MintDeltasArgsH cd p args) : MintDeltasArgs cd p args :=
  let ⟨m, e⟩ := h; ⟨m, _, _, hookLen_lt _ _ _, e⟩

set_option hygiene false in
/-- A walk step over a `CALLDATALOAD`, for the `Ahead` walks of this module. -/
macro "cdl_step" : tactic => `(tactic| (
  refine cpsPre_calldataload hs hc hst hm hw ?_
  intro nx hs hc hst hm hw))

set_option hygiene false in
/-- Walk straight-line code with calldata reads. -/
macro "dec_walk" : tactic => `(tactic| (
  repeat (first | step_spine | cdl_step)
  simp only [List.set] at hst))

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- `decode263H` for any walk relation the loop carries (`LoopWalkF`). -/
theorem decode263R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_4185_c263 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = hookLen ctx.calldata p (Bytes.toU256 [96]) ::
        hookOff ctx.calldata p (Bytes.toU256 [96]) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [64]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [32]).toNat 32 0) :: Bytes.toU256 (ctx.calldata.sliceD p.toNat 32 0) :: rest →
      mid.start.state.memory.ByteEq M → R mid none) :
    R nd ek := by
  dsimp only [t_4185_c263] at hs
  dec_walk
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    clear * - iR hs hc hst hm hw k
    dsimp only [t_41be_c263] at hs
    dec_walk
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact LoopWalkF.irr (k mid same hc hst hm)
  · intro nx _ hs _ _ _ _
    exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)

/-- **The decoder `263`** (`0x4185`, for `burn` and `increaseFromDeltas`): five words from the
parameter slice (the words at `p + 32 k`, as `incDecList` and its siblings list them), the hook data's offset and length
as the parameters' own `bytes` field (`hookOff`, `hookLen`); no memory written, no store, no spawn. -/
theorem decode263H {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_4185_c263 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = hookLen ctx.calldata p (Bytes.toU256 [96]) ::
        hookOff ctx.calldata p (Bytes.toU256 [96]) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [64]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [32]).toNat 32 0) :: Bytes.toU256 (ctx.calldata.sliceD p.toNat 32 0) :: rest →
      mid.start.state.memory.ByteEq M → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decode263R hs hc hst hm hw k

/-- **The decoder `263`**, for some offset and length (`decode263H`) (`0x4185`, for `burn` and `increaseFromDeltas`): five words from the
parameter slice (the words at `p + 32 k`, as `incDecList` and its siblings list them), the top one
(the hook data's length) below `2^64`; no memory written, no store, no spawn. -/
theorem decode263 {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_4185_c263 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (off len : U256), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = len :: off ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [64]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [32]).toNat 32 0) :: Bytes.toU256 (ctx.calldata.sliceD p.toNat 32 0) :: rest →
      mid.start.state.memory.ByteEq M → len.toNat < 2 ^ 64 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decode263H hs hc hst hm hw fun mid same hc hst hm => k mid _ _ same hc hst hm (hookLen_lt _ _ _)


/-- `decode261H` for any walk relation the loop carries (`LoopWalkF`). -/
theorem decode261R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_49cc_c261 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = hookLen ctx.calldata p (Bytes.toU256 [128]) ::
        hookOff ctx.calldata p (Bytes.toU256 [128]) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [96]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [64]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [32]).toNat 32 0) :: Bytes.toU256 (ctx.calldata.sliceD p.toNat 32 0) :: rest →
      mid.start.state.memory.ByteEq M → R mid none) :
    R nd ek := by
  dsimp only [t_49cc_c261] at hs
  dec_walk
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    clear * - iR hs hc hst hm hw k
    dsimp only [t_4a0b_c261] at hs
    dec_walk
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact LoopWalkF.irr (k mid same hc hst hm)
  · intro nx _ hs _ _ _ _
    exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)

/-- **The decoder `261`** (`0x49cc`, for `increase` and `decrease`): six words from the
parameter slice (the words at `p + 32 k`, as `incDecList` and its siblings list them), the hook data's offset and length
as the parameters' own `bytes` field (`hookOff`, `hookLen`); no memory written, no store, no spawn. -/
theorem decode261H {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_49cc_c261 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = hookLen ctx.calldata p (Bytes.toU256 [128]) ::
        hookOff ctx.calldata p (Bytes.toU256 [128]) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [96]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [64]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [32]).toNat 32 0) :: Bytes.toU256 (ctx.calldata.sliceD p.toNat 32 0) :: rest →
      mid.start.state.memory.ByteEq M → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decode261R hs hc hst hm hw k

/-- **The decoder `261`**, for some offset and length (`decode261H`) (`0x49cc`, for `increase` and `decrease`): six words from the
parameter slice (the words at `p + 32 k`, as `incDecList` and its siblings list them), the top one
(the hook data's length) below `2^64`; no memory written, no store, no spawn. -/
theorem decode261 {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_49cc_c261 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (off len : U256), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = len :: off ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [96]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [64]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [32]).toNat 32 0) :: Bytes.toU256 (ctx.calldata.sliceD p.toNat 32 0) :: rest →
      mid.start.state.memory.ByteEq M → len.toNat < 2 ^ 64 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decode261H hs hc hst hm hw fun mid same hc hst hm => k mid _ _ same hc hst hm (hookLen_lt _ _ _)


/-- `decode266H` for any walk relation the loop carries (`LoopWalkF`). -/
theorem decode266R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_45df_c266 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = hookLen ctx.calldata p (Bytes.toU256 [1, 96]) ::
        hookOff ctx.calldata p (Bytes.toU256 [1, 96]) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 64]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 32]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 0]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [224]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [192]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [160]).toNat 32 0) :: p :: rest →
      mid.start.state.memory.ByteEq M → R mid none) :
    R nd ek := by
  dsimp only [t_45df_c266] at hs
  dec_walk
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    clear * - iR hs hc hst hm hw k
    dsimp only [t_4633_c266] at hs
    dec_walk
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact LoopWalkF.irr (k mid same hc hst hm)
  · intro nx _ hs _ _ _ _
    exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)

/-- **The decoder `266`** (`0x45df`, for `mint`): nine words from the
parameter slice (the words at `p + 32 k`, as `incDecList` and its siblings list them), the hook data's offset and length
as the parameters' own `bytes` field (`hookOff`, `hookLen`); no memory written, no store, no spawn. -/
theorem decode266H {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_45df_c266 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = hookLen ctx.calldata p (Bytes.toU256 [1, 96]) ::
        hookOff ctx.calldata p (Bytes.toU256 [1, 96]) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 64]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 32]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 0]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [224]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [192]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [160]).toNat 32 0) :: p :: rest →
      mid.start.state.memory.ByteEq M → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decode266R hs hc hst hm hw k

/-- **The decoder `266`**, for some offset and length (`decode266H`) (`0x45df`, for `mint`): nine words from the
parameter slice (the words at `p + 32 k`, as `incDecList` and its siblings list them), the top one
(the hook data's length) below `2^64`; no memory written, no store, no spawn. -/
theorem decode266 {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_45df_c266 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (off len : U256), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = len :: off ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 64]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 32]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 0]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [224]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [192]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [160]).toNat 32 0) :: p :: rest →
      mid.start.state.memory.ByteEq M → len.toNat < 2 ^ 64 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decode266H hs hc hst hm hw fun mid same hc hst hm => k mid _ _ same hc hst hm (hookLen_lt _ _ _)


/-- `decode269H` for any walk relation the loop carries (`LoopWalkF`). -/
theorem decode269R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_4481_c269 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = hookLen ctx.calldata p (Bytes.toU256 [1, 64]) ::
        hookOff ctx.calldata p (Bytes.toU256 [1, 64]) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 32]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 0]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [224]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [192]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [160]).toNat 32 0) :: p :: rest →
      mid.start.state.memory.ByteEq M → R mid none) :
    R nd ek := by
  dsimp only [t_4481_c269] at hs
  dec_walk
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    clear * - iR hs hc hst hm hw k
    dsimp only [t_44cd_c269] at hs
    dec_walk
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact LoopWalkF.irr (k mid same hc hst hm)
  · intro nx _ hs _ _ _ _
    exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)

/-- **The decoder `269`** (`0x4481`, for `mintFromDeltas`): eight words from the
parameter slice (the words at `p + 32 k`, as `incDecList` and its siblings list them), the hook data's offset and length
as the parameters' own `bytes` field (`hookOff`, `hookLen`); no memory written, no store, no spawn. -/
theorem decode269H {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_4481_c269 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = hookLen ctx.calldata p (Bytes.toU256 [1, 64]) ::
        hookOff ctx.calldata p (Bytes.toU256 [1, 64]) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 32]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 0]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [224]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [192]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [160]).toNat 32 0) :: p :: rest →
      mid.start.state.memory.ByteEq M → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decode269R hs hc hst hm hw k

/-- **The decoder `269`**, for some offset and length (`decode269H`) (`0x4481`, for `mintFromDeltas`): eight words from the
parameter slice (the words at `p + 32 k`, as `incDecList` and its siblings list them), the top one
(the hook data's length) below `2^64`; no memory written, no store, no spawn. -/
theorem decode269 {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {p q r : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_4481_c269 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: q :: r :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (off len : U256), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = len :: off ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 32]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [1, 0]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [224]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [192]).toNat 32 0) ::
        Bytes.toU256 (ctx.calldata.sliceD (p + Bytes.toU256 [160]).toNat 32 0) :: p :: rest →
      mid.start.state.memory.ByteEq M → len.toNat < 2 ^ 64 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decode269H hs hc hst hm hw fun mid same hc hst hm => k mid _ _ same hc hst hm (hookLen_lt _ _ _)

end

/-! ### The handler paths of the dispatcher -/

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C C' : Frame.Run.Node → Spawn → Prop}

/-- `backToLoop` for any walk relation the loop carries (`LoopWalkF`). -/
theorem backToLoopR {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {d : U256}
    {rest : List U256} (fmp : FmpOk M) (hs : SFunc.RunPrefix cert nd t_02b5_c239 ek)
    (hc : nd.start.context = F.start.context) (hst : nd.start.state.stack = d :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R mid none) : R nd ek := by
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_02b5_c239] at hs
  refine cpsPre_dest (R := R) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact LoopWalkF.irr (k mid M same hc hst hm fmp)

/-- The handlers' shared return (`0x02b5`): back to the loop. -/
theorem backToLoop {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {d : U256}
    {rest : List U256} (fmp : FmpOk M) (hs : SFunc.RunPrefix cert nd t_02b5_c239 ek)
    (hc : nd.start.context = F.start.context) (hst : nd.start.state.stack = d :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  backToLoopR fmp hs hc hst hm k

/-- `burnPathH` for any walk relation the loop carries (`LoopWalkF`). -/
theorem burnPathR {R R' : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] [iR' : LoopWalkF R'] {p : U256}
    (spec : BodySpecR F R R' t_41c1_c272 5 (BurnArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_38ff_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = p :: q :: act :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R' mid none) : R nd ek := by
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_38ff_c239] at hs
  step_spine_all
  refine LoopWalkF.enterCall (show cert.prog[263]? = some t_4185_c263 from rfl) hs hc hst hm hw ?_
  intro nx ek1 hs hc hst hm hw cont
  refine decode263R hs hc hst hm hw ?_
  intro mid same hc hst hm
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - iR iR' spec fmp k hs hc hst hm hw
  refine LoopWalkF.irr (e := ek) (e' := none) ?_
  dsimp only [t_390e_c239] at hs
  step_spine_all
  simp only [List.set] at hst
  refine LoopWalkF.enterCall (show cert.prog[272]? = some t_41c1_c272 from rfl) hs hc hst hm hw ?_
  intro nx ek2 hs hc hst hm _ cont
  exact spec nx ek2 M (burnList _ p (hookOff _ p (Bytes.toU256 [96])) (hookLen _ p (Bytes.toU256 [96]))) _ _
    rfl rfl fmp hs hc hst hm
    (fun mid M' same hc hst hm f => LoopWalkF.irr (backToLoopR f (cont mid same) hc hst hm k : R' mid ek))

/-- The burn's path (`0x38ff`): decode with `263`, run the handler `272` (`0x41c1`). -/
theorem burnPathH {p : U256}
    (spec : BodySpec2 F S C C' t_41c1_c272 5 (BurnArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_38ff_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = p :: q :: act :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C' mid none) : Ahead F S C nd ek :=
  burnPathR (R := Ahead F S C) (R' := Ahead F S C') spec fmp hs hc hst hm k

/-- The burn's path (`0x38ff`): decode with `263`, run the handler `272` (`0x41c1`). -/
theorem burnPath {p : U256}
    (spec : BodySpec F S C t_41c1_c272 5 (BurnArgs F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_38ff_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = p :: q :: act :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  burnPathH (spec.mono fun _ h => h.weak) fmp hs hc hst hm k


/-- `increasePathH` for any walk relation the loop carries (`LoopWalkF`). -/
theorem increasePathR {R R' : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] [iR' : LoopWalkF R'] {p : U256}
    (spec : BodySpecR F R R' t_4b63_c262 6 (IncDecArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_380e_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R' mid none) : R nd ek := by
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_380e_c239] at hs
  step_spine_all
  refine LoopWalkF.enterCall (show cert.prog[261]? = some t_49cc_c261 from rfl) hs hc hst hm hw ?_
  intro nx ek1 hs hc hst hm hw cont
  refine decode261R hs hc hst hm hw ?_
  intro mid same hc hst hm
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - iR iR' spec fmp k hs hc hst hm hw
  refine LoopWalkF.irr (e := ek) (e' := none) ?_
  dsimp only [t_381b_c239] at hs
  step_spine_all
  simp only [List.set] at hst
  refine LoopWalkF.enterCall (show cert.prog[262]? = some t_4b63_c262 from rfl) hs hc hst hm hw ?_
  intro nx ek2 hs hc hst hm _ cont
  exact spec nx ek2 M (incDecList _ p (hookOff _ p (Bytes.toU256 [128])) (hookLen _ p (Bytes.toU256 [128]))) _ _
    rfl rfl fmp hs hc hst hm
    (fun mid M' same hc hst hm f => LoopWalkF.irr (backToLoopR f (cont mid same) hc hst hm k : R' mid ek))

/-- The increase's path (`0x380e`): decode with `261`, run the handler `262` (`0x4b63`). -/
theorem increasePathH {p : U256}
    (spec : BodySpec2 F S C C' t_4b63_c262 6 (IncDecArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_380e_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C' mid none) : Ahead F S C nd ek :=
  increasePathR (R := Ahead F S C) (R' := Ahead F S C') spec fmp hs hc hst hm k

/-- The increase's path (`0x380e`): decode with `261`, run the handler `262` (`0x4b63`). -/
theorem increasePath {p : U256}
    (spec : BodySpec F S C t_4b63_c262 6 (IncDecArgs F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_380e_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  increasePathH (spec.mono fun _ h => h.weak) fmp hs hc hst hm k


/-- `increaseDeltasPathH` for any walk relation the loop carries (`LoopWalkF`). -/
theorem increaseDeltasPathR {R R' : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] [iR' : LoopWalkF R'] {p : U256}
    (spec : BodySpecR F R R' t_4a79_c264 5 (BurnArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_3830_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R' mid none) : R nd ek := by
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_3830_c239] at hs
  step_spine_all
  refine LoopWalkF.enterCall (show cert.prog[263]? = some t_4185_c263 from rfl) hs hc hst hm hw ?_
  intro nx ek1 hs hc hst hm hw cont
  refine decode263R hs hc hst hm hw ?_
  intro mid same hc hst hm
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - iR iR' spec fmp k hs hc hst hm hw
  refine LoopWalkF.irr (e := ek) (e' := none) ?_
  dsimp only [t_383d_c239] at hs
  step_spine_all
  simp only [List.set] at hst
  refine LoopWalkF.enterCall (show cert.prog[264]? = some t_4a79_c264 from rfl) hs hc hst hm hw ?_
  intro nx ek2 hs hc hst hm _ cont
  exact spec nx ek2 M (burnList _ p (hookOff _ p (Bytes.toU256 [96])) (hookLen _ p (Bytes.toU256 [96]))) _ _
    rfl rfl fmp hs hc hst hm
    (fun mid M' same hc hst hm f => LoopWalkF.irr (backToLoopR f (cont mid same) hc hst hm k : R' mid ek))

/-- The increase-from-deltas path (`0x3830`): decode with `263`, run the handler `264` (`0x4a79`). -/
theorem increaseDeltasPathH {p : U256}
    (spec : BodySpec2 F S C C' t_4a79_c264 5 (BurnArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_3830_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C' mid none) : Ahead F S C nd ek :=
  increaseDeltasPathR (R := Ahead F S C) (R' := Ahead F S C') spec fmp hs hc hst hm k

/-- The increase-from-deltas path (`0x3830`): decode with `263`, run the handler `264` (`0x4a79`). -/
theorem increaseDeltasPath {p : U256}
    (spec : BodySpec F S C t_4a79_c264 5 (BurnArgs F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_3830_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  increaseDeltasPathH (spec.mono fun _ h => h.weak) fmp hs hc hst hm k


/-- `decreasePathH` for any walk relation the loop carries (`LoopWalkF`). -/
theorem decreasePathR {R R' : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] [iR' : LoopWalkF R'] {p : U256}
    (spec : BodySpecR F R R' t_4a0e_c265 6 (IncDecArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_384f_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R' mid none) : R nd ek := by
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_384f_c239] at hs
  step_spine_all
  refine LoopWalkF.enterCall (show cert.prog[261]? = some t_49cc_c261 from rfl) hs hc hst hm hw ?_
  intro nx ek1 hs hc hst hm hw cont
  refine decode261R hs hc hst hm hw ?_
  intro mid same hc hst hm
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - iR iR' spec fmp k hs hc hst hm hw
  refine LoopWalkF.irr (e := ek) (e' := none) ?_
  dsimp only [t_385c_c239] at hs
  step_spine_all
  simp only [List.set] at hst
  refine LoopWalkF.enterCall (show cert.prog[265]? = some t_4a0e_c265 from rfl) hs hc hst hm hw ?_
  intro nx ek2 hs hc hst hm _ cont
  exact spec nx ek2 M (incDecList _ p (hookOff _ p (Bytes.toU256 [128])) (hookLen _ p (Bytes.toU256 [128]))) _ _
    rfl rfl fmp hs hc hst hm
    (fun mid M' same hc hst hm f => LoopWalkF.irr (backToLoopR f (cont mid same) hc hst hm k : R' mid ek))

/-- The decrease's path (`0x384f`): decode with `261`, run the handler `265` (`0x4a0e`). -/
theorem decreasePathH {p : U256}
    (spec : BodySpec2 F S C C' t_4a0e_c265 6 (IncDecArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_384f_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C' mid none) : Ahead F S C nd ek :=
  decreasePathR (R := Ahead F S C) (R' := Ahead F S C') spec fmp hs hc hst hm k

/-- The decrease's path (`0x384f`): decode with `261`, run the handler `265` (`0x4a0e`). -/
theorem decreasePath {p : U256}
    (spec : BodySpec F S C t_4a0e_c265 6 (IncDecArgs F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_384f_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  decreasePathH (spec.mono fun _ h => h.weak) fmp hs hc hst hm k



/-- The raw recipient argument, at byte offset 320 of the mint's parameter slice. -/
def mintRecipientInput (cd : Bytes) (p : U256) : U256 :=
  Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [1, 64]).toNat 32 0)

/-- The recipient resolver compares the low 160 bits with the sentinels. For the sender
sentinel it reads the lock word, for the self sentinel it returns `ADDRESS`, and otherwise
it returns the original word. -/
def mintRecipientWord (ctx : CallContext) (W : World) (raw : U256) : U256 :=
  let tag := raw.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1])
  if tag = Bytes.toU256 [1] then ShellLock.lockOf W ctx.recipient
  else if tag = Bytes.toU256 [2] then ctx.recipient.toU256 else raw

/-- The certified recipient resolver returns the selected word and preserves the world. -/
theorem mapRecipientR {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoopWalkF R]
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {raw ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_3cc2_c267 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = raw :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = mintRecipientWord ctx W raw :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → R mid none) : R nd ek := by
  dsimp only [t_3cc2_c267] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx zero hs hc hst hm hw
    have one := WordBits.U256.sub_eq_zero_iff'.mp zero
    dsimp only [t_3cd5_c267] at hs
    iterate 3 step_spine
    step_spine_input
    step_spine_all
    simp only [List.set] at hst
    refine cpsPre_ret (R := R) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact LoopWalkF.irr (k mid same hc (by
      rw [mintRecipientWord, ite_eq_left one]
      exact hst) hm hw)
  · intro nx nonzero hs hc hst hm hw
    have notOne := fun eq => nonzero (WordBits.U256.sub_eq_zero_iff'.mpr eq)
    dsimp only [t_3cfb_c267] at hs
    step_spine_all
    refine cpsPre_branchTo (R := R) hs hc hst hm hw ?_ ?_
    · intro nx zero hs hc hst hm hw
      have two := (WordBits.U256.sub_eq_zero_iff'.mp zero).symm
      dsimp only [t_3d03_c267] at hs
      step_spine
      refine cpsPre_contextWord (R := R) (word := fun cx => cx.recipient.toU256)
        (by decide) step_address hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      step_spine_all
      simp only [List.set] at hst
      refine cpsPre_ret (R := R) hs hc hst hm hw ?_
      intro mid same hc hst hm hw
      exact LoopWalkF.irr (k mid same hc (by
        rw [mintRecipientWord, ite_eq_right notOne, ite_eq_left two]
        exact hst) hm hw)
    · intro nx tree nonzero found hs hc hst hm hw
      have notTwo := fun eq => nonzero (WordBits.U256.sub_eq_zero_iff'.mpr (Eq.symm eq))
      cases Option.some.inj (found.symm.trans (show cert.prog[2]? = some t_0339_c2 from rfl))
      dsimp only [t_0339_c2] at hs
      step_spine_all
      simp only [List.set] at hst
      refine cpsPre_ret (R := R) hs hc hst hm hw ?_
      intro mid same hc hst hm hw
      exact LoopWalkF.irr (k mid same hc (by
        rw [mintRecipientWord, ite_eq_right notOne, ite_eq_right notTwo]
        exact hst) hm hw)

/-- The hook data and the resolved recipient are exact. For the sender sentinel, the resolver
reads the transient lock word of the world carried unchanged to the handler's entry. -/
def MintArgsV (ctx : CallContext) (W : World) (p : U256) (args : List U256) : Prop :=
  args = mintList ctx.calldata p (mintRecipientWord ctx W (mintRecipientInput ctx.calldata p))
    (hookOff ctx.calldata p (Bytes.toU256 [1, 96])) (hookLen ctx.calldata p (Bytes.toU256 [1, 96]))

/-- Forget the resolved value for a walk that only needs the mint's other arguments. -/
theorem MintArgsV.weak {ctx : CallContext} {W : World} {p : U256} {args : List U256}
    (h : MintArgsV ctx W p args) : MintArgsH ctx.calldata p args := ⟨_, h⟩

/-- A mint body walk with the mapped recipient, whose value can depend on the entry world. -/
def MintBodySpecR (F : Frame.Run.Node) (R R' : Frame.Run.Node → Option Frame.Run.Node → Prop)
    (p : U256) : Prop :=
  ∀ (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (args : List U256) (ret : U256)
    (rest : List U256), args.length = 9 → MintArgsV F.start.context nd.start.state.world p args → FmpOk M →
    SFunc.RunPrefix cert nd t_478a_c268 ek → nd.start.context = F.start.context →
    nd.start.state.stack = args ++ ret :: rest → nd.start.state.memory.ByteEq M →
    (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' → R' mid none) →
    R nd ek

theorem MintBodySpecR.of_weak {F : Frame.Run.Node} {R R' : Frame.Run.Node → Option Frame.Run.Node → Prop}
    {p : U256} (spec : BodySpecR F R R' t_478a_c268 9 (MintArgsH F.start.context.calldata p)) :
    MintBodySpecR F R R' p :=
  fun nd ek M args ret rest len pre => spec nd ek M args ret rest len pre.weak

/-- The mint path supplies the actual result of the recipient resolver. -/
theorem mintPathValueR {R R' : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] [iR' : LoopWalkF R'] {p : U256}
    (spec : MintBodySpecR F R R' p) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_3871_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R' mid none) : R nd ek := by
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_3871_c239] at hs
  step_spine_all
  refine LoopWalkF.enterCall (show cert.prog[266]? = some t_45df_c266 from rfl) hs hc hst hm hw ?_
  intro nx ek1 hs hc hst hm hw cont
  refine decode266R hs hc hst hm hw ?_
  intro mid same hc hst hm
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - iR iR' spec fmp k hs hc hst hm hw
  refine LoopWalkF.irr (e := ek) (e' := none) ?_
  dsimp only [t_3881_c239] at hs
  step_spine_all
  simp only [List.set] at hst
  refine LoopWalkF.enterCall (show cert.prog[267]? = some t_3cc2_c267 from rfl) hs hc hst hm hw ?_
  intro nx mapped hs hc hst hm hw back
  refine mapRecipientR hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := back mid same
  refine LoopWalkF.irr (e := ek) (e' := none) ?_
  clear * - iR iR' spec fmp k hs hc hst hm hw
  dsimp only [t_3891_c239] at hs
  step_spine_all
  simp only [List.set] at hst
  refine LoopWalkF.enterCall (show cert.prog[268]? = some t_478a_c268 from rfl) hs hc hst hm hw ?_
  intro nx ek2 hs hc hst hm hw cont
  exact spec nx ek2 M (mintList _ p (mintRecipientWord F.start.context W (mintRecipientInput F.start.context.calldata p))
    (hookOff _ p (Bytes.toU256 [1, 96])) (hookLen _ p (Bytes.toU256 [1, 96]))) _ _ rfl
    (by unfold MintArgsV; rw [hw]) fmp hs hc hst hm
    (fun mid M' same hc hst hm f => LoopWalkF.irr (backToLoopR f (cont mid same) hc hst hm k : R' mid ek))

/-- `mintPathH` for any walk relation the loop carries (`LoopWalkF`). -/
theorem mintPathR {R R' : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] [iR' : LoopWalkF R'] {p : U256}
    (spec : BodySpecR F R R' t_478a_c268 9 (MintArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_3871_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R' mid none) : R nd ek :=
  mintPathValueR (.of_weak spec) fmp hs hc hst hm k

/-- The mint's path (`0x3871`): decode with `266`, map the recipient (`267`), run the handler `268` (`0x478a`). -/
theorem mintPathH {p : U256}
    (spec : BodySpec2 F S C C' t_478a_c268 9 (MintArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_3871_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C' mid none) : Ahead F S C nd ek :=
  mintPathR (R := Ahead F S C) (R' := Ahead F S C') spec fmp hs hc hst hm k

/-- The mint's path (`0x3871`): decode with `266`, map the recipient (`267`), run the handler `268` (`0x478a`). -/
theorem mintPath {p : U256}
    (spec : BodySpec F S C t_478a_c268 9 (MintArgs F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_3871_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  mintPathH (spec.mono fun _ h => h.weak) fmp hs hc hst hm k

/-- `mintDeltasPathH` for any walk relation the loop carries (`LoopWalkF`). -/
theorem mintDeltasPathR {R R' : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] [iR' : LoopWalkF R'] {p : U256}
    (spec : BodySpecR F R R' t_4543_c270 8 (MintDeltasArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_38a0_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R' mid none) : R nd ek := by
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_38a0_c239] at hs
  step_spine_all
  refine LoopWalkF.enterCall (show cert.prog[269]? = some t_4481_c269 from rfl) hs hc hst hm hw ?_
  intro nx ek1 hs hc hst hm hw cont
  refine decode269R hs hc hst hm hw ?_
  intro mid same hc hst hm
  have hs := cont mid same
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - iR iR' spec fmp k hs hc hst hm hw
  refine LoopWalkF.irr (e := ek) (e' := none) ?_
  dsimp only [t_38b0_c239] at hs
  step_spine_all
  simp only [List.set] at hst
  refine LoopWalkF.callKeep (show cert.prog[267]? = some t_3cc2_c267 from rfl)
    (show cert.entries[267]? = some ⟨0x3cc2, [.unk, .ret], 1⟩ from rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hs hc hst hm ?_
  intro mid out len hc hst hm hs
  obtain ⟨m, rfl⟩ : ∃ m, out = [m] := by
    match out, len with
    | [m], _ => exact ⟨m, rfl⟩
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
    List.drop_zero] at hst
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  clear * - iR iR' spec fmp k hs hc hst hm hw
  dsimp only [t_38bd_c239] at hs
  step_spine_all
  simp only [List.set] at hst
  refine LoopWalkF.enterCall (show cert.prog[270]? = some t_4543_c270 from rfl) hs hc hst hm hw ?_
  intro nx ek2 hs hc hst hm _ cont
  exact spec nx ek2 M (mintDeltasList _ p m (hookOff _ p (Bytes.toU256 [1, 64]))
    (hookLen _ p (Bytes.toU256 [1, 64]))) _ _ rfl ⟨m, rfl⟩ fmp hs hc hst hm
    (fun mid M' same hc hst hm f => LoopWalkF.irr (backToLoopR f (cont mid same) hc hst hm k : R' mid ek))

/-- The mint-from-deltas path (`0x38a0`): decode with `269`, map the recipient (`267`), run the handler `270` (`0x4543`). -/
theorem mintDeltasPathH {p : U256}
    (spec : BodySpec2 F S C C' t_4543_c270 8 (MintDeltasArgsH F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_38a0_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C' mid none) : Ahead F S C nd ek :=
  mintDeltasPathR (R := Ahead F S C) (R' := Ahead F S C') spec fmp hs hc hst hm k

/-- The mint-from-deltas path (`0x38a0`): decode with `269`, map the recipient (`267`), run the handler `270` (`0x4543`). -/
theorem mintDeltasPath {p : U256}
    (spec : BodySpec F S C t_4543_c270 8 (MintDeltasArgs F.start.context.calldata p)) {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {M : Memory} {q act R2 : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_38a0_c239 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: q :: p :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  mintDeltasPathH (spec.mono fun _ h => h.weak) fmp hs hc hst hm k
end

/-! ### The dispatcher -/

/-- **What the dispatcher needs of each action whose code `ActOk` admits**: the six handlers'
`HandlerSpec`s, at their entries, and for each of the nine other actions a `BodySpec` of its path
in the dispatcher, entered with the code and the parameter slice above the loop's return address
(for `unwrap` in the order `0x3a82` finds them). -/
structure ActionSpecs (F : Frame.Run.Node) (S : Frame.Run.Node → Prop)
    (C : Frame.Run.Node → Spawn → Prop) (ActOk : U256 → Prop) : Prop where
  increase : ActOk 0x00 → HandlerSpec F S C t_4b63_c262 6
  decrease : ActOk 0x01 → HandlerSpec F S C t_4a0e_c265 6
  mint : ActOk 0x02 → HandlerSpec F S C t_478a_c268 9
  burn : ActOk 0x03 → HandlerSpec F S C t_41c1_c272 5
  increaseDeltas : ActOk 0x04 → HandlerSpec F S C t_4a79_c264 5
  mintDeltas : ActOk 0x05 → HandlerSpec F S C t_4543_c270 8
  settle : ActOk 0x0b → BodySpec F S C t_3964_c239 3 fun _ => True
  settlePair : ActOk 0x0d → BodySpec F S C t_3920_c239 3 fun _ => True
  take : ActOk 0x0e → BodySpec F S C t_3998_c239 3 fun _ => True
  takePair : ActOk 0x11 → BodySpec F S C t_393c_c239 3 fun _ => True
  closeCurrency : ActOk 0x12 → BodySpec F S C t_39ca_c239 3 fun _ => True
  clearOrTake : ActOk 0x13 → BodySpec F S C t_39e5_c239 3 fun _ => True
  sweep : ActOk 0x14 → BodySpec F S C t_3a01_c239 3 fun _ => True
  wrap : ActOk 0x15 → BodySpec F S C t_3a28_c239 3 fun _ => True
  unwrap : ActOk 0x16 → BodySpec F S C t_3a82_c239 3 fun _ => True

/-- **What the dispatcher needs of each action, given its parameter slice**: as `ActionSpecs`, for
an `ActOk` of the code and the slice's offset `p`, each handler's walk for the arguments its
decoder reads from that slice (`IncDecArgs`, `BurnArgs`, `MintArgs`, `MintDeltasArgs`), and each
other action's walk entered with the code and the slice `(p, q)` (`[code, q, p]`, for `unwrap`
`[p, q, code]`). -/
structure ActionSpecsAt (F : Frame.Run.Node) (S : Frame.Run.Node → Prop)
    (C : Frame.Run.Node → Spawn → Prop) (ActOk : U256 → U256 → Prop) : Prop where
  increase : ∀ p, ActOk 0x00 p →
    BodySpec F S C t_4b63_c262 6 (IncDecArgs F.start.context.calldata p)
  decrease : ∀ p, ActOk 0x01 p →
    BodySpec F S C t_4a0e_c265 6 (IncDecArgs F.start.context.calldata p)
  mint : ∀ p, ActOk 0x02 p → BodySpec F S C t_478a_c268 9 (MintArgs F.start.context.calldata p)
  burn : ∀ p, ActOk 0x03 p → BodySpec F S C t_41c1_c272 5 (BurnArgs F.start.context.calldata p)
  increaseDeltas : ∀ p, ActOk 0x04 p →
    BodySpec F S C t_4a79_c264 5 (BurnArgs F.start.context.calldata p)
  mintDeltas : ∀ p, ActOk 0x05 p →
    BodySpec F S C t_4543_c270 8 (MintDeltasArgs F.start.context.calldata p)
  settle : ∀ p q, ActOk 0x0b p → BodySpec F S C t_3964_c239 3 fun args => ∃ c, args = [c, q, p]
  settlePair : ∀ p q, ActOk 0x0d p → BodySpec F S C t_3920_c239 3 fun args => ∃ c, args = [c, q, p]
  take : ∀ p q, ActOk 0x0e p → BodySpec F S C t_3998_c239 3 fun args => ∃ c, args = [c, q, p]
  takePair : ∀ p q, ActOk 0x11 p → BodySpec F S C t_393c_c239 3 fun args => ∃ c, args = [c, q, p]
  closeCurrency : ∀ p q, ActOk 0x12 p →
    BodySpec F S C t_39ca_c239 3 fun args => ∃ c, args = [c, q, p]
  clearOrTake : ∀ p q, ActOk 0x13 p → BodySpec F S C t_39e5_c239 3 fun args => ∃ c, args = [c, q, p]
  sweep : ∀ p q, ActOk 0x14 p → BodySpec F S C t_3a01_c239 3 fun args => ∃ c, args = [c, q, p]
  wrap : ∀ p q, ActOk 0x15 p → BodySpec F S C t_3a28_c239 3 fun args => ∃ c, args = [c, q, p]
  unwrap : ∀ p q, ActOk 0x16 p → BodySpec F S C t_3a82_c239 3 fun args => ∃ c, args = [p, q, c]

/-- **`ActionSpecsAt`, each handler walked for the arguments its decoder hands it, with one
obligation `C` ahead of the action's return and another `C'` from there on** (`BodySpec2`): the
hook data the parameters' own `bytes` field (`IncDecArgsH`, `BurnArgsH`, `MintArgsH`,
`MintDeltasArgsH`). -/
structure ActionSpecsAtH2 (F : Frame.Run.Node) (S : Frame.Run.Node → Prop)
    (C C' : Frame.Run.Node → Spawn → Prop) (ActOk : U256 → U256 → Prop) : Prop where
  increase : ∀ p, ActOk 0x00 p →
    BodySpec2 F S C C' t_4b63_c262 6 (IncDecArgsH F.start.context.calldata p)
  decrease : ∀ p, ActOk 0x01 p →
    BodySpec2 F S C C' t_4a0e_c265 6 (IncDecArgsH F.start.context.calldata p)
  mint : ∀ p, ActOk 0x02 p → BodySpec2 F S C C' t_478a_c268 9 (MintArgsH F.start.context.calldata p)
  burn : ∀ p, ActOk 0x03 p → BodySpec2 F S C C' t_41c1_c272 5 (BurnArgsH F.start.context.calldata p)
  increaseDeltas : ∀ p, ActOk 0x04 p →
    BodySpec2 F S C C' t_4a79_c264 5 (BurnArgsH F.start.context.calldata p)
  mintDeltas : ∀ p, ActOk 0x05 p →
    BodySpec2 F S C C' t_4543_c270 8 (MintDeltasArgsH F.start.context.calldata p)
  settle : ∀ p q, ActOk 0x0b p → BodySpec2 F S C C' t_3964_c239 3 fun args => ∃ c, args = [c, q, p]
  settlePair : ∀ p q, ActOk 0x0d p → BodySpec2 F S C C' t_3920_c239 3 fun args => ∃ c, args = [c, q, p]
  take : ∀ p q, ActOk 0x0e p → BodySpec2 F S C C' t_3998_c239 3 fun args => ∃ c, args = [c, q, p]
  takePair : ∀ p q, ActOk 0x11 p → BodySpec2 F S C C' t_393c_c239 3 fun args => ∃ c, args = [c, q, p]
  closeCurrency : ∀ p q, ActOk 0x12 p →
    BodySpec2 F S C C' t_39ca_c239 3 fun args => ∃ c, args = [c, q, p]
  clearOrTake : ∀ p q, ActOk 0x13 p → BodySpec2 F S C C' t_39e5_c239 3 fun args => ∃ c, args = [c, q, p]
  sweep : ∀ p q, ActOk 0x14 p → BodySpec2 F S C C' t_3a01_c239 3 fun args => ∃ c, args = [c, q, p]
  wrap : ∀ p q, ActOk 0x15 p → BodySpec2 F S C C' t_3a28_c239 3 fun args => ∃ c, args = [c, q, p]
  unwrap : ∀ p q, ActOk 0x16 p → BodySpec2 F S C C' t_3a82_c239 3 fun args => ∃ c, args = [p, q, c]

/-- **`ActionSpecsAtH2` for any walk relations** (`BodySpecR`): `R` up to the action's return,
`R'` from there on. -/
structure ActionSpecsR (F : Frame.Run.Node) (R R' : Frame.Run.Node → Option Frame.Run.Node → Prop)
    (ActOk : U256 → U256 → Prop) : Prop where
  increase : ∀ p, ActOk 0x00 p → BodySpecR F R R' t_4b63_c262 6 (IncDecArgsH F.start.context.calldata p)
  decrease : ∀ p, ActOk 0x01 p → BodySpecR F R R' t_4a0e_c265 6 (IncDecArgsH F.start.context.calldata p)
  mint : ∀ p, ActOk 0x02 p → MintBodySpecR F R R' p
  burn : ∀ p, ActOk 0x03 p → BodySpecR F R R' t_41c1_c272 5 (BurnArgsH F.start.context.calldata p)
  increaseDeltas : ∀ p, ActOk 0x04 p →
    BodySpecR F R R' t_4a79_c264 5 (BurnArgsH F.start.context.calldata p)
  mintDeltas : ∀ p, ActOk 0x05 p →
    BodySpecR F R R' t_4543_c270 8 (MintDeltasArgsH F.start.context.calldata p)
  settle : ∀ p q, ActOk 0x0b p → BodySpecR F R R' t_3964_c239 3 fun args => ∃ c, args = [c, q, p]
  settlePair : ∀ p q, ActOk 0x0d p → BodySpecR F R R' t_3920_c239 3 fun args => ∃ c, args = [c, q, p]
  take : ∀ p q, ActOk 0x0e p → BodySpecR F R R' t_3998_c239 3 fun args => ∃ c, args = [c, q, p]
  takePair : ∀ p q, ActOk 0x11 p → BodySpecR F R R' t_393c_c239 3 fun args => ∃ c, args = [c, q, p]
  closeCurrency : ∀ p q, ActOk 0x12 p →
    BodySpecR F R R' t_39ca_c239 3 fun args => ∃ c, args = [c, q, p]
  clearOrTake : ∀ p q, ActOk 0x13 p → BodySpecR F R R' t_39e5_c239 3 fun args => ∃ c, args = [c, q, p]
  sweep : ∀ p q, ActOk 0x14 p → BodySpecR F R R' t_3a01_c239 3 fun args => ∃ c, args = [c, q, p]
  wrap : ∀ p q, ActOk 0x15 p → BodySpecR F R R' t_3a28_c239 3 fun args => ∃ c, args = [c, q, p]
  unwrap : ∀ p q, ActOk 0x16 p → BodySpecR F R R' t_3a82_c239 3 fun args => ∃ c, args = [p, q, c]

/-- The `Ahead` walks of `ActionSpecsAtH2` are `ActionSpecsR` walks. -/
theorem ActionSpecsAtH2.toR {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C C' : Frame.Run.Node → Spawn → Prop} {ActOk : U256 → U256 → Prop}
    (specs : ActionSpecsAtH2 F S C C' ActOk) : ActionSpecsR F (Ahead F S C) (Ahead F S C') ActOk where
  increase := specs.increase
  decrease := specs.decrease
  mint := fun p ok => .of_weak (specs.mint p ok)
  burn := specs.burn
  increaseDeltas := specs.increaseDeltas
  mintDeltas := specs.mintDeltas
  settle := specs.settle
  settlePair := specs.settlePair
  take := specs.take
  takePair := specs.takePair
  closeCurrency := specs.closeCurrency
  clearOrTake := specs.clearOrTake
  sweep := specs.sweep
  wrap := specs.wrap
  unwrap := specs.unwrap

/-- **`ActionSpecsAt`, each handler walked for the arguments its decoder hands it**: the hook data
the parameters' own `bytes` field (`IncDecArgsH`, `BurnArgsH`, `MintArgsH`, `MintDeltasArgsH`);
`ActionSpecsAtH2` with one obligation throughout. -/
abbrev ActionSpecsAtH (F : Frame.Run.Node) (S : Frame.Run.Node → Prop)
    (C : Frame.Run.Node → Spawn → Prop) (ActOk : U256 → U256 → Prop) : Prop :=
  ActionSpecsAtH2 F S C C ActOk

/-- The walks of `ActionSpecsAt` are walks for the decoders' exact arguments. -/
theorem ActionSpecsAt.toH {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} {ActOk : U256 → U256 → Prop}
    (specs : ActionSpecsAt F S C ActOk) : ActionSpecsAtH F S C ActOk where
  increase p h := (specs.increase p h).mono fun _ h => h.weak
  decrease p h := (specs.decrease p h).mono fun _ h => h.weak
  mint p h := (specs.mint p h).mono fun _ h => h.weak
  burn p h := (specs.burn p h).mono fun _ h => h.weak
  increaseDeltas p h := (specs.increaseDeltas p h).mono fun _ h => h.weak
  mintDeltas p h := (specs.mintDeltas p h).mono fun _ h => h.weak
  settle := specs.settle
  settlePair := specs.settlePair
  take := specs.take
  takePair := specs.takePair
  closeCurrency := specs.closeCurrency
  clearOrTake := specs.clearOrTake
  sweep := specs.sweep
  wrap := specs.wrap
  unwrap := specs.unwrap

/-- The walks of `ActionSpecs` are walks for the arguments the decoders read. -/
theorem ActionSpecs.toAt {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    {C : Frame.Run.Node → Spawn → Prop} {ActOk : U256 → Prop} (specs : ActionSpecs F S C ActOk) :
    ActionSpecsAt F S C (fun c _ => ActOk c) where
  increase _ h := (specs.increase h).mono fun _ ⟨_, _, b, e⟩ => by subst e; exact b
  decrease _ h := (specs.decrease h).mono fun _ ⟨_, _, b, e⟩ => by subst e; exact b
  mint _ h := (specs.mint h).mono fun _ ⟨_, _, _, b, e⟩ => by subst e; exact b
  burn _ h := (specs.burn h).mono fun _ ⟨_, _, b, e⟩ => by subst e; exact b
  increaseDeltas _ h := (specs.increaseDeltas h).mono fun _ ⟨_, _, b, e⟩ => by subst e; exact b
  mintDeltas _ h := (specs.mintDeltas h).mono fun _ ⟨_, _, _, b, e⟩ => by subst e; exact b
  settle _ _ h := (specs.settle h).mono fun _ _ => trivial
  settlePair _ _ h := (specs.settlePair h).mono fun _ _ => trivial
  take _ _ h := (specs.take h).mono fun _ _ => trivial
  takePair _ _ h := (specs.takePair h).mono fun _ _ => trivial
  closeCurrency _ _ h := (specs.closeCurrency h).mono fun _ _ => trivial
  clearOrTake _ _ h := (specs.clearOrTake h).mono fun _ _ => trivial
  sweep _ _ h := (specs.sweep h).mono fun _ _ => trivial
  wrap _ _ h := (specs.wrap h).mono fun _ _ => trivial
  unwrap _ _ h := (specs.unwrap h).mono fun _ _ => trivial

set_option hygiene false in
/-- The code a dispatcher branch selected, from its condition `hz`. -/
macro "code_of" : tactic => `(tactic| first
  | exact hz
  | exact (WordBits.U256.sub_eq_zero_iff'.mp hz).trans (by decide)
  | exact (WordBits.U256.sub_eq_zero_iff'.mp hz).symm.trans (by decide)
  | exact U256.eqCheck_ne_zero_iff.mp hz
  | exact (U256.eqCheck_ne_zero_iff.mp hz).symm)

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- `dispatchWalkH2` for any walk relation the loop carries (`LoopWalkF`). -/
theorem dispatchWalkR {R R' : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] [iR' : LoopWalkF R'] {ActOk : U256 → U256 → Prop}
    (specs : ActionSpecsR F R R' ActOk)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {act p q R2 : U256}
    {rest : List U256} (ok : ActOk act p) (fmp : FmpOk M) (hs : SFunc.RunPrefix cert nd t_37fc_c239 ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: p :: q :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      R' mid none) : R nd ek := by
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_37fc_c239] at hs
  step_spine_all
  refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3809_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact increasePathR (specs.increase _ (by rw [← show act = 0 by code_of]; exact ok)) fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_3827_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact increaseDeltasPathR (specs.increaseDeltas _ (by rw [← show act = 4 by code_of]; exact ok))
        fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_3846_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact decreasePathR (specs.decrease _ (by rw [← show act = 1 by code_of]; exact ok)) fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_3868_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact mintPathValueR (specs.mint _ (by rw [← show act = 2 by code_of]; exact ok)) fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_3897_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact mintDeltasPathR (specs.mintDeltas _ (by rw [← show act = 5 by code_of]; exact ok))
        fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_38c3_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx _ hs _ _ _ _
      exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)
    · intro nx hz hs hc hst hm _
      exact burnPathR (specs.burn _ (by rw [← show act = 3 by code_of]; exact ok)) fmp hs hc hst hm k
  · intro nx _ hs hc hst hm hw
    dsimp only [t_3917_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact specs.settlePair p q (by rw [← show act = 0x0d by code_of]; exact ok) nx ek M [act, q, p] R2
        rest rfl ⟨act, rfl⟩ fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_3933_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact specs.takePair p q (by rw [← show act = 0x11 by code_of]; exact ok) nx ek M [act, q, p] R2
        rest rfl ⟨act, rfl⟩ fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_395b_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact specs.settle p q (by rw [← show act = 0x0b by code_of]; exact ok) nx ek M [act, q, p] R2
        rest rfl ⟨act, rfl⟩ fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_398f_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact specs.take p q (by rw [← show act = 0x0e by code_of]; exact ok) nx ek M [act, q, p] R2
        rest rfl ⟨act, rfl⟩ fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_39c1_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact specs.closeCurrency p q (by rw [← show act = 0x12 by code_of]; exact ok) nx ek M [act, q, p] R2
        rest rfl ⟨act, rfl⟩ fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_39dc_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact specs.clearOrTake p q (by rw [← show act = 0x13 by code_of]; exact ok) nx ek M [act, q, p] R2
        rest rfl ⟨act, rfl⟩ fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_39f8_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact specs.sweep p q (by rw [← show act = 0x14 by code_of]; exact ok) nx ek M [act, q, p] R2
        rest rfl ⟨act, rfl⟩ fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_3a1f_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm _
      exact specs.wrap p q (by rw [← show act = 0x15 by code_of]; exact ok) nx ek M [act, q, p] R2
        rest rfl ⟨act, rfl⟩ fmp hs hc hst hm k
    intro nx _ hs hc hst hm hw
    dsimp only [t_3a6d_c239] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx _ hs _ _ _ _
      exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)
    · intro nx hz hs hc hst hm _
      exact specs.unwrap p q (by rw [← show act = 0x16 by code_of]; exact ok) nx ek M [p, q, act] R2
        rest rfl ⟨act, rfl⟩ fmp hs hc hst hm k

/-- **The dispatcher `239`** (`0x37fc`), entered with the action code `act`, the parameter slice
`(p, q)` and the loop's return address `R2`: if `ActOk act p`, the action's walk runs (the handler,
after its decoder, or the action's path), or the dispatcher reverts (`UnsupportedAction`); it
returns to `R2` with a valid free-memory pointer. The steps up to the action's return meet `C`,
those from it on `C'`. -/
theorem dispatchWalkH2 {C' : Frame.Run.Node → Spawn → Prop} {ActOk : U256 → U256 → Prop}
    (specs : ActionSpecsAtH2 F S C C' ActOk)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {act p q R2 : U256}
    {rest : List U256} (ok : ActOk act p) (fmp : FmpOk M) (hs : SFunc.RunPrefix cert nd t_37fc_c239 ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: p :: q :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C' mid none) : Ahead F S C nd ek :=
  dispatchWalkR specs.toR ok fmp hs hc hst hm k


/-- **The dispatcher `239`** (`0x37fc`), entered with the action code `act`, the parameter slice
`(p, q)` and the loop's return address `R2`: if `ActOk act p`, the action's walk runs (the handler,
after its decoder, or the action's path), or the dispatcher reverts (`UnsupportedAction`); it
returns to `R2` with a valid free-memory pointer (`dispatchWalkH2`, one obligation throughout). -/
theorem dispatchWalkH {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAtH F S C ActOk)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {act p q R2 : U256}
    {rest : List U256} (ok : ActOk act p) (fmp : FmpOk M) (hs : SFunc.RunPrefix cert nd t_37fc_c239 ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: p :: q :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  dispatchWalkH2 specs ok fmp hs hc hst hm k


/-- **The dispatcher `239`** (`0x37fc`), entered with the action code `act`, the parameter slice
`(p, q)` and the loop's return address `R2`: if `ActOk act p`, the action's walk runs (the handler,
after its decoder, or the action's path), or the dispatcher reverts (`UnsupportedAction`); it
returns to `R2` with a valid free-memory pointer. -/
theorem dispatchWalk {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAt F S C ActOk)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {act p q R2 : U256}
    {rest : List U256} (ok : ActOk act p) (fmp : FmpOk M) (hs : SFunc.RunPrefix cert nd t_37fc_c239 ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = act :: p :: q :: R2 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  dispatchWalkH specs.toH ok fmp hs hc hst hm k

end

set_option hygiene false in
/-- One step of an `AheadLt F S C L` walk (`step_spine` with the walk named). -/
macro "lt_step" : tactic => `(tactic| first
  | (refine cpsPre_push hs hc hst hm hw ?_; intro nx hs hc hst hm hw)
  | (refine cpsPre_dup hs hc hst rfl hm hw ?_; intro nx hs hc hst hm hw)
  | (refine cpsPre_swap hs hc hst rfl hm hw ?_; intro nx hs hc hst hm hw)
  | (refine cpsPre_binary (by decide) rfl hs hc hst hm hw ?_; intro nx hs hc hst hm hw)
  | (refine cpsPre_unary (by decide) rfl hs hc hst hm hw ?_; intro nx hs hc hst hm hw)
  | (refine cpsPre_pop hs hc hst hm hw ?_; intro nx hs hc hst hm hw)
  | (refine cpsPre_dest hs hc hst hm hw ?_; intro nx hs hc hst hm hw)
  | (refine cpsPre_binary_shift (by decide) rfl hs hc hst hm hw ?_; intro nx hs hc hst hm hw)
  | (refine cpsPre_calldataload hs hc hst hm hw ?_; intro nx hs hc hst hm hw))

/-! ### The loop -/

/-! The `i`-th parameter slice, as the slicer `184` (`0x278c`, Solidity's `params[i]` on a calldata
`bytes[]`) computes it from the offsets table at `base`. -/

/-- Where the `i`-th element of a `bytes[]` whose offsets table begins at `base` begins in the
call data: `base` plus the element's offset word (masked by nothing: the slicer checks it). -/
def elemAt (cd : Bytes) (base i : U256) : U256 :=
  base + Bytes.toU256 (cd.sliceD (base + i <<< (Bytes.toU256 [5]).toNat).toNat 32 0)

/-- The offset of the `i`-th element's bytes: past its length word. -/
def paramOff (cd : Bytes) (base i : U256) : U256 := Bytes.toU256 [32] + elemAt cd base i

/-- The length of the `i`-th element: the word at its start. -/
def paramLen (cd : Bytes) (base i : U256) : U256 := Bytes.toU256 (cd.sliceD (elemAt cd base i).toNat 32 0)

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- `slice184` for any walk relation the loop carries (`LoopWalkF`). -/
theorem slice184R {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] {L : Nat} {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {W : World} {x0 x1 x2 x3 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_278c_c184 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = paramLen ctx.calldata x0 x2 :: paramOff ctx.calldata x0 x2 :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → WalkLt R L mid none) :
    WalkLt R L nd ek := by
  dsimp only [t_278c_c184] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := WalkLt R L) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_2796_c184] at hs
    repeat step_spine_input
    refine cpsPre_branch (R := WalkLt R L) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_27c9_c184] at hs
      repeat step_spine_input
      refine cpsPre_branch (R := WalkLt R L) hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        dsimp only [t_27dd_c184] at hs
        repeat step_spine_input
        refine cpsPre_branch (R := WalkLt R L) hs hc hst hm hw ?_ ?_
        · intro nx _ hs hc hst hm hw
          dsimp only [t_27e9_c184] at hs
          repeat step_spine_input
          refine cpsPre_ret (R := WalkLt R L) hs hc hst hm hw ?_
          intro mid same hc hst hm hw
          simp only [List.set] at hst
          exact LoopWalkF.irr (k mid same hc hst hm hw)
        · intro nx _ hs _ _ _ _ _
          exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)
      · intro nx _ hs _ _ _ _ _
        exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)
    · intro nx _ hs _ _ _ _ _
      exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs hc hst hm hw _
    dsimp only [t_27ec_c184] at hs
    repeat step_spine_input
    refine cpsPre_jump (R := R) (show cert.prog[243]? = some t_275f_c243 from rfl)
      hs hc hst hm hw ?_
    intro nx hs _ _ _ _
    exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)

/-- **The slicer `184`** (`0x278c`), entered with the offsets table `x0`, the element count `x1`, the
index `x2` and its return address: it returns the `x2`-th element's length and offset
(`paramLen`, `paramOff`), or reverts (an index out of range, a malformed offset or length). It
writes no memory, stores nothing, spawns nothing. -/
theorem slice184 {L : Nat} {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {W : World} {x0 x1 x2 x3 : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_278c_c184 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = paramLen ctx.calldata x0 x2 :: paramOff ctx.calldata x0 x2 :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → AheadLt F S C L mid none) :
    AheadLt F S C L nd ek :=
  slice184R (R := Ahead F S C) hs hc hst hm hw k


/-- The action code the loop reads at index `j`: the byte of the call data at `a0 + j`. -/
def actionCode (cd : Bytes) (a0 j : U256) : U256 :=
  Bytes.toU256 (cd.sliceD (a0 + j).toNat 32 0) >>> (Bytes.toU256 [0xf8]).toNat

/-- The first round's loop head is the later rounds'. -/
theorem head_eq : t_3778_c177 = t_3778_c240 := rfl

/-- `loopBack` for any walk relation the loop carries (`LoopWalkF`). -/
theorem loopBackR {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [iR : LoopWalkF R] {L : Nat} {mid : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {i RET a0 a3 a1 a2 : U256} {rest : List U256} (hs : SFunc.RunPrefix cert mid t_379e_c240 ek)
    (hc : mid.start.context = F.start.context)
    (hst : mid.start.state.stack = i :: Bytes.toU256 [1] :: RET :: a0 :: a3 :: a1 :: a2 :: rest)
    (hm : mid.start.state.memory.ByteEq M)
    (k : ∀ nx, SFunc.RunPrefix cert nx t_3778_c240 ek → nx.start.context = F.start.context →
      nx.start.state.stack = (i + Bytes.toU256 [1]) :: RET :: a0 :: a3 :: a1 :: a2 :: rest →
      nx.start.state.memory.ByteEq M → (Frame.Run.spine nx.run).length < L → R nx ek) :
    WalkLt R L mid ek := by
  obtain ⟨W, hw⟩ : ∃ W, mid.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_379e_c240] at hs
  repeat lt_step
  refine cpsPre_jump (R := WalkLt R L) (show cert.prog[240]? = some t_3778_c240 from rfl)
    hs hc hst hm hw ?_
  intro nx hs hc hst hm _ hlt
  exact k nx hs hc hst hm hlt

/-- **The steps after a round's action, back to the loop's head** (`0x379e`): the index goes up by
one. -/
theorem loopBack {L : Nat} {mid : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {i RET a0 a3 a1 a2 : U256} {rest : List U256} (hs : SFunc.RunPrefix cert mid t_379e_c240 ek)
    (hc : mid.start.context = F.start.context)
    (hst : mid.start.state.stack = i :: Bytes.toU256 [1] :: RET :: a0 :: a3 :: a1 :: a2 :: rest)
    (hm : mid.start.state.memory.ByteEq M)
    (k : ∀ nx, SFunc.RunPrefix cert nx t_3778_c240 ek → nx.start.context = F.start.context →
      nx.start.state.stack = (i + Bytes.toU256 [1]) :: RET :: a0 :: a3 :: a1 :: a2 :: rest →
      nx.start.state.memory.ByteEq M → (Frame.Run.spine nx.run).length < L → Ahead F S C nx ek) :
    AheadLt F S C L mid ek :=
  loopBackR (R := Ahead F S C) hs hc hst hm k

/-- **What the loop needs of each round, at the dispatcher's call** (`0x3794`, entry `239`): from
round `r`'s call node, the action's code and parameter offset passing `ActOk r` and memory meeting
`Inv`, round `r`'s relation holds, given that round `r + 1`'s holds from the call's return on (the
dispatcher's arguments popped, memory meeting `Inv`). -/
def LoopSpecG (F : Frame.Run.Node) (Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop)
    (ActOk : Nat → U256 → U256 → Prop) (Inv : Memory → Prop) : Prop :=
  ∀ (r : Nat) (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (act p q R2 : U256)
    (rest : List U256), ActOk r act p → Inv M →
    SFunc.RunPrefix cert nd (.callNext 239 t_379e_c240) ek → nd.start.context = F.start.context →
    nd.start.state.stack = Bytes.toU256 [0x37, 0xfc] :: act :: p :: q :: R2 :: rest →
    nd.start.state.memory.ByteEq M →
    (∀ mid (M' : Memory), SFunc.RunPrefix cert mid t_379e_c240 ek → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → Inv M' → Rs (r + 1) mid ek) →
    Rs r nd ek

/-- The action specs of every round meet `LoopSpecG` at a valid free-memory pointer: enter the
dispatcher and walk it (`dispatchWalkR`). -/
theorem LoopSpecG.ofR {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)]
    {ActOk : Nat → U256 → U256 → Prop} (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r)) :
    LoopSpecG F Rs ActOk FmpOk := by
  intro r nd ek M act p q R2 rest ok fmp hs hc hst hm k
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  refine LoopWalkF.enterCall (show cert.prog[239]? = some t_37fc_c239 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm _ cont
  refine dispatchWalkR (specs r) ok fmp hs hc hst hm ?_
  intro mid M' same hc hst hm f
  exact LoopWalkF.irr (k mid M' (cont mid same) hc hst hm f)

/-- **The loop from its head, one obligation per round, from what each round needs at the
dispatcher's call** (`LoopSpecG`), memory meeting `Inv`; by induction on the rounds left. -/
theorem loopHeadG {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)]
    {ActOk : Nat → U256 → U256 → Prop} {Inv : Memory → Prop} (specs : LoopSpecG F Rs ActOk Inv)
    {a0 a1 a2 a3 RET : U256} {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata a0 j) (paramOff F.start.context.calldata a2 j)) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (i : U256),
      a1.toNat - i.toNat < N → Inv M → SFunc.RunPrefix cert nd t_3778_c240 ek →
      nd.start.context = F.start.context →
      nd.start.state.stack = i :: RET :: a0 :: a3 :: a1 :: a2 :: rest →
      nd.start.state.memory.ByteEq M →
      (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
        mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → Inv M' →
        Rs (max i.toNat a1.toNat) mid none) → Rs i.toNat nd ek := by
  intro N
  induction N with
  | zero => intro _ _ _ _ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
    intro nd ek M i hN inv hs hc hst hm k
    have inst : LoopWalkF (Rs i.toNat) := inferInstance
    generalize hC : Rs i.toNat = R at inst ⊢
    obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
    dsimp only [t_3778_c240] at hs
    step_spine_all
    refine cpsPre_branch (R := R) hs hc hst hm hw ?_ ?_
    · intro nx hz hs hc hst hm hw
      have lt : i.toNat < a1.toNat := U256.lt_iff_toNat_lt_toNat.mp
        (U256.ltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz))
      clear hz
      dsimp only [t_3781_c240] at hs
      step_spine_all
      simp only [List.set] at hst
      refine LoopWalkF.enterCall (R := R) (show cert.prog[184]? = some t_278c_c184 from rfl) hs hc hst hm hw ?_
      intro nx ek1 hs hc hst hm hw cont
      refine slice184R (R := R) (L := (Frame.Run.spine nx.run).length + 1) hs hc hst hm hw ?_
        (Nat.lt_succ_self _)
      intro mid same hc hst hm hw _
      have hs := cont mid same
      refine LoopWalkF.irr (e := ek) (e' := none) ?_
      clear * - inst instR specs ok IH inv k hs hc hst hm hw hN lt hC
      dsimp only [t_3794_c240] at hs
      repeat step_spine_input
      rw [← hC]
      refine specs i.toNat _ ek M _ _ _ _ _ (ok i lt) inv hs hc hst hm ?_
      intro mid M' hs hc hst hm f
      have e : (i + Bytes.toU256 [1]).toNat = i.toNat + 1 :=
        toNat_add_small (by rw [show (Bytes.toU256 [1]).toNat = 1 from rfl]; have := a1.toNat_lt; omega)
      have m : max (i + Bytes.toU256 [1]).toNat a1.toNat = max i.toNat a1.toNat := by
        rw [e, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
      refine loopBackR (L := (Frame.Run.spine mid.run).length + 1) hs hc hst hm ?_ (Nat.lt_succ_self _)
      intro nx hs hc hst hm _
      rw [← e]
      exact IH nx ek M' _ (by omega) f hs hc hst hm (by rw [m]; exact k)
    · intro nx hz hs hc hst hm hw
      have ge : a1.toNat ≤ i.toNat := Nat.le_of_not_lt fun h =>
        U256.ltCheck_ne_zero_iff.mpr (U256.lt_iff_toNat_lt_toNat.mpr h) (U256.eqCheck_ne_zero_iff.mp hz)
      clear * - inst k inv hs hc hst hm hw hC ge
      dsimp only [t_37a4_c240] at hs
      step_spine_all
      refine cpsPre_ret (R := R) hs hc hst hm hw ?_
      intro mid same hc hst hm _
      rw [← hC, ← Nat.max_eq_left ge]
      exact LoopWalkF.irr (k mid M same hc hst hm inv)

/-- `loopHeadI` for any walk relation the loop carries (`LoopWalkF`). -/
theorem loopHeadR {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)] {ActOk : Nat → U256 → U256 → Prop}
    (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r))
    {a0 a1 a2 a3 RET : U256} {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata a0 j) (paramOff F.start.context.calldata a2 j)) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (i : U256),
      (Frame.Run.spine nd.run).length < N → FmpOk M → SFunc.RunPrefix cert nd t_3778_c240 ek →
      nd.start.context = F.start.context →
      nd.start.state.stack = i :: RET :: a0 :: a3 :: a1 :: a2 :: rest →
      nd.start.state.memory.ByteEq M →
      (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
        mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
        Rs (max i.toNat a1.toNat) mid none) → Rs i.toNat nd ek :=
  fun _ nd ek M i _ fmp hs hc hst hm k =>
    loopHeadG (LoopSpecG.ofR specs) ok _ nd ek M i (Nat.lt_succ_self _) fmp hs hc hst hm k

/-- **The loop from its head, one obligation per round** (`0x3778`, entry `240`), at index `i` with
return address `RET`, the action bytes' offset `a0` and length `a1` and the parameters' offset `a2`
and length `a3`. The round at loop index `j` (a word) is round `j.toNat`: it runs the action whose
code is `actionCode cd a0 j` on the slice at `paramOff cd a2 j`, by `specs j.toNat`; its steps up to
the action's return meet `Cs j.toNat`, those from there on `Cs (j.toNat + 1)`. The loop leaves at
index `max i a1`, whose obligation the continuation meets. -/
theorem loopHeadI {Cs : Nat → Frame.Run.Node → Spawn → Prop} {ActOk : Nat → U256 → U256 → Prop}
    (specs : ∀ r, ActionSpecsAtH2 F S (Cs r) (Cs (r + 1)) (ActOk r))
    {a0 a1 a2 a3 RET : U256} {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata a0 j) (paramOff F.start.context.calldata a2 j)) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (i : U256),
      (Frame.Run.spine nd.run).length < N → FmpOk M → SFunc.RunPrefix cert nd t_3778_c240 ek →
      nd.start.context = F.start.context →
      nd.start.state.stack = i :: RET :: a0 :: a3 :: a1 :: a2 :: rest →
      nd.start.state.memory.ByteEq M →
      (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
        mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
        Ahead F S (Cs (max i.toNat a1.toNat)) mid none) → Ahead F S (Cs i.toNat) nd ek :=
  loopHeadR (Rs := fun r => Ahead F S (Cs r)) (fun r => (specs r).toR) ok


/-- **The loop from its head** (`0x3778`, entry `240`), at index `i` with return address `RET`, the
action bytes' offset `a0` and length `a1` and the parameters' offset `a2` and length `a3`. -/
theorem loopHeadH {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAtH F S C ActOk)
    {a0 a1 a2 a3 RET : U256} {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat →
      ActOk (actionCode F.start.context.calldata a0 j) (paramOff F.start.context.calldata a2 j)) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (i : U256),
      (Frame.Run.spine nd.run).length < N → FmpOk M → SFunc.RunPrefix cert nd t_3778_c240 ek →
      nd.start.context = F.start.context →
      nd.start.state.stack = i :: RET :: a0 :: a3 :: a1 :: a2 :: rest →
      nd.start.state.memory.ByteEq M →
      (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
        mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
        Ahead F S C mid none) → Ahead F S C nd ek :=
  loopHeadI (Cs := fun _ => C) (ActOk := fun _ => ActOk) (fun _ => specs) ok

/-- **The loop from its head** (`0x3778`, entry `240`), at index `i` with return address `RET`, the
action bytes' offset `a0` and length `a1` and the parameters' offset `a2` and length `a3`. -/
theorem loopHead {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAt F S C ActOk)
    {a0 a1 a2 a3 RET : U256} {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat →
      ActOk (actionCode F.start.context.calldata a0 j) (paramOff F.start.context.calldata a2 j)) :
    ∀ (N : Nat) (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (i : U256),
      (Frame.Run.spine nd.run).length < N → FmpOk M → SFunc.RunPrefix cert nd t_3778_c240 ek →
      nd.start.context = F.start.context →
      nd.start.state.stack = i :: RET :: a0 :: a3 :: a1 :: a2 :: rest →
      nd.start.state.memory.ByteEq M →
      (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
        mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
        Ahead F S C mid none) → Ahead F S C nd ek :=
  loopHeadH specs.toH ok


/-- `loopWalkR` from what each round needs at the dispatcher's call (`LoopSpecG`), memory meeting
`Inv`. -/
theorem loopWalkG {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)] {ActOk : Nat → U256 → U256 → Prop}
    {Inv : Memory → Prop} (specs : LoopSpecG F Rs ActOk Inv)
    {a0 a1 a2 a3 RET : U256} {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata a0 j) (paramOff F.start.context.calldata a2 j))
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} (fmp : Inv M)
    (hs : SFunc.RunPrefix cert nd t_376b_c177 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: RET :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → Inv M' →
      Rs a1.toNat mid none) : Rs 0 nd ek := by
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  dsimp only [t_376b_c177] at hs
  step_spine_all
  refine cpsPre_branch (R := Rs 0) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    clear * - instR specs ok fmp k hs hc hst hm hw
    dsimp only [t_3777_c177] at hs
    refine cpsPre_push (R := Rs 0) hs hc hst hm hw ?_
    intro nx hs hc hst hm _
    rw [head_eq] at hs
    simp only [List.set] at hst
    exact loopHeadG specs ok _ nx ek M _ (Nat.lt_succ_self _) fmp hs hc hst hm fun mid M' same hc hst hm f => by
      rw [show (Bytes.toU256 []).toNat = 0 from rfl, Nat.max_eq_right (Nat.zero_le _)]
      exact k mid M' same hc hst hm f
  · intro nx _ hs _ _ _ _
    exact LoopWalkF.closed quiet_checked closed_checked hs (by decide +kernel) (by decide +kernel)

/-- `loopWalkAtI` for any walk relation the loop carries (`LoopWalkF`). -/
theorem loopWalkR {Rs : Nat → Frame.Run.Node → Option Frame.Run.Node → Prop} [instR : ∀ r, LoopWalkF (Rs r)] {ActOk : Nat → U256 → U256 → Prop}
    (specs : ∀ r, ActionSpecsR F (Rs r) (Rs (r + 1)) (ActOk r))
    {a0 a1 a2 a3 RET : U256} {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata a0 j) (paramOff F.start.context.calldata a2 j))
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_376b_c177 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: RET :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Rs a1.toNat mid none) : Rs 0 nd ek :=
  loopWalkG (LoopSpecG.ofR specs) ok fmp hs hc hst hm k

/-- **The action loop `177`, one obligation per round** (`0x376b`), entered with the action bytes
`(a0, a1)` and the parameters `(a2, a3)` (offsets and lengths) above its return address `RET`, a
valid free-memory pointer, in `F`'s context: if the two lengths differ it reverts; else, for each
index `j < a1`, round `j.toNat` runs the action whose code is the call data's byte at `a0 + j`
(`actionCode`) on the `j`-th parameter slice (`paramOff`), by `specs j.toNat`, whose steps up to
the action's return meet `Cs j.toNat` and from there on `Cs (j.toNat + 1)`. Every store and spawn
ahead satisfies `S` and `Cs 0`, given that from the return on they satisfy `S` and `Cs a1.toNat`;
the loop returns to `RET` with a valid free-memory pointer. -/
theorem loopWalkAtI {Cs : Nat → Frame.Run.Node → Spawn → Prop} {ActOk : Nat → U256 → U256 → Prop}
    (specs : ∀ r, ActionSpecsAtH2 F S (Cs r) (Cs (r + 1)) (ActOk r))
    {a0 a1 a2 a3 RET : U256} {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat →
      ActOk j.toNat (actionCode F.start.context.calldata a0 j) (paramOff F.start.context.calldata a2 j))
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_376b_c177 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: RET :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S (Cs a1.toNat) mid none) : Ahead F S (Cs 0) nd ek :=
  loopWalkR (Rs := fun r => Ahead F S (Cs r)) (fun r => (specs r).toR) ok fmp hs hc hst hm k

/-- **The action loop `177`** (`0x376b`), entered with the action bytes `(a0, a1)` and the
parameters `(a2, a3)` (offsets and lengths) above its return address `RET`, a valid free-memory
pointer, in `F`'s context: if the two lengths differ it reverts; else, for each index `i < a1`, it
runs the action whose code is the call data's byte at `a0 + i` (`actionCode`) on the `i`-th
parameter slice. If `ActOk` admits every such code and `specs` gives the admitted actions' walks,
every store and spawn ahead satisfies `S` and `C` (given that it holds from the return on), and the
loop returns to `RET` with a valid free-memory pointer. -/
theorem loopWalkAtH {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAtH F S C ActOk)
    {a0 a1 a2 a3 RET : U256} {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat →
      ActOk (actionCode F.start.context.calldata a0 j) (paramOff F.start.context.calldata a2 j))
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_376b_c177 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: RET :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  loopWalkAtI (Cs := fun _ => C) (ActOk := fun _ => ActOk) (fun _ => specs) ok fmp hs hc hst hm k

/-- **The action loop `177`** (`0x376b`), entered with the action bytes `(a0, a1)` and the
parameters `(a2, a3)` (offsets and lengths) above its return address `RET`, a valid free-memory
pointer, in `F`'s context: if the two lengths differ it reverts; else, for each index `i < a1`, it
runs the action whose code is the call data's byte at `a0 + i` (`actionCode`) on the `i`-th
parameter slice. If `ActOk` admits every such code and `specs` gives the admitted actions' walks,
every store and spawn ahead satisfies `S` and `C` (given that it holds from the return on), and the
loop returns to `RET` with a valid free-memory pointer. -/
theorem loopWalkAt {ActOk : U256 → U256 → Prop} (specs : ActionSpecsAt F S C ActOk)
    {a0 a1 a2 a3 RET : U256} {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat →
      ActOk (actionCode F.start.context.calldata a0 j) (paramOff F.start.context.calldata a2 j))
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_376b_c177 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: RET :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  loopWalkAtH specs.toH ok fmp hs hc hst hm k

/-- **The action loop, for a predicate of the codes alone** (`loopWalkAt` with `ActionSpecs.toAt`). -/
theorem loopWalk {ActOk : U256 → Prop} (specs : ActionSpecs F S C ActOk) {a0 a1 a2 a3 RET : U256}
    {rest : List U256}
    (ok : ∀ j : U256, j.toNat < a1.toNat → ActOk (actionCode F.start.context.calldata a0 j))
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_376b_c177 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: RET :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) : Ahead F S C nd ek :=
  loopWalkAt specs.toAt ok fmp hs hc hst hm k

end

end Blanc.Lift.UniswapV4.PositionManager.HandlerEntry
