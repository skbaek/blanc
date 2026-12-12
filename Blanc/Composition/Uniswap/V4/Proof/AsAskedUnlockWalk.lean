import Blanc.Composition.Lift.UniswapV4.PositionManager.ModifyCallHead
import Blanc.Composition.Lift.UniswapV4.PositionManager.TailKit
import Blanc.Lift.SpineCall
import Blanc.Composition.Uniswap.V4.Proof.AsAskedSuccess

/-!
# A finished `modifyLiquidities` frame's `unlock` call succeeded (WP1, lemma (ii))

Goal `blanc-uniswap-line-v1`, WP1 of the additions/removals proof plan (§3, lemma (ii)). A frame of
the deployed position manager entered with `modifyLiquidities`' selector that finished (`STOP`,
`RETURN`) sent the manager a call whose result is a success.

The frame is walked from its first instruction over a prefix run in `Ends F Q` (WSL's
`Lift/SpineEnds.lean`: if the node lies on `F`'s spine and `F` finished, then `Q`), the walk of
`ModifyCallHead.modifyArm` with its reverting branches closed by `TailKit.TailWalk.closed`. At the
`CALL` at `0x21ba` (`ends_call`): a nonzero flag gives the spawn, its recipient (the manager word the
code pushes) and its successful result (`callNode_success`), so `Q`; a zero flag goes on to
`DUP1 ISZERO PUSH2 0x13c9 JUMPI`, jumps to `0x13c9` and the reverting helper (entry `192`), which
finishes nothing.

* `ends_call`: `Ends` across a `CALL`, from the successful spawn or the zero flag;
* `modifyArmEnds`, `fromStartEnds`: the walk;
* `modifyLiquidities_unlock_ok`: `UnlockSucceeds` for a finished `modifyLiquidities` frame (the
  selector from `ModifyCallHead.modifyFrameSends`: the data sent begins with `unlock`'s selector).
* `modifyArmFirst`, `modifyLiquidities_firstCall`: the same walk in `FirstWalk` (`Ahead` under
  `WithQuietPrefix` from the frame's start), any exit: every spawn of the frame is reached with no
  call or finish before it and is sent to the manager with `unlock`'s selector (after the `CALL` the
  code sends nothing, `modQuiet`), so the frame's one call is its first.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager
open ApprovalWalk SubscribeWalk HandlerKit HandlerEntry ActionKit ShellLoop ModifyCallHead TailKit
open UniswapV4.PoolManager (SelectorRoute findSelector)

/-! ## `Ends` across a `CALL` -/

/-- **`Ends` across a `CALL`**: if the node is on `F`'s spine and its spawn is to the stack's target
with a successful result, then `Q`; on the zero flag the walk goes on. -/
theorem ends_call {F nd : Frame.Run.Node} {Q : Prop} {c : Cert} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {gas target value ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (here : nd ∈ Frame.Run.spine F.run → ∀ sp, nodeSpawn nd = some sp →
      sp.child.message.context.recipient = target.toAddress →
      (∃ out gl sg w sub tr, sp.result = .ok (.success out gl sg w sub tr)) → Q)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = 0 :: rest → Ends F Q nx endN) :
    Ends F Q nd endN := by
  cases run with
  | cut hop hpn => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
  | next hop step hpn _ tail =>
    obtain ⟨⟨flag, stack⟩, -⟩ := NextOp.call_run_effects hst step
    intro loc fin
    by_cases zero : flag = 0
    · subst zero
      exact Ends.cons (e' := endN) hpn (k _ tail ((parentNext_context hpn).1.trans hc) stack) loc fin
    · obtain ⟨sp, spawn, -, -, recipient, -, -, -, gl, sg, sub, tr, result⟩ :=
        callNode_success hop hpn (hc ▸ hn) hst stack zero
      exact here (loc.subset (spine_self_mem nd)) sp spawn recipient ⟨_, _, _, _, _, _, result⟩

/-! ## The walk -/

/-- The reverting helpers the walk closes: `modClosed`'s and the bubbling revert (entry `192`). -/
def unlockClosed : List Bool := (List.range cert.prog.length).map [6, 116, 192].contains

theorem unlockClosed_checked : entriesAheadClosed cert.prog modQuiet unlockClosed = true := by
  decide +kernel

/-- What the walk proves at the frame's finish: a node of the frame's spine sends the manager a
call whose result is a success. -/
def UnlockReached (F : Frame.Run.Node) : Prop :=
  ∃ x ∈ Frame.Run.spine F.run, ∃ sp, nodeSpawn x = some sp ∧
    sp.child.message.context.recipient = manager ∧
    ∃ out gl sg w sub tr, sp.result = .ok (.success out gl sg w sub tr)

set_option hygiene false in
macro "ends_close" : tactic => `(tactic|
  (intro nx _ hs _ _ _ _
   exact TailWalk.closed hs ⟨⟨_, _, modQuiet_checked, unlockClosed_checked, by decide +kernel⟩,
     by decide +kernel⟩))

section

variable {F : Frame.Run.Node}

/-- **The `modifyLiquidities` arm in `Ends`**: `modifyArm`'s walk, to the `CALL` at `0x21ba`. -/
theorem modifyArmEnds (rules : F.start.context.block.rules.stateGas = none) {nd : Frame.Run.Node}
    {M : Memory} {W : World} {st : List U256}
    (hs : SFunc.RunPrefix cert nd t_01dc_c367 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Ends F (UnlockReached F) nd none := by
  dsimp only [t_01dc_c367] at hs
  step_spine_all
  refine cpsPre_jump (R := Ends F (UnlockReached F)) (show cert.prog[108]? = some t_20c5_c108 from rfl)
    hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_20c5_c108] at hs
  mod_walk
  refine cpsPre_branch (R := Ends F (UnlockReached F)) hs hc hst hm hw ?_ (by ends_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_20d2_c108] at hs
  mod_walk
  refine cpsPre_branch (R := Ends F (UnlockReached F)) hs hc hst hm hw ?_ (by ends_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_20e4_c108] at hs
  mod_walk
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) prog157 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  clear * - rules hs hc hst hm hw cont
  generalize Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4]).toNat 32 0) = off
    at hst
  dsimp only [t_02b7_c157] at hs
  mod_walk
  refine cpsPre_branch (R := Ends F (UnlockReached F)) hs hc hst hm hw ?_ (by ends_close)
  intro nx _ hs hc hst hm hw
  clear * - rules hs hc hst hm hw cont
  dsimp only [t_02c4_c157] at hs
  mod_walk
  refine cpsPre_branch (R := Ends F (UnlockReached F)) hs hc hst hm hw ?_ (by ends_close)
  intro nx _ hs hc hst hm hw
  clear * - rules hs hc hst hm hw cont
  dsimp only [t_02d6_c157] at hs
  mod_walk
  refine cpsPre_branch (R := Ends F (UnlockReached F)) hs hc hst hm hw ?_ (by ends_close)
  intro nx _ hs hc hst hm hw
  clear * - rules hs hc hst hm hw cont
  dsimp only [t_02e4_c157] at hs
  refine cpsPre_ret (R := Ends F (UnlockReached F)) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  refine TailWalk.irr (e := none) ?_
  clear * - rules hs hc hst hm hw
  dsimp only [t_20f1_c108] at hs
  mod_walk
  refine cpsPre_branch (R := Ends F (UnlockReached F)) hs hc hst hm hw ?_ (by ends_close)
  intro nx _ hs hc hst hm hw
  clear * - rules hs hc hst hm hw
  dsimp only [t_2124_c108] at hs
  mod_walk
  refine cpsPre_tstore (R := Ends F (UnlockReached F)) hs hc hst hm ?_
  intro nx hs hc hst hm _
  have hw : nx.start.state.world = nx.start.state.world := rfl
  mod_walk
  refine cpsPre_branch (R := Ends F (UnlockReached F)) hs hc hst hm hw ?_ (by ends_close)
  intro nx _ hs hc hst hm hw
  clear * - rules hs hc hst hm hw
  dsimp only [t_214e_c108] at hs
  mod_walk
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h) prog166 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  dsimp only [t_23c0_c166] at hs
  mod_walk
  refine cpsPre_ret (R := Ends F (UnlockReached F)) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  refine TailWalk.irr (e := none) ?_
  clear * - rules hs hc hst hm hw
  dsimp only [t_218b_c108] at hs
  mod_walk
  refine ends_call (hc ▸ rules) hs rfl hst ?_ ?_
  · intro member sp spawn recipient ok
    refine ⟨_, member, sp, spawn, recipient.trans (by decide +kernel), ok⟩
  · intro nx hs hc hst
    have hm := Memory.ByteEq.refl nx.start.state.memory
    have hw : nx.start.state.world = nx.start.state.world := rfl
    mod_walk
    refine cpsPre_branch (R := Ends F (UnlockReached F)) hs hc hst hm hw ?_ (by ends_close)
    intro _ nonzero
    exact absurd nonzero (by decide)

/-- **From the frame's first instruction to a selector's wrapper, in `Ends`** (`ShellLoop.fromStart`
for `Ends`). -/
theorem fromStartEnds {Q : Prop} {sel : U256} {idx : Nat} {target : SFunc}
    (found : (findSelector sel 60 t_0032_c0).map Subtype.val = some idx)
    (entry : cert.prog[idx]? = some target) (first : sel ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a])
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = sel)
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (arm : ∀ nx (M : Memory) (W' : World),
      SFunc.RunPrefix cert nx target none → nx.start.context = F.start.context →
      nx.start.state.stack = [sel] → nx.start.state.memory.ByteEq M → nx.start.state.world = W' →
      Ends F Q nx none) : Ends F Q nd none := by
  obtain ⟨route⟩ : Nonempty (SelectorRoute sel t_0032_c0 idx) := by
    cases routeEq : findSelector sel 60 t_0032_c0 with
    | none => rw [routeEq] at found; cases found
    | some route =>
      rw [routeEq, Option.map_some, Option.some.injEq] at found
      exact ⟨found ▸ route.property⟩
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ends F Q) hs hc hst hm hw ?_ ?_
  · intro nx short _ _ _ _ _
    refine (U256.eqCheck_eq_zero_iff.mp short (U256.ltCheck_eq_zero_of_toNat_le ?_)).elim
    rw [U256.toNat_toU256_of_lt (by omega)]
    exact long
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0022_c0] at hs
    repeat step_spine_input
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    refine cpsPre_branch (R := Ends F Q) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc stack hm hw
      exact route.enterPrefix entry hs hc stack hm hw fun nx hs hc hst hm hw =>
        arm nx _ _ hs hc hst hm hw
    · intro _ nonzero _ _ _ _ _
      exact (first (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim

end

/-! ## The `unlock` call succeeded -/

/-- **A finished `modifyLiquidities` frame's `unlock` call succeeded** (lemma (ii)): a frame of the
position manager entered with `modifyLiquidities`' selector, sized, that finished, has a node of
its spine whose spawn is sent to the manager with `unlock`'s selector and has a successful result. -/
theorem modifyLiquidities_unlock_ok {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (sel : entrySelector F = selModifyLiquidities) (finished : Frame.rawFinished F.exit = true) :
    UnlockSucceeds F := by
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  rw [selModifyLiquidities_eq] at sel
  have word := UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0xdd46508f : Nat).toU256 = ShellLock.Shell.selector .modify by decide +kernel] at word
  have long := ShellLock.four_le_length (S := [0xdd, 0x46, 0x50, 0x8f]) rfl (by decide)
    (sel.trans (by decide +kernel))
  have ends : Ends F (UnlockReached F) F none :=
    fromStartEnds (idx := 367) (by decide +kernel) rfl (by decide) word long sized.1 spine rfl
      frame.entered.stack memory rfl
      fun _ _ _ hs hc _ hm hw => modifyArmEnds frame.noStateGas hs hc rfl hm hw
  obtain ⟨x, hx, sp, hsp, toManager, ok⟩ := ends List.suffix_rfl finished
  have ahead := modifyFrameSends (S := fun _ => True)
    frame.noStateGas word long sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl
  have sent : sp.child.message.context.calldata = unlockWindow F.start.context.calldata :=
    (ahead x hx).2 sp hsp
  refine ⟨x, hx, sp, hsp, toManager, ?_, ok⟩
  rw [sent, unlockWindow, List.append_assoc, List.append_assoc, List.append_assoc,
    calldataSelector_append_four rfl]
  decide +kernel

/-! ## The frame's one call is its first: no call or finish before it, sent to the manager -/

instance {origin : Frame.Run.Node} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [cutR : SpineCut R] :
    SpineCut (WithQuietPrefix origin R) where
  cut hop quiet ns last := fun _ => cutR.cut hop quiet ns last

/-- What the first-call walk asks of a spawn: no call or finish precedes its node on `F`'s spine,
and it is sent to the manager. -/
def FirstCall (F x : Frame.Run.Node) (s : Spawn) : Prop :=
  QuietPrefix F x ∧ s.child.message.context.recipient = manager

/-- The first-call walk's relation: from a node reached from `F`'s start with no call or finish
between, every spawn ahead is a `FirstCall`. -/
abbrev FirstWalk (F : Frame.Run.Node) : Frame.Run.Node → Option Frame.Run.Node → Prop :=
  WithQuietPrefix F (Ahead F (fun _ => True) (FirstCall F))

set_option hygiene false in
macro "first_close" : tactic => `(tactic|
  (intro nx _ hs _ _ _ _
   exact fun _ => hs.ahead_of_closed modQuiet_checked modClosed_checked (by decide +kernel)))

section

variable {F : Frame.Run.Node}

/-- **The `modifyLiquidities` arm in `FirstWalk`**: `modifyArmEnds`' walk, to the `CALL` at
`0x21ba`; its node is reached with no call or finish before it and sends to the manager word; the code
after it sends nothing (`modQuiet`). -/
theorem modifyArmFirst (rules : F.start.context.block.rules.stateGas = none) {nd : Frame.Run.Node}
    {M : Memory} {W : World} {st : List U256}
    (hs : SFunc.RunPrefix cert nd t_01dc_c367 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : FirstWalk F nd none := by
  dsimp only [t_01dc_c367] at hs
  step_spine_all
  refine cpsPre_jump (R := FirstWalk F) (show cert.prog[108]? = some t_20c5_c108 from rfl)
    hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_20c5_c108] at hs
  mod_walk
  refine cpsPre_branch (R := FirstWalk F) hs hc hst hm hw ?_ (by first_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_20d2_c108] at hs
  mod_walk
  refine cpsPre_branch (R := FirstWalk F) hs hc hst hm hw ?_ (by first_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_20e4_c108] at hs
  mod_walk
  refine cpsPre_enterCall (R := FirstWalk F) (fun _ _ _ h => h) prog157 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  clear * - rules hs hc hst hm hw cont
  generalize Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4]).toNat 32 0) = off
    at hst
  dsimp only [t_02b7_c157] at hs
  mod_walk
  refine cpsPre_branch (R := FirstWalk F) hs hc hst hm hw ?_ (by first_close)
  intro nx _ hs hc hst hm hw
  clear * - rules hs hc hst hm hw cont
  dsimp only [t_02c4_c157] at hs
  mod_walk
  refine cpsPre_branch (R := FirstWalk F) hs hc hst hm hw ?_ (by first_close)
  intro nx _ hs hc hst hm hw
  clear * - rules hs hc hst hm hw cont
  dsimp only [t_02d6_c157] at hs
  mod_walk
  refine cpsPre_branch (R := FirstWalk F) hs hc hst hm hw ?_ (by first_close)
  intro nx _ hs hc hst hm hw
  clear * - rules hs hc hst hm hw cont
  dsimp only [t_02e4_c157] at hs
  refine cpsPre_ret (R := FirstWalk F) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  change FirstWalk F mid none
  clear * - rules hs hc hst hm hw
  dsimp only [t_20f1_c108] at hs
  mod_walk
  refine cpsPre_branch (R := FirstWalk F) hs hc hst hm hw ?_ (by first_close)
  intro nx _ hs hc hst hm hw
  clear * - rules hs hc hst hm hw
  dsimp only [t_2124_c108] at hs
  mod_walk
  refine cpsPre_tstore (R := FirstWalk F) hs hc hst hm ?_
  intro nx hs hc hst hm _
  have hw : nx.start.state.world = nx.start.state.world := rfl
  mod_walk
  refine cpsPre_branch (R := FirstWalk F) hs hc hst hm hw ?_ (by first_close)
  intro nx _ hs hc hst hm hw
  clear * - rules hs hc hst hm hw
  dsimp only [t_214e_c108] at hs
  mod_walk
  refine cpsPre_enterCall (R := FirstWalk F) (fun _ _ _ h => h) prog166 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  dsimp only [t_23c0_c166] at hs
  mod_walk
  refine cpsPre_ret (R := FirstWalk F) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  change FirstWalk F mid none
  clear * - rules hs hc hst hm hw
  dsimp only [t_218b_c108] at hs
  mod_walk
  intro pre
  have hop : nx.start.context.code.getOp nx.start.pc = some (.next (.message .call)) := by
    cases hs with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine Ahead.call (hc ▸ rules) hs rfl hst hm ?_ ?_
  · intro s sp _
    obtain ⟨_, actual⟩ := message_spawn_of_nodeSpawn hop sp
    exact ⟨pre, (message_step_spawn_eq_of_call hst (hc ▸ rules) actual).2.2.2.1.trans
      (by decide +kernel)⟩
  · intro nx _ _ hs _ _ _ _
    exact hs.ahead_of_quiet modQuiet_checked (by decide +kernel) (fun _ h => by cases h)

end

/-- **A `modifyLiquidities` frame's every call is its first, to the manager, with `unlock`'s
selector**: for a frame of the position manager entered with `modifyLiquidities`' selector, sized
(any exit), every node of its spine that spawns is reached from the frame's start with no call or
finish before it (`QuietPrefix`), and its spawn is sent to the manager with `unlock`'s selector. -/
theorem modifyLiquidities_firstCall {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (sel : entrySelector F = selModifyLiquidities) {x : Frame.Run.Node}
    (hx : x ∈ Frame.Run.spine F.run) {sp : Spawn} (hsp : nodeSpawn x = some sp) :
    QuietPrefix F x ∧ sp.child.message.context.recipient = manager ∧
      calldataSelector sp.child.message.context.calldata = selUnlockSent := by
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  rw [selModifyLiquidities_eq] at sel
  have word := UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0xdd46508f : Nat).toU256 = ShellLock.Shell.selector .modify by decide +kernel] at word
  have long := ShellLock.four_le_length (S := [0xdd, 0x46, 0x50, 0x8f]) rfl (by decide)
    (sel.trans (by decide +kernel))
  have walk : FirstWalk F F none :=
    ShellLoop.fromStart (R := FirstWalk F) (idx := 367) (by decide +kernel) rfl (by decide) word long
      sized.1 spine rfl frame.entered.stack memory rfl
      fun _ _ _ _ hs hc _ hm hw => modifyArmFirst frame.noStateGas hs hc rfl hm hw
  obtain ⟨quiet, toManager⟩ := (walk (QuietPrefix.refl F) List.suffix_rfl x hx).2 sp hsp
  have ahead := modifyFrameSends (S := fun _ => True)
    frame.noStateGas word long sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl
  have sent : sp.child.message.context.calldata = unlockWindow F.start.context.calldata :=
    (ahead x hx).2 sp hsp
  refine ⟨quiet, toManager, ?_⟩
  rw [sent, unlockWindow, List.append_assoc, List.append_assoc, List.append_assoc,
    calldataSelector_append_four rfl]
  decide +kernel

end Blanc.V4.Proof
