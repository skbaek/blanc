import Blanc.Lift.UniswapV4.PositionManager.ShellMasks
import Blanc.Lift.UniswapV4.PoolManager.DispatchPrefix
import Blanc.Lift.UniswapV4.PositionManager.SubscribeKit

/-!
# The request shells' lock: walked from the frame's first instruction

Goal `blanc-uniswap-line-v1`, row B2e. Over a prefix run (any exit) of a frame of the deployed
position manager entered with the selector of `modifyLiquiditiesWithoutUnlock` or
`modifyLiquidities`, one walk (`FinishAhead`) shows:

* **at every finishing node the lock word is zero, and it was clear at entry**: the only way to a
  `STOP` passes the shell's `isNotLocked` check (`0x154e` / `0x211e`: the masked lock word, read in
  the entry's world, is zero, else revert), and the `STOP` (`0x15a3`, or `0x21` after the clearing
  helper at `0x3746`) follows the `TSTORE` of zero (`0x15a2` / `0x3769`);
* for `modifyLiquidities`, **the lock word holds the caller where the frame calls out**: the frame's
  one message operation (`0x21ba`, `unlock`) follows the `TSTORE` of `CALLER` (`0x2146`) with only
  steps that keep the transient storage between (the encoder `166` writes no world).

The calldata decoders before the check write no world (`ShellMasks.worldMask`); the action loop,
the encoder and the reply decoders are crossed by their decided absence of a finishing leaf
(`ShellMasks.loopMask`, `quietMask`). The dispatcher is followed to the arm; the short-calldata
branch is refuted from the selector (its last byte is not zero).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ShellLock

open Jaune Blanc.Lift Blanc.Chain ShellMasks
open PoolManager (SelectorRoute findSelector)

/-- **Short call data carries no selector whose last byte is nonzero**: the selector is read from
the call data padded with zero bytes, so call data shorter than four bytes gives a selector whose
fourth byte is zero. -/
theorem four_le_length {cd S : Bytes} (hS : S.length = 4) (low : S[3]? ≠ some 0)
    (sel : calldataSelector cd = (Bytes.toU256 S).toNat) : 4 ≤ cd.length := by
  refine Nat.le_of_not_lt fun short => low ?_
  unfold calldataSelector at sel
  have words := U256.toNat_inj _ _ sel
  have hL : ((cd ++ List.replicate 4 0).take 4).length = 4 := by
    rw [List.length_take, List.length_append, List.length_replicate]
    omega
  have padded := congrArg U256.toBytes
    (show Bytes.toU256 (List.replicate 28 0 ++ (cd ++ List.replicate 4 0).take 4) =
        Bytes.toU256 (List.replicate 28 0 ++ S) by
      rw [toU256_replicate_zero, toU256_replicate_zero, words])
  rw [Bytes.toBytes_toU256 _ (by rw [List.length_append, List.length_replicate, hL]),
    Bytes.toBytes_toU256 _ (by rw [List.length_append, List.length_replicate, hS])] at padded
  rw [← List.append_cancel_left padded, List.getElem?_take_of_lt (by decide),
    List.getElem?_append_right (by omega), List.getElem?_replicate]
  simp only [show 3 - cd.length < 4 by omega, ite_true]

/-- The lock word's key, `keccak256("LockedBy")`. -/
def lockKey : U256 :=
  Bytes.toU256 [0x0a, 0xed, 0xd6, 0xbd, 0xe1, 0x0e, 0x3a, 0xa2, 0xad, 0xec, 0x09, 0x2b, 0x02, 0xa3,
    0xe3, 0xe8, 0x05, 0x79, 0x55, 0x16, 0xcd, 0xa4, 0x1f, 0x27, 0xaa, 0x14, 0x5b, 0x8f, 0x30, 0x0a,
    0xf8, 0x7a]

/-- The lock word of a world, for a recipient. -/
def lockOf (W : World) (a : Address) : U256 := (W.transientStorage.getD a .empty).get lockKey

/-- What the walks show at a finishing node: the lock word of the frame's recipient `a` is zero
there, and its address part (its low 160 bits) was zero in the entry's world `W0`. -/
def Clears (W0 : World) (a : Address) (x : Frame.Run.Node) : Prop :=
  lockOf x.start.state.world a = 0 ∧ (lockOf W0 a).toNat % 2 ^ 160 = 0

/-- The `isNotLocked` check: the lock word masked to its address part is zero. -/
theorem low_zero_of_and {w : U256}
    (h : w.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) = 0) :
    w.toNat % 2 ^ 160 = 0 := by
  rw [show Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1] =
    (0xffffffffffffffffffffffffffffffffffffffff : U256) from by decide +kernel] at h
  have low := congrArg U256.toNat h
  rwa [U256.toNat_and,
    show (0xffffffffffffffffffffffffffffffffffffffff : U256).toNat = 2 ^ 160 - 1 from by
      decide +kernel,
    Nat.and_two_pow_sub_one_eq_mod, U256.toNat_zero] at low

/-- What the walk of `modifyLiquidities` shows at a call: the lock word of the frame's recipient
holds the frame's caller (both from the frame's context `ctx`). -/
def HoldsCaller (ctx : CallContext) (x : Frame.Run.Node) (_ : Spawn) : Prop :=
  lockOf x.start.state.world ctx.recipient = ctx.caller.toU256

/-- The two shells. -/
inductive Shell
  | withoutUnlock
  | modify
deriving DecidableEq

/-- The shell's selector, as the dispatcher compares it. -/
def Shell.selector : Shell → U256
  | .withoutUnlock => Bytes.toU256 [0x4a, 0xfe, 0x39, 0x3c]
  | .modify => Bytes.toU256 [0xdd, 0x46, 0x50, 0x8f]

/-- What the shell's walk asks of a call. -/
def Shell.calls : Shell → CallContext → Frame.Run.Node → Spawn → Prop
  | .withoutUnlock => fun _ _ _ => True
  | .modify => HoldsCaller

private def wrapper : Shell → Nat
  | .withoutUnlock => 349
  | .modify => 367

private def body : Shell → SFunc
  | .withoutUnlock => t_0236_c349
  | .modify => t_01dc_c367

private theorem routeExists (e : Shell) : Nonempty (SelectorRoute e.selector t_0032_c0 (wrapper e)) := by
  have found : (findSelector e.selector 60 t_0032_c0).map Subtype.val = some (wrapper e) := by
    cases e <;> decide +kernel
  cases routeEq : findSelector e.selector 60 t_0032_c0 with
  | none => rw [routeEq] at found; cases found
  | some route =>
    have eq : route.val = (wrapper e) := by
      rw [routeEq, Option.map_some, Option.some.injEq] at found
      exact found
    exact ⟨eq ▸ route.property⟩

private theorem wrapperChecked (e : Shell) : cert.prog[(wrapper e)]? = some (body e) := by
  cases e <;> rfl

private theorem ne_first (e : Shell) : e.selector ≠ Bytes.toU256 [0x2a, 0x3e, 0x3a] := by
  cases e <;> decide

set_option hygiene false in
/-- One step of a walk that tracks only the context (`hc`) and the transient storage (`ht`): a
`JUMPDEST`, or an operation other than a message operation or a `TSTORE`. -/
macro "finish_step" : tactic => `(tactic| first
  | (refine FinishAhead.dest hs ?_
     intro nx hs hc' ht'
     replace hc := hc'.trans hc
     replace ht := ht'.trans ht
     clear hc' ht')
  | (refine FinishAhead.next ?_ hs ?_
     · intro _ h; cases h
     intro nx hs hc' ht'
     replace hc := hc'.trans hc
     replace ht := (ht' (by intro h; cases h)).trans ht
     clear hc' ht'))

section

variable {W0 : World} {a : Address}

/-- A list of length two. -/
private theorem pair_of_length {S : List U256} {n : Nat} (h : S.length = n) (two : n = 2) :
    ∃ x y, S = [x, y] := by
  subst two
  match S, h with
  | [x, y], _ => exact ⟨x, y, rfl⟩

/-- Cross a helper with no finishing leaf that writes no world: the walk goes on at its return
node, in the caller's context and world, with the helper's results on the stack. -/
private theorem crossKept {Q : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    {calls : Bool} {mask : List Bool} {nd : Frame.Run.Node} {f g : SFunc}
    {endN : Option Frame.Run.Node} {idx : Nat} {e : Entry} {d : U256} {rest : List U256} {W : World}
    (hent : entriesNoFinish calls cert.prog mask = true) (hcalls : calls = true → ∀ x s, C x s)
    (hmk : mask.getD idx false = true) (hwm : worldMask.getD idx false = true)
    (found : cert.prog[idx]? = some g) (entry : cert.entries[idx]? = some e)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hst : nd.start.state.stack = d :: rest)
    (hw : nd.start.state.world = W)
    (k : ∀ mid, SFunc.RunPrefix cert mid f endN → mid.start.context = nd.start.context →
      (∃ S1 : List U256, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.state.world = W → FinishAhead Q C mid endN) :
    FinishAhead Q C nd endN :=
  FinishAhead.call hent hcalls hmk found entry run hst fun _ mid sub wnx _ hc stack cont =>
    k mid cont hc stack ((sub.world_eq_of_entry world_checked hwm found).trans (wnx.trans hw))

/-- A revert subtree of the shells. -/
private theorem closeQuiet {C : Frame.Run.Node → Spawn → Prop} {nd : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunPrefix cert nd f none) (quiet : f.noFinish false quietMask = true) :
    FinishAhead (Clears W0 a) C nd none :=
  hs.finishAhead_of_tree quiet_checked (fun h => by cases h) quiet (fun _ h => by cases h)

/-- The end of `modifyLiquidities` (`0x21c5`): the clearing helper (`0x3746`: `TSTORE` of zero at
`0x3769`), then `STOP`. -/
private theorem closeTail {C : Frame.Run.Node → Spawn → Prop} {nd : Frame.Run.Node} {ctx : CallContext}
    (entryClear : (lockOf W0 ctx.recipient).toNat % 2 ^ 160 = 0)
    (hs : SFunc.RunPrefix cert nd t_21c5_c25 none) (hc : nd.start.context = ctx) :
    FinishAhead (Clears W0 ctx.recipient) C nd none := by
  dsimp only [t_21c5_c25] at hs
  have hst : nd.start.state.stack = nd.start.state.stack := rfl
  have hm := Memory.ByteEq.refl nd.start.state.memory
  have hw : nd.start.state.world = nd.start.state.world := rfl
  repeat step_spine_input
  refine FinishAhead.enterCall rfl hs hc hst hm hw ?_
  intro nx ek hs hc hst hm _ cont
  dsimp only [t_3746_c135] at hs
  have hw : nx.start.state.world = nx.start.state.world := rfl
  refine cpsPre_dest (R := FinishAhead (Clears W0 ctx.recipient) C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine cpsPre_push (R := FinishAhead (Clears W0 ctx.recipient) C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine cpsPre_push (R := FinishAhead (Clears W0 ctx.recipient) C) hs hc hst hm hw ?_
  intro nx hs hc hst hm _
  refine cpsPre_tstore (R := FinishAhead (Clears W0 ctx.recipient) C) hs hc hst hm ?_
  intro nx hs hc hst hm stored
  have hw : nx.start.state.world = nx.start.state.world := rfl
  refine cpsPre_ret (R := FinishAhead (Clears W0 ctx.recipient) C) hs hc hst hm hw ?_
  intro mid hend hc _ _ hw
  subst hend
  have tail := cont mid rfl
  dsimp only [t_0020_c25] at tail
  show FinishAhead _ _ mid none
  refine FinishAhead.dest tail ?_
  intro nx hs hc' ht
  refine FinishAhead.last hs fun _ => ⟨?_, entryClear⟩
  unfold lockOf
  rw [ht, hw]
  exact stored

/-- The `modifyLiquiditiesWithoutUnlock` arm, from its wrapper. -/
theorem withoutUnlockArm {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {st : List U256}
    (hs : SFunc.RunPrefix cert nd t_0236_c349 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W0) :
    FinishAhead (Clears W0 ctx.recipient) (Shell.calls .withoutUnlock ctx) nd none := by
  dsimp only [t_0236_c349] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[90]? = some t_14d7_c90 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_14d7_c90] at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
  intro nx _ hs hc hst hm hw
  dsimp only [t_14e4_c90] at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
  intro nx _ hs hc hst hm hw
  dsimp only [t_14f6_c90] at hs
  repeat step_spine_input
  simp only [Fin.isValue, Fin.val_zero, List.set_cons_zero] at hst
  refine crossKept loop_checked (fun _ _ _ => trivial) (by decide +kernel) (by decide +kernel) rfl rfl
    hs hst hw ?_
  intro nx hs hc' stack hw
  obtain ⟨S1, len, hst⟩ := stack
  obtain ⟨x, y, rfl⟩ := pair_of_length len rfl
  simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.cons_append,
    List.nil_append] at hst
  have hm := Memory.ByteEq.refl nx.start.state.memory
  have hc := hc'.trans hc
  clear hc' len
  dsimp only [t_1503_c90] at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
  intro nx _ hs hc hst hm hw
  dsimp only [t_1516_c90] at hs
  repeat step_spine_input
  simp only [Fin.isValue, Fin.val_zero, List.set_cons_zero] at hst
  refine crossKept loop_checked (fun _ _ _ => trivial) (by decide +kernel) (by decide +kernel) rfl rfl
    hs hst hw ?_
  intro nx hs hc' stack hw
  obtain ⟨S1, len, hst⟩ := stack
  obtain ⟨p, q, rfl⟩ := pair_of_length len rfl
  simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.cons_append,
    List.nil_append] at hst
  have hm := Memory.ByteEq.refl nx.start.state.memory
  have hc := hc'.trans hc
  clear hc' len
  dsimp only [t_1523_c90] at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
  intro nx clear hs hc hst hm hw
  have entryClear := low_zero_of_and clear
  clear clear
  dsimp only [t_1554_c90] at hs
  repeat step_spine_input
  refine cpsPre_tstore hs hc hst hm ?_
  intro nx hs hc hst hm _
  have hw : nx.start.state.world = nx.start.state.world := rfl
  repeat step_spine_input
  refine FinishAhead.callAny loop_checked (fun _ _ _ => trivial) (by decide +kernel) rfl hs ?_
  intro nx hs hc'
  have hc := hc'.trans hc
  have hm := Memory.ByteEq.refl nx.start.state.memory
  have hw : nx.start.state.world = nx.start.state.world := rfl
  have hst : nx.start.state.stack = nx.start.state.stack := rfl
  clear hc'
  dsimp only [t_157f_c90] at hs
  repeat step_spine_input
  refine cpsPre_tstore hs hc hst hm ?_
  intro nx hs hc _ _ stored
  exact FinishAhead.last hs fun _ => ⟨stored, entryClear⟩

/-- The `modifyLiquidities` arm, from its wrapper. -/
theorem modifyArm {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {st : List U256}
    (hs : SFunc.RunPrefix cert nd t_01dc_c367 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W0) :
    FinishAhead (Clears W0 ctx.recipient) (Shell.calls .modify ctx) nd none := by
  dsimp only [t_01dc_c367] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[108]? = some t_20c5_c108 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_20c5_c108] at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
  intro nx _ hs hc hst hm hw
  dsimp only [t_20d2_c108] at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
  intro nx _ hs hc hst hm hw
  dsimp only [t_20e4_c108] at hs
  repeat step_spine_input
  simp only [Fin.isValue, Fin.val_zero, List.set_cons_zero] at hst
  refine crossKept quiet_checked (fun h => by cases h) (by decide +kernel) (by decide +kernel) rfl rfl
    hs hst hw ?_
  intro nx hs hc' stack hw
  obtain ⟨S1, len, hst⟩ := stack
  obtain ⟨x, y, rfl⟩ := pair_of_length len rfl
  simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.cons_append,
    List.nil_append] at hst
  have hm := Memory.ByteEq.refl nx.start.state.memory
  have hc := hc'.trans hc
  clear hc' len
  dsimp only [t_20f1_c108] at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ (fun nx _ hs _ _ _ _ => closeQuiet hs (by decide))
  intro nx clear hs hc hst hm hw
  have entryClear := low_zero_of_and clear
  clear clear
  dsimp only [t_2124_c108] at hs
  repeat step_spine_input
  refine cpsPre_tstore hs hc hst hm ?_
  intro nx hs hc _ _ stored
  generalize ht : nx.start.state.world.transientStorage = T at stored
  clear hw hst hm
  repeat finish_step
  refine FinishAhead.branch hs ?_ (fun nx hs _ _ => closeQuiet hs (by decide))
  intro nx hs hc' ht'
  replace hc := hc'.trans hc
  replace ht := ht'.trans ht
  clear hc' ht'
  dsimp only [t_214e_c108] at hs
  repeat finish_step
  refine FinishAhead.callKept quiet_checked (fun h => by cases h) (by decide +kernel) world_checked
    (by decide +kernel) rfl hs ?_
  intro nx hs hc' hw'
  replace hc := hc'.trans hc
  replace ht := (congrArg World.transientStorage hw').trans ht
  clear hc' hw'
  dsimp only [t_218b_c108] at hs
  repeat finish_step
  refine FinishAhead.message hs ?_ ?_
  · intro _ _
    change lockOf nx.start.state.world ctx.recipient = ctx.caller.toU256
    unfold lockOf
    rw [ht]
    exact stored
  intro nx next _ hs
  have hc := (parentNext_context next).1.trans hc
  have ht : nx.start.state.world.transientStorage = nx.start.state.world.transientStorage := rfl
  clear stored next
  repeat finish_step
  refine FinishAhead.branch hs ?_ (fun nx hs _ _ => closeQuiet hs (by decide +kernel))
  intro nx hs hc' ht'
  replace hc := hc'.trans hc
  replace ht := ht'.trans ht
  clear hc' ht'
  dsimp only [t_21c1_c108] at hs
  repeat finish_step
  refine FinishAhead.branch hs (fun nx hs hc' _ => closeTail entryClear hs (hc'.trans hc)) ?_
  intro nx hs hc' ht'
  replace hc := hc'.trans hc
  replace ht := ht'.trans ht
  clear hc' ht'
  dsimp only [t_21cd_c108] at hs
  repeat finish_step
  refine FinishAhead.callAny quiet_checked (fun h => by cases h) (by decide +kernel) rfl hs ?_
  intro nx hs hc'
  replace hc := hc'.trans hc
  clear hc' ht
  have ht : nx.start.state.world.transientStorage = nx.start.state.world.transientStorage := rfl
  dsimp only [t_21dc_c108] at hs
  repeat finish_step
  refine FinishAhead.branch hs ?_ (fun nx hs _ _ => closeQuiet hs (by decide))
  intro nx hs hc' ht'
  replace hc := hc'.trans hc
  replace ht := ht'.trans ht
  clear hc' ht'
  dsimp only [t_21ea_c108] at hs
  repeat finish_step
  refine FinishAhead.branch hs ?_ (fun nx hs _ _ => closeQuiet hs (by decide))
  intro nx hs hc' ht'
  replace hc := hc'.trans hc
  replace ht := ht'.trans ht
  clear hc' ht'
  dsimp only [t_21fc_c108] at hs
  repeat finish_step
  refine FinishAhead.branch hs ?_ (fun nx hs _ _ => closeQuiet hs (by decide))
  intro nx hs hc' ht'
  replace hc := hc'.trans hc
  replace ht := ht'.trans ht
  clear hc' ht'
  dsimp only [t_2209_c108] at hs
  repeat finish_step
  refine FinishAhead.callAny quiet_checked (fun h => by cases h) (by decide +kernel) rfl hs ?_
  intro nx hs hc'
  replace hc := hc'.trans hc
  clear hc' ht
  have ht : nx.start.state.world.transientStorage = nx.start.state.world.transientStorage := rfl
  dsimp only [t_2216_c108] at hs
  repeat finish_step
  refine FinishAhead.jump rfl hs fun nx hs hc' _ => closeTail entryClear hs (hc'.trans hc)

/-- **Either shell, from the frame's first instruction**: at every finishing node the lock word is
zero and its address part was zero at entry; for `modifyLiquidities`, every call is made while
the lock word holds the caller. The call data is at least four bytes long (`four_le_length`), so
the dispatcher does not take the short-input path (whose empty-input branch stops). -/
theorem shellWalk (e : Shell) {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory}
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = e.selector)
    (long : 4 ≤ ctx.calldata.length) (sized : ctx.calldata.length < 2 ^ 128)
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W0) :
    FinishAhead (Clears W0 ctx.recipient) (e.calls ctx) nd none := by
  obtain ⟨route⟩ := routeExists e
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx short _ _ _ _ _
    refine (U256.eqCheck_eq_zero_iff.mp short (U256.ltCheck_eq_zero_of_toNat_le ?_)).elim
    rw [U256.toNat_toU256_of_lt (by omega)]
    exact long
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0022_c0] at hs
    repeat step_spine_input
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    refine cpsPre_branch hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc stack hm hw
      exact route.enterPrefix (wrapperChecked e) hs hc stack hm hw fun _ hs hc hst hm hw => by
        cases e with
        | withoutUnlock => exact withoutUnlockArm hs hc hst hm hw
        | modify => exact modifyArm hs hc hst hm hw
    · intro _ nonzero _ _ _ _ _
      exact (ne_first e (U256.eqCheck_ne_zero_iff.mp nonzero).symm).elim

end

end Blanc.Lift.UniswapV4.PositionManager.ShellLock
