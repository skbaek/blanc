import Blanc.Composition.Uniswap.V4.Proof.ConductWalkRequests
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerArgsAt
import Blanc.Composition.Uniswap.V4.Headline.IntegrityAdditions

/-! # A finished request's manager calls passed their actions' slippage checks

Goal `blanc-uniswap-line-v1`, the request-level slippage clause the addition and removal headlines
read. In a frame of the position manager entered with a request whose actions are `acts`, every
`modifyLiquidity` call the frame makes is, if the frame finished, the call of an action of `acts`
with code at most `0x05` (`CallOf`), whose slippage check the manager's reply words pass
(`SlipOk`).

The action loop's specs (`HandlerEntry.ActionSpecsAt`) are met at the obligation `SlipC` by each
handler's own action (`slipSpecs`): the loop hands the `j`-th round the code and the parameters of
`acts[j]` (`RequestSlices.withoutUnlock_slices`, `callback_slices`), and the handlers' arguments
are the words of those parameters (`word_at_off`). The decrease, the increase and the mint walk
their tails at the frame's end (`HandlerArgsAt.decreaseSpecArgsE`, `increaseSpecArgsE`,
`mintSpecArgsOfE`).
-/

namespace Blanc.V4.Proof.SlippageRequest

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (ActionSpecsAt actionCode paramOff IncDecArgs
  BurnArgs MintArgs MintDeltasArgs)
open Blanc.Lift.UniswapV4.PositionManager.CallbackActions (callbackData callbackCount callbackParams)
open Blanc.Lift.UniswapV4.PositionManager.ShellLoop (wuActions wuCount wuParams)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SendsSafe StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (hashed)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintAt MintSlotAt)
open Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall (ReplyOf)
open Blanc.Lift.UniswapV4.PositionManager.HandlerSlippage (principal PrincipalFits MinOut MaxIn)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)

/-! ### The clause -/

/-- Word `i` of an action's ABI-encoded parameters. -/
def _root_.Blanc.V4.PosmAction.word (act : PosmAction) (i : Nat) : U256 :=
  Bytes.toU256 (act.params.sliceD (32 * i) 32 0)

/-- **The manager call's data has this action's shape**: `modifyLiquidity`; for a decrease
(`0x01`) salt the action's token (word `0` of its parameters) and liquidity word the negated
liquidity it asks for (word `1`); for an increase (`0x00`) the same, not negated; for a mint
(`0x02`) the tick words `5` and `6` the decoder's `SIGNEXTEND 2` of the parameters' words `5` and
`6`, and liquidity word the parameters' word `7`. A mint's salt is the new token, not a parameter
(`MintTie`). -/
def CallOf (act : PosmAction) (cd : Bytes) : Prop :=
  calldataSelector cd = selModifyLiquidity ∧
    (act.code = 0x01 → calldataWord cd 8 = (act.word 0).toNat ∧
      calldataWord cd 7 = (Bytes.toU256 [] - act.word 1).toNat) ∧
    (act.code = 0x00 → calldataWord cd 8 = (act.word 0).toNat ∧ calldataWord cd 7 = (act.word 1).toNat) ∧
    (act.code = 0x02 → calldataWord cd 5 = ((Bytes.toU256 [2]).signextend (act.word 5)).toNat ∧
      calldataWord cd 6 = ((Bytes.toU256 [2]).signextend (act.word 6)).toNat ∧
      calldataWord cd 7 = (act.word 7).toNat)

/-- **The action's slippage check, on the manager's reply words `v1`, `v2`.** Decrease (`0x01`):
the principal delta `v2 - v1` fits `int128` and meets the minima (words `2` and `3`). Increase
(`0x00`): it fits and stays within the maxima (words `2` and `3`). Mint (`0x02`): the first reply
word stays within the maxima (words `8` and `9`). Burn (`0x03`) and the `FROM_DELTAS` forms
(`0x04`, `0x05`): nothing; they are outside the approved statements. -/
def SlipOk (act : PosmAction) (v1 v2 : U256) : Prop :=
  (act.code = 0x01 → PrincipalFits v1 v2 ∧ MinOut (principal v1 v2) (act.word 2) (act.word 3)) ∧
    (act.code = 0x00 → PrincipalFits v1 v2 ∧ MaxIn (principal v1 v2) (act.word 2) (act.word 3)) ∧
    (act.code = 0x02 → MaxIn v2 (act.word 8) (act.word 9))

/-- **A mint's salt is the token it checked, numbered by `nextTokenId`**: for a mint (`0x02`), the
call's word `8` is a token `T` that had no owner at a node `g` of the frame (`MintAt`), the frame
hashed `(T, 2)`, only static calls lie between `g` and the call's node `x`, and `T` was the word of
slot `8` (`nextTokenId`) at the mint's first store, which set it to `T + 1`, with only static calls
from that store to `g` (`MintSlotAt`). -/
def MintTie (F x : Frame.Run.Node) (cd : Bytes) (act : PosmAction) : Prop :=
  act.code = 0x02 → ∃ g T, MintAt F g T ∧ T.toBytes ++ (2 : U256).toBytes ∈ hashed F ∧
    Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ StaticPrefix g x ∧ calldataWord cd 8 = T.toNat ∧
    MintSlotAt F g T

/-- **The parameters are long enough for the words the handler reads**: four words for an increase
or a decrease, ten for a mint. -/
def ParamsLong (act : PosmAction) : Prop :=
  (act.code = 0x00 ∨ act.code = 0x01 → 128 ≤ act.params.length) ∧
    (act.code = 0x02 → 320 ≤ act.params.length)

/-- **The obligation at a spawn**: if it carries `modifyLiquidity` and the frame finished, then for
the manager's reply words some action of `acts` with code at most `0x05` has the call's shape and
passed its check. -/
def SlipC (F : Frame.Run.Node) (acts : List PosmAction) (x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 →
      ∃ act ∈ acts, act.code.toNat ≤ 0x05 ∧ CallOf act s.child.message.context.calldata ∧
        SlipOk act v1 v2 ∧ MintTie F x s.child.message.context.calldata act

/-- **What the loop must know of a round**: its code is that of an action of `acts` whose
parameters lie at the slice's offset `p` and are long enough. -/
def SlipActOk (acts : List PosmAction) (cd : Bytes) (c p : U256) : Prop :=
  ∃ act ∈ acts, c = Nat.toU256 act.code.toNat ∧ act.params <+: cd.drop p.toNat ∧ ParamsLong act

/-! ### The words -/

/-- An action's code from the loop's word. -/
theorem code_toNat {act : PosmAction} {k : Nat} (hk : k < 256)
    (e : Nat.toU256 k = Nat.toU256 act.code.toNat) : act.code.toNat = k := by
  have lt : act.code.toNat < 2 ^ 256 := by have := act.code.toNat_lt; omega
  have h := congrArg U256.toNat e
  rw [U256.toNat_toU256_of_lt (by omega), U256.toNat_toU256_of_lt lt] at h
  exact h.symm

theorem code_eq {act : PosmAction} {k : Nat} (h : act.code.toNat = k) {b : UInt8} (hb : b.toNat = k) :
    act.code = b :=
  UInt8.toNat_inj.mp (h.trans hb.symm)

theorem code_ne {act : PosmAction} {k : Nat} (h : act.code.toNat = k) {b : UInt8} (hb : b.toNat ≠ k) :
    act.code ≠ b := by
  intro e
  rw [e] at h
  exact hb h

/-- **A word of the call data where the parameters lie is the parameters' word.** -/
theorem word_of_prefix {act : PosmAction} {cd : Bytes} {p : U256} {q i : Nat}
    (pre : act.params <+: cd.drop p.toNat) (long : 32 * i + 32 ≤ act.params.length)
    (hq : q = p.toNat + 32 * i) :
    Bytes.toU256 (cd.sliceD q 32 0) = act.word i := by
  obtain ⟨rest, eq⟩ := pre
  have e1 : cd.drop q = act.params.drop (32 * i) ++ rest := by
    rw [hq, ← List.drop_drop, ← eq, List.drop_append_of_le_length (by omega)]
  have e2 : act.params.drop (32 * i) = act.params.drop (32 * i) ++ [] := (List.append_nil _).symm
  unfold PosmAction.word
  rw [sliceD_of_drop e1 (by rw [List.length_drop]; omega),
    sliceD_of_drop e2 (by rw [List.length_drop]; omega)]

/-- **The handler's argument at offset `k` from the slice is the parameters' word**, the call data
below `2^32` bytes. -/
theorem word_at_off {act : PosmAction} {cd : Bytes} {p k : U256} {i : Nat}
    (pre : act.params <+: cd.drop p.toNat) (short : cd.length < 2 ^ 32)
    (long : 32 * i + 32 ≤ act.params.length) (hk : k.toNat = 32 * i) :
    Bytes.toU256 (cd.sliceD (p + k).toNat 32 0) = act.word i := by
  have le := pre.length_le
  rw [List.length_drop] at le
  refine word_of_prefix pre long ?_
  rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega), hk]

/-! ### The handlers at the obligation -/

/-- Data whose first byte is not `0x5a` does not carry `modifyLiquidity`. -/
theorem slipC_of_head {F x : Frame.Run.Node} {acts : List PosmAction} {s : Spawn}
    (h : s.child.message.context.calldata.headD 0 ≠ 0x5a) : SlipC F acts x s := by
  intro sel
  have modify : selModifyLiquidity = (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda]).toNat := by decide +kernel
  rw [modify] at sel
  exact (calldataSelector_ne_of_head rfl h sel).elim

/-- The walks' static reads meet the obligation. -/
theorem slipC_sendsSafe {F : Frame.Run.Node} {acts : List PosmAction} : SendsSafe (SlipC F acts) :=
  fun _ _ _ h5a _ _ => slipC_of_head h5a

/-- **A burn's or a `FROM_DELTAS` form's call meets the obligation**, its own action the witness. -/
theorem slipC_of_other {F x : Frame.Run.Node} {acts : List PosmAction} {s : Spawn} {act : PosmAction}
    (mem : act ∈ acts) {k : Nat} (code : act.code.toNat = k) (hk : k = 3 ∨ k = 4 ∨ k = 5) :
    SlipC F acts x s := by
  intro sel _ _ _ _
  have n0 : act.code ≠ 0x00 := code_ne code (by rcases hk with e | e | e <;> rw [e] <;> decide)
  have n1 : act.code ≠ 0x01 := code_ne code (by rcases hk with e | e | e <;> rw [e] <;> decide)
  have n2 : act.code ≠ 0x02 := code_ne code (by rcases hk with e | e | e <;> rw [e] <;> decide)
  exact ⟨act, mem, by omega, ⟨sel, fun h => (n1 h).elim, fun h => (n0 h).elim, fun h => (n2 h).elim⟩,
    ⟨fun h => (n1 h).elim, fun h => (n0 h).elim, fun h => (n2 h).elim⟩, fun h => (n2 h).elim⟩

/-- **Every action's walk at the obligation**, for the rounds `SlipActOk` admits. -/
theorem slipSpecs {F : Frame.Run.Node} (frame : PosmFrame F) {acts : List PosmAction}
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ActionSpecsAt F (fun _ => True) (SlipC F acts) (SlipActOk acts F.start.context.calldata) :=
  have rules := frame.noStateGas
  have d8 : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      SlipC F acts x s := fun _ _ _ h => slipC_of_head (by rw [h]; decide)
  have b1 : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      SlipC F acts x s := fun _ _ _ h => slipC_of_head (by rw [h]; decide)
  { increase := fun p ⟨act, mem, code, pre, long⟩ =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt.increaseSpecArgsE rules d8).mono fun args h => by
        obtain ⟨off, len, lt, rfl⟩ := h
        have c0 : act.code.toNat = 0 := code_toNat (by decide) code
        have L := long.1 (Or.inl (code_eq c0 rfl))
        have n1 : act.code ≠ 0x01 := code_ne c0 (by decide)
        have n2 : act.code ≠ 0x02 := code_ne c0 (by decide)
        have e0 := word_of_prefix (q := p.toNat) (i := 0) pre (by omega) (by omega)
        have e1 := word_at_off (i := 1) (k := Bytes.toU256 [32]) pre short (by omega) (by decide)
        have e2 := word_at_off (i := 2) (k := Bytes.toU256 [64]) pre short (by omega) (by decide)
        have e3 := word_at_off (i := 3) (k := Bytes.toU256 [96]) pre short (by omega) (by decide)
        refine ⟨?_, lt⟩
        intro g x s _ _ _ _ sel w7 w8 _ done _ fin v1 v2 rep
        obtain ⟨fits, maxs⟩ := done fin v1 v2 rep
        refine ⟨act, mem, by omega, ⟨sel, fun h => (n1 h).elim, fun _ => ⟨?_, ?_⟩, fun h => (n2 h).elim⟩,
          ⟨fun h => (n1 h).elim, fun _ => ⟨fits, ?_⟩, fun h => (n2 h).elim⟩, fun h => (n2 h).elim⟩
        · rw [← e0]; exact w8
        · rw [← e1]; exact w7
        · rw [← e2, ← e3]; exact maxs
    decrease := fun p ⟨act, mem, code, pre, long⟩ =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt.decreaseSpecArgsE rules d8).mono fun args h => by
        obtain ⟨off, len, lt, rfl⟩ := h
        have c1 : act.code.toNat = 1 := code_toNat (by decide) code
        have L := long.1 (Or.inr (code_eq c1 rfl))
        have n0 : act.code ≠ 0x00 := code_ne c1 (by decide)
        have n2 : act.code ≠ 0x02 := code_ne c1 (by decide)
        have e0 := word_of_prefix (q := p.toNat) (i := 0) pre (by omega) (by omega)
        have e1 := word_at_off (i := 1) (k := Bytes.toU256 [32]) pre short (by omega) (by decide)
        have e2 := word_at_off (i := 2) (k := Bytes.toU256 [64]) pre short (by omega) (by decide)
        have e3 := word_at_off (i := 3) (k := Bytes.toU256 [96]) pre short (by omega) (by decide)
        refine ⟨?_, lt⟩
        intro g x s _ _ _ _ sel w7 w8 _ done _ fin v1 v2 rep
        obtain ⟨fits, mins⟩ := done fin v1 v2 rep
        refine ⟨act, mem, by omega, ⟨sel, fun _ => ⟨?_, ?_⟩, fun h => (n0 h).elim, fun h => (n2 h).elim⟩,
          ⟨fun _ => ⟨fits, ?_⟩, fun h => (n0 h).elim, fun h => (n2 h).elim⟩, fun h => (n2 h).elim⟩
        · rw [← e0]; exact w8
        · rw [← e1]; exact w7
        · rw [← e2, ← e3]; exact mins
    mint := fun p ⟨act, mem, code, pre, long⟩ =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt.mintSpecArgsOfE rules).mono fun args h => by
        obtain ⟨m, off, len, lt, rfl⟩ := h
        have c2 : act.code.toNat = 2 := code_toNat (by decide) code
        have L := long.2 (code_eq c2 rfl)
        have n0 : act.code ≠ 0x00 := code_ne c2 (by decide)
        have n1 : act.code ≠ 0x01 := code_ne c2 (by decide)
        have e5 := word_at_off (i := 5) (k := Bytes.toU256 [160]) pre short (by omega) (by decide)
        have e6 := word_at_off (i := 6) (k := Bytes.toU256 [192]) pre short (by omega) (by decide)
        have e7 := word_at_off (i := 7) (k := Bytes.toU256 [224]) pre short (by omega) (by decide)
        have e8 := word_at_off (i := 8) (k := Bytes.toU256 [1, 0]) pre short (by omega) (by decide)
        have e9 := word_at_off (i := 9) (k := Bytes.toU256 [1, 32]) pre short (by omega) (by decide)
        refine ⟨fun _ _ => trivial, ?_, lt⟩
        intro g T x s mintAt seen loc pre' _ sel w5 w6 w7 w8 _ done slot _ fin v1 v2 rep
        refine ⟨act, mem, by omega, ⟨sel, fun h => (n1 h).elim, fun h => (n0 h).elim, fun _ => ⟨?_, ?_, ?_⟩⟩,
          ⟨fun h => (n1 h).elim, fun h => (n0 h).elim, fun _ => ?_⟩,
          fun _ => ⟨g, T, mintAt, seen, loc, pre', w8, slot⟩⟩
        · rw [← e5]; exact w5
        · rw [← e6]; exact w6
        · rw [← e7]; exact w7
        · rw [← e8, ← e9]; exact done fin v1 v2 rep
    burn := fun p ⟨act, mem, code, _, _⟩ =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.burnSpecAt rules slipC_sendsSafe b1).mono
        fun _ h => ⟨fun _ _ _ _ _ _ _ _ _ => slipC_of_other mem (code_toNat (by decide) code) (Or.inl rfl),
          fun _ _ => trivial, fun _ _ => trivial,
          Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.burnArgs_last h⟩
    increaseDeltas := fun p ⟨act, mem, code, _, _⟩ =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.deltasSpecAt rules slipC_sendsSafe d8).mono
        fun _ h => ⟨fun _ _ _ _ _ _ _ _ _ =>
            slipC_of_other mem (code_toNat (by decide) code) (Or.inr (Or.inl rfl)),
          Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.burnArgs_last h⟩
    mintDeltas := fun p ⟨act, mem, code, _, _⟩ =>
      (Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas.mintDeltasSpec rules (fun _ _ => trivial)
        slipC_sendsSafe (fun _ _ _ _ _ _ _ _ _ _ _ =>
          slipC_of_other mem (code_toNat (by decide) code) (Or.inr (Or.inr rfl)))).mono
        fun _ ⟨_, _, _, b, e⟩ => by subst e; exact b
    settle := fun _ _ _ => (body0b rules slipC_sendsSafe).mono fun _ _ => trivial
    settlePair := fun _ _ _ => (body0d rules slipC_sendsSafe).mono fun _ _ => trivial
    take := fun _ _ _ => (body0e rules slipC_sendsSafe).mono fun _ _ => trivial
    takePair := fun _ _ _ => (body11 rules slipC_sendsSafe).mono fun _ _ => trivial
    closeCurrency := fun _ _ _ => (body12 rules slipC_sendsSafe).mono fun _ _ => trivial
    clearOrTake := fun _ _ _ => (body13 rules slipC_sendsSafe).mono fun _ _ => trivial
    sweep := fun _ _ _ => (body14 rules slipC_sendsSafe).mono fun _ _ => trivial
    wrap := fun _ _ _ => (body15 rules slipC_sendsSafe).mono fun _ _ => trivial
    unwrap := fun _ _ _ => (body16 rules slipC_sendsSafe).mono fun _ _ => trivial }

/-! ### The frames -/

/-- **`modifyLiquiditiesWithoutUnlock` on the request `acts`**: every spawn of the frame meets the
obligation. `short` bounds the frame's own call data. -/
theorem withoutUnlock_slip {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {acts : List PosmAction} (e : F.start.context.calldata = actionsRequest .withoutUnlock acts)
    (short : F.start.context.calldata.length < 2 ^ 32) (long : ∀ act ∈ acts, ParamsLong act) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → SlipC F acts x s := by
  have sel : entrySelector F = 0x4afe393c := by
    unfold entrySelector
    rw [e, actionsRequest,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x4afe393c : Nat).toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .withoutUnlock by
      decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      SlipActOk acts F.start.context.calldata (actionCode F.start.context.calldata
        (wuActions F.start.context.calldata) j) (paramOff F.start.context.calldata
          (wuParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, pre⟩ := withoutUnlock_slices acts (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem_mem hj, code, pre, long _ (List.getElem_mem hj)⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  intro x hx
  exact (Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrameAt (slipSpecs frame short) ok
    word four sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl x hx).2

/-- **`unlockCallback` on the request `acts`**: every spawn of the frame meets the obligation.
`short` bounds the frame's own call data, the callback's encoding `callbackRequest acts`, not the
bytes of the `modifyLiquidities` call that led to it. -/
theorem callback_slip {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {acts : List PosmAction} (e : F.start.context.calldata = callbackRequest acts)
    (short : F.start.context.calldata.length < 2 ^ 32) (long : ∀ act ∈ acts, ParamsLong act) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → SlipC F acts x s := by
  have sel : entrySelector F = 0x91dd7346 := by
    unfold entrySelector
    rw [e, callbackRequest, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x91dd7346 : Nat).toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by
    decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      SlipActOk acts F.start.context.calldata (actionCode F.start.context.calldata
        (callbackData F.start.context.calldata + Bytes.toU256 [96]) j) (paramOff F.start.context.calldata
          (callbackParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, pre⟩ := callback_slices acts (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem_mem hj, code, pre, long _ (List.getElem_mem hj)⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  intro x hx
  exact (Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrameOkAt (slipSpecs frame short) ok
    word four sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl x hx).2

/-- **A finished request's manager calls passed their actions' slippage checks.** In a frame of
the position manager entered with the request whose actions are `acts` (`modifyLiquidities`,
`modifyLiquiditiesWithoutUnlock` or `unlockCallback`), whose actions with code at most `0x05` have
parameters long enough for the words their handlers read (`ParamsLong`), if the frame finished
(`STOP`/`RETURN`), every successful `modifyLiquidity` call the frame made is the call of an action
of `acts` with code at most `0x05` (by its code's shape, `CallOf`, and for a mint its salt the
token it checked, `MintTie`) whose slippage check its reply words pass (`SlipOk`). `short` bounds
the frame's own call data: for `modifyLiquiditiesWithoutUnlock` the request's bytes, for
`unlockCallback` the callback's encoding of the unlock data (`callbackRequest acts`), not the bytes
of the `modifyLiquidities` call that led to it. Entered with `modifyLiquidities` the frame makes no
such call (`modify_spawn_head`). -/
theorem request_slippage {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {acts : List PosmAction}
    (data : F.start.context.calldata = actionsRequest entry acts ∨
      F.start.context.calldata = callbackRequest acts)
    (short : F.start.context.calldata.length < 2 ^ 32) (long : ∀ act ∈ acts, ParamsLong act)
    (fin : Frame.rawFinished F.exit = true) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      ∀ v1 v2, ReplyOf s v1 v2 →
        ∃ act ∈ acts, act.code.toNat ≤ 0x05 ∧ CallOf act s.child.message.context.calldata ∧
          SlipOk act v1 v2 ∧ MintTie F x s.child.message.context.calldata act := by
  intro x hx s spawn sel
  have slip : SlipC F acts x s := by
    rcases data with e | e
    · cases entry with
      | unlocking deadline =>
        have selE : entrySelector F = selModifyLiquidities := by
          unfold entrySelector
          rw [e, actionsRequest, List.append_assoc, List.append_assoc,
            calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
          decide +kernel
        exact slipC_of_head (by rw [modify_spawn_head selE frame sized x hx s spawn]; decide)
      | withoutUnlock => exact withoutUnlock_slip frame sized e short long x hx s spawn
    · exact callback_slip frame sized e short long x hx s spawn
  exact slip sel fin

/-! ### The witness, in a request paid for by settling actions -/

/-- **In a request `pay.before ++ a :: pay.after` whose payment only settles, an action with code
at most `0x05` is `a`.** -/
theorem witness_of_settles {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    {P : PosmAction → Prop} (h : ∃ act ∈ pay.before ++ a :: pay.after, act.code.toNat ≤ 0x05 ∧ P act) :
    P a := by
  obtain ⟨act, mem, low, p⟩ := h
  have notSettles : ¬ act.Settles := by
    intro st
    have := st.1
    rw [UInt8.le_iff_toNat_le_toNat] at this
    have e : (0x0b : UInt8).toNat = 11 := rfl
    omega
  rcases List.mem_append.mp mem with m | m
  · exact (notSettles (settles.1 act m)).elim
  · rcases List.mem_cons.mp m with e | m
    · exact e ▸ p
    · exact (notSettles (settles.2 act m)).elim

/-- **The decrease's call and check, in a removal request.** -/
theorem slip_removal {F x : Frame.Run.Node} {pay : Payment} (settles : pay.Settles) {ps cd : Bytes}
    {v1 v2 : U256}
    (h : ∃ act ∈ pay.before ++ ⟨0x01, ps⟩ :: pay.after, act.code.toNat ≤ 0x05 ∧ CallOf act cd ∧
      SlipOk act v1 v2 ∧ MintTie F x cd act) :
    calldataSelector cd = selModifyLiquidity ∧
      calldataWord cd 8 = (PosmAction.word ⟨0x01, ps⟩ 0).toNat ∧
      calldataWord cd 7 = (Bytes.toU256 [] - PosmAction.word ⟨0x01, ps⟩ 1).toNat ∧
      PrincipalFits v1 v2 ∧
      MinOut (principal v1 v2) (PosmAction.word ⟨0x01, ps⟩ 2) (PosmAction.word ⟨0x01, ps⟩ 3) := by
  obtain ⟨⟨sel, dec, -, -⟩, ⟨ok, -, -⟩, -⟩ := witness_of_settles settles h
  exact ⟨sel, (dec rfl).1, (dec rfl).2, ok rfl⟩

/-- **The increase's or the mint's call and check, in an addition request.** -/
theorem slip_addition {F x : Frame.Run.Node} {pay : Payment} (settles : pay.Settles) {move : Addition}
    {ask : AddAsk} {cd : Bytes} {v1 v2 : U256}
    (h : ∃ act ∈ pay.before ++ move.action ask :: pay.after, act.code.toNat ≤ 0x05 ∧ CallOf act cd ∧
      SlipOk act v1 v2 ∧ MintTie F x cd act) :
    CallOf (move.action ask) cd ∧ SlipOk (move.action ask) v1 v2 ∧ MintTie F x cd (move.action ask) :=
  witness_of_settles settles h

end Blanc.V4.Proof.SlippageRequest
