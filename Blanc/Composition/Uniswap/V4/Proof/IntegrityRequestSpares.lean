import Blanc.Composition.Lift.UniswapV4.PositionManager.CallbackActions
import Blanc.Composition.Uniswap.V4.Proof.IntegrityHandlerRules
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalEntryGas
import Blanc.Lift.CallKeepSite

/-!
# H-req: a request with no burn and no minting stores nothing (rows B2e, B2f, B2g's remainder)

Goal `blanc-uniswap-line-v1`, D14. `PosmRequestSpares` (`IntegrityInterface`, section 6b) asks that
a frame of the position manager entered with a request whose actions neither mint nor burn store
none of a token's owner, approval and subscriber words, and keep its record word above the low
byte. It holds because such a frame stores nothing:

* entered with `modifyLiquidities`, the frame stores nothing at all
  (`ModifyStoreFree.modify_noSStore`; its one call is `unlock`);
* entered with `unlockCallback` on `callbackRequest acts`, the shell's decoder hands the action loop
  the action bytes at `callbackData + 0x60` with length `callbackCount`
  (`CallbackActions.callbackFrameOk`), which on this data are the codes of `acts`
  (`callback_codes`). So the loop needs the walks only of the actions that spare (`SparesCode`),
  and those store nothing (`sparesSpecs`: the increase, decrease and increase-from-deltas handlers
  and the nine settling actions, by the walks rows B2f and B2g already use).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.CallbackActions (callbackData callbackCount)
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (actionCode ActionSpecs)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SendsSafe)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)

/-! ### The callback's data, read as the decoder reads it -/

/-- The top byte of a word read from 32 bytes is the first byte. -/
theorem toU256_shr_248 {b : Bytes} (hb : b.length = 32) :
    Bytes.toU256 b >>> (Bytes.toU256 [0xf8]).toNat = Nat.toU256 (b.getD 0 0).toNat := by
  have hx : (Bytes.toU256 b).toBytes = b := Bytes.toBytes_toU256 b hb
  have digit : (b.getD 0 0).toNat = ((Bytes.toU256 b).toNat >>> 248) % 256 := by
    conv_lhs => rw [← hx]
    rw [U256.toNat_getD_toBytes]
    simp only [show (0 : Nat) < 32 from by decide, ↓reduceIte]
  have lt : (Bytes.toU256 b).toNat >>> 248 < 256 := by
    have := U256.toNat_lt (Bytes.toU256 b)
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, U256.toNat_toU256_of_lt (by omega), digit, Nat.mod_eq_of_lt lt]
  rfl

/-- The first byte of a window is the byte where it starts. -/
theorem sliceD_getD_zero (cd : Bytes) (k : Nat) : (cd.sliceD k 32 0).getD 0 0 = cd.getD k 0 := by
  unfold List.sliceD
  have hd : cd.getD k 0 = (cd.drop k).getD 0 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
  rw [hd]
  cases cd.drop k with
  | nil => rfl
  | cons x xs => rfl

/-- **The callback's data, split where the action bytes begin**: a header of 132 bytes, the
action count's word, the action codes, and the rest. -/
theorem callbackRequest_split (acts : List PosmAction) :
    ∃ (H rest : Bytes), H.length = 132 ∧
      callbackRequest acts = H ++ (wordOf acts.length ++ (acts.map (·.code) ++ rest)) := by
  refine ⟨(wordOf selCallbackEntry).drop 28 ++ wordOf 32 ++
    wordOf (encodeActions acts).length ++ wordOf 64 ++
    wordOf (64 + (Lp.abiBytes (acts.map (·.code))).length),
    List.replicate ((32 - (acts.map (·.code)).length % 32) % 32) 0 ++
      bytesArray (acts.map (·.params)) ++
      List.replicate ((32 - (encodeActions acts).length % 32) % 32) 0, ?_, ?_⟩
  · simp only [List.length_append, List.length_drop, wordOf, U256.length_toBytes]
  · simp only [callbackRequest, Lp.abiBytes, encodeActions, List.append_assoc, List.length_map]

/-- **The callback reads the request's action codes**: on `callbackRequest acts`, every code the
action loop reads (one of the first `callbackCount` bytes from `callbackData + 0x60`) is the code of
an action of `acts`. -/
theorem callback_codes (acts : List PosmAction) (sized : (callbackRequest acts).length < 2 ^ 128) :
    ∀ j : U256, j.toNat < (callbackCount (callbackRequest acts)).toNat →
      ∃ act ∈ acts, actionCode (callbackRequest acts)
        (callbackData (callbackRequest acts) + Bytes.toU256 [96]) j = Nat.toU256 act.code.toNat := by
  intro j lt
  have hw : ∀ x, (wordOf x).length = 32 := fun _ => U256.length_toBytes _
  have hs4 : ((wordOf selCallbackEntry).drop 28).length = 4 := by
    simp only [List.length_drop, wordOf, U256.length_toBytes]
  have word4 : Bytes.toU256 ((callbackRequest acts).sliceD (Bytes.toU256 [4]).toNat 32 0) =
      Nat.toU256 32 := by
    rw [show (Bytes.toU256 [4]).toNat = 4 by decide, callbackRequest,
      bytes_window_left (by rw [List.length_append, hs4, hw]), sliceD_append_right hs4 (hw _), wordOf,
      U256.toU256_toBytes]
  have data : callbackData (callbackRequest acts) = Nat.toU256 68 := by
    rw [callbackData, word4]
    decide
  obtain ⟨H, rest, hH, eq⟩ := callbackRequest_split acts
  have hn : acts.length < 2 ^ 128 := by
    have := congrArg List.length eq
    simp only [List.length_append, List.length_map, hw] at this
    omega
  have count : (callbackCount (callbackRequest acts)).toNat ≤ acts.length := by
    rw [callbackCount, data, show (Nat.toU256 68 + Bytes.toU256 [64]).toNat = 132 by decide, eq,
      ← List.append_assoc, bytes_window_left (by rw [List.length_append, hH, hw]),
      sliceD_append_right hH (hw _), wordOf, U256.toU256_toBytes, U256.toNat_and,
      U256.toNat_toU256_of_lt (by omega)]
    exact Nat.and_le_left
  have hj : j.toNat < acts.length := by omega
  refine ⟨acts[j.toNat], List.getElem_mem _, ?_⟩
  unfold actionCode
  rw [toU256_shr_248 (b := List.sliceD _ _ 32 0) (List.takeD_length _ _ _), sliceD_getD_zero, data,
    show Nat.toU256 68 + Bytes.toU256 [96] = Nat.toU256 164 by decide,
    toNat_add_small (by rw [U256.toNat_toU256_of_lt (by omega)]; omega),
    U256.toNat_toU256_of_lt (by omega), eq, show 164 + j.toNat = H.length + (32 + j.toNat) by omega,
    List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append_right _ _ _ _ (by rw [hw]; omega), hw, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by rw [List.length_map]; exact hj), List.getD_eq_getElem _ _
      (by rw [List.length_map]; exact hj), List.getElem_map]

/-! ### The walk of a request that spares -/

/-- A code the action loop may read in a request that spares: not a minting or a burn. -/
def SparesCode (c : U256) : Prop := c ≠ 0x02 ∧ c ≠ 0x03 ∧ c ≠ 0x05

/-- An action that spares has a code that spares. -/
theorem sparesCode_of_spares {act : PosmAction} (h : act.Spares) :
    SparesCode (Nat.toU256 act.code.toNat) := by
  have hlt : act.code.toNat < 2 ^ 256 := by have := act.code.toNat_lt; omega
  refine ⟨fun e => h.1 ?_, fun e => h.2.1 ?_, fun e => h.2.2 ?_⟩ <;>
  · apply UInt8.toNat_inj.mp
    have := congrArg U256.toNat e
    rw [U256.toNat_toU256_of_lt hlt] at this
    exact this.trans (by decide)

/-- **The action walks of a request that spares, at no store**: the increase, decrease and
increase-from-deltas handlers and the nine other actions store nothing (`HandlerIncDecSpec`,
`ActionBodies`); the mintings and the burn are not admitted. -/
theorem sparesSpecs {F : Frame.Run.Node} (rules : F.start.context.block.rules.stateGas = none) :
    ActionSpecs F (fun _ => False) (fun _ _ => True) SparesCode :=
  have safe : SendsSafe (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  { increase := fun _ => Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.increaseSpec rules
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    decrease := fun _ => Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.decreaseSpec rules
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    mint := fun h => (h.1 rfl).elim
    burn := fun h => (h.2.1 rfl).elim
    increaseDeltas := fun _ => Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.deltasSpec rules
      safe (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    mintDeltas := fun h => (h.2.2 rfl).elim
    settle := fun _ => body0b rules safe
    settlePair := fun _ => body0d rules safe
    take := fun _ => body0e rules safe
    takePair := fun _ => body11 rules safe
    closeCurrency := fun _ => body12 rules safe
    clearOrTake := fun _ => body13 rules safe
    sweep := fun _ => body14 rules safe
    wrap := fun _ => body15 rules safe
    unwrap := fun _ => body16 rules safe }

/-- **A frame entered with a request that spares stores nothing**: neither `modifyLiquidities`
(which stores nothing at all, `ModifyStoreFree.modify_noSStore`) nor `unlockCallback` on a request
none of whose actions mints or burns (`CallbackActions.callbackFrameOk` with `sparesSpecs`). -/
theorem request_spares_noSStore {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {acts : List PosmAction} (runs : RunsRequest F acts) (spares : ∀ act ∈ acts, act.Spares) :
    ∀ x ∈ Frame.Run.spine F.run, ¬ Blanc.Lift.IsSStoreNode x := by
  rcases runs with ⟨deadline, e⟩ | e
  · have sel : entrySelector F = 0xdd46508f := by
      unfold entrySelector
      rw [e, actionsRequest, List.append_assoc, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
    rw [show (0xdd46508f : Nat).toU256 =
      Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel by decide +kernel] at word
    exact Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore frame.code
      frame.entered.pc frame.entered.stack word
  · have sel : entrySelector F = 0x91dd7346 := by
      unfold entrySelector
      rw [e, callbackRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
    rw [show (0x91dd7346 : Nat).toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by
      decide +kernel] at word
    have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
      (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (sel.trans (by decide +kernel))
    have ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
        SparesCode (actionCode F.start.context.calldata
          (callbackData F.start.context.calldata + Bytes.toU256 [96]) j) := by
      intro j lt
      rw [e] at lt ⊢
      obtain ⟨act, mem, code⟩ := callback_codes acts (e ▸ sized.1) j lt
      rw [code]
      exact sparesCode_of_spares (spares act mem)
    obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
    cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
    have memory : F.start.state.memory.ByteEq Memory.empty :=
      frame.entered.memory ▸ Memory.ByteEq.refl _
    have ahead := Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrameOk
      (sparesSpecs frame.noStateGas) ok word long sized.1 spine rfl frame.entered.stack memory rfl
      List.suffix_rfl
    exact fun x hx st => (ahead x hx).1 st

/-- **H-req** (rows B2e, B2f and B2g's remainder): a request with no burn and no minting stores
none of a token's words. In fact its frame stores nothing (`request_spares_noSStore`). -/
theorem posmRequestSpares : PosmRequestSpares := by
  intro F frame _static sized acts runs spares ref t a _apart w
  have none := request_spares_noSStore frame sized runs spares
  exact ⟨fun st => none w st.1 st.2.1, fun st => none w st.1 st.2.1, fun st => none w st.1 st.2.1,
    fun st => (none w st.1 st.2.1).elim⟩

end Blanc.V4.Proof
