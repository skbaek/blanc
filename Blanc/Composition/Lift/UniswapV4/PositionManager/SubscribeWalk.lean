import Blanc.Lift.UniswapV4.PositionManager.SubscribeKit
import Blanc.Lift.UniswapV4.PositionManager.SubscribeSites
import Blanc.Composition.Lift.UniswapV4.PositionManager.ApproveStore
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # Walking the deployed `subscribe` and `unsubscribe` to their stores and calls

One forward walk (`Ahead`) of each entry's actual code proves what every store and every call of
the frame is: the two stores write the token's record word and its subscriber word, after the
`onlyIfApproved` check passed in the world they write; every call's data begins with the first
byte of the lock query (`exttload`), of `notifySubscribe` or of `notifyUnsubscribe`. -/

namespace Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk
open PoolManager (SelectorRoute findSelector)

/-- The byte strings the frame's own steps hash. -/
def hashed (F : Frame.Run.Node) : List Bytes :=
  (Frame.Run.spine F.run).filterMap fun y => hashedAt? (bare y)

/-- A word of the running account's storage in a world. -/
def word (ctx : CallContext) (W : World) (k : U256) : U256 :=
  (W.state.get ctx.recipient).storage.get k

/-- **The deployed `onlyIfApproved` check passes in world `W`**, with the words it read hashed by
the frame: the caller is the token's owner; or its approved address; or the owner's operator
word for the caller has a nonzero low byte. -/
def GuardRead (F : Frame.Run.Node) (W : World) (token : U256) : Prop :=
  token.toBytes ++ (2 : U256).toBytes ∈ hashed F ∧
    (F.start.context.caller = loadedOwner F.start.context W token ∨
      (token.toBytes ++ (4 : U256).toBytes ∈ hashed F ∧
        F.start.context.caller = (word F.start.context W (keccakTwoWords token 4)).toAddress) ∨
      ((loadedOwner F.start.context W token).toU256.toBytes ++ (5 : U256).toBytes ∈ hashed F ∧
        F.start.context.caller.toU256.toBytes ++
            (keccakTwoWords (loadedOwner F.start.context W token).toU256 5).toBytes ∈ hashed F ∧
        (word F.start.context W (keccakTwoWords F.start.context.caller.toU256
          (keccakTwoWords (loadedOwner F.start.context W token).toU256 5))).and 0xff ≠ 0))

/-- **A store of either entry**: for the token the call data names (its first argument word, at
byte 4), after the check passed for `token` in world `W`, it writes the
record word in `W`, keeping all but its low byte; or the subscriber word, in a world that
differs from `W` at most at the record word. Both words' keys are hashed by the frame. -/
def SubWrite (F w : Frame.Run.Node) : Prop :=
  ∃ (token : U256) (W : World), token = Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0) ∧
    GuardRead F W token ∧
    token.toBytes ++ (9 : U256).toBytes ∈ hashed F ∧ token.toBytes ++ (7 : U256).toBytes ∈ hashed F ∧
    ((SStoreKey w = keccakTwoWords token 9 ∧ w.start.state.world = W ∧
        (SStoreVal w).toNat / 2 ^ 8 = (word F.start.context W (keccakTwoWords token 9)).toNat / 2 ^ 8) ∨
      (SStoreKey w = keccakTwoWords token 7 ∧
        ∀ k, k ≠ keccakTwoWords token 9 → word F.start.context w.start.state.world k = word F.start.context W k))

/-- **A call of either entry** sends data whose first byte is that of `exttload(bytes32)`,
`notifySubscribe(uint256,bytes)` or `notifyUnsubscribe(uint256)`. -/
def SubCall (_ : Frame.Run.Node) (s : Spawn) : Prop :=
  s.child.message.context.calldata.headD 0 ∈ ([0xf1, 0x8d, 0xaf] : List UInt8)

/-- What one walk proves of a frame of either entry. -/
abbrev Walk (F : Frame.Run.Node) := Ahead F (SubWrite F) SubCall

private def quietMask : List Bool :=
  (List.range cert.prog.length).map fun i =>
    [1, 6, 27, 30, 31, 32, 33, 112, 116, 118, 122, 137, 138, 139, 142, 143, 155, 157, 166, 167, 169,
      171, 202, 209, 231, 236, 246].contains i

theorem quiet_checked : entriesAheadQuiet cert.prog quietMask = true := by decide +kernel

private def closedMask : List Bool :=
  (List.range cert.prog.length).map fun i => [6, 116, 171, 231, 236, 246].contains i

theorem closed_checked : entriesAheadClosed cert.prog quietMask closedMask = true := by decide +kernel

/-- The free-memory pointer lies in `[0x80, 2^64)`. -/
def FmpOk (M : Memory) : Prop := 0x80 ≤ (M.wordAt 0x40).toNat ∧ (M.wordAt 0x40).toNat < 2 ^ 64

private theorem query_head :
    (Bytes.toU256 [241, 53, 186, 170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0]).toBytes.headD 0 = 0xf1 := by decide +kernel

section
variable {F : Frame.Run.Node}

/-- Writes at or above `0x60` keep the free-memory pointer and its bounds. -/
theorem FmpOk.write {M : Memory} (fmp : FmpOk M) {i : Nat} (bs : Bytes) (h : 0x60 ≤ i) :
    FmpOk (M.write i bs) ∧ (M.write i bs).wordAt 0x40 = M.wordAt 0x40 := by
  rw [FmpOk, Memory.wordAt_fmp_write M bs h]
  exact ⟨fmp, rfl⟩

/-- The two scratch words below `0x40` keep the free-memory pointer. -/
theorem FmpOk.scratch {M : Memory} (fmp : FmpOk M) (a b : U256) :
    FmpOk ((M.write 0 a.toBytes).write 32 b.toBytes) := by
  have keep : ((M.write 0 a.toBytes).write 32 b.toBytes).wordAt 0x40 = M.wordAt 0x40 := by
    rw [Memory.wordAt_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ 32 _ _ b.toBytes
      (Or.inl (by rw [U256.length_toBytes]))),
      Memory.wordAt_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ 0 _ _ a.toBytes
      (Or.inl (by rw [U256.length_toBytes]; decide)))]
  rw [FmpOk, keep]
  exact fmp

/-- A pointer stored at `0x40` within bounds is a valid free-memory pointer. -/
theorem FmpOk.set {M : Memory} {n : U256} (lo : 0x80 ≤ n.toNat) (hi : n.toNat < 2 ^ 64) :
    FmpOk (M.write 0x40 n.toBytes) := by
  rw [FmpOk, Memory.wordAt_write_self]
  exact ⟨lo, hi⟩

/-- The allocator at `0x06ae` moves the free-memory pointer from `x` up by `y` rounded to words,
and reverts unless the new pointer is at least `x` and below `2^64`. -/
theorem fmpUpdate {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {x y ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_06ae_c118 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (n : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq (M.write 0x40 n.toBytes) → mid.start.state.world = W →
      x.toNat ≤ n.toNat → n.toNat < 2 ^ 64 → Walk F mid none) : Walk F nd ek := by
  dsimp only [t_06ae_c118] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branchTo (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  · intro nx fits hs hc hst hm hw
    obtain ⟨high, wraps⟩ := PoolManager.u256_or_eq_zero_iff.mp fits
    have bound := PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero high
    have above := PoolManager.toNat_le_of_ltCheck_eq_zero wraps
    dsimp only [t_06eb_c118] at hs
    show Ahead F (SubWrite F) SubCall nx ek
    step_spine_all
    refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact k mid _ same hc hst hm hw above bound
  · intro nx g _ found hs _ _ _ _
    cases Option.some.inj (found.symm.trans (show cert.prog[6]? = some t_06a9_c6 from rfl))
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)

/-- The word decoder at `0x2f8d` reads one word of memory or reverts; it keeps memory and world. -/
theorem decodeWord {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {a b ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_2f8d_c142 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = v :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → Walk F mid none) : Walk F nd ek := by
  dsimp only [t_2f8d_c142] at hs
  step_spine_all
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    step_spine_all
    refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact k mid _ same hc hst hm hw
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)

/-- The stack's address mask applied to a loaded word. -/
theorem wordMask (x : U256) :
    x.and ((Bytes.toU256 [1] <<< (Bytes.toU256 [0xa0]).toNat) - Bytes.toU256 [1]) = x.toAddress.toU256 := by
  have eq := stackAddressMask x
  change ((Bytes.toU256 [1] <<< (Bytes.toU256 [0xa0]).toNat) - Bytes.toU256 [1]) &&& x = _ at eq
  rw [WordBits.U256.and_comm] at eq
  exact eq

/-- The owner read at `0x2648` hashes `(token, 2)`, loads the owner and reverts if it is zero. -/
theorem ownerRead {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {tok ret : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_2648_c137 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = (loadedOwner ctx W tok).toU256 :: rest → mid.start.state.memory.ByteEq M' →
      FmpOk M' → mid.start.state.world = W → tok.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      Walk F mid none) : Walk F nd ek := by
  dsimp only [t_2648_c137] at hs
  iterate 13 step_spine
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen
  show Ahead F (SubWrite F) SubCall nx ek
  step_spine_all
  simp only [List.set] at hst
  rw [wordMask] at hst
  refine Ahead.enterCall (show cert.prog[209]? = some t_25e3_c209 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  dsimp only [t_25e3_c209] at hs
  step_spine_all
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek'
    dsimp only [t_25e9_c209] at hs
    refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont mid same
    show Ahead F (SubWrite F) SubCall mid ek
    dsimp only [t_02b5_c137] at hs
    step_spine_all
    refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl] at hm
    exact k mid _ same hc hst hm (fmp.scratch _ _) hw seen
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek'
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)

/-- The deployed `onlyIfApproved` check at `0x32b6` returns a word that is nonzero only if the
check passes, with the words it read hashed. -/
theorem guardWalk {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {tok ret : U256} {rest : List U256} (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_32b6_c167 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = F.start.context.caller.toU256 :: tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      mid.start.state.world = W → (v ≠ 0 → GuardRead F W tok) → Walk F mid none) : Walk F nd ek := by
  dsimp only [t_32b6_c167] at hs
  step_spine_all
  refine Ahead.enterCall (show cert.prog[137]? = some t_2648_c137 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine ownerRead fmp hs hc hst hm hw ?_
  intro mid M1 same hc hst hm fmp1 hw seen2
  have hs := cont mid same
  show Ahead F (SubWrite F) SubCall mid ek
  dsimp only [t_32c7_c167] at hs
  step_spine_all
  rw [callerMask, callerMask] at hst
  simp only [List.set] at hst
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  · intro nx owns hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    dsimp only [t_32de_c33] at hs
    step_spine_all
    refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      show Ahead F (SubWrite F) SubCall nx ek
      dsimp only [t_32e6_c33] at hs
      step_spine_all
      refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
      intro mid same hc hst hm hw
      refine k mid _ M1 same hc hst hm fmp1 hw (fun pass => ⟨seen2, Or.inl ?_⟩)
      have h := U256.eqCheck_ne_zero_iff.mp pass
      simpa only [toAddress_toU256] using congrArg U256.toAddress h
    · intro nx fails _ _ _ _ _
      exact absurd owns fails
  · intro nx _ hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    dsimp only [t_332a_c167] at hs
    iterate 17 step_spine
    simp only [List.set] at hst
    apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen4
    show Ahead F (SubWrite F) SubCall nx ek
    step_spine_all
    rw [wordMask] at hst
    simp only [List.set] at hst
    refine cpsPre_jump (show cert.prog[33]? = some t_32de_c33 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    dsimp only [t_32de_c33] at hs
    step_spine_all
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl] at hm
    refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      show Ahead F (SubWrite F) SubCall nx ek
      dsimp only [t_32e6_c33] at hs
      step_spine_all
      refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
      intro mid same hc hst hm hw
      refine k mid _ _ same hc hst hm (fmp1.scratch _ _) hw (fun pass => ⟨seen2, Or.inr (Or.inl ⟨seen4, ?_⟩)⟩)
      have h := congrArg U256.toAddress (U256.eqCheck_ne_zero_iff.mp pass)
      simp only [toAddress_toU256] at h
      exact h.symm
    · intro nx denied hs hc hst hm hw
      show Ahead F (SubWrite F) SubCall nx ek
      dsimp only [t_32ea_c33] at hs
      step_spine_all
      simp only [List.set] at hst
      refine Ahead.enterCall (show cert.prog[137]? = some t_2648_c137 from rfl) hs hc hst hm hw ?_
      intro nx ek' hs hc hst hm hw cont
      refine ownerRead (fmp1.scratch _ _) hs hc hst hm hw ?_
      intro mid M2 same hc hst hm fmp2 hw _
      have hs := cont mid same
      show Ahead F (SubWrite F) SubCall mid ek
      dsimp only [t_3303_c33] at hs
      iterate 9 step_spine
      apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
      intro nx hs hc hst hm hw seen5
      show Ahead F (SubWrite F) SubCall nx ek
      iterate 13 step_spine
      apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
      intro nx hs hc hst hm hw seenC
      show Ahead F (SubWrite F) SubCall nx ek
      step_spine_all
      simp only [callerMask, stackAddressMask, toAddress_toU256, List.set] at seen5 seenC hst hm
      refine cpsPre_jump (show cert.prog[138]? = some t_3325_c138 from rfl) hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      show Ahead F (SubWrite F) SubCall nx ek
      dsimp only [t_3325_c138] at hs
      step_spine_all
      refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
      intro mid same hc hst hm hw
      rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl] at hm
      refine k mid _ _ same hc hst hm ((((fmp2.scratch _ _).scratch _ _))) hw
        (fun pass => ⟨seen2, Or.inr (Or.inr ⟨seen5, seenC, pass⟩)⟩)

/-- The record word's mask clearing only its low byte. -/
abbrev lowByteClear : U256 :=
  Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0]

private theorem div256_testBit (n i : Nat) : (n / 256).testBit i = n.testBit (8 + i) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

/-- Clearing the low byte keeps the word's value above it. -/
theorem lowByteClear_div (x : U256) : (lowByteClear.and x).toNat / 256 = x.toNat / 256 := by
  have hm : lowByteClear.toNat = (2 ^ 248 - 1) <<< 8 := by decide +kernel
  rw [U256.toNat_and, hm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [div256_testBit, div256_testBit, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 248
  · simp only [ge_iff_le, le_add_iff_nonneg_right, zero_le, decide_true, add_tsub_cancel_left, hi,
      Bool.and_self, Bool.true_and]
  · have : x.toNat.testBit (8 + i) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (U256.toNat_lt x) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [ge_iff_le, le_add_iff_nonneg_right, zero_le, decide_true, add_tsub_cancel_left,
      Bool.true_and, this, Bool.and_false]

/-- Setting the low bit keeps the word's value above its low byte. -/
theorem or_one_div (x : U256) : (x.or 1).toNat / 256 = x.toNat / 256 := by
  rw [U256.toNat_or, show (1 : U256).toNat = 1 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  have : Nat.testBit 1 (8 + i) = false :=
    Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [div256_testBit, div256_testBit, Nat.testBit_or, this, Bool.or_false]

/-- Setting the low bit keeps the word's value above its low byte (operands in stack order). -/
theorem one_or_div (x : U256) : ((Bytes.toU256 [1]).or x).toNat / 256 = x.toNat / 256 := by
  have h := or_one_div x
  rw [U256.toNat_or] at h ⊢
  rw [Nat.lor_comm]
  exact h

/-- A byte below a write keeps its value. -/
theorem keepBelow {M : Memory} {j i : Nat} {b : UInt8} (bs : Bytes) (h : j < i) (hb : M.byteAt j = b) :
    (M.write i bs).byteAt j = b :=
  (Memory.byteAt_write_of_lt h).trans hb

/-- A write strictly above a byte keeps it, as a fresh memory. -/
theorem keepAbove {M M' : Memory} {j i : Nat} {b : UInt8} {bs : Bytes} (hm : M'.ByteEq (M.write i bs))
    (h : j < i) (hb : M.byteAt j = b) : ∃ M₁ : Memory, M'.ByteEq M₁ ∧ M₁.byteAt j = b :=
  ⟨_, hm, keepBelow bs h hb⟩

/-- A mask never raises a word. -/
theorem and_toNat_le (x y : U256) : (x.and y).toNat ≤ x.toNat := by
  rw [U256.toNat_and]
  exact Nat.and_le_left

/-- The length word of an encoded call packet: the end pointer less the packet head and its own word. -/
theorem packetLen {E P : U256} (h : P.toNat + 132 ≤ E.toNat) :
    (E - P + Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 224]).toNat =
      E.toNat - P.toNat - 32 := by
  have hm : (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 224]).toNat = 2 ^ 256 - 32 := by
    decide +kernel
  have hE := U256.toNat_lt (x := E)
  have hs : (E - P).toNat = E.toNat - P.toNat := by
    rw [U256.toNat_sub, Nat.lowBits,
      show 2 ^ 256 + E.toNat - P.toNat = (E.toNat - P.toNat) + 2 ^ 256 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [WordBits.toNat_add_lt, hs, hm,
    show E.toNat - P.toNat + (2 ^ 256 - 32) = (E.toNat - P.toNat - 32) + 2 ^ 256 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- A packet of a selector and one word spans 36 bytes from a pointer below `2^64`. -/
theorem packetSize {q : U256} (h : q.toNat < 2 ^ 64) :
    (q + Bytes.toU256 [4] + Bytes.toU256 [32] - q).toNat = 36 := by
  have h1 : (q + Bytes.toU256 [4]).toNat = q.toNat + 4 :=
    toNat_add_small (by rw [show (Bytes.toU256 [4]).toNat = 4 from rfl]; omega)
  have h2 : (q + Bytes.toU256 [4] + Bytes.toU256 [32]).toNat = q.toNat + 36 := by
    rw [toNat_add_small (by rw [h1, show (Bytes.toU256 [32]).toNat = 32 from rfl]; omega), h1]
    rfl
  rw [U256.toNat_sub, h2, Nat.lowBits, show 2 ^ 256 + (q.toNat + 36) - q.toNat = 36 + 2 ^ 256 by omega,
    Nat.add_mod_right]
  decide

private theorem unsubscribe_head :
    (Bytes.toU256 [175, 69, 221, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0]).toBytes.headD 0 = 0xaf := by decide +kernel

/-- The deployed `_unsubscribe` body at `0x315e`: after a passed check it writes the record word
and the subscriber word as `SubWrite` says, and its one call is `notifyUnsubscribe`. -/
theorem unsubscribeBody {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {tok ret : U256} {rest : List U256}
    (hn : F.start.context.block.rules.stateGas = none) (fmp : FmpOk M) (guard : GuardRead F W tok)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0))
    (hs : SFunc.RunPrefix cert nd t_315e_c189 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → Walk F mid none) : Walk F nd ek := by
  dsimp only [t_315e_c189] at hs
  iterate 16 step_spine
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen7
  show Ahead F (SubWrite F) SubCall nx ek
  step_spine_all
  refine Ahead.enterCall (show cert.prog[122]? = some t_0b3b_c122 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_0b3b_c122] at hs
  step_spine_all
  refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F (SubWrite F) SubCall mid ek
  dsimp only [t_317b_c189] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    dsimp only [t_3184_c189] at hs
    iterate 9 step_spine
    simp only [List.set] at hst
    apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen9
    show Ahead F (SubWrite F) SubCall nx ek
    iterate 5 step_spine
    simp only [List.set] at hst
    refine Ahead.store hs (fun _ => ⟨tok, W, tokArg, guard, seen9, seen7, Or.inl ⟨?_, hw, ?_⟩⟩) ?_
    · simp only [SStoreKey, hst, List.headD_cons]
      rfl
    · simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
      exact lowByteClear_div _
    intro nx hpn run hs
    obtain ⟨hst, hm', -, -, keep, -, -⟩ := step_sstore_world hst run
    rw [hc, hw] at keep
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    generalize hw : nx.start.state.world = W1 at keep
    show Ahead F (SubWrite F) SubCall nx ek
    iterate 10 step_spine
    apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw _
    show Ahead F (SubWrite F) SubCall nx ek
    step_spine_all
    refine Ahead.enterCall (show cert.prog[204]? = some t_0c56_c204 from rfl) hs hc hst hm hw ?_
    intro nx ek' hs hc hst hm hw cont
    show Ahead F (SubWrite F) SubCall nx ek'
    dsimp only [t_0c56_c204] at hs
    iterate 6 step_spine
    simp only [List.set] at hst
    refine Ahead.store hs (fun _ => ⟨tok, W, tokArg, guard, seen9, seen7, Or.inr ⟨?_, ?_⟩⟩) ?_
    · simp only [SStoreKey, hst, List.headD_cons]
      rfl
    · intro k' ne
      rw [hw]
      exact keep k' ne
    intro nx hpn run hs
    obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
    have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
    have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
    have hw : nx.start.state.world = nx.start.state.world := rfl
    show Ahead F (SubWrite F) SubCall nx ek'
    refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont mid same
    show Ahead F (SubWrite F) SubCall mid ek
    dsimp only [t_31cb_c189] at hs
    step_spine_all
    apply cpsPre_extcodesize hs hc hst hm hw
    intro nx _ hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    step_spine_all
    refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
    · intro nx _ hs _ _ _ _
      show Ahead F (SubWrite F) SubCall nx ek
      exact hs.ahead_of_quiet quiet_checked (by decide +kernel) k
    intro nx _ hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    dsimp only [t_31f8_c189] at hs
    step_spine_all
    apply cpsPre_gas hs hc hst hm hw
    intro nx _ hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    step_spine_all
    refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
    swap
    · intro nx _ hs _ _ _ _
      show Ahead F (SubWrite F) SubCall nx ek
      exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
    intro nx _ hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    dsimp only [t_3222_c189] at hs
    step_spine_all
    apply cpsPre_extcodesize hs hc hst hm hw
    intro nx _ hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    step_spine_all
    refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
    swap
    · intro nx _ hs _ _ _ _
      show Ahead F (SubWrite F) SubCall nx ek
      exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
    intro nx _ hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    dsimp only [t_3229_c189] at hs
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl] at hm
    obtain ⟨M2, hm, fmp2⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧ FmpOk M2 :=
      ⟨_, hm, ((fmp.scratch _ _).scratch _ _).scratch _ _⟩
    step_spine_all
    refine cpsPre_jump (show cert.prog[245]? = some t_3267_c245 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    show Ahead F (SubWrite F) SubCall nx ek
    dsimp only [t_3267_c245] at hs
    step_spine_all
    simp only [List.set] at hst
    rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
    have lo := fmp2.1
    have hi := fmp2.2
    have four : (M2.wordAt 0x40 + Bytes.toU256 [4]).toNat = (M2.wordAt 0x40).toNat + 4 :=
      toNat_add_small (by rw [show (Bytes.toU256 [4]).toNat = 4 from rfl]; omega)
    apply Ahead.call hn hs hc hst hm
    · intro s _ data
      show s.child.message.context.calldata.headD 0 ∈ _
      rw [data, four, packetSize hi, Memory.read_headD_write_write _ _ _ (by omega)
        (List.ne_nil_of_length_pos (by rw [U256.length_toBytes]; decide)) (by decide), unsubscribe_head]
      decide
    · intro nx _ _ hs _ _ _ _
      show Ahead F (SubWrite F) SubCall nx ek
      exact hs.ahead_of_quiet quiet_checked (by decide +kernel) k
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)

theorem queryWalk {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {mgr ret : U256} {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_2f9c_c163 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = mgr :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) (fmp : FmpOk M)
    (k : ∀ mid (v : U256) (M' : Memory), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = v :: rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Walk F mid none) : Walk F nd ek := by
  dsimp only [t_2f9c_c163] at hs
  step_spine_all
  simp only [List.set] at hst
  apply cpsPre_gas hs hc hst hm hw
  intro nx g hs hc hst hm hw
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  have lo := fmp.1
  have hi := fmp.2
  have four : (M.wordAt 0x40 + Bytes.toU256 [4]).toNat = (M.wordAt 0x40).toNat + 4 :=
    toNat_add_small (by rw [show (Bytes.toU256 [4]).toNat = 4 from rfl]; omega)
  apply Ahead.staticcall hn hs hc hst hm
  · intro s _ data
    show s.child.message.context.calldata.headD 0 ∈ _
    rw [data, four, Memory.read_headD_write_write _ _ _ (by omega) (List.ne_nil_of_length_pos (by rw [U256.length_toBytes]; decide)) (by decide +kernel),
      query_head]
    decide
  · intro nx flag bytes hs hc hst len hm
    show Ahead F (SubWrite F) SubCall nx ek
    have hw : nx.start.state.world = nx.start.state.world := rfl
    have f1 := fmp.write (Bytes.toU256 [241, 53, 186, 170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).toBytes (i := (M.wordAt 64).toNat) (by omega)
    have f2 := f1.1.write (Bytes.toU256 [192, 144, 252, 70, 131, 98, 76, 252, 56, 132, 233, 216, 222, 94, 202, 19,
      47, 45, 14, 192, 98, 175, 247, 93, 67, 192, 70, 93, 92, 238, 171, 35]).toBytes
      (i := (M.wordAt 64 + Bytes.toU256 [4]).toNat) (by omega)
    have f3 := f2.1.write bytes (i := (M.wordAt 64).toNat) (by omega)
    have same : _ = M.wordAt 64 := f3.2.trans (f2.2.trans f1.2)
    show Ahead F (SubWrite F) SubCall nx ek
    step_spine_all
    simp only [List.set] at hst
    refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      show Ahead F (SubWrite F) SubCall nx ek
      dsimp only [t_3004_c163] at hs
      step_spine_all
      simp only [List.set] at hst
      refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        show Ahead F (SubWrite F) SubCall nx ek
        dsimp only [t_300a_c30] at hs
        step_spine_all
        simp only [List.set] at hst
        refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
        intro mid same hc hst hm _
        exact k mid _ _ same hc hst hm f3.1
      · intro nx _ hs hc hst hm hw
        show Ahead F (SubWrite F) SubCall nx ek
        dsimp only [t_3010_c163] at hs
        step_spine_all
        apply cpsPre_returndatasize hs hc hst hm hw
        intro nx r hs hc hst hm hw
        show Ahead F (SubWrite F) SubCall nx ek
        step_spine_all
        simp only [List.set] at hst
        refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
        · intro nx _ hs hc hst hm hw
          show Ahead F (SubWrite F) SubCall nx ek
          dsimp only [t_3020_c163] at hs
          step_spine_all
          refine Ahead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
          intro nx ek' hs hc hst hm hw cont
          refine fmpUpdate hs hc hst hm hw ?_
          intro mid n same hc hst hm hw above bound
          have hs := cont mid same
          show Ahead F (SubWrite F) SubCall mid ek
          dsimp only [t_2f7a_c163] at hs
          step_spine_all
          refine Ahead.enterCall (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
          intro nx ek' hs hc hst hm hw cont
          refine decodeWord hs hc hst hm hw ?_
          intro mid v same hc hst hm hw
          have hs := cont mid same
          show Ahead F (SubWrite F) SubCall mid ek
          dsimp only [t_3029_c163] at hs
          step_spine_all
          refine cpsPre_jump (show cert.prog[30]? = some t_300a_c30 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst hm hw
          show Ahead F (SubWrite F) SubCall nx ek
          dsimp only [t_300a_c30] at hs
          step_spine_all
          simp only [List.set] at hst
          refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
          intro mid same hc hst hm _
          exact k mid _ _ same hc hst hm (FmpOk.set (le_trans lo above) bound)
        · intro nx _ hs hc hst hm hw
          show Ahead F (SubWrite F) SubCall nx ek
          dsimp only [t_2f86_c163] at hs
          step_spine_all
          apply cpsPre_returndatasize hs hc hst hm hw
          intro nx r hs hc hst hm hw
          show Ahead F (SubWrite F) SubCall nx ek
          step_spine_all
          refine Ahead.enterCall (show cert.prog[143]? = some t_2f70_c143 from rfl) hs hc hst hm hw ?_
          intro nx ek' hs hc hst hm hw cont
          dsimp only [t_2f70_c143] at hs
          step_spine_all
          refine Ahead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
          intro nx ek'' hs hc hst hm hw cont'
          refine fmpUpdate hs hc hst hm hw ?_
          intro mid n same hc hst hm hw above bound
          have hs := cont' mid same
          show Ahead F (SubWrite F) SubCall mid ek'
          dsimp only [t_2f7a_c143] at hs
          step_spine_all
          refine cpsPre_jump (show cert.prog[142]? = some t_2f8d_c142 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst hm hw
          refine decodeWord hs hc hst hm hw ?_
          intro mid v same hc hst hm hw
          have hs := cont mid same
          show Ahead F (SubWrite F) SubCall mid ek
          dsimp only [t_3029_c163] at hs
          step_spine_all
          refine cpsPre_jump (show cert.prog[30]? = some t_300a_c30 from rfl) hs hc hst hm hw ?_
          intro nx hs hc hst hm hw
          show Ahead F (SubWrite F) SubCall nx ek
          dsimp only [t_300a_c30] at hs
          step_spine_all
          simp only [List.set] at hst
          refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
          intro mid same hc hst hm _
          exact k mid _ _ same hc hst hm (FmpOk.set (le_trans lo above) bound)
    · intro nx _ hs _ _ _ _
      show Ahead F (SubWrite F) SubCall nx ek
      exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
/-- The deployed `unsubscribe(uint256)` body at `0x1c28`: its stores are `SubWrite` stores and
its calls are `exttload` or `notifyUnsubscribe`. -/
theorem unsubscribeEntry {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {st : List U256}
    (hn : F.start.context.block.rules.stateGas = none) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_1c28_c103 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Walk F nd ek := by
  dsimp only [t_1c28_c103] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek
  dsimp only [t_1c35_c103] at hs
  repeat step_spine_input
  refine Ahead.enterCall (show cert.prog[163]? = some t_2f9c_c163 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine queryWalk hn hs hc hst hm hw fmp ?_
  intro mid v M1 same hc hst hm fmp1
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  dsimp only [t_1c60_c103] at hs
  show Ahead F (SubWrite F) SubCall mid ek
  step_spine_all
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek
  dsimp only [t_1c65_c103] at hs
  step_spine_all
  refine Ahead.enterCall (show cert.prog[167]? = some t_32b6_c167 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine guardWalk fmp1 hs hc hst hm hw ?_
  intro mid v M2 same hc hst hm fmp2 hw guard
  have hs := cont mid same
  show Ahead F (SubWrite F) SubCall mid ek
  dsimp only [t_1c6e_c103] at hs
  step_spine_all
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx pass hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek
  dsimp only [t_1c74_c103] at hs
  step_spine_all
  refine Ahead.enterCall (show cert.prog[189]? = some t_315e_c189 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine unsubscribeBody hn fmp2 (guard (U256.eqCheck_eq_zero_iff.mp pass)) rfl hs hc hst hm hw ?_
  intro mid same
  show Ahead F (SubWrite F) SubCall mid ek
  exact (cont mid same).ahead_of_closed quiet_checked closed_checked (by decide +kernel)

/-- The deployed `subscribe(uint256,address,bytes)` body at `0x0e72`: its stores are `SubWrite`
stores and its calls are `exttload` or `notifySubscribe`. -/
theorem subscribeEntry {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {st : List U256}
    (hn : F.start.context.block.rules.stateGas = none) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_0e72_c84 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) : Walk F nd ek := by
  dsimp only [t_0e72_c84] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek
  dsimp only [t_0e7f_c84] at hs
  repeat step_spine_input
  refine Ahead.enterCall (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_0295_c155] at hs
  step_spine_all
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek'
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_02a5_c155] at hs
  refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F (SubWrite F) SubCall mid ek
  dsimp only [t_0e8d_c84] at hs
  repeat step_spine_input
  generalize tokArg : Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4]).toNat 32 0) = tok at hst
  generalize Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [36]).toNat 32 0) = sub at hst
  generalize Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [68]).toNat 32 0) = off at hst
  clear * - hs hc hst hm hw hn fmp tokArg
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek
  dsimp only [t_0ea0_c84] at hs
  repeat step_spine_input
  generalize Nat.toU256 (List.length F.start.context.calldata) = cds at hst
  refine Ahead.enterCall (show cert.prog[157]? = some t_02b7_c157 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_02b7_c157] at hs
  repeat step_spine_input
  clear * - hs hc hst hm hw hn fmp cont tokArg
  simp only [List.set] at hst
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek'
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_02c4_c157] at hs
  repeat step_spine_input
  generalize Bytes.toU256 (List.sliceD F.start.context.calldata (Bytes.toU256 [4] + off).toNat 32 0) = len at hst
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek'
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx lenOk hs hc hst hm hw
  have lenLt : len.toNat < 2 ^ 64 := PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero lenOk
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_02d6_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek'
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_02e4_c157] at hs
  refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F (SubWrite F) SubCall mid ek
  dsimp only [t_0ead_c84] at hs
  step_spine_all
  clear * - hs hc hst hm hw hn fmp lenLt tokArg
  simp only [List.set] at hst
  refine Ahead.enterCall (show cert.prog[163]? = some t_2f9c_c163 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine queryWalk hn hs hc hst hm hw fmp ?_
  intro mid v M1 same hc hst hm fmp1
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  dsimp only [t_0ed9_c84] at hs
  show Ahead F (SubWrite F) SubCall mid ek
  step_spine_all
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek
  dsimp only [t_0ede_c84] at hs
  step_spine_all
  refine Ahead.enterCall (show cert.prog[167]? = some t_32b6_c167 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine guardWalk fmp1 hs hc hst hm hw ?_
  intro mid v M2 same hc hst hm fmp2 hw guard
  have hs := cont mid same
  show Ahead F (SubWrite F) SubCall mid ek
  dsimp only [t_0ee7_c84] at hs
  step_spine_all
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx pass hs hc hst hm hw
  have guard := guard (U256.eqCheck_eq_zero_iff.mp pass)
  show Ahead F (SubWrite F) SubCall nx ek
  dsimp only [t_0eed_c84] at hs
  clear * - hs hc hst hm hw hn fmp2 lenLt guard tokArg
  generalize mid.start.state.world = W at hw guard
  iterate 15 step_spine
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen7
  show Ahead F (SubWrite F) SubCall nx ek
  step_spine_all
  refine Ahead.enterCall (show cert.prog[122]? = some t_0b3b_c122 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_0b3b_c122] at hs
  step_spine_all
  refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F (SubWrite F) SubCall mid ek
  dsimp only [t_0f09_c84] at hs
  step_spine_all
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek
  dsimp only [t_0f10_c84] at hs
  clear * - hs hc hst hm hw hn fmp2 lenLt guard seen7 tokArg
  iterate 10 step_spine
  simp only [List.set] at hst
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen9
  show Ahead F (SubWrite F) SubCall nx ek
  iterate 5 step_spine
  simp only [List.set] at hst
  clear * - hs hc hst hm hw hn fmp2 lenLt guard seen7 seen9 tokArg
  refine Ahead.store hs (fun _ => ⟨tok, W, tokArg.symm, guard, seen9, seen7, Or.inl ⟨?_, hw, ?_⟩⟩) ?_
  · simp only [SStoreKey, hst, List.headD_cons]
    rfl
  · simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
    exact one_or_div _
  intro nx hpn run hs
  obtain ⟨hst, hm', -, -, keep, -, -⟩ := step_sstore_world hst run
  rw [hc, hw] at keep
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  generalize hw : nx.start.state.world = W1 at keep
  show Ahead F (SubWrite F) SubCall nx ek
  clear * - hs hc hst hm hw hn fmp2 lenLt guard seen7 seen9 keep tokArg
  iterate 24 step_spine
  simp only [List.set] at hst
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw _
  show Ahead F (SubWrite F) SubCall nx ek
  step_spine_all
  refine Ahead.enterCall (show cert.prog[168]? = some t_0c0e_c168 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_0c0e_c168] at hs
  iterate 14 step_spine
  simp only [List.set] at hst
  refine Ahead.store hs (fun _ => ⟨tok, W, tokArg.symm, guard, seen9, seen7, Or.inr ⟨?_, ?_⟩⟩) ?_
  · simp only [SStoreKey, hst, List.headD_cons]
    rfl
  · intro k' ne
    rw [hw]
    exact keep k' ne
  intro nx hpn run hs
  obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  have hw : nx.start.state.world = nx.start.state.world := rfl
  show Ahead F (SubWrite F) SubCall nx ek'
  refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F (SubWrite F) SubCall mid ek
  dsimp only [t_0f50_c84] at hs
  rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl] at hm
  obtain ⟨M3, hm, fmp3⟩ : ∃ M3, mid.start.state.memory.ByteEq M3 ∧ FmpOk M3 :=
    ⟨_, hm, (((fmp2.scratch _ _).scratch _ _).scratch _ _)⟩
  clear * - hs hc hst hm hw hn fmp3 lenLt
  have lo := fmp3.1
  have hi := fmp3.2
  generalize hP : M3.wordAt 0x40 = P at lo hi
  show Ahead F (SubWrite F) SubCall mid ek
  iterate 4 step_spine
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl, hP] at hst
  iterate 8 step_spine
  have p32 : (P + Bytes.toU256 [32]).toNat = P.toNat + 32 :=
    toNat_add_small (by rw [show (Bytes.toU256 [32]).toNat = 32 from rfl]; omega)
  rw [p32] at hm
  obtain ⟨M4, hm, inv⟩ : ∃ M4, nx.start.state.memory.ByteEq M4 ∧ M4.byteAt (P.toNat + 32) = 0x8d :=
    ⟨_, hm, by
      rw [Memory.byteAt_write_in (Nat.le_refl _) (by rw [U256.length_toBytes]; omega), Nat.sub_self]
      decide +kernel⟩
  clear * - hs hc hst hm hw hn lo hi lenLt inv
  simp only [List.set] at hst
  show Ahead F (SubWrite F) SubCall nx ek
  step_spine_all
  refine Ahead.enterCall (show cert.prog[169]? = some t_2495_c169 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_2495_c169] at hs
  iterate 7 step_spine
  simp only [List.set] at hst
  clear * - hs hc hst hm hw hn lo hi lenLt inv cont
  have h36 : (P + Bytes.toU256 [36]).toNat = P.toNat + 36 :=
    toNat_add_small (by rw [show (Bytes.toU256 [36]).toNat = 36 from rfl]; omega)
  show Ahead F (SubWrite F) SubCall nx ek'
  step_spine
  obtain ⟨M5, hm, inv⟩ := keepAbove hm (by omega) inv
  iterate 5 step_spine
  have h68 : (P + Bytes.toU256 [36] + Bytes.toU256 [32]).toNat = P.toNat + 68 := by
    rw [toNat_add_small (by rw [h36, show (Bytes.toU256 [32]).toNat = 32 from rfl]; omega), h36]
    rfl
  obtain ⟨M6, hm, inv⟩ := keepAbove hm (by omega) inv
  clear * - hs hc hst hm hw hn lo hi lenLt inv cont h36 h68
  show Ahead F (SubWrite F) SubCall nx ek'
  step_spine_all
  simp only [List.set] at hst
  clear * - hs hc hst hm hw hn lo hi lenLt inv cont h36 h68
  refine Ahead.enterCall (show cert.prog[166]? = some t_23c0_c166 from rfl) hs hc hst hm hw ?_
  intro nx ek'' hs hc hst hm hw cont2
  show Ahead F (SubWrite F) SubCall nx ek''
  dsimp only [t_23c0_c166] at hs
  iterate 9 step_spine
  simp only [List.set] at hst
  clear * - hs hc hst hm hw hn lo hi lenLt inv cont cont2 h36 h68
  have hH : (P + Bytes.toU256 [36] + Bytes.toU256 [64]).toNat = P.toNat + 100 := by
    rw [toNat_add_small (by rw [h36, show (Bytes.toU256 [64]).toNat = 64 from rfl]; omega), h36]
    rfl
  generalize P + Bytes.toU256 [36] + Bytes.toU256 [64] = H at hst hH
  clear h36 h68
  show Ahead F (SubWrite F) SubCall nx ek''
  iterate 2 step_spine
  rw [hH] at hm
  obtain ⟨M7, hm, inv⟩ := keepAbove hm (by omega) inv
  iterate 3 step_spine
  have h32 : (H + len).toNat = P.toNat + 100 + len.toNat := by
    rw [toNat_add_small (by omega), hH]
  clear * - hs hc hst hm hw hn lo hi lenLt inv cont cont2 hH
  have hH32 : (H + Bytes.toU256 [32]).toNat = P.toNat + 132 := by
    rw [toNat_add_small (by rw [hH, show (Bytes.toU256 [32]).toNat = 32 from rfl]; omega), hH]
    rfl
  refine cpsPre_calldatacopy (R := fun n e => Walk F n e) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  rw [hH32] at hm
  obtain ⟨M8, hm, inv⟩ := keepAbove hm (by omega) inv
  show Ahead F (SubWrite F) SubCall nx ek''
  iterate 6 step_spine
  clear * - hs hc hst hm hw hn lo hi lenLt inv cont cont2 hH
  have hpad : (H + len + Bytes.toU256 [32]).toNat = P.toNat + 132 + len.toNat := by
    have h1 : (H + len).toNat = P.toNat + 100 + len.toNat := by
      rw [toNat_add_small (by omega), hH]
    rw [toNat_add_small (by rw [h1, show (Bytes.toU256 [32]).toNat = 32 from rfl]; omega), h1,
      show (Bytes.toU256 [32]).toNat = 32 from rfl]
    omega
  show Ahead F (SubWrite F) SubCall nx ek''
  step_spine
  rw [hpad] at hm
  obtain ⟨M9, hm, inv⟩ := keepAbove hm (by omega) inv
  iterate 5 step_spine
  clear * - hs hc hst hm hw hn lo hi lenLt inv cont cont2 hH
  simp only [List.set] at hst
  have hE : P.toNat + 132 ≤ ((len + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 224]) + H + Bytes.toU256 [32]).toNat ∧
      ((len + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 224]) + H + Bytes.toU256 [32]).toNat < 2 ^ 66 := by
    have h31 : (len + Bytes.toU256 [31]).toNat = len.toNat + 31 := by
      rw [toNat_add_small (by rw [show (Bytes.toU256 [31]).toNat = 31 from rfl]; omega)]
      rfl
    have hr := and_toNat_le (len + Bytes.toU256 [31]) (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 224])
    rw [h31] at hr
    generalize ((len + Bytes.toU256 [31]).and _) = r at hr ⊢
    have h2 : (r + H).toNat = r.toNat + (P.toNat + 100) := by
      rw [toNat_add_small (by omega), hH]
    rw [toNat_add_small (by rw [h2, show (Bytes.toU256 [32]).toNat = 32 from rfl]; omega), h2,
      show (Bytes.toU256 [32]).toNat = 32 from rfl]
    omega
  generalize ((len + Bytes.toU256 [31]).and _) + H + Bytes.toU256 [32] = E at hst hE
  clear hH
  refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont2 mid same
  show Ahead F (SubWrite F) SubCall mid ek'
  dsimp only [t_0339_c2] at hs
  iterate 2 step_spine
  refine cpsPre_ret (R := fun n e => Walk F n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F (SubWrite F) SubCall mid ek
  dsimp only [t_0f89_c84] at hs
  clear * - hs hc hst hm hw hn lo hi lenLt inv hE
  simp only [List.set] at hst
  show Ahead F (SubWrite F) SubCall mid ek
  iterate 6 step_spine
  have hx := packetLen hE.1
  generalize E - P + Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 224] = x at hst hx
  clear * - hs hc hst hm hw hn lo hi inv hE hx
  show Ahead F (SubWrite F) SubCall nx ek
  step_spine
  obtain ⟨M10, hm, inv, hlen⟩ : ∃ M10 : Memory, nx.start.state.memory.ByteEq M10 ∧
      M10.byteAt (P.toNat + 32) = 141 ∧ M10.wordAt P.toNat = x :=
    ⟨_, hm, (Memory.byteAt_write_of_ge (by rw [U256.length_toBytes])).trans inv,
      Memory.wordAt_write_self _ _ _⟩
  iterate 2 step_spine
  refine Ahead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine fmpUpdate hs hc hst hm hw ?_
  intro mid n same hc hst hm hw _ _
  have hs := cont mid same
  obtain ⟨M11, hm, inv, hlen⟩ : ∃ M11 : Memory, mid.start.state.memory.ByteEq M11 ∧
      M11.byteAt (P.toNat + 32) = 141 ∧ M11.wordAt P.toNat = x :=
    ⟨_, hm, (Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)).trans inv,
      (Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))).trans hlen⟩
  show Ahead F (SubWrite F) SubCall mid ek
  dsimp only [t_0fb5_c84] at hs
  clear * - hs hc hst hm hw hn lo hi inv hE hx hlen
  step_spine_all
  refine Ahead.enterCall (show cert.prog[170]? = some t_334b_c170 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_334b_c170] at hs
  step_spine_all
  apply cpsPre_extcodesize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek'
  step_spine_all
  refine cpsPre_branch (R := fun n e => Walk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek'
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek'
  dsimp only [t_3353_c170] at hs
  step_spine_all
  clear * - hs hc hst hm hw hn lo hi inv hE hx hlen cont
  simp only [List.set] at hst
  rw [hlen] at hst
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show Ahead F (SubWrite F) SubCall nx ek'
  have p32 : (P + Bytes.toU256 [32]).toNat = P.toNat + 32 :=
    toNat_add_small (by rw [show (Bytes.toU256 [32]).toNat = 32 from rfl]; omega)
  apply Ahead.call hn hs hc hst hm
  · intro s _ data
    show s.child.message.context.calldata.headD 0 ∈ _
    rw [data, Memory.read_headD, if_neg (by omega), p32, inv]
    decide
  · intro nx _ _ hs _ _ _ _
    show Ahead F (SubWrite F) SubCall nx ek'
    refine hs.ahead_of_quiet quiet_checked (by decide +kernel) ?_
    intro mid same
    show Ahead F (SubWrite F) SubCall mid ek
    exact (cont mid same).ahead_of_closed quiet_checked closed_checked (by decide +kernel)

end

end Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk
