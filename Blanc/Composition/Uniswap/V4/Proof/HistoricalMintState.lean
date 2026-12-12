import Blanc.Composition.Uniswap.V4.Proof.MintPostState

/-! # The watched position at a historical mint's manager call -/

namespace Blanc.V4.Proof.HistoricalMint

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager (intW intW_toBytes)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint
  (CanonicalKeyCd MintAt MintSlotOf MintStoreNodes cdWord keyCdBytes signextend_two_mod)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall (cdKey)
open Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall (callBytes)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall (selBytes)
open Blanc.V4.Proof.MintPostWrites (ReadMintWrites)

/-- A manager call's pool key, caller, range and salt name the watched position. -/
def NamesPosition (s : Spawn) (P : Pos) : Prop :=
  let ctx := s.child.message.context
  calldataKey ctx.calldata 0 = P.key ∧ ctx.caller = P.owner ∧
    TickIndex.ofInt (bits (calldataWord ctx.calldata 5) 0 24) = P.lo ∧
    TickIndex.ofInt (bits (calldataWord ctx.calldata 6) 0 24) = P.hi ∧
    calldataWord ctx.calldata 8 = P.salt.toNat

/-- At the first store of a mint of the watched salt, the watched key's own prefix is empty or
already holds the watched key. The history supplies this condition for that one key. -/
def FiledKeyAtMint (F : Frame.Run.Node) (P : Pos) : Prop :=
  ∀ g y y', MintAt F g P.salt → MintSlotOf F g P.salt y y' →
    (filedUnder (nodeWorldN y) (bits P.key.id 56 200)).tickSpacing.val = 0 ∨
      filedUnder (nodeWorldN y) (bits P.key.id 56 200) = P.key

/-- The actual mint check and its ordered stores, with the resulting owner and position at the
manager call. -/
structure AtCall (F x : Frame.Run.Node) (P : Pos) : Prop where
  stores : ∃ g, ∃ (owner info : U256), Upto F g x ∧ QuietUpto g x ∧ Unminted P.salt (nodeWorldN g) ∧
    owner.toNat % 2 ^ 160 ≠ 0 ∧ MintStoreNodes g x P.salt owner info ∧
    Lp.owner (nodeWorldN x) P.salt = wordAddr owner.toNat ∧ Posm.info (nodeWorldN x) P.salt = info.toNat
  owner : Lp.owner (nodeWorldN x) P.salt ≠ 0
  position : Lp.position (nodeWorldN x) P.salt = P

private theorem cdKey_canonical {cd : Bytes} {p : U256} (clean : CanonicalKeyCd cd p) :
    cdKey cd p = [cdWord cd p, cdWord cd (p + 32), cdWord cd (p + 64),
      cdWord cd (p + 96), cdWord cd (p + 128)] := by
  have mask : Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.mask160 =
      Blanc.Lift.UniswapV4.PoolManager.mask160 := by decide
  unfold cdKey
  change [(cdWord cd p).and _, (cdWord cd (p + 32)).and _,
      (cdWord cd (p + 64)).and 0xffffff, (2 : U256).signextend (cdWord cd (p + 96)),
      (cdWord cd (p + 128)).and _] = _
  rw [mask, clean.currency0, clean.currency1, clean.fee, clean.spacing, clean.hooks]

private theorem call_key_words {cd out : Bytes} {p lo hi liq salt : U256} {hook : Bytes}
    (clean : CanonicalKeyCd cd p) (data : out = callBytes (cdKey cd p) lo hi liq salt hook) :
    calldataWord out 0 = (cdWord cd p).toNat ∧
      calldataWord out 1 = (cdWord cd (p + 32)).toNat ∧
      calldataWord out 2 = (cdWord cd (p + 64)).toNat ∧
      calldataWord out 3 = (cdWord cd (p + 96)).toNat ∧
      calldataWord out 4 = (cdWord cd (p + 128)).toNat := by
  have selLen : Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall.selBytes.length = 4 := rfl
  simp only [data, cdKey_canonical clean, callBytes, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, calldataWord_succ_of selLen (U256.length_toBytes _), calldataWord_zero_of selLen, and_self]

private theorem key_fields {cd out : Bytes} {p lo hi liq salt : U256} {hook : Bytes} {key : PoolKey}
    (clean : CanonicalKeyCd cd p) (data : out = callBytes (cdKey cd p) lo hi liq salt hook)
    (names : calldataKey out 0 = key) :
    cdWord cd p = key.currency0.toU256 ∧ cdWord cd (p + 32) = key.currency1.toU256 ∧
      cdWord cd (p + 64) = (key.fee : Nat).toU256 ∧ cdWord cd (p + 96) = intW key.tickSpacing ∧
      cdWord cd (p + 128) = key.hooks.toU256 := by
  obtain ⟨w0, w1, w2, w3, w4⟩ := call_key_words clean data
  subst key
  unfold calldataKey
  simp only [Nat.zero_add, w0, w1, w2, w3, w4]
  have addressWord (x : U256) (h : x.and Blanc.Lift.UniswapV4.PoolManager.mask160 = x) :
      x = (wordAddr x.toNat).toU256 := by
    rw [Blanc.Lift.UniswapV4.PoolManager.wordAddr_eq_toAddress,
      ← Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256]
    exact h.symm
  have shiftZero (x : U256) : x >>> (0 : Nat) = x := by
    apply U256.toNat_inj
    rw [U256.toNat_shiftRight, Nat.shiftRight_zero]
  refine ⟨addressWord _ clean.currency0, addressWord _ clean.currency1, ?_, ?_,
    addressWord _ clean.hooks⟩
  · have mask := and_and_mask24 (cdWord cd (p + 64)) 0
    rwa [shiftZero, clean.fee, clean.fee] at mask
  · have bytes := signextend_toBytes (cdWord cd (p + 96)) 0
    rw [shiftZero, clean.spacing, tickOf_wrapped, ← intW_toBytes] at bytes
    simpa only [U256.toU256_toBytes] using congrArg Bytes.toU256 bytes

private theorem key_prefix {cd : Bytes} {p I : U256} {key : PoolKey}
    (c0 : cdWord cd p = key.currency0.toU256) (c1 : cdWord cd (p + 32) = key.currency1.toU256)
    (fee : cdWord cd (p + 64) = (key.fee : Nat).toU256)
    (spacing : cdWord cd (p + 96) = intW key.tickSpacing)
    (hooks : cdWord cd (p + 128) = key.hooks.toU256)
    (hash : I.toNat / 2 ^ 56 = (keccakBytes (keyCdBytes cd p)).toNat / 2 ^ 56) :
    bits I.toNat 56 200 = bits key.id 56 200 := by
  have keyBytes : keyCdBytes cd p = key.idPre := by
    unfold keyCdBytes
    rw [show Bytes.toU256 [32] = (32 : U256) by decide, show Bytes.toU256 [64] = (64 : U256) by decide,
      show Bytes.toU256 [96] = (96 : U256) by decide, show Bytes.toU256 [128] = (128 : U256) by decide,
      c0, c1, fee, spacing, hooks, intW_toBytes]
    simp only [PoolKey.idPre, addrWord, wordOf, List.append_assoc]
  rw [keyBytes] at hash
  exact congrArg (fun n : Nat => n % 2 ^ 200) hash

private theorem tick_of_call {W : Nat} {I : U256} {shift : Nat} {tick : TickIndex}
    (word : W = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> shift))).toNat)
    (read : TickIndex.ofInt (bits W 0 24) = tick) :
    TickIndex.ofInt (Blanc.CL.wrapI 24 (bits I.toNat shift 24)) = tick := by
  rw [word] at read
  rw [tickOf_wrapped]
  have e : bits ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
      (I >>> shift))).toNat 0 24 = bits I.toNat shift 24 := by
    unfold bits
    rw [Nat.pow_zero, Nat.div_one, signextend_two_mod, signextend_two_mod, U256.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  rwa [e] at read

/-- The mint wrote a nonzero owner and hashed the filed slot. Its position is the one
in the call if the key test holds at the original check or in the call's own world. -/
structure MintCallFacts (F x : Frame.Run.Node) (P : Pos) : Prop where
  owner : Lp.owner (nodeWorldN x) P.salt ≠ 0
  seen : Posm.poolKeyPre (nodeWorldN x) P.salt ∈ ownHashes F
  exactAt : FiledKeyAtMint F P ∨
    (Addition.mint P.key P.lo P.hi 0).KeyFiledAsNamed (nodeWorldN x) → AtCall F x P

theorem mintCallFacts {F x g y y' : Frame.Run.Node} {s : Spawn} {P : Pos}
    {p a6 I L a7 a8 : U256} (frame : PosmFrame F) (posm : P.owner = Posm.addr)
    (names : NamesPosition s P)
    (mint : MintAt F g P.salt) (slot : MintSlotOf F g P.salt y y')
    (loc : Frame.Run.spine g.run <:+ Frame.Run.spine F.run) (pre : StaticPrefix g x)
    (stores : MintStoreNodes g x P.salt a6 I) (nonzero : a6.toNat % 2 ^ 160 ≠ 0)
    (reads : ReadMintWrites F p a6 P.salt I (nodeWorldN y) (nodeWorldN x))
    (hash : I.toNat / 2 ^ 56 = (keccakBytes (keyCdBytes F.start.context.calldata p)).toNat / 2 ^ 56)
    (clean : CanonicalKeyCd F.start.context.calldata p)
    (lo : calldataWord s.child.message.context.calldata 5 =
      ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
        (I >>> (Bytes.toU256 [8]).toNat))).toNat)
    (hi : calldataWord s.child.message.context.calldata 6 =
      ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
        (I >>> (Bytes.toU256 [32]).toNat))).toNat)
    (data : s.child.message.context.calldata = callBytes (cdKey F.start.context.calldata p)
      (Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.tickWord I (Bytes.toU256 [8]).toNat)
      (Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.tickWord I (Bytes.toU256 [32]).toNat)
      L P.salt (F.start.context.calldata.sliceD a7.toNat a8.toNat 0)) : MintCallFacts F x P := by
  obtain ⟨key, _, low, high, _⟩ := names
  obtain ⟨c0, c1, fee, spacing, hooks⟩ := key_fields clean data key
  have idPrefix := key_prefix c0 c1 fee spacing hooks hash
  have owned : Lp.owner (nodeWorldN x) P.salt ≠ 0 := by
    rw [reads.owner]
    intro zero
    rw [Blanc.Lift.UniswapV4.PoolManager.wordAddr_eq_toAddress] at zero
    have masked := congrArg (fun a : Address => a.toU256.toNat) zero
    rw [← and_mask160, U256.toNat_and, show addrMask.toNat = 2 ^ 160 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at masked
    exact nonzero (masked.trans (by decide))
  refine ⟨owned, ?_, ?_⟩
  · obtain ⟨pid, wordEq, seen, _⟩ := reads.filed
    unfold Posm.poolKeyPre
    rw [reads.info, wordEq]
    exact seen
  intro filed
  have pool := read_filed_key_either reads idPrefix c0 c1 fee spacing hooks (owner := 0)
    (lo := P.lo) (hi := P.hi) (filed.imp_left (fun h => h g y y' mint slot))
  have readLo : TickIndex.ofInt (Blanc.CL.wrapI 24 (bits I.toNat 8 24)) = P.lo :=
    tick_of_call lo low
  have readHi : TickIndex.ofInt (Blanc.CL.wrapI 24 (bits I.toNat 32 24)) = P.hi :=
    tick_of_call hi high
  have freeAt : Unminted P.salt (nodeWorldN g) := by
    unfold Unminted
    rw [Lp.owner_eq]
    unfold Posm.word nodeWorldN
    rw [← beq_iff_eq.mp frame.runsAs]
    exact mint.2
  refine ⟨⟨g, a6, I, ⟨loc.subset (spine_self_mem g), pre.mem⟩, quietUpto_of_staticPrefix pre,
    freeAt, nonzero, stores, reads.owner, reads.info⟩, owned, ?_⟩
  cases P
  simp only [Lp.position, Posm.decodePosition, Lp.poolKey, reads.info, idPrefix, pool, readLo, readHi, Pos.mk.injEq,
      true_and, and_true]
  exact posm.symm

/-- Read the mint's owner and position from the actual call's world, under the watched key's
filing condition. -/
theorem atCall_of_writes {F x g y y' : Frame.Run.Node} {s : Spawn} {P : Pos}
    {p a6 I L a7 a8 : U256} (frame : PosmFrame F) (posm : P.owner = Posm.addr)
    (names : NamesPosition s P) (filed : FiledKeyAtMint F P)
    (mint : MintAt F g P.salt) (slot : MintSlotOf F g P.salt y y')
    (loc : Frame.Run.spine g.run <:+ Frame.Run.spine F.run) (pre : StaticPrefix g x)
    (stores : MintStoreNodes g x P.salt a6 I) (nonzero : a6.toNat % 2 ^ 160 ≠ 0)
    (reads : ReadMintWrites F p a6 P.salt I (nodeWorldN y) (nodeWorldN x))
    (hash : I.toNat / 2 ^ 56 = (keccakBytes (keyCdBytes F.start.context.calldata p)).toNat / 2 ^ 56)
    (clean : CanonicalKeyCd F.start.context.calldata p)
    (lo : calldataWord s.child.message.context.calldata 5 =
      ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
        (I >>> (Bytes.toU256 [8]).toNat))).toNat)
    (hi : calldataWord s.child.message.context.calldata 6 =
      ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
        (I >>> (Bytes.toU256 [32]).toNat))).toNat)
    (data : s.child.message.context.calldata = callBytes (cdKey F.start.context.calldata p)
      (Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.tickWord I (Bytes.toU256 [8]).toNat)
      (Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.tickWord I (Bytes.toU256 [32]).toNat)
      L P.salt (F.start.context.calldata.sliceD a7.toNat a8.toNat 0)) : AtCall F x P :=
  (mintCallFacts frame posm names mint slot loc pre stores nonzero reads hash clean lo hi data).exactAt
    (.inl filed)

end Blanc.V4.Proof.HistoricalMint
