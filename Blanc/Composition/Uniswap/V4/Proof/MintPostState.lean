import Blanc.Composition.Uniswap.V4.Proof.MintPostWalk
import Blanc.Composition.Uniswap.V4.Proof.MintPostWrites
import Blanc.Composition.Uniswap.V4.Proof.IsolationMintRequest
import Blanc.Composition.Uniswap.V4.Proof.RemovesAsAsked

/-! # The requested mint position at the call to the manager -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager (intW intW_toBytes)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (cdWord keyCdBytes add_natZero)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (mintRecipientInput mintRecipientWord)
open Blanc.Lift.UniswapV4.PositionManager.ShellLock (lockOf lockKey)
open Blanc.V4.Proof.MintPostWalk (request_mintValues)
open Blanc.V4.Proof.MintPostWrites (ReadMintWrites readMintWrites)

private def mintWords (key : PoolKey) (lo hi : TickIndex) (owner : Address) (ask : AddAsk) :
    List U256 :=
  [key.currency0.toU256, key.currency1.toU256, (key.fee : Nat).toU256,
    intW key.tickSpacing, key.hooks.toU256, intW lo, intW hi,
    ask.liquidity.val.toU256, ask.max0.val.toU256, ask.max1.val.toU256, owner.toU256]

private theorem mintWord_eq {cd : Bytes} {p : U256} {key : PoolKey} {lo hi : TickIndex}
    {owner : Address} {ask : AddAsk}
    (params : mintParams key lo hi owner ask <+: cd.drop p.toNat) (short : cd.length < 2 ^ 32)
    (i : Fin 11) :
    cdWord cd (p + (32 * i.val).toU256) = (mintWords key lo hi owner ask)[i.val]'(by exact i.isLt) := by
  let ws := mintWords key lo hi owner ask
  have within : i.val < ws.length := i.isLt
  let head := ((ws.take i.val).map U256.toBytes).flatten
  let word := ws[i.val]'within
  let tail := ((ws.drop (i.val + 1)).map U256.toBytes).flatten
  have splitWords : (ws.map U256.toBytes).flatten = head ++ word.toBytes ++ tail := by
    have split : ws = (ws.take i.val) ++ word :: ws.drop (i.val + 1) := by
      exact (List.take_append_drop i.val ws).symm.trans
        (congrArg (fun tail => ws.take i.val ++ tail) (List.drop_eq_getElem_cons within))
    conv_lhs => rw [split]
    simp only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
      List.append_assoc, head, tail]
  have split : mintParams key lo hi owner ask =
      head ++ word.toBytes ++ (tail ++ (wordOf 384 ++ Lp.abiBytes ask.hookData)) := by
    calc
      mintParams key lo hi owner ask = (ws.map U256.toBytes).flatten ++ (wordOf 384 ++ Lp.abiBytes ask.hookData) := by
        simp only [ws, mintWords, mintParams, PoolKey.idPre, addrWord, intW_toBytes, wordOf,
          List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
      _ = _ := by rw [splitWords]; simp only [List.append_assoc]
  have headLen : head.length = 32 * i.val := by
    unfold head
    rw [length_flatten_words _ (fun w mem => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
      exact U256.length_toBytes v),
      List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt within)]
  unfold cdWord
  rw [LiquidityCallData.word_at params short split (U256.length_toBytes word)
    (by rw [headLen]; exact U256.toNat_toU256_of_lt (by have := i.isLt; omega)),
    U256.toU256_toBytes]
  rfl

private theorem filed_slot_word (w : World) {pfx : Nat} {pid : U256}
    (pidEq : wordOf (pfx * 2 ^ 56) = pid.toBytes) (j : Nat) (hj : j < 3) :
    sload Posm.addr w (hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) j) =
      (Posm.word w (keccakTwoWords pid 10 + j.toU256)).toNat := by
  have preEq : mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase = pairPre pid 10 := by
    rw [mapPre, pidEq]
    rfl
  rw [preEq, ← keccakTwoWords_add_toNat pid 10 (by omega : j < 2 ^ 256), sload, Jaune.toU256_toNat,
    Posm.word]

private theorem filedUnder_words (w : World) {pfx : Nat} {pid : U256}
    (pidEq : wordOf (pfx * 2 ^ 56) = pid.toBytes) :
    let w0 := (Posm.word w (keccakTwoWords pid 10)).toNat
    let w1 := (Posm.word w (keccakTwoWords pid 10 + 1)).toNat
    let w2 := (Posm.word w (keccakTwoWords pid 10 + 2)).toNat
    filedUnder w pfx =
      ⟨wordAddr w0, wordAddr w1, ⟨bits w1 160 24, Nat.mod_lt _ (Nat.two_pow_pos 24)⟩,
        TickIndex.ofInt (Blanc.CL.wrapI 24 (bits w1 184 24)), wordAddr w2⟩ := by
  have off (j : Nat) : (hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) 0 + j) % 2 ^ 256 =
      hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) j := by
    unfold hashSlot
    rw [Nat.add_zero, Nat.mod_add_mod]
  let slot := fun j => hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) j
  have h0 : sload Posm.addr w (slot 0) = (Posm.word w (keccakTwoWords pid 10)).toNat := by
    simpa only [add_natZero] using filed_slot_word w pidEq 0 (by decide)
  have h1 : sload Posm.addr w ((slot 0 + 1) % 2 ^ 256) =
      (Posm.word w (keccakTwoWords pid 10 + 1)).toNat := by
    rw [show (slot 0 + 1) % 2 ^ 256 = slot 1 from off 1]
    simpa only [show (1 : Nat).toU256 = (1 : U256) by decide] using filed_slot_word w pidEq 1 (by decide)
  have h2 : sload Posm.addr w ((slot 0 + 2) % 2 ^ 256) =
      (Posm.word w (keccakTwoWords pid 10 + 2)).toNat := by
    rw [show (slot 0 + 2) % 2 ^ 256 = slot 2 from off 2]
    simpa only [show (2 : Nat).toU256 = (2 : U256) by decide] using filed_slot_word w pidEq 2 (by decide)
  simp only [filedUnder, Posm.decodeKey, ← h0, ← h1, ← h2, slot]

theorem tickOf_wrapped (v : Int) :
    TickIndex.ofInt (Blanc.CL.wrapI 24 v) = TickIndex.ofInt v := by
  apply Subtype.ext
  exact Blanc.CL.wrapI_of_inI (by decide) (Blanc.CL.wrapI_inI (by decide) v)

private theorem tickOf_nonzero {b : Nat} (lt : b < 2 ^ 24) (ne : b ≠ 0) :
    (TickIndex.ofInt (b : Int) : Int) ≠ 0 := by
  intro zero
  have h : Blanc.CL.wrapI 24 (b : Int) = 0 := by
    simpa only [TickIndex.ofInt] using zero
  unfold Blanc.CL.wrapI at h
  rw [Int.emod_eq_of_lt (show 0 ≤ (b : Int) by omega) (show (b : Int) < 2 ^ 24 by omega)] at h
  split at h <;> omega

private theorem tickOf_intW_low (t : TickIndex) :
    TickIndex.ofInt ((intW t).toNat % 2 ^ 24 : Nat) = t := by
  simpa only [bits, Nat.pow_zero, Nat.div_one, intW] using ofInt_bits_intWord t

private theorem addr_of_low {n m : Nat} (eq : n % 2 ^ 160 = m % 2 ^ 160) :
    wordAddr n = wordAddr m := by
  unfold wordAddr bits
  rw [Nat.pow_zero, Nat.div_one, Nat.div_one, eq]

theorem ReadMintWrites.at_call {F : Frame.Run.Node} {a0 a6 T I : U256} {W V X : World}
    (reads : ReadMintWrites F a0 a6 T I W V) (same : ∀ k, Posm.word X k = Posm.word V k) :
    ReadMintWrites F a0 a6 T I W X := by
  constructor
  · rw [Posm.info_eq, same, ← Posm.info_eq]
    exact reads.info
  · rw [Lp.owner_eq, same, ← Lp.owner_eq]
    exact reads.owner
  · simpa only [same] using reads.filed

private theorem mintOwner {F x y z : Frame.Run.Node} {p a6 T I : U256}
    {owner : Address} (frame : PosmFrame F)
    (values : MintPostWalk.CallValues F x y z p a6 T I)
    (raw : mintRecipientInput F.start.context.calldata p = owner.toU256) :
    wordAddr a6.toNat =
      (if owner = 1 then locker (nodeWorldN x) else if owner = 2 then Posm.addr else owner) := by
  have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have mask : (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) = addrMask :=
    by decide +kernel
  have tag : owner.toU256.and addrMask = owner.toU256 := by
    rw [and_mask160, toAddress_toU256]
  have one : owner.toU256 = Bytes.toU256 [1] ↔ owner = 1 := by
    constructor
    · intro h
      apply Address.toU256_inj
      exact h.trans (by decide +kernel)
    · rintro rfl
      decide +kernel
  have two : owner.toU256 = Bytes.toU256 [2] ↔ owner = 2 := by
    constructor
    · intro h
      apply Address.toU256_inj
      exact h.trans (by decide +kernel)
    · rintro rfl
      decide +kernel
  simp only [values.recipient, raw, mintRecipientWord, mask, tag, one, two, recip]
  by_cases sent : owner = 1
  · simp only [sent, ite_true]
    unfold locker nodeWorldN tload lockOf
    rw [values.transient, show Posm.lockSlot.toU256 = lockKey by decide +kernel]
  · by_cases self : owner = 2
    · simp only [ite_eq_right sent, ite_eq_left self, wordAddr_addrWord_toNat]
    · simp only [ite_eq_right sent, ite_eq_right self, wordAddr_addrWord_toNat]

/-- The key test can be made before filing or at the call. In the branch that
keeps the filed words, the two tests read the same key. -/
theorem read_filed_key_either {F : Frame.Run.Node} {p a6 T I : U256} {W X : World} {key : PoolKey}
    {lo hi : TickIndex} {owner : Address} (reads : ReadMintWrites F p a6 T I W X)
    (name : bits I.toNat 56 200 = bits key.id 56 200)
    (c0 : cdWord F.start.context.calldata p = key.currency0.toU256)
    (c1 : cdWord F.start.context.calldata (p + 32) = key.currency1.toU256)
    (fee : cdWord F.start.context.calldata (p + 64) = (key.fee : Nat).toU256)
    (spacing : cdWord F.start.context.calldata (p + 96) = intW key.tickSpacing)
    (hook : cdWord F.start.context.calldata (p + 128) = key.hooks.toU256)
    (named : (Addition.mint key lo hi owner).KeyFiledAsNamed W ∨
      (Addition.mint key lo hi owner).KeyFiledAsNamed X) :
    filedUnder X (bits key.id 56 200) = key := by
  obtain ⟨pid, pidEq, _, branch⟩ := reads.filed
  rw [name] at pidEq
  rcases branch with ⟨nonzero, prev⟩ | ⟨r0, r1, rFee, rSpace, rHook⟩
  · have same : filedUnder X (bits key.id 56 200) = filedUnder W (bits key.id 56 200) := by
      apply filedUnder_eq_of_slots
      intro j lt
      rw [filed_slot_word X pidEq j lt, filed_slot_word W pidEq j lt, prev j lt]
    have atCall : (filedUnder X (bits key.id 56 200)).tickSpacing.val = 0 ∨
        filedUnder X (bits key.id 56 200) = key := by
      rcases named with before | after
      · rw [same]
        exact before
      · exact after
    rcases atCall with zero | equal
    · exact False.elim (by
        apply tickOf_nonzero (Nat.mod_lt _ (by decide)) nonzero
        rw [filedUnder_words X pidEq, tickOf_wrapped] at zero
        exact zero)
    · exact equal
  · rw [c0] at r0
    rw [c1] at r1
    rw [fee] at rFee
    rw [spacing] at rSpace
    rw [hook] at rHook
    rw [filedUnder_words X pidEq]
    rw [addr_of_low r0, addr_of_low r1, addr_of_low rHook, wordAddr_addrWord_toNat,
      wordAddr_addrWord_toNat, wordAddr_addrWord_toNat, tickOf_wrapped]
    have feeExact : bits (Posm.word X (keccakTwoWords pid 10 + 1)).toNat 160 24 = key.fee.val := by
      unfold bits
      rw [rFee, U256.toNat_toU256_of_lt (Nat.lt_trans key.fee.isLt (by decide)), Nat.mod_eq_of_lt key.fee.isLt]
    have spacingExact : TickIndex.ofInt (bits (Posm.word X (keccakTwoWords pid 10 + 1)).toNat 184 24 : Nat) =
        key.tickSpacing := by
      unfold bits
      rw [rSpace]
      exact tickOf_intW_low key.tickSpacing
    obtain ⟨k0, k1, kFee, kSpace, kHook⟩ := key
    rw [spacingExact]
    congr 1
    exact Fin.ext feeExact

theorem read_filed_key {F : Frame.Run.Node} {p a6 T I : U256} {W X : World} {key : PoolKey}
    {lo hi : TickIndex} {owner : Address} (reads : ReadMintWrites F p a6 T I W X)
    (name : bits I.toNat 56 200 = bits key.id 56 200)
    (c0 : cdWord F.start.context.calldata p = key.currency0.toU256)
    (c1 : cdWord F.start.context.calldata (p + 32) = key.currency1.toU256)
    (fee : cdWord F.start.context.calldata (p + 64) = (key.fee : Nat).toU256)
    (spacing : cdWord F.start.context.calldata (p + 96) = intW key.tickSpacing)
    (hook : cdWord F.start.context.calldata (p + 128) = key.hooks.toU256)
    (named : (Addition.mint key lo hi owner).KeyFiledAsNamed W) :
    filedUnder X (bits key.id 56 200) = key :=
  read_filed_key_either reads name c0 c1 fee spacing hook (.inl named)

/-- In a finished mint request, the stores before the liquidity call give the token's named
pool-id prefix and mapped owner. If the named key was filed or the prefix was empty when the
mint began storing, the record names the requested key and range. -/
theorem mintAtCallPosition {F : Frame.Run.Node} (pay : Payment) (key : PoolKey) (lo hi : TickIndex)
    (owner : Address) (ask : AddAsk) (frame : PosmFrame F) (sized : FrameSized F)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (apart : PosmPreApart (ownHashes F)) (settles : pay.Settles)
    (data : F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∨
      F.start.context.calldata =
        callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) (finished : Frame.rawFinished F.exit = true) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      ∃ (pre : List Frame.Run.Node) (y : Frame.Run.Node),
        pre ++ Frame.Run.spine y.run = Frame.Run.spine F.run ∧ (∀ w ∈ pre, ¬ IsSStoreNode w) ∧
        bits (Posm.info (nodeWorldN x) (nextPositionNumber (nodeWorldN y))) 56 200 = bits key.id 56 200 ∧
        Lp.owner (nodeWorldN x) (nextPositionNumber (nodeWorldN y)) =
          (if owner = 1 then locker (nodeWorldN x) else if owner = 2 then Posm.addr else owner) ∧
        ((Addition.mint key lo hi owner).KeyFiledAsNamed (nodeWorldN y) →
          Lp.position (nodeWorldN x) (nextPositionNumber (nodeWorldN y)) =
            ⟨key, Posm.addr, lo, hi, nextPositionNumber (nodeWorldN y)⟩) := by
  intro x hx s spawn sel
  obtain ⟨y, z, p, a6, T, I, params, values⟩ :=
    request_mintValues frame sized coded settles rfl data short finished x hx s spawn sel
  have wo := mintWord_eq (key := key) (lo := lo) (hi := hi) (owner := owner) (ask := ask) params short
  have c0 : cdWord F.start.context.calldata p = key.currency0.toU256 := by
    have this := wo 0
    rw [show (32 * (0 : Fin 11).val).toU256 = (0 : Nat).toU256 from by decide, add_natZero] at this
    exact this
  have c1 : cdWord F.start.context.calldata (p + 32) = key.currency1.toU256 := wo 1
  have c2 : cdWord F.start.context.calldata (p + 64) = (key.fee : Nat).toU256 := wo 2
  have c3 : cdWord F.start.context.calldata (p + 96) = intW key.tickSpacing := wo 3
  have c4 : cdWord F.start.context.calldata (p + 128) = key.hooks.toU256 := wo 4
  have c5 : cdWord F.start.context.calldata (p + Bytes.toU256 [160]) = intW lo := wo 5
  have c6 : cdWord F.start.context.calldata (p + Bytes.toU256 [192]) = intW hi := wo 6
  have raw : mintRecipientInput F.start.context.calldata p = owner.toU256 := wo 10
  have keyBytes : keyCdBytes F.start.context.calldata p = key.idPre := by
    unfold keyCdBytes
    rw [show Bytes.toU256 [32] = (32 : U256) by decide, show Bytes.toU256 [64] = (64 : U256) by decide,
      show Bytes.toU256 [96] = (96 : U256) by decide, show Bytes.toU256 [128] = (128 : U256) by decide,
      c0, c1, c2, c3, c4, intW_toBytes]
    simp only [PoolKey.idPre, addrWord, wordOf, List.append_assoc]
  have name : bits I.toNat 56 200 = bits key.id 56 200 := by
    have h := values.key
    rw [keyBytes] at h
    exact congrArg (fun n : Nat => n % 2 ^ 200) h
  have token : nextPositionNumber (nodeWorldN y) = T :=
    (MintAtCallRequest.nextPositionNumber_eq frame _).trans values.token
  have same : ∀ k, Posm.word (nodeWorldN x) k = Posm.word (nodeWorldN z) k := by
    intro k
    have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
    rw [Posm.word, Posm.word, ← recip]
    exact values.storage k
  have reads : ReadMintWrites F p a6 T I (nodeWorldN y) (nodeWorldN x) :=
    ReadMintWrites.at_call (readMintWrites frame apart values.seen2 values.writes) same
  obtain ⟨pre, eq, noStore⟩ := values.first
  refine ⟨pre, y, eq, noStore, ?_, ?_, ?_⟩
  · rw [token, reads.info]
    exact name
  · rw [token, reads.owner]
    exact mintOwner frame values raw
  · intro filed
    rw [token]
    have pool := read_filed_key reads name c0 c1 c2 c3 c4 filed
    have loRead : TickIndex.ofInt (bits I.toNat 8 24 : Nat) = lo := by
      have t := values.ticks.1
      rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow, c5] at t
      unfold bits
      rw [show (Bytes.toU256 [8]).toNat = 8 from rfl] at t
      rw [t]
      exact tickOf_intW_low lo
    have hiRead : TickIndex.ofInt (bits I.toNat 32 24 : Nat) = hi := by
      have t := values.ticks.2
      rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow, c6] at t
      unfold bits
      rw [show (Bytes.toU256 [32]).toNat = 32 from rfl] at t
      rw [t]
      exact tickOf_intW_low hi
    simp only [Lp.position, Posm.decodePosition, Lp.poolKey, reads.info, name, pool, tickOf_wrapped, loRead, hiRead]

end Blanc.V4.Proof
