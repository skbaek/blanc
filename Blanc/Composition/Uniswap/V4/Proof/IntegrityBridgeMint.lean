import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerMintCall
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerMintDeltas
import Blanc.Composition.Uniswap.V4.Proof.IntegrityBurnBridge

/-!
# Row B2f: from the mint's walk to the interface's clauses

Goal `blanc-uniswap-line-v1`, D14, row B2f, family B (mint). The mint's walk
(`HandlerMintCall.mintSpec`) proves, of each store, `MintStore`, and of its call to the manager, an
obligation `C` at the call's node `x` given the `ALREADY_MINTED` check's node `g` (`MintAt`: the
token's owner word reads zero there) and only static calls from `g` to `x`. This module turns
those into the interface's terms:

* `mint_checked`: the check's node gives `CheckedBefore F x (Unminted t)`.
* `mint_hCall`: the walk's `hCall` for `HandlerCallRule` (the minting's disjunct).
* `MintStoreClauses`, `mintStore_clauses`: each store of the mint meets `PosmFrameStores`' clause
  for the word it hits, in the minting's disjunct (the owner and record words after the check
  that the token has no owner, the record's pool-id bits those of the key the frame hashed; the
  three filed words after the check that the tick spacing filed reads zero), and hits neither the
  approval, operator nor subscriber words.
* `mintDeltas_spec`: `mintFromDeltas` (action `0x05`, `HandlerMintDeltas.mintDeltasSpec`) meets
  the handler spec with stores `MintStore` (so `mintStore_clauses` applies unchanged) and calls
  `HandlerCallRule` (its manager reads by `handlerCallRule_sendsSafe`, its `modifyLiquidity` call
  by `mint_hCall`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintAt FiledPrefix MintStore MintPrefix)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (hashed word)

private theorem unminted_of_mintAt {F g : Frame.Run.Node} {t : U256}
    (frame : PosmFrame F) (mint : MintAt F g t) : Unminted t (nodeWorldN g) := by
  show Lp.owner (nodeWorldN g) t = 0
  rw [Lp.owner_eq]
  unfold Posm.word nodeWorldN
  rw [← beq_iff_eq.mp frame.runsAs]
  exact mint.2

/-- **The mint's call is checked before**: at the check's node `g` the token has no owner, and from
`g` to `x` only static calls lie. -/
theorem mint_checked {F g x : Frame.Run.Node} {T : U256} (frame : PosmFrame F) (mint : MintAt F g T)
    (loc : Frame.Run.spine g.run <:+ Frame.Run.spine F.run) (pre : StaticPrefix g x) :
    CheckedBefore F x (Unminted T) := by
  exact ⟨g, ⟨loc.subset (spine_self_mem g), pre.mem⟩, quietUpto_of_staticPrefix pre,
    unminted_of_mintAt frame mint⟩

/-- **Mint's `hCall` for the rule** (`HandlerMintCall.mintSpec`'s obligation at the call to the
manager): a spawn after the `ALREADY_MINTED` check's node for `T` with only static calls between,
with the selector of `modifyLiquidity` and `T` as word 8, meets `HandlerCallRule`. -/
theorem mint_hCall {F : Frame.Run.Node} (frame : PosmFrame F) :
    ∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = T.toNat → HandlerCallRule F x s := by
  intro g T x s mint _ loc pre _ sel salt
  refine ⟨by rw [sel]; exact selModifyLiquidity_ne_unlock, fun t _ salt' => Or.inr ?_⟩
  have same : t = T := U256.toNat_inj _ _ (salt'.symm.trans salt)
  subst same
  exact mint_checked frame mint loc pre

/-! ### The mint's stores -/

/-- A filing store belongs to a sequence for a single pool id. The first node still
sees zero tick spacing. Keeping the prefix lets the mint carry use its exact indices. -/
def FiledCheck (F w : Frame.Run.Node) (ref : World) (t : U256) : Prop :=
  ∃ g pid, Posm.poolKeyPre ref t = pairPre pid 10 ∧ Unfiled ref t (nodeWorldN g) ∧
    Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧ FiledPrefix pid g w

theorem FiledCheck.checkedBefore {F w : Frame.Run.Node} {ref : World} {t : U256}
    (h : FiledCheck F w ref t) : CheckedBefore F w (Unfiled ref t) := by
  obtain ⟨g, _, _, zero, loc, pre⟩ := h
  exact ⟨g, ⟨loc.subset (spine_self_mem g), pre.static.mem⟩, quietUpto_of_staticPrefix pre.static, zero⟩

/-- The unminted check and the whole path of intervening stores. -/
def MintCheck (F w : Frame.Run.Node) (t : U256) : Prop :=
  ∃ g, Unminted t (nodeWorldN g) ∧ Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧
    MintPrefix F t g w

theorem MintCheck.checkedBefore {F w : Frame.Run.Node} {t : U256} (h : MintCheck F w t) :
    CheckedBefore F w (Unminted t) := by
  obtain ⟨g, zero, loc, path⟩ := h
  have pre := Blanc.Lift.UniswapV4.PositionManager.HandlerMint.MintPrefix.static path
  exact ⟨g, ⟨loc.subset (spine_self_mem g), pre.mem⟩, quietUpto_of_staticPrefix pre, zero⟩

private theorem mint_path {F g w : Frame.Run.Node} {t : U256}
    (frame : PosmFrame F) (mint : MintAt F g t)
    (loc : Frame.Run.spine g.run <:+ Frame.Run.spine F.run) (path : MintPrefix F t g w) :
    MintCheck F w t := by
  exact ⟨g, unminted_of_mintAt frame mint, loc, path⟩

/-- **The stores' clauses for one store of the mint**: what `PosmFrameStores` asks of a store `w`
of the frame to each watched word of `t`, in the disjunct a minting proves, or refuted (the
approval, operator and subscriber words are not the mint's). -/
structure MintStoreClauses (F : Frame.Run.Node) (ref : World) (t : U256) (a : Address)
    (w : Frame.Run.Node) : Prop where
  ownerPath : StoreTo F w (tokenSlot t Posm.ownerOfBase) → MintCheck F w t
  approved : ¬ StoreTo F w (tokenSlot t Posm.approvedBase)
  operator : ¬ StoreTo F w (operatorSlot (Lp.owner ref t) a)
  subscriber : ¬ StoreTo F w (tokenSlot t Posm.subscriberBase)
  infoWithPath : StoreTo F w (tokenSlot t Posm.infoBase) → MintCheck F w t ∧ RecordOfHashedKey F w
  filed : ∀ j < 3, StoreTo F w (filedSlot ref t j) → FiledCheck F w ref t

namespace MintStoreClauses

variable {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}

theorem owner (m : MintStoreClauses F ref t a w) (s : StoreTo F w (tokenSlot t Posm.ownerOfBase)) :
    CheckedBefore F w (Unminted t) := (m.ownerPath s).checkedBefore

theorem infoPath (m : MintStoreClauses F ref t a w) (s : StoreTo F w (tokenSlot t Posm.infoBase)) :
    MintCheck F w t := (m.infoWithPath s).1

theorem info (m : MintStoreClauses F ref t a w) (s : StoreTo F w (tokenSlot t Posm.infoBase)) :
    CheckedBefore F w (Unminted t) ∧ RecordOfHashedKey F w :=
  ⟨(m.infoPath s).checkedBefore, (m.infoWithPath s).2⟩

end MintStoreClauses

/-- A word plus a small offset is the hashed slot at that offset. -/
theorem keccakTwoWords_add_toNat (k b : U256) {j : Nat} (hj : j < 2 ^ 256) :
    (keccakTwoWords k b + j.toU256).toNat = hashSlot (pairPre k b) j := by
  rw [U256.toNat_add, U256.toNat_toU256_of_lt hj, ← pairPre_zero, Nat.lowBits_eq]
  unfold hashSlot
  rw [Nat.mod_add_mod, Nat.add_zero]

/-- **Every watched preimage of `t`** (`watchedPre`'s listed part), as membership facts. -/
theorem mem_watched {ref : World} {t : U256} {a : Address} :
    Posm.tokenPre t Posm.ownerOfBase ∈ watchedPre ref t a ∧
      Posm.tokenPre t Posm.approvedBase ∈ watchedPre ref t a ∧
      Posm.tokenPre t Posm.subscriberBase ∈ watchedPre ref t a ∧
      Posm.tokenPre t Posm.infoBase ∈ watchedPre ref t a ∧
      Posm.operatorInnerPre (Lp.owner ref t) ∈ watchedPre ref t a ∧
      Posm.operatorPre (Lp.owner ref t) a ∈ watchedPre ref t a ∧
      Posm.poolKeyPre ref t ∈ watchedPre ref t a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine List.mem_append_left _ ?_ <;>
    simp only [Posm.listedPre, Posm.tokenPreimages, List.mem_cons, true_or, or_true]

/-- **A store at offset `i` of a pair the frame hashed** (`Keyed`): the key of `w` is the slot at
offset `i` of `pairPre src sb`, which the frame hashed. -/
def Keyed (F w : Frame.Run.Node) (src sb : U256) (i : Nat) : Prop :=
  i ∈ slotOffsets ∧ pairPre src sb ∈ ownHashes F ∧ (SStoreKey w).toNat = hashSlot (pairPre src sb) i

section

variable {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}

/-- A keyed store to a hashed slot of a watched preimage: the preimages and the offsets agree. -/
theorem Keyed.align (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {src sb : U256}
    {i j : Nat} {pre : Bytes} (kd : Keyed F w src sb i) (oj : j ∈ slotOffsets)
    (watch : pre ∈ watchedPre ref t a) (store : StoreTo F w (hashSlot pre j)) : pairPre src sb = pre ∧ i = j :=
  apart.1 _ (List.mem_append_left _ kd.2.1) _ (List.mem_append_right _ watch) i kd.1 j oj
    (kd.2.2.symm.trans store.2.2)

/-- A keyed store with base `sb` is not to a token word of another base. -/
theorem Keyed.not_token (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {src sb : U256}
    {i base : Nat} (kd : Keyed F w src sb i) (watch : Posm.tokenPre t base ∈ watchedPre ref t a)
    (ne : sb ≠ base.toU256) : ¬ StoreTo F w (tokenSlot t base) := by
  intro store
  have same := (kd.align apart zeroOffset watch store).1
  rw [Posm.tokenPre_eq] at same
  exact ne (pairPre_eq same).2

/-- A keyed store to the token word of its own base is keyed by that token. -/
theorem Keyed.token (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {src : U256}
    {i base : Nat} (kd : Keyed F w src base.toU256 i) (watch : Posm.tokenPre t base ∈ watchedPre ref t a)
    (store : StoreTo F w (tokenSlot t base)) : src = t := by
  have same := (kd.align apart zeroOffset watch store).1
  rw [Posm.tokenPre_eq] at same
  exact (pairPre_eq same).1

/-- A keyed store with a small base is not to the operator word of the owner for `a`. -/
theorem Keyed.not_operator (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {src sb : U256}
    {i : Nat} (kd : Keyed F w src sb i) (small : sb.toNat < Posm.plainSlots) :
    ¬ StoreTo F w (operatorSlot (Lp.owner ref t) a) := by
  intro store
  have outer : Posm.operatorPre (Lp.owner ref t) a =
      pairPre a.toU256 (keccakTwoWords (Lp.owner ref t).toU256 5) := by
    unfold Posm.operatorPre Posm.operatorInnerPre mapPre addrWord pairPre keccakN keccakTwoWords keccakBytes
    rw [Blanc.Lift.UniswapV4.PoolManager.wordOf_toNat]
    rfl
  have same := (kd.align apart zeroOffset mem_watched.2.2.2.2.2.1 store).1
  rw [outer] at same
  have inner : hashSlot (pairPre (Lp.owner ref t).toU256 5) 0 = sb.toNat := by
    rw [pairPre_zero, (pairPre_eq same).2]
  exact apart.2 _ (List.mem_append_right _ mem_watched.2.2.2.2.1) 0 zeroOffset _ small inner

/-- A keyed store with a base other than `10` is not to a word of the filed key. -/
theorem Keyed.not_filed (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {src sb : U256}
    {i : Nat} (kd : Keyed F w src sb i) (ne : sb ≠ 10) : ∀ j < 3, ¬ StoreTo F w (filedSlot ref t j) := by
  intro j bound store
  have same := (kd.align apart (List.mem_append_left _ (List.mem_range.mpr (by omega)))
    mem_watched.2.2.2.2.2.2 store).1
  have keyEq : Posm.poolKeyPre ref t = pairPre (bits (Posm.info ref t) 56 200 * 2 ^ 56).toU256 10 := rfl
  rw [keyEq] at same
  exact ne (pairPre_eq same).2

/-- A store to a plain slot is not to a hashed slot of a watched preimage. -/
theorem plain_not_hashed (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {n j : Nat}
    {pre : Bytes} (key : (SStoreKey w).toNat = n) (small : n < Posm.plainSlots)
    (watch : pre ∈ watchedPre ref t a) (oj : j ∈ slotOffsets) : ¬ StoreTo F w (hashSlot pre j) :=
  fun store => apart.2 _ (List.mem_append_right _ watch) j oj n small (store.2.2.symm.trans key)

end

/-- **The mint's stores meet the stores' clauses** (`MintStore`: `nextTokenId`; a balance word; after
the `ALREADY_MINTED` check, the owner word, or the record word with the hashed key's pool-id bits;
after the filing check, the three filed words). -/
theorem mintStore_clauses {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (frame : PosmFrame F) (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (store : MintStore F w) : MintStoreClauses F ref t a w := by
  obtain ⟨wOwner, wApproved, wSub, wInfo, -, -, wFiled⟩ := (mem_watched : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    Posm.poolKeyPre ref t ∈ watchedPre ref t a)
  rcases store with key | ⟨k, seen, key⟩ |
      ⟨g, tok, mint, loc, pre, ⟨seen, key⟩ | ⟨seen, key, h, pre', inF, inH, hashedH, len, val, -⟩⟩ |
      ⟨g, pid, j, file, loc, pre, hj, key⟩
  · have key8 : (SStoreKey w).toNat = 8 := by rw [key]; rfl
    have small : 8 < Posm.plainSlots := by decide
    exact ⟨fun s => (plain_not_hashed apart key8 small wOwner zeroOffset s).elim,
      plain_not_hashed apart key8 small wApproved zeroOffset,
      plain_not_hashed apart key8 small mem_watched.2.2.2.2.2.1 zeroOffset,
      plain_not_hashed apart key8 small wSub zeroOffset,
      fun s => (plain_not_hashed apart key8 small wInfo zeroOffset s).elim,
      fun j bound s => (plain_not_hashed apart key8 small wFiled
        (List.mem_append_left _ (List.mem_range.mpr (by omega))) s).elim⟩
  · have kd : Keyed F w k 3 0 := ⟨zeroOffset, seen, by rw [key, pairPre_zero]⟩
    exact ⟨fun s => (kd.not_token apart wOwner (by decide) s).elim, kd.not_token apart wApproved (by decide),
      kd.not_operator apart (by decide), kd.not_token apart wSub (by decide),
      fun s => (kd.not_token apart wInfo (by decide) s).elim,
      fun j bound s => (kd.not_filed apart (by decide) j bound s).elim⟩
  · have kd : Keyed F w tok (Posm.ownerOfBase.toU256) 0 := ⟨zeroOffset, seen, by rw [key, pairPre_zero]; rfl⟩
    refine ⟨fun s => ?_, kd.not_token apart wApproved (by decide), kd.not_operator apart (by decide),
      kd.not_token apart wSub (by decide), fun s => (kd.not_token apart wInfo (by decide) s).elim,
      fun j bound s => (kd.not_filed apart (by decide) j bound s).elim⟩
    obtain rfl := kd.token apart wOwner s
    exact mint_path frame mint loc pre
  · have kd : Keyed F w tok (Posm.infoBase.toU256) 0 := ⟨zeroOffset, seen, by rw [key, pairPre_zero]; rfl⟩
    refine ⟨fun s => (kd.not_token apart wOwner (by decide) s).elim, kd.not_token apart wApproved (by decide),
      kd.not_operator apart (by decide), kd.not_token apart wSub (by decide), fun s => ?_,
      fun j bound s => (kd.not_filed apart (by decide) j bound s).elim⟩
    obtain rfl := kd.token apart wInfo s
    exact ⟨mint_path frame mint loc pre, h, pre', ⟨inF, inH⟩, hashedH, len, val⟩
  · have kd : Keyed F w pid 10 j := ⟨List.mem_append_left _ (List.mem_range.mpr (by omega)), file.2.1,
      by rw [key, keccakTwoWords_add_toNat _ _ (by omega)]⟩
    refine ⟨fun s => (kd.not_token apart wOwner (by decide) s).elim, kd.not_token apart wApproved (by decide),
      kd.not_operator apart (by decide), kd.not_token apart wSub (by decide),
      fun s => (kd.not_token apart wInfo (by decide) s).elim, fun j' bound s => ?_⟩
    have al := kd.align apart (List.mem_append_left _ (List.mem_range.mpr (by omega))) wFiled s
    have keyEq : Posm.poolKeyPre ref t = pairPre pid 10 := al.1.symm
    refine ⟨g, pid, keyEq, ?_, loc, pre⟩
    show bits (sload Posm.addr (nodeWorldN g) (filedSlot ref t 1)) 184 24 = 0
    unfold filedSlot sload bits nodeWorldN
    rw [keyEq, ← keccakTwoWords_add_toNat _ _ (by decide), toU256_toNat, ← beq_iff_eq.mp frame.runsAs]
    exact file.2.2

/-- **`mintFromDeltas` meets the handler spec in the interface's terms**: every store of the
handler is a `MintStore` (whose clauses `mintStore_clauses` gives) and every spawn meets
`HandlerCallRule`: the manager reads' data begin with `0x1e` or `0xf1`, and the
`modifyLiquidity` call is the mint body's, checked by `mint_hCall`. -/
theorem mintDeltas_spec {F : Frame.Run.Node} (frame : PosmFrame F)
    (rules : F.start.context.block.rules.stateGas = none) :
    Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.HandlerSpec F (MintStore F) (HandlerCallRule F)
      Blanc.Lift.UniswapV4.PositionManager.t_4543_c270 8 :=
  Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas.mintDeltasSpec rules (fun _ h => h)
    handlerCallRule_sendsSafe (mint_hCall frame)

end Blanc.V4.Proof
