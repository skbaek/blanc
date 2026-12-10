import Blanc.Uniswap.V4.Proof.WithdrawalUnlockGas
import Blanc.Lift.UniswapV4.PositionManager.GasCallbackReply
import Blanc.Lift.UniswapV4.PoolManager.UnlockReturn
import Blanc.Lift.WordSigned

/-!
# W12: a withdrawal request reaches the manager's `modifyLiquidity` with a bounded grant

The third frame of a withdrawal. The position manager entered by the manager with the call data
of `unlockCallback(bytes)` on the request's two actions (`Lp.callbackCalldata`, what
`Lp.withdrawal_opens_callback`'s child carries), on the world that frame is entered from
(`Lp.callbackWorld W a`: the request's sender `a` in the position manager's lock), with at least
`23971` gas, reaches its `CALL` of the manager's `modifyLiquidity` at pc `0x5791` after at most
`21371` gas of its own code, every storage read priced cold, and opens the child with at least
`except64th (g − 23971)` (`Lp.callback_opens_modify`). The walk is `GasCallback.to_modify_call_paid`;
this module discharges what it asks:

* of the frame (`GasCallback.Req`), from the call data's concrete shape: it is the selector and
  twenty words (`Lp.callbackWords`), of which only the token, the amount, the two currencies and
  the recipient vary (`Lp.callback_req`);
* of the world (`GasCallback.Reads`): the lock's word is the sender, and the storage words are
  the position manager's own, at the slots its bytecode hashes (`Lp.vals`, `Lp.callback_reads`);
* of the tests the path makes, from `Withdrawal.lean`'s vocabulary: `Lp.ApprovedOrOwner W a t`
  (`Lp.Eligible.side`) says the token has an owner and selects which of the three approval paths
  is walked (`Lp.callback_case`); `x ≤ Lp.liquidity W t` (`Lp.Eligible.part`) bounds the amount
  below `2^128`, so the cast to a signed word and the negation do not revert
  (`Lp.callback_facts`).

Composed with the first two frames (`Lp.withdrawal_opens_modify`): a withdrawal request with at
least `32744` gas reaches the entry of the manager's `modifyLiquidity` with at least
`except64th (except64th (except64th (G − 4258) − 3690) − 23971)` gas, three sixty-fourths
withheld, one at each `CALL`; `23971 = 21371 + 2600` is the callback's own code with its seven
storage reads priced cold (the operator's path; the owner's is `14619`, the approved address's
`16829`) and its `CALL`'s account access priced cold.

The child's call data is `Lp.modifyCalldata W t x`: the selector of `modifyLiquidity`, the pool
key and the range as the position manager's storage words give them (masked and sign-extended as
its bytecode does), the liquidity delta `−x`, the token as salt, and empty hook data.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (lockKey managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback

/-! ### Words of a byte string that is a list of words -/

/-- The bytes of a list of words. -/
def wordsBytes : List U256 → Bytes
  | [] => []
  | w :: ws => w.toBytes ++ wordsBytes ws

/-- The window just after the first of three lists, as long as the second, reads the second. -/
theorem sliceD_mid {A B C : Bytes} {m n : Nat} (hA : A.length = m) (hB : B.length = n)
    (d : UInt8) : (A ++ (B ++ C)).sliceD m n d = B := by
  rw [← List.append_assoc, sliceD_append_left (by rw [List.length_append, hA, hB]) d]
  exact sliceD_append_right hA hB d

/-- The `k`-th word after a prefix, read as `CALLDATALOAD` reads it. -/
theorem wordsBytes_word (pre : Bytes) : ∀ (ws : List U256) (k : Nat) (w : U256),
    ws[k]? = some w →
      Bytes.toU256 ((pre ++ wordsBytes ws).sliceD (pre.length + 32 * k) 32 0) = w
  | [], k, w, h => by cases h
  | a :: ws, 0, w, h => by
    obtain rfl : a = w := Option.some.inj h
    unfold wordsBytes
    rw [Nat.mul_zero, Nat.add_zero, sliceD_mid rfl (U256.length_toBytes _) 0,
      U256.toU256_toBytes]
  | a :: ws, k + 1, w, h => by
    have ih := wordsBytes_word (pre ++ a.toBytes) ws k w h
    rw [List.length_append, U256.length_toBytes, List.append_assoc] at ih
    unfold wordsBytes
    rw [show pre.length + 32 * (k + 1) = pre.length + 32 + 32 * k by omega]
    exact ih

/-! ### The `unlockCallback` call data's shape -/

/-- **The twenty words of the `unlockCallback` call data after its selector**: the offset `0x20`
and the length `0x240` of the `bytes` argument; the offsets `0x40` and `0x80` of the actions and
of their parameters; the two actions (`0x01`, `0x11`); the two parameters' offsets; the decrease's
parameters (the token, the amount, two minima of zero, empty hook data); and the take's (the two
currencies and the recipient). -/
def Lp.callbackWords (t : U256) (x : Nat) (c0 c1 r : Address) : List U256 :=
  [0x20, 0x240, 0x40, 0x80, 0x2,
    0x0111000000000000000000000000000000000000000000000000000000000000, 0x2, 0x40, 0x120, 0xc0,
    t, x.toU256, 0x0, 0x0, 0xa0, 0x0, 0x60, c0.toU256, c1.toU256, r.toU256]

/-- The twenty words of `Lp.callbackCalldataWith` after its selector: those of
`Lp.callbackWords`, with the decrease's minima `min0`, `min1` in place of its two zeros. -/
def Lp.callbackWordsWith (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) : List U256 :=
  [0x20, 0x240, 0x40, 0x80, 0x2,
    0x0111000000000000000000000000000000000000000000000000000000000000, 0x2, 0x40, 0x120, 0xc0,
    t, x.toU256, min0.toU256, min1.toU256, 0xa0, 0x0, 0x60, c0.toU256, c1.toU256, r.toU256]

/-- The call data with minima is the selector followed by its twenty words. -/
theorem Lp.callbackCalldataWith_eq (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) :
    Lp.callbackCalldataWith t x min0 min1 c0 c1 r =
      [0x91, 0xdd, 0x73, 0x46] ++ wordsBytes (Lp.callbackWordsWith t x min0 min1 c0 c1 r) := by
  have hw : ∀ n, (wordOf n).length = 32 := fun n => U256.length_toBytes _
  have ha : ∀ a, (addrWord a).length = 32 := fun a => U256.length_toBytes _
  have hd : (Lp.decreaseParamsWith t x min0 min1).length = 192 := by
    unfold Lp.decreaseParamsWith
    simp only [List.length_append, hw]
  have hp : (Lp.takePairParams c0 c1 r).length = 96 := by
    unfold Lp.takePairParams
    simp only [List.length_append, ha]
  unfold Lp.callbackCalldataWith Lp.unlockDataWith Lp.abiBytes
  simp only [hd, hp, hw, Lp.actions, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub, List.replicate_zero,
    List.append_nil]
  rw [show List.drop 28 (wordOf selUnlockCallback) = [0x91, 0xdd, 0x73, 0x46] from by
      decide +kernel]
  unfold Lp.decreaseParamsWith Lp.takePairParams Lp.callbackWordsWith
  simp only [wordsBytes]
  rw [show U256.toBytes 0x0111000000000000000000000000000000000000000000000000000000000000 =
      [1, 17] ++ List.replicate 30 0 from by decide +kernel,
    show wordOf t.toNat = U256.toBytes t from by unfold wordOf; rw [toU256_toNat]]
  simp only [List.append_assoc, List.append_nil]
  rfl

/-- The call data is the selector followed by its twenty words. -/
theorem Lp.callbackCalldata_eq (t : U256) (x : Nat) (c0 c1 r : Address) :
    Lp.callbackCalldata t x c0 c1 r =
      [0x91, 0xdd, 0x73, 0x46] ++ wordsBytes (Lp.callbackWords t x c0 c1 r) :=
  Lp.callbackCalldataWith_eq t x 0 0 c0 c1 r

/-- A word of the call data with minima after the selector. -/
theorem Lp.callback_wordWith (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) (o : U256) (k : Nat)
    (w : U256) (ho : o.toNat = 4 + 32 * k)
    (hk : (Lp.callbackWordsWith t x min0 min1 c0 c1 r)[k]? = some w) :
    Bytes.toU256 ((Lp.callbackCalldataWith t x min0 min1 c0 c1 r).sliceD o.toNat 32 0) = w := by
  rw [Lp.callbackCalldataWith_eq, ho]
  exact wordsBytes_word [0x91, 0xdd, 0x73, 0x46] _ k w hk

/-- A word of the call data after the selector. -/
theorem Lp.callback_word (t : U256) (x : Nat) (c0 c1 r : Address) (o : U256) (k : Nat) (w : U256)
    (ho : o.toNat = 4 + 32 * k) (hk : (Lp.callbackWords t x c0 c1 r)[k]? = some w) :
    Bytes.toU256 ((Lp.callbackCalldata t x c0 c1 r).sliceD o.toNat 32 0) = w :=
  Lp.callback_wordWith t x 0 0 c0 c1 r o k w ho hk


/-! ### The position manager's storage words, and the lock -/

/-- The position manager's storage word at a slot. -/
def Posm.word (W : World) (k : U256) : U256 := (Jaune.State.get W.state Posm.addr).storage.get k

/-- A hashed slot of the position manager, read as its bytecode reads it. -/
theorem Posm.sload_hash (W : World) (pre : Bytes) :
    sload Posm.addr W (hashSlot pre 0) = (Posm.word W (keccakBytes pre)).toNat := by
  unfold sload hashSlot keccakN Posm.word keccakBytes
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _), toU256_toNat]

theorem Posm.tokenPre_eq (t : U256) (b : Nat) :
    Posm.tokenPre t b = t.toBytes ++ b.toU256.toBytes := by
  unfold Posm.tokenPre mapPre wordOf
  rw [toU256_toNat]

/-- The mask of an address, as the bytecode pushes it (`2^160 − 1`). -/
abbrev addrMask : U256 := 0xffffffffffffffffffffffffffffffffffffffff

theorem mask160_lit : addrMask = PoolManager.mask160 := by
  decide +kernel

/-- A word masked to 160 bits is its address. -/
theorem and_mask160 (x : U256) : U256.and x addrMask = x.toAddress.toU256 := by
  rw [mask160_lit]
  exact PoolManager.mask160_and_toAddress_toU256 x

theorem mask160_and (x : U256) : U256.and addrMask x = x.toAddress.toU256 :=
  (WordBits.U256.and_comm _ _).trans (and_mask160 x)

/-- An address's word is unchanged by the mask. -/
theorem and_mask160_addr (a : Address) : U256.and a.toU256 addrMask = a.toU256 := by
  rw [and_mask160, toAddress_toU256]

/-- The token's holder is the address of `_ownerOf[t]`'s word. -/
theorem Lp.owner_eq (W : World) (t : U256) :
    Lp.owner W t = (Posm.word W (keccakTwoWords t 0x2)).toAddress := by
  unfold Lp.owner
  rw [Posm.sload_hash, Posm.tokenPre_eq, PoolManager.wordAddr_eq_toAddress]
  rfl

/-- The address approved for the token is the address of `getApproved[t]`'s word. -/
theorem Lp.approved_eq (W : World) (t : U256) :
    Lp.approved W t = (Posm.word W (keccakTwoWords t 0x4)).toAddress := by
  unfold Lp.approved
  rw [Posm.sload_hash, Posm.tokenPre_eq, PoolManager.wordAddr_eq_toAddress]
  rfl

/-- `a` is an operator of `h`: the low byte of `isApprovedForAll[h][a]`'s word is not zero. -/
theorem Lp.isOperator_iff (W : World) (h a : Address) :
    Lp.IsOperator W h a ↔
      U256.and (Posm.word W (keccakTwoWords a.toU256 (keccakTwoWords h.toU256 0x5))) 0xff ≠ 0 := by
  have hpre : keccakBytes (Posm.operatorPre h a) =
      keccakTwoWords a.toU256 (keccakTwoWords h.toU256 0x5) := by
    unfold Posm.operatorPre Posm.operatorInnerPre mapPre wordOf addrWord keccakN
    rw [toU256_toNat]
    rfl
  have hlow := WordBits.toNat_and_lowMask
    (Posm.word W (keccakTwoWords a.toU256 (keccakTwoWords h.toU256 0x5))) (k := 8) (by decide)
  unfold Lp.IsOperator bits
  rw [Posm.sload_hash, hpre, Nat.pow_zero, Nat.div_one, ← hlow]
  constructor
  · intro hne h0
    apply hne
    rw [show Nat.toU256 (2 ^ 8 - 1) = (0xff : U256) from rfl]
    exact (congrArg U256.toNat h0).trans rfl
  · intro hne h0
    apply hne
    apply U256.toNat_inj
    rw [show (0xff : U256) = Nat.toU256 (2 ^ 8 - 1) from rfl]
    exact h0.trans rfl

/-- The transient word just written is the word read. -/
theorem getD_setStorageValue_self (τ : TransientStorage) (a : Address) (k v : U256) :
    ((τ.setStorageValue a k v).getD a .empty).get k = v := by
  unfold TransientStorage.setStorageValue
  rw [Std.TreeMap.getD_eq_getD_getElem?, TransientStorage.getElem?_set, ite_eq_left rfl]
  split
  · rename_i he
    have hs := Storage.get_set_self (Std.TreeMap.getD τ a Storage.empty) k v
    rw [Std.TreeMap.eq_empty_iff_isEmpty.mpr he] at hs
    exact hs
  · exact Storage.get_set_self _ k v

/-! ### Comparisons of words -/

theorem eqCheck_self (x : U256) : U256.eqCheck x x = 0x1 := by
  unfold U256.eqCheck
  rw [ite_eq_left rfl]

theorem eqCheck_of_ne {x y : U256} (h : x ≠ y) : U256.eqCheck x y = 0x0 :=
  U256.eqCheck_eq_zero_iff.mpr h

theorem addr_toU256_ne_zero {a : Address} (h : a ≠ 0) : a.toU256 ≠ 0 := fun e =>
  h (Address.toU256_inj (e.trans (by decide +kernel)))

/-- A word below `2^255` is not negative as a signed word. -/
theorem sltCheck_zero_of_lt {x : Nat} (hx : x < 2 ^ 255) : U256.sltCheck x.toU256 0x0 = 0x0 := by
  have hn : x.toU256.toNat = x := U256.toNat_toU256_of_lt (by omega)
  rw [WordBits.sltCheck_eq, ite_eq_right]
  unfold U256.toInt
  rw [hn, ite_eq_left hx, show (0x0 : U256).toNat = 0 from rfl, ite_eq_left (by decide)]
  omega

/-- A word below `2^255` is not the least signed word. -/
theorem eqCheck_min_of_lt {x : Nat} (hx : x < 2 ^ 255) :
    U256.eqCheck x.toU256 0x8000000000000000000000000000000000000000000000000000000000000000 =
      0x0 := by
  refine eqCheck_of_ne fun h => ?_
  have hn := congrArg U256.toNat h
  rw [U256.toNat_toU256_of_lt (by omega),
    show (0x8000000000000000000000000000000000000000000000000000000000000000 : U256).toNat =
      2 ^ 255 from by decide +kernel] at hn
  omega


/-! ### The words the walk does not fix, from the world -/

/-- **The words of a withdrawal's callback** (`GasCallback.Vals`), read from the world `W`, the
sender `a`, the token `t`, the amount `x` and the decrease's least principals `min0`, `min1` (as
the walk carries them to the slippage check): the storage words are the position manager's, at
the slots its bytecode hashes. -/
def Lp.valsWith (W : World) (a : Address) (t : U256) (x min0 min1 : Nat) : Vals :=
  let ow := Posm.word W (keccakTwoWords t 0x2)
  let info := Posm.word W (keccakTwoWords t 0x9)
  let pk := keccakTwoWords
    (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 info) 0xa
  { t := t
    x := x.toU256
    lockW := a.toU256
    ow := ow
    apw := Posm.word W (keccakTwoWords t 0x4)
    opw := Posm.word W (keccakTwoWords (U256.and addrMask a.toU256)
      (keccakTwoWords (U256.and (U256.and ow addrMask) addrMask) 0x5))
    info := info
    k0 := Posm.word W pk
    k1 := Posm.word W (pk + 0x1)
    k2 := Posm.word W (pk + 0x2)
    m0 := min0.toU256
    m1 := min1.toU256 }

/-- **The words of a withdrawal's callback with no minima**: `Lp.valsWith` at `0`, `0`. -/
abbrev Lp.vals (W : World) (a : Address) (t : U256) (x : Nat) : Vals := Lp.valsWith W a t x 0 0

/-- **The call data of `modifyLiquidity` for a withdrawal**, from the position manager's storage
in `W`, the token `t` and the amount `x` (`GasCallback.modifyCalldata`): the selector; the pool
key filed under the token's record (`currency0`, `currency1`, `fee`, `tickSpacing`, `hooks`, as
the bytecode masks and sign-extends the three words of `poolKeys`); the record's two ticks; the
liquidity delta `−x`; the token as salt; and empty hook data. It does not depend on the sender. -/
def Lp.modifyCalldata (W : World) (t : U256) (x : Nat) : Bytes :=
  PositionManager.GasCallback.modifyCalldata (Lp.vals W 0 t x)

theorem Lp.modifyCalldata_vals (W : World) (a : Address) (t : U256) (x : Nat) {min0 min1 : Nat} :
    PositionManager.GasCallback.modifyCalldata (Lp.valsWith W a t x min0 min1) = Lp.modifyCalldata W t x :=
  rfl

/-! ### What the walk asks, discharged -/

theorem wordsBytes_length : ∀ ws : List U256, (wordsBytes ws).length = 32 * ws.length
  | [] => rfl
  | w :: ws => by
    unfold wordsBytes
    rw [List.length_append, U256.length_toBytes, wordsBytes_length ws, List.length_cons]
    omega

theorem Lp.callbackCalldataWith_length (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) :
    (Lp.callbackCalldataWith t x min0 min1 c0 c1 r).length = 644 := by
  rw [Lp.callbackCalldataWith_eq, List.length_append, wordsBytes_length,
    show (Lp.callbackWordsWith t x min0 min1 c0 c1 r).length = 20 from rfl]
  rfl

theorem Lp.callbackCalldata_length (t : U256) (x : Nat) (c0 c1 r : Address) :
    (Lp.callbackCalldata t x c0 c1 r).length = 644 :=
  Lp.callbackCalldataWith_length t x 0 0 c0 c1 r

/-- **The `unlockCallback` call data with minima is what the walk reads** (`GasCallback.Req`), the
walk carrying the minima (`Lp.valsWith`): as `Lp.callback_req`. -/
theorem Lp.callback_reqWith {ctx : CallContext} (W : World) (a : Address) (t : U256)
    (x min0 min1 : Nat) (c0 c1 r : Address) (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.callbackCalldataWith t x min0 min1 c0 c1 r) (hvalue : ctx.value = 0)
    (hcaller : ctx.caller = manager) : Req ctx (Lp.valsWith W a t x min0 min1) := by
  have hw : ∀ (o : U256) (k : Nat) (w : U256), o.toNat = 4 + 32 * k →
      (Lp.callbackWordsWith t x min0 min1 c0 c1 r)[k]? = some w →
        Bytes.toU256 (ctx.calldata.sliceD o.toNat 32 0) = w := fun o k w ho hk => by
    rw [hcd]
    exact Lp.callback_wordWith t x min0 min1 c0 c1 r o k w ho hk
  refine ⟨hcode, managerForks_walkRules hfork, ?_, hvalue, ?_, ?_, hw 0x4 0 _ (by decide +kernel) rfl,
    hw 0x24 1 _ (by decide +kernel) rfl, hw 0x44 2 _ (by decide +kernel) rfl,
    hw 0x64 3 _ (by decide +kernel) rfl, hw 0x84 4 _ (by decide +kernel) rfl,
    hw 0xa4 5 _ (by decide +kernel) rfl, hw 0xc4 6 _ (by decide +kernel) rfl,
    hw 0xe4 7 _ (by decide +kernel) rfl, hw 0x104 8 _ (by decide +kernel) rfl,
    hw 0x124 9 _ (by decide +kernel) rfl, hw 0x144 10 _ (by decide +kernel) rfl,
    hw 0x164 11 _ (by decide +kernel) rfl, hw 0x184 12 _ (by decide +kernel) rfl,
    hw 0x1a4 13 _ (by decide +kernel) rfl, hw 0x1c4 14 _ (by decide +kernel) rfl,
    hw 0x1e4 15 _ (by decide +kernel) rfl, hw 0x204 16 _ (by decide +kernel) rfl⟩
  · rw [hcd, Lp.callbackCalldataWith_length]
    rfl
  · rw [hcaller]
    decide +kernel
  · rw [hcd, Lp.callbackCalldataWith_eq]
    unfold Lp.callbackWordsWith
    rw [wordsBytes, ← List.append_assoc,
      sliceD_append_left (A := [0x91, 0xdd, 0x73, 0x46] ++ U256.toBytes 0x20)
        (m := U256.toNat 0x0) (n := 32) (by decide +kernel) 0]
    decide +kernel

/-- **The `unlockCallback` call data is what the walk reads** (`GasCallback.Req`): a frame of the
position manager's code under a covered fork, called by the manager with no value, whose call
data is `unlockCallback(bytes)` on the request's two actions. -/
theorem Lp.callback_req {ctx : CallContext} (W : World) (a : Address) (t : U256) (x : Nat)
    (c0 c1 r : Address) (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.callbackCalldata t x c0 c1 r) (hvalue : ctx.value = 0)
    (hcaller : ctx.caller = manager) : Req ctx (Lp.vals W a t x) :=
  Lp.callback_reqWith W a t x 0 0 c0 c1 r hcode hfork hcd hvalue hcaller

/-- **The callback's world is what the walk reads** (`GasCallback.Reads`): in
`Lp.callbackWorld W a` the position manager's lock holds the sender `a`, and its storage is
`W`'s. -/
theorem Lp.callback_reads {ctx : CallContext} (W : World) (a : Address) (t : U256) (x : Nat)
    {min0 min1 : Nat} (hrec : ctx.recipient = Posm.addr) :
    Reads (Lp.callbackWorld W a) ctx (Lp.valsWith W a t x min0 min1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hrec]
  · show ((TransientStorage.setStorageValue
        (TransientStorage.setStorageValue W.transientStorage Posm.addr lockKey a.toU256) manager
        PoolManager.GasUnlock.unlockKey 1).getD Posm.addr .empty).get lockKey = a.toU256
    rw [TransientStorage.getD_setStorageValue_ne _ (by decide +kernel : manager ≠ Posm.addr)]
    exact getD_setStorageValue_self _ _ _ _
  all_goals rfl

/-- The token's liquidity is below `2^128`: it is a `uint128` field of the manager's storage. -/
theorem Lp.liquidity_lt (W : World) (t : U256) : Lp.liquidity W t < 2 ^ 128 := by
  unfold Lp.liquidity positionLiquidity bits
  exact Nat.mod_lt _ (by decide)

/-- **The tests every path makes** (`GasCallback.Facts`): the token has a holder, and the amount
is below `2^255`. -/
theorem Lp.callback_facts (W : World) (a : Address) (t : U256) (x : Nat) {min0 min1 : Nat}
    (hown : Lp.owner W t ≠ 0) (hx : x < 2 ^ 255) : Facts (Lp.valsWith W a t x min0 min1) := by
  refine ⟨?_, sltCheck_zero_of_lt hx, eqCheck_min_of_lt hx⟩
  show U256.eqCheck (U256.and (Posm.word W (keccakTwoWords t 0x2)) addrMask) 0 = 0x0
  rw [and_mask160, ← Lp.owner_eq]
  exact eqCheck_of_ne (addr_toU256_ne_zero hown)

/-- **The holder's side selects the approval path** (`Lp.ApprovedOrOwner`, `Lp.Eligible.side`): the
sender is the holder; or it is not and is the approved address; or it is neither and is an
operator of the holder. These are the three ways the bytecode's check at pc `0x32d6` to `0x4a44`
succeeds, in the order it tries them. -/
theorem Lp.callback_case (W : World) (a : Address) (t : U256) (x : Nat) {min0 min1 : Nat}
    (hside : Lp.ApprovedOrOwner W a t) :
    PositionManager.GasCallback.IsHolder (Lp.valsWith W a t x min0 min1) ∨
      PositionManager.GasCallback.IsApproved (Lp.valsWith W a t x min0 min1) ∨
      PositionManager.GasCallback.IsOperator (Lp.valsWith W a t x min0 min1) := by
  obtain ⟨-, -, hcase⟩ := hside
  have hlock : U256.and a.toU256 addrMask = a.toU256 := and_mask160_addr a
  have hown : U256.and (U256.and (Posm.word W (keccakTwoWords t 0x2)) addrMask) addrMask =
      (Lp.owner W t).toU256 := by
    rw [and_mask160 (Posm.word W _), ← Lp.owner_eq, and_mask160_addr]
  have happ : U256.and (Posm.word W (keccakTwoWords t 0x4)) addrMask =
      (Lp.approved W t).toU256 := by
    rw [and_mask160, ← Lp.approved_eq]
  by_cases h1 : a = Lp.owner W t
  · refine .inl ⟨?_⟩
    show U256.eqCheck (U256.and a.toU256 addrMask)
      (U256.and (U256.and (Posm.word W (keccakTwoWords t 0x2)) addrMask) addrMask) = 0x1
    rw [hlock, hown, ← h1]
    exact eqCheck_self _
  · have hne : U256.eqCheck (U256.and a.toU256 addrMask)
        (U256.and (U256.and (Posm.word W (keccakTwoWords t 0x2)) addrMask) addrMask) = 0x0 := by
      rw [hlock, hown]
      exact eqCheck_of_ne fun e => h1 (Address.toU256_inj e)
    by_cases h2 : a = Lp.approved W t
    · refine .inr (.inl ⟨hne, ?_⟩)
      show U256.eqCheck (U256.and (Posm.word W (keccakTwoWords t 0x4)) addrMask)
        (U256.and a.toU256 addrMask) = 0x1
      rw [hlock, happ, ← h2]
      exact eqCheck_self _
    · have hop : Lp.IsOperator W (Lp.owner W t) a := by
        rcases hcase with h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h
      refine .inr (.inr ⟨hne, ?_, ?_⟩)
      · show U256.eqCheck (U256.and (Posm.word W (keccakTwoWords t 0x4)) addrMask)
          (U256.and a.toU256 addrMask) = 0x0
        rw [hlock, happ]
        exact eqCheck_of_ne fun e => h2 (Address.toU256_inj e).symm
      · show U256.eqCheck (U256.and (Posm.word W (keccakTwoWords (U256.and addrMask a.toU256)
          (keccakTwoWords
            (U256.and (U256.and (Posm.word W (keccakTwoWords t 0x2)) addrMask) addrMask) 0x5)))
          0xff) 0 = 0x0
        rw [hown, mask160_and, toAddress_toU256]
        exact eqCheck_of_ne ((Lp.isOperator_iff W _ a).mp hop)

/-! ### The position manager's callback frame -/

/-- **The position manager's `unlockCallback` reaches the manager's `modifyLiquidity` with a
bounded grant.** A fresh frame (empty stack and memory, `g` gas) on the world a withdrawal's
callback is entered from (`Lp.callbackWorld W a`: the sender `a` in the position manager's lock),
running the position manager's code as the position manager, called by the manager with no value,
under a covered fork, with depth left, whose call data is `unlockCallback(bytes)` on the
request's two actions (`Lp.callbackCalldata`); the sender on the token's holder's side in `W`
(`Lp.ApprovedOrOwner`, `Lp.Eligible.side`) and the amount at most the token's liquidity
(`Lp.Eligible.part`); the manager's code at its address; and `23971 ≤ g < 2^256`. Then the
frame's run reaches pc `0x5791` with at least `g − 21371` gas left (its own code, every storage
read priced cold: seven reads on the operator's path), and its next step is the `CALL` that opens
a child: a call of the manager's code as the manager, from the position manager, with no value,
as static as the frame, one level deeper, in the same block, on the call data of
`modifyLiquidity` for the token's position and the amount (`Lp.modifyCalldata W t x`), entered
from the same world; the child's gas is at least `except64th (g − 23971)` and at most `g`; and
the child enters its code as a fresh frame `cr` with that gas. -/
theorem Lp.callback_opens_modify {ctx : CallContext} {s : Frame.State} {g : Nat} {W : World}
    (a : Address) (t : U256) (x : Nat) (c0 c1 r : Address) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.callbackCalldataWith t x min0 min1 c0 c1 r) (hvalue : ctx.value = 0)
    (hdepth : ctx.depthLeft ≠ 0) (hrec : ctx.recipient = Posm.addr)
    (hcaller : ctx.caller = manager) (hside : Lp.ApprovedOrOwner W a t)
    (hpart : x ≤ Lp.liquidity W t) (hmgr : W.state.getCode manager = managerCode)
    (hfresh : Sh (Lp.callbackWorld W a) s [] Memory.empty g 0) (hg : 23971 ≤ g)
    (hG : g < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x5791 ∧ q.context = ctx ∧
      g - 21371 ≤ q.state.gasLeft ∧ q.state.gasLeft ≤ g ∧
      ∃ child pending cr, step q = .ok (.spawn child pending 0x5792) ∧
        except64th (g - 23971) ≤ child.message.gas ∧
        child.message.gas ≤ g ∧
        child.message.kind = .call ∧
        child.message.context.caller = Posm.addr ∧
        child.message.context.recipient = manager ∧
        child.message.context.code = managerCode ∧
        child.message.context.value = 0 ∧
        child.message.context.isStatic = ctx.isStatic ∧
        child.message.context.depthLeft = ctx.depthLeft - 1 ∧
        child.message.context.block = ctx.block ∧
        child.message.context.calldata = Lp.modifyCalldata W t x ∧
        child.checkpoint.world = Lp.callbackWorld W a ∧
        enter child = .run cr ∧ cr.pc = 0 ∧ cr.context = child.message.context ∧
        Sh (Lp.callbackWorld W a) cr.state [] Memory.empty child.message.gas 0 ∧
        q.state.memory.size = 992 ∧
        ∃ access, access ≤ 2600 ∧
          child = modifyChild ctx (Lp.callbackWorld W a) q.state (Lp.valsWith W a t x min0 min1)
            q.state.machine.gasLeft access ∧ pending = ⟨.call 0x240 64, false⟩ := by
  have hx : x < 2 ^ 255 :=
    Nat.lt_of_le_of_lt hpart (Nat.lt_trans (Lp.liquidity_lt W t) (by decide))
  have R := Lp.callback_reqWith W a t x min0 min1 c0 c1 r hcode hfork hcd hvalue hcaller
  have Rd := Lp.callback_reads (ctx := ctx) W a t x (min0 := min0) (min1 := min1) hrec
  have F := Lp.callback_facts W a t x (min0 := min0) (min1 := min1) hside.1 hx
  have hnd : getDelegatedCodeAddress
      ((Lp.callbackWorld W a).state.get managerWord.toAddress).code = none := by
    rw [managerWord_toAddress]
    show getDelegatedCodeAddress (W.state.get manager).code = none
    rw [show (W.state.get manager).code = managerCode from hmgr]
    exact managerCode_not_designator
  refine (to_modify_call_paid R Rd F (Lp.callback_case W a t x (min0 := min0) (min1 := min1) hside) hnd hdepth hfresh hg hG).mono ?_
  rintro q ⟨hpc, hctx, hw, paid, L, acc, hlo, hhi, hgas, hacc, hstep⟩
  subst hgas
  have hpre : ¬ (modifyChild ctx (Lp.callbackWorld W a) q.state (Lp.valsWith W a t x min0 min1)
      q.state.machine.gasLeft acc).message.context.block.rules.isPrecompile manager := by
    show manager ∉ ctx.block.rules.precompiles
    exact (forks_notPrecompile _ hfork).1
  obtain ⟨cr, hent, hpc0, hctx0, hsh0⟩ := enter_call_fresh
    (f := modifyChild ctx (Lp.callbackWorld W a) q.state (Lp.valsWith W a t x min0 min1) q.state.machine.gasLeft
      acc) (a := manager)
    rfl rfl (congrArg some managerWord_toAddress) hpre
  have hcw : (modifyChild ctx (Lp.callbackWorld W a) q.state (Lp.valsWith W a t x min0 min1)
      q.state.machine.gasLeft acc).checkpoint.world = Lp.callbackWorld W a := hw
  rw [hcw] at hsh0
  refine ⟨hpc, hctx, Nat.sub_le_iff_le_add.mpr hlo, hhi, _, _, cr, hstep,
    modifyChild_gas_ge hlo hacc, Nat.le_trans modifyChild_gas_le hhi, rfl, hrec,
    managerWord_toAddress, ?_, rfl, Bool.false_or _, rfl, rfl, Lp.modifyCalldata_vals W a t x, hcw,
    hent, hpc0, hctx0, hsh0, paid, acc, hacc, rfl, rfl⟩
  show ((Lp.callbackWorld W a).state.get managerWord.toAddress).code = managerCode
  rw [managerWord_toAddress]
  exact hmgr

/-! ### The three frames composed -/

/-- **A withdrawal request reaches the entry of the manager's `modifyLiquidity`, with a bounded
grant.** A fresh frame (empty stack and memory, `G` gas, world `W`) running the position manager's
code as the position manager, under a covered fork, not static, with three levels of depth left,
whose call data is the withdrawal request `Lp.withdrawalWith w t x deadline min0 min1 r` with its deadline
not past the block's timestamp (`timestamp ≤ deadline < 2^256`); no request in progress in `W`
(`Lp.NoRequest`), the manager locked in `W` (`Locked`), each contract's code at its address, the
request's sender on the token's holder's side in `W` (`Lp.ApprovedOrOwner`) and the amount at most
the token's liquidity in `W`; and `32744 ≤ G < 2^256`. Then:

* the frame's run reaches pc `0x21ba` with exactly `G − 1658` gas left, and its next step opens a
  child that enters the manager's code as the manager (`cr`);
* that frame's run reaches pc `0x234b` with exactly `1090` of its gas spent, and its next step
  opens a child that enters the position manager's code as the position manager (`cr'`), its
  `unlockCallback`;
* that frame's run reaches pc `0x5791` with at most `21371` of its gas spent, and its next step
  opens a child: a call of the manager's code as the manager, from the position manager, with no
  value, not static, three levels deeper than the request, in the same block, on the call data of
  `modifyLiquidity` for the token's position and the amount (`Lp.modifyCalldata W t x`);
* that child's gas is at least
  `except64th (except64th (except64th (G − 4258) − 3690) − 23971)` and at most `G`; and
* it enters its code as a fresh frame `cr''` with that gas, on the world the callback was entered
  from (`Lp.callbackWorld W ctx.caller`).

The bound withholds one sixty-fourth at each of the three `CALL`s; `4258`, `3690` and `23971` are
each frame's own code (`1658` and `1090`, exact; at most `21371`, its seven storage reads priced
cold) and its `CALL`'s account access priced cold (`2600`, from above). -/
theorem Lp.withdrawalUntil_opens_modify {ctx : CallContext} {s : Frame.State} {G : Nat} {W : World}
    (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 3 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hpart : x ≤ Lp.liquidity W t)
    (hfresh : Sh W s [] Memory.empty G 0) (hg : 32744 ≤ G) (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x21ba ∧ q.context = ctx ∧ q.state.gasLeft = G - 1658 ∧
      ∃ child pending cr, step q = .ok (.spawn child pending 0x21bb) ∧ enter child = .run cr ∧
        cr.pc = 0 ∧ cr.context = child.message.context ∧
        cr.context.recipient = manager ∧ cr.context.code = managerCode ∧
        Reach cr fun q' => q'.pc = 0x234b ∧ q'.context = cr.context ∧
          q'.state.gasLeft = child.message.gas - 1090 ∧
          ∃ child' pending' cr', step q' = .ok (.spawn child' pending' 0x234c) ∧
            enter child' = .run cr' ∧ cr'.pc = 0 ∧ cr'.context = child'.message.context ∧
            cr'.context.recipient = Posm.addr ∧ cr'.context.code = Posm.code ∧
            Reach cr' fun q'' => q''.pc = 0x5791 ∧ q''.context = cr'.context ∧
              child'.message.gas - 21371 ≤ q''.state.gasLeft ∧
              q''.state.gasLeft ≤ child'.message.gas ∧
              ∃ child'' pending'' cr'', step q'' = .ok (.spawn child'' pending'' 0x5792) ∧
                except64th (except64th (except64th (G - 4258) - 3690) - 23971) ≤
                  child''.message.gas ∧
                child''.message.gas ≤ G ∧
                child''.message.kind = .call ∧
                child''.message.context.caller = Posm.addr ∧
                child''.message.context.recipient = manager ∧
                child''.message.context.code = managerCode ∧
                child''.message.context.value = 0 ∧
                child''.message.context.isStatic = false ∧
                child''.message.context.depthLeft = ctx.depthLeft - 3 ∧
                child''.message.context.block = ctx.block ∧
                child''.message.context.calldata = Lp.modifyCalldata W t x ∧
                child''.checkpoint.world = Lp.callbackWorld W ctx.caller ∧
                enter child'' = .run cr'' ∧ cr''.pc = 0 ∧
                cr''.context = child''.message.context ∧
                Sh (Lp.callbackWorld W ctx.caller) cr''.state [] Memory.empty
                  child''.message.gas 0 := by
  refine (Lp.withdrawalUntil_opens_callback w t x r deadline hcode hfork hcd hlive hdl hstatic
    (by omega) hrec hlock
    hlocked hmgr hposm hfresh (by omega) hG).mono ?_
  rintro q ⟨hpc, hctx, hgas, child, pending, cr, hstep, hent, hpc0, hctx0, hcrec, hccode, hreach⟩
  refine ⟨hpc, hctx, hgas, child, pending, cr, hstep, hent, hpc0, hctx0, hcrec, hccode,
    hreach.mono ?_⟩
  rintro q' ⟨hpc', hctx', hgas', child', pending', cr', hstep', hlo, hhi, hk, hcal, hrcp, hcode',
    hval, hst, hdl, hblk, hcdata, hworld, hent', hpc0', hctx0', hsh0'⟩
  refine ⟨hpc', hctx', hgas', child', pending', cr', hstep', hent', hpc0', hctx0',
    by rw [hctx0']; exact hrcp, by rw [hctx0']; exact hcode', ?_⟩
  obtain ⟨pc, c, st⟩ := cr'
  dsimp only at hpc0' hctx0' hsh0' ⊢
  subst hpc0' hctx0'
  have h1 : 28486 ≤ G - 4258 := by omega
  have h2 : 28041 ≤ except64th (G - 4258) := by
    unfold except64th
    omega
  have h3 : 24351 ≤ except64th (G - 4258) - 3690 := by omega
  have hg' : 23971 ≤ child'.message.gas := by
    refine Nat.le_trans ?_ hlo
    unfold except64th at h3 ⊢
    omega
  refine (Lp.callback_opens_modify (W := W) ctx.caller t x (Lp.currency w t 0) (Lp.currency w t 1)
    r hcode' (by rw [hblk]; exact hfork) hcdata hval (by rw [hdl]; omega) hrcp hcal hside hpart
    hmgr hsh0' hg' (Nat.lt_of_le_of_lt hhi hG)).mono ?_
  rintro q'' ⟨hpc'', hctx'', hglo, hghi, child'', pending'', cr'', hstep'', hlo'', hhi'', hk'',
    hcal'', hrcp'', hcode'', hval'', hst'', hdl'', hblk'', hcd'', hw'', hent'', hpc0'', hctx0'',
    hsh0'', _, _⟩
  exact ⟨hpc'', hctx'', hglo, hghi, child'', pending'', cr'', hstep'',
    Nat.le_trans (except64th_mono (Nat.sub_le_sub_right hlo 23971)) hlo'',
    Nat.le_trans hhi'' hhi, hk'', hcal'', hrcp'', hcode'', hval'', hst''.trans hst,
    hdl''.trans (by rw [hdl]; omega), hblk''.trans hblk, hcd'', hw'', hent'', hpc0'', hctx0'',
    hsh0''⟩


/-- `Lp.withdrawalUntil_opens_modify` at the largest deadline, `2^256 − 1`. -/
theorem Lp.withdrawal_opens_modify {ctx : CallContext} {s : Frame.State} {G : Nat} {W : World}
    (w : World) (t : U256) (x : Nat) (r : Address)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawal w t x r) (hstatic : ctx.isStatic = false)
    (hdepth : 3 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hpart : x ≤ Lp.liquidity W t)
    (hfresh : Sh W s [] Memory.empty G 0) (hg : 32744 ≤ G) (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x21ba ∧ q.context = ctx ∧ q.state.gasLeft = G - 1658 ∧
      ∃ child pending cr, step q = .ok (.spawn child pending 0x21bb) ∧ enter child = .run cr ∧
        cr.pc = 0 ∧ cr.context = child.message.context ∧
        cr.context.recipient = manager ∧ cr.context.code = managerCode ∧
        Reach cr fun q' => q'.pc = 0x234b ∧ q'.context = cr.context ∧
          q'.state.gasLeft = child.message.gas - 1090 ∧
          ∃ child' pending' cr', step q' = .ok (.spawn child' pending' 0x234c) ∧
            enter child' = .run cr' ∧ cr'.pc = 0 ∧ cr'.context = child'.message.context ∧
            cr'.context.recipient = Posm.addr ∧ cr'.context.code = Posm.code ∧
            Reach cr' fun q'' => q''.pc = 0x5791 ∧ q''.context = cr'.context ∧
              child'.message.gas - 21371 ≤ q''.state.gasLeft ∧
              q''.state.gasLeft ≤ child'.message.gas ∧
              ∃ child'' pending'' cr'', step q'' = .ok (.spawn child'' pending'' 0x5792) ∧
                except64th (except64th (except64th (G - 4258) - 3690) - 23971) ≤
                  child''.message.gas ∧
                child''.message.gas ≤ G ∧
                child''.message.kind = .call ∧
                child''.message.context.caller = Posm.addr ∧
                child''.message.context.recipient = manager ∧
                child''.message.context.code = managerCode ∧
                child''.message.context.value = 0 ∧
                child''.message.context.isStatic = false ∧
                child''.message.context.depthLeft = ctx.depthLeft - 3 ∧
                child''.message.context.block = ctx.block ∧
                child''.message.context.calldata = Lp.modifyCalldata W t x ∧
                child''.checkpoint.world = Lp.callbackWorld W ctx.caller ∧
                enter child'' = .run cr'' ∧ cr''.pc = 0 ∧
                cr''.context = child''.message.context ∧
                Sh (Lp.callbackWorld W ctx.caller) cr''.state [] Memory.empty
                  child''.message.gas 0 :=
  Lp.withdrawalUntil_opens_modify w t x r (2 ^ 256 - 1) hcode hfork
    (hcd.trans (Lp.withdrawal_eq_until _ _ _ _)) (Lp.live_maxDeadline ctx) (by decide) hstatic
    hdepth hrec hlock hlocked hmgr hposm hside hpart hfresh hg hG

/-- Execute the two outer frames of a deployed withdrawal around the actual
callback. The callback continuation is given its concrete packet, context,
entry world and grant. This proof enters the callback and settles its checked
return. Each outer frame uses its retained gas to finish even with no child refund. -/
theorem Lp.withdrawal_finishesWithCallback {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World}
    (w : World) (t : U256) (x : Nat) (r : Address)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawal w t x r) (hstatic : ctx.isStatic = false)
    (hdepth : 2 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hfresh : Sh W s [] Memory.empty G 0) (hg : 64000 ≤ G) (hG : G < 2 ^ 256)
    (executeCallback : ∀ (child : Frame) (state : Frame.State),
      child.message.context.recipient = Posm.addr →
      child.message.context.code = Posm.code →
      child.message.context.caller = manager →
      child.message.context.value = 0 →
      child.message.context.isStatic = false →
      child.message.context.depthLeft = ctx.depthLeft - 2 →
      child.message.context.block = ctx.block →
      child.message.context.calldata =
        Lp.callbackCalldata t x (Lp.currency w t 0) (Lp.currency w t 1) r →
      child.checkpoint.world = Lp.callbackWorld W ctx.caller →
      except64th (except64th (G - 4258) - 3690) ≤ child.message.gas →
      child.message.gas < 2 ^ 256 →
      Sh (Lp.callbackWorld W ctx.caller) state [] Memory.empty child.message.gas 0 →
      ∃ out, Nonempty (Frame.Run ⟨0, child.message.context, state⟩
        (.exit (.ok (.finished PositionManager.GasCallback.modifyLiquiditiesUnlockReply out)))) ∧
        (out.world.transientStorage.getD manager .empty).get PoolManager.countSlotU256 = 0) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧ Locked out.world := by
  let deadline : U256 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let c0 := Lp.currency w t 0
  let c1 := Lp.currency w t 1
  have request : PositionManager.GasToCall.Req ctx deadline := Lp.withdrawal_req w t x r hcode hfork hcd hstatic
  have managerOrdinary : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none := by
    rw [managerWord_toAddress, show (W.state.get manager).code = managerCode from hmgr]
    exact managerCode_not_designator
  obtain ⟨acc, unlockOut, out, _, run, lockedOut, ready, paid, cleared⟩ :=
    PositionManager.GasCallback.modifyLiquidities_successfulRun (unlockPost := fun out => Locked out.world)
      request (Lp.lockClear_of_noRequest hrec hlock) managerOrdinary (by omega) hfresh (by omega) hG
      (by
        intro atCall access preCall child spawn saved floor width
        have managerRecipient : child.message.context.recipient = manager := managerWord_toAddress
        have mgrCode : child.message.context.code = managerCode := by
          change (W.state.get managerWord.toAddress).code = managerCode
          rw [managerWord_toAddress]
          exact hmgr
        have packet : child.message.context.calldata = Lp.unlockCalldata t x 0 0 c0 c1 r := by
          dsimp only [child, PositionManager.GasToCall.unlockChild, callMessage]
          rw [hcd]
          exact Lp.unlock_calldata w t x r
        have static : child.message.context.isStatic = false := by
          change (false || ctx.isStatic) = false
          simp only [Bool.false_or, hstatic]
        have managerReq := Lp.unlock_req t x 0 0 c0 c1 r mgrCode hfork packet rfl static
        have ordinary : getDelegatedCodeAddress
            (child.checkpoint.world.state.get child.message.context.caller).code = none := by
          change getDelegatedCodeAddress (child.checkpoint.world.state.get ctx.recipient).code = none
          rw [saved, hrec]
          change getDelegatedCodeAddress (W.state.get Posm.addr).code = none
          rw [show (W.state.get Posm.addr).code = Posm.code from hposm]
          exact Posm.code_not_designator
        have managerLocked : PoolManager.GasUnlock.FlagClear child.checkpoint.world child.message.context := by
          rw [saved]
          exact Lp.flagClear_of_locked managerRecipient (Lp.locked_lockedWorld hrec hlocked)
        have room : child.message.context.depthLeft ≠ 0 := by
          change ctx.depthLeft - 1 ≠ 0
          omega
        have managerGas : 58730 ≤ child.message.gas := by
          apply Nat.le_trans _ floor
          have lower : 59742 ≤ G - 4258 := by omega
          exact Nat.le_trans (by decide : 58730 ≤ except64th 59742) (except64th_mono lower)
        have managerPrecompile : ¬ child.message.context.block.rules.isPrecompile manager :=
          (forks_notPrecompile _ hfork).1
        obtain ⟨running, rawOut, _, callbackOut, _, _, entered, run, relocked, _⟩ :=
          PoolManager.GasUnlock.unlock_successfulCall managerReq rfl
            (congrArg some managerWord_toAddress) managerPrecompile managerLocked ordinary room
            managerGas width
            (by
              intro entered atCallback callbackAccess before enteredToCall actualCallback callbackSpawn
                callbackWorld callbackFloor callbackWidth
              have actualRec : actualCallback.message.context.recipient = Posm.addr := hrec
              have actualCode : actualCallback.message.context.code = Posm.code := by
                change (child.checkpoint.world.state.get ctx.recipient).code = Posm.code
                rw [saved, hrec]
                exact hposm
              have actualDepth : actualCallback.message.context.depthLeft = ctx.depthLeft - 2 := by
                change (ctx.depthLeft - 1) - 1 = ctx.depthLeft - 2
                omega
              have actualStatic : actualCallback.message.context.isStatic = false := by
                change (false || child.message.context.isStatic) = false
                simp only [Bool.false_or, static]
              have actualPacket : actualCallback.message.context.calldata =
                  Lp.callbackCalldata t x c0 c1 r := by
                dsimp only [actualCallback, PoolManager.GasUnlock.callbackChild, callMessage]
                rw [packet]
                exact Lp.callback_calldata t x 0 0 c0 c1 r
              have actualWorld : actualCallback.checkpoint.world = Lp.callbackWorld W ctx.caller := by
                rw [callbackWorld, saved]
                unfold PoolManager.GasUnlock.unlockedWorld PositionManager.GasToCall.lockedWorld
                rw [managerRecipient, hrec]
                rfl
              have callbackPrecompile : ¬ actualCallback.message.context.block.rules.isPrecompile Posm.addr :=
                (forks_notPrecompile _ hfork).2
              obtain ⟨⟨pc, actual, state⟩, callbackEntry, atEntry, sameContext, initial⟩ :=
                enter_call_fresh (f := actualCallback) rfl rfl (congrArg some actualRec) callbackPrecompile
              change pc = 0 at atEntry
              change actual = actualCallback.message.context at sameContext
              subst pc
              subst actual
              rw [actualWorld] at initial
              obtain ⟨out, ⟨callbackRun⟩, zero⟩ :=
                executeCallback actualCallback state actualRec actualCode managerRecipient rfl
                  actualStatic actualDepth rfl actualPacket actualWorld
                  ((except64th_mono (Nat.sub_le_sub_right floor 3690)).trans callbackFloor)
                  callbackWidth initial
              let reply := PositionManager.GasCallback.modifyLiquiditiesUnlockReply
              let touched := out.recordTouch actualCallback.message.context.block.rules true
                actualCallback.message.context.recipient
              have settled : settle actualCallback (.finished reply out) =
                  .ok (.success reply out.machine.gasLeft touched.machine.stateGas out.world
                    touched.substate touched.trail) := by
                exact MessageExecution.settle_ok_call actualCallback reply out rfl
              exact ⟨_, _, _, _, _, _, _, callbackEntry, ⟨callbackRun⟩, settled, by
                rw [managerRecipient]
                exact zero⟩)
        have lockedAfter : Locked rawOut.world := by
          apply (PoolManager.v4_locked_iff_flag rawOut.world).2
          rw [relocked, managerRecipient, ← unlockKey_word]
          change ((callbackOut.transientStorage.setStorageValue manager
            PoolManager.GasUnlock.unlockKey 0).getD manager .empty).get PoolManager.GasUnlock.unlockKey = 0
          rw [getD_setStorageValue_self]
        exact ⟨running, rawOut, entered, run, lockedAfter⟩)
  refine ⟨out, run, paid, cleared, (PoolManager.v4_locked_iff_flag out.world).2 ?_⟩
  rw [ready.world, hrec]
  change ((unlockOut.world.transientStorage.setStorageValue Posm.addr lockKey 0).getD
    manager .empty).get PoolManager.unlockedSlotU256 = 0
  rw [TransientStorage.getD_setStorageValue_ne _ (by decide +kernel : Posm.addr ≠ manager)]
  exact (PoolManager.v4_locked_iff_flag unlockOut.world).1 lockedOut

end Blanc.V4
