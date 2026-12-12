import Blanc.Uniswap.V4.Solvency
import Blanc.Uniswap.V4.LiquidityCall
import Blanc.Lift.UniswapV4.PositionManager.Cert
import Blanc.Chain.PremiseAlong

/-!
# The position manager and a withdrawal request: the vocabulary

What the withdrawal statement reads of Uniswap v4's position manager: its address, code and storage
layout; a position token's owner, approvals, pool, liquidity and what it is owed; the withdrawal
request as call data; and how a transaction that carries it is prepared. The statement itself is
`v4_withdraws_headline` in `Blanc/Uniswap/V4/Headline/Withdrawal.lean`.

Nothing here is a statement about executions. The earlier call form and transaction form
(`v4_withdraws`, `v4_withdraws_tx`) and the definitions only they used were removed on 2026-12-09.
`Lp.Eligible` is kept because the walk of the position manager's code (`Proof/Withdrawal*.lean`)
still states its facts over it; the headline does not use it.

**Where the constants come from** (none is an axiom or an `opaque`).

* The position manager's layout constants (`Posm.ownerOfBase` … `Posm.poolKeysBase`, the packing of
  `Lp.poolKey` and of the position record) are read from the deployed source's declaration order and
  the Solidity packing rules. The checks at the end of this module find each base the statements
  use hashed in the certified runtime (`PUSH1 base PUSH1 0x20 MSTORE`, before a `KECCAK256`; a
  linear sweep finds exactly the bases `2, 3, 4, 5, 6, 7, 9, 10` hashed); which mapping each base
  belongs to, and the packings, are from the source, and S1's comparison with `ownerOf`,
  `getPositionLiquidity` and `getPoolAndPositionInfo` checks them. The lock slot and its 160-bit
  read are from the bytes (`PUSH32` at pc `0x20fd`, `TLOAD` at `0x211e`, `AND` at `0x211f`; the
  same slot is pushed at pc `0x152d` and read at `0x154e` by `modifyLiquiditiesWithoutUnlock`).
* The selectors are checked against their ABI derivation and found in the certified runtime. The
  actions' codes (`0x01` decrease, `0x11` take pair) are found as constants of the runtime's action
  dispatch; which handler each selects, and the ABI shape of their parameters, are from the source,
  and S1's witness checks the request against the deployed contract by execution.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-! ### The position manager: address, code, layout -/

/-- The position manager's mainnet address. -/
def Posm.addr : Address := 0xbD216513d74C8cf14cf4747E6AaA6420FF64ee9e

/-- The position manager's deployed runtime: the bytes its lift certifies. -/
def Posm.code : ByteArray := Blanc.Lift.UniswapV4.PositionManager.code

/-- The transient slot of the position manager's lock (`Locker.LOCKED_BY_SLOT`), a `PUSH32` operand
of the runtime: `keccak256("LockedBy") − 1`. -/
def Posm.lockSlot : Nat := stringSlot "LockedBy"

/-- `_ownerOf` (solmate `ERC721`): slot 2. -/
def Posm.ownerOfBase : Nat := 2

/-- `getApproved`: slot 4. -/
def Posm.approvedBase : Nat := 4

/-- `isApprovedForAll`: slot 5. -/
def Posm.operatorBase : Nat := 5

/-- `Notifier.subscriber`: slot 7. -/
def Posm.subscriberBase : Nat := 7

/-- `positionInfo`: slot 9. -/
def Posm.infoBase : Nat := 9

/-- `poolKeys` (keyed by the pool id's first 25 bytes): slot 10. -/
def Posm.poolKeysBase : Nat := 10

/-- The position manager's plain slots, `0` to `10` (`nextTokenId` is slot 8). -/
def Posm.plainSlots : Nat := 11

/-- The slot of the position manager's `name` (the ERC-721 name, "Uniswap v4 Positions NFT"). -/
def Posm.nameSlot : Nat := 0

/-- The slot of its `symbol` ("UNI-V4-POSM"). -/
def Posm.symbolSlot : Nat := 1

/-- The slot of `nextTokenId`: the number the next position minted gets. -/
def Posm.nextTokenIdSlot : Nat := 8

/-- The preimage of a token-keyed mapping entry at `base`. -/
def Posm.tokenPre (t : U256) (base : Nat) : Bytes := mapPre (t.toBytes) base

/-- The preimage of `isApprovedForAll[h]`. -/
def Posm.operatorInnerPre (h : Address) : Bytes := mapPre (addrWord h) Posm.operatorBase

/-- The preimage of `isApprovedForAll[h][a]`. -/
def Posm.operatorPre (h a : Address) : Bytes := mapPre (addrWord a) (keccakN (Posm.operatorInnerPre h))

/-- The token's record word (`PositionInfo`): `| 200 bits pool id | 24 tickUpper | 24 tickLower |
8 hasSubscriber |`. -/
def Posm.info (w : World) (t : U256) : Nat := sload Posm.addr w (hashSlot (Posm.tokenPre t Posm.infoBase) 0)

/-- The preimage of `poolKeys[id25]` for the token's record: the first 25 bytes of the pool id, as a
left-aligned `bytes25` key. -/
def Posm.poolKeyPre (w : World) (t : U256) : Bytes :=
  mapPre (wordOf (bits (Posm.info w t) 56 200 * 2 ^ 56)) Posm.poolKeysBase

/-! ### The provider's vocabulary (section 3.1) -/

/-- **The owner of position token `t`** (`ownerOf(t)`, the ERC-721 owner); zero when the token does
not exist. -/
def Lp.owner (w : World) (t : U256) : Address :=
  wordAddr (sload Posm.addr w (hashSlot (Posm.tokenPre t Posm.ownerOfBase) 0))

/-- The recorded owner, or zero for a nonexistent token. -/
def Lp.ownerAt (s : State) (t : U256) : Address :=
  wordAddr (storageWord Posm.addr s (hashSlot (Posm.tokenPre t Posm.ownerOfBase) 0))

/-- The address approved for the token (`getApproved[t]`). -/
def Lp.approvedAt (s : State) (t : U256) : Address :=
  wordAddr (storageWord Posm.addr s (hashSlot (Posm.tokenPre t Posm.approvedBase) 0))

/-- The address approved for the token in an execution world. -/
def Lp.approved (w : World) (t : U256) : Address :=
  Lp.approvedAt w.state t

/-- `a` is an operator of `h` (`isApprovedForAll[h][a]`, a `bool`). -/
def Lp.IsOperatorAt (s : State) (h a : Address) : Prop :=
  bits (storageWord Posm.addr s (hashSlot (Posm.operatorPre h a) 0)) 0 8 ≠ 0

/-- `a` is an operator of `h` in an execution world. -/
def Lp.IsOperator (w : World) (h a : Address) : Prop :=
  Lp.IsOperatorAt w.state h a

/-- **`a` may act on position token `t`**, by the position manager's own check
(`_isApprovedOrOwner`): the token exists (it has an owner), `a` is not the zero address, and `a` is
the token's owner, the address approved for the token (`getApproved(t)`), or an operator the owner
approved for all its tokens (`isApprovedForAll(owner, a)`). (`a` is asked not to be zero because a
token with no approval has the zero address as its approved address.) -/
def Lp.ApprovedOrOwnerAt (s : State) (a : Address) (t : U256) : Prop :=
  Lp.ownerAt s t ≠ 0 ∧ a ≠ 0 ∧
    (a = Lp.ownerAt s t ∨ a = Lp.approvedAt s t ∨ Lp.IsOperatorAt s (Lp.ownerAt s t) a)

/-- `a` may act on position token `t` in an execution world. -/
def Lp.ApprovedOrOwner (w : World) (a : Address) (t : U256) : Prop :=
  Lp.ApprovedOrOwnerAt w.state a t

/-- **No request is in progress**: the position manager's lock is clear, read as its bytecode reads
it (the low 160 bits of the lock word). -/
def Lp.NoRequest (w : World) : Prop := bits (tload Posm.addr w Posm.lockSlot) 0 160 = 0

/-- Decode the three words filed for a pool key. -/
def Posm.decodeKey (w0 w1 w2 : Nat) : PoolKey :=
  { currency0 := wordAddr w0
    currency1 := wordAddr w1
    fee := ⟨bits w1 160 24, Nat.mod_lt _ (Nat.two_pow_pos 24)⟩
    tickSpacing := TickIndex.ofInt (Blanc.CL.wrapI 24 (bits w1 184 24))
    hooks := wordAddr w2 }

/-- The position specified by a pool key and the token's packed record. -/
def Posm.decodePosition (key : PoolKey) (info : Nat) (t : U256) : Pos where
  key := key
  owner := Posm.addr
  lo := TickIndex.ofInt (Blanc.CL.wrapI 24 (bits info 8 24))
  hi := TickIndex.ofInt (Blanc.CL.wrapI 24 (bits info 32 24))
  salt := t

/-- **The pool key the position manager has filed under a 200-bit id prefix**: the key it keeps
under the first 25 bytes of a pool's id (`poolKeys[bytes25]`), in three words (`| currency0 |`,
`| tickSpacing | fee | currency1 |`, `| hooks |`). -/
def filedUnder (w : World) (idPrefix : Nat) : PoolKey :=
  let s := hashSlot (mapPre (wordOf (idPrefix * 2 ^ 56)) Posm.poolKeysBase) 0
  Posm.decodeKey (sload Posm.addr w s) (sload Posm.addr w ((s + 1) % 2 ^ 256))
    (sload Posm.addr w ((s + 2) % 2 ^ 256))

/-- The pool the token's record names: the key filed under its id's first 25 bytes, the prefix its
record holds. -/
def Lp.poolKey (w : World) (t : U256) : PoolKey := filedUnder w (bits (Posm.info w t) 56 200)

/-- The position the token's record names: in that pool, owned by the position manager, at the
record's range, with the token id as salt. -/
def Lp.position (w : World) (t : U256) : Pos :=
  Posm.decodePosition (Lp.poolKey w t) (Posm.info w t) t

/-- The token's currency on side `i` (`0` is native ether). -/
def Lp.currency (w : World) (t : U256) (i : Fin 2) : Address :=
  if i = 0 then (Lp.poolKey w t).currency0 else (Lp.poolKey w t).currency1

/-- **The token's liquidity**: the liquidity the manager records for the position the token names. -/
def Lp.liquidity (w : World) (t : U256) : Nat := positionLiquidity w (Lp.position w t)

/-- The fees owed to the token on side `i`, as the manager computes them at `w`. -/
def Lp.feesOwed (w : World) (t : U256) (i : Fin 2) : Nat :=
  let p := Lp.position w t
  Blanc.CL.feesOwed (feeGrowthInsideAt w p.key i p.lo p.hi) (positionLast w p i) (positionLiquidity w p)

/-- **What the token is owed on side `i` for `x` of its liquidity**: the formula amount for removing
`x` at the pool's stored price and tick, rounded down, plus the fees owed. -/
def Lp.owed (w : World) (t : U256) (x : Nat) (i : Fin 2) : Nat :=
  let p := Lp.position w t
  Blanc.CL.principalDown i x p.lo p.hi (sqrtPrice w p.key) (tick w p.key) + Lp.feesOwed w t i

/-- **What the token is owed on side `i` for `x` of its liquidity, less the fees**: the principal, the
formula amount for removing `x` at the pool's stored price and tick, rounded down. The position
manager checks a decrease's minima against it (`liquidityDelta - feesAccrued`). -/
def Lp.principal (w : World) (t : U256) (x : Nat) (i : Fin 2) : Nat :=
  let p := Lp.position w t
  Blanc.CL.principalDown i x p.lo p.hi (sqrtPrice w p.key) (tick w p.key)

theorem Lp.owed_eq_principal_add (w : World) (t : U256) (x : Nat) (i : Fin 2) :
    Lp.owed w t x i = Lp.principal w t x i + Lp.feesOwed w t i := rfl

/-- The sides on which something is owed, in the order the position manager takes them. -/
def Lp.owedSides (w : World) (t : U256) (x : Nat) : List Side :=
  ([.token0, .token1] : List Side).filter fun side => 0 < Lp.owed w t x side.idx

/-- The token has a subscriber (the record's flag). -/
def Lp.hasSubscriber (w : World) (t : U256) : Bool := bits (Posm.info w t) 0 8 ≠ 0

/-- The token's subscriber. -/
def Lp.subscriber (w : World) (t : U256) : Address :=
  wordAddr (sload Posm.addr w (hashSlot (Posm.tokenPre t Posm.subscriberBase) 0))

/-! ### Account-proof reads

These reads take a persistent state. The pool and position decoders are shared with
the execution reads above. -/

/-- The position manager's packed record at a state. -/
def Posm.infoAt (s : State) (t : U256) : Nat :=
  storageWord Posm.addr s (hashSlot (Posm.tokenPre t Posm.infoBase) 0)

/-- The preimage of the filed key named by a token's record. -/
def Posm.poolKeyPreAt (s : State) (t : U256) : Bytes :=
  mapPre (wordOf (bits (Posm.infoAt s t) 56 200 * 2 ^ 56)) Posm.poolKeysBase

/-- The key filed under the leading 200 bits of the record. -/
def Lp.poolKeyAt (s : State) (t : U256) : PoolKey :=
  let base := hashSlot (Posm.poolKeyPreAt s t) 0
  let word := storageWord Posm.addr s
  Posm.decodeKey (word base) (word ((base + 1) % 2 ^ 256)) (word ((base + 2) % 2 ^ 256))

/-- The pool manager position that backs the token. -/
def Lp.positionAt (s : State) (t : U256) : Pos :=
  Posm.decodePosition (Lp.poolKeyAt s t) (Posm.infoAt s t) t

/-- The liquidity recorded for that position. -/
def Lp.liquidityAt (s : State) (t : U256) : Nat :=
  positionLiquidityAt s (Lp.positionAt s t)

/-- The low byte of the record indicates whether a subscriber is present. -/
def Lp.hasSubscriberAt (s : State) (t : U256) : Bool := bits (Posm.infoAt s t) 0 8 ≠ 0

/-- The address recorded separately for the subscriber. -/
def Lp.subscriberAt (s : State) (t : U256) : Address :=
  wordAddr (storageWord Posm.addr s (hashSlot (Posm.tokenPre t Posm.subscriberBase) 0))

/-- A recipient the statement admits: neither contract, nor the two values the position manager
rewrites (`1`, the caller; `2`, itself). -/
def Lp.Admits (r : Address) : Prop := r ≠ manager ∧ r ≠ Posm.addr ∧ r ≠ 1 ∧ r ≠ 2

/-- The pool's hook has no removal-time callback: neither `BEFORE_REMOVE_LIQUIDITY` (bit 9) nor
`AFTER_REMOVE_LIQUIDITY` (bit 8) is set. -/
def Lp.NoRemovalHook (k : PoolKey) : Prop := hookHas k.hooks 9 = false ∧ hookHas k.hooks 8 = false

/-- A subscriber the position manager can call: neither contract, with code. -/
def Lp.SubscriberCallable (w : World) (t : U256) : Prop :=
  Lp.subscriber w t ≠ manager ∧ Lp.subscriber w t ≠ Posm.addr ∧ (w.state.getCode (Lp.subscriber w t)).size ≠ 0

/-! ### The request -/

/-- A `bytes` value, ABI-encoded: its length, then its bytes padded to a word. -/
def Lp.abiBytes (b : Bytes) : Bytes := wordOf b.length ++ b ++ List.replicate ((32 - b.length % 32) % 32) 0

/-- **A `uint128`**: a number below `2^128`. -/
abbrev Word128 : Type := Fin (2 ^ 128)

/-- **A `bytes[]`, ABI-encoded**: its length, the offset of each element (from the first offset),
then each element as a `bytes` value. -/
def bytesArray (elems : List Bytes) : Bytes :=
  let encoded := elems.map Lp.abiBytes
  let offsets := encoded.foldl (fun (acc : List Nat × Nat) e => (acc.1 ++ [acc.2], acc.2 + e.length))
    ([], 32 * encoded.length)
  wordOf encoded.length ++ (offsets.1.map wordOf).flatten ++ encoded.flatten

/-- **An action of the position manager, with its parameters**: one entry of a request's
`actions`, with the matching entry of its `params`. -/
structure PosmAction where
  /-- The action's code. -/
  code : UInt8
  /-- Its parameters, ABI-encoded. -/
  params : Bytes

/-- **An action that only settles**: its code lies from `SETTLE` (`0x0b`) to `UNWRAP` (`0x16`):
settling, taking, closing, clearing, sweeping, wrapping and unwrapping. The position manager
dispatches every code from `0x0b` up to the settling actions, which do not change a position, and
refuses the codes it does not know. -/
def PosmAction.Settles (a : PosmAction) : Prop := 0x0b ≤ a.code ∧ a.code ≤ 0x16

/-- **A list of actions, ABI-encoded** as the position manager reads it:
`abi.encode(bytes actions, bytes[] params)`. -/
def encodeActions (acts : List PosmAction) : Bytes :=
  let codes := Lp.abiBytes (acts.map (·.code))
  wordOf 64 ++ wordOf (64 + codes.length) ++ codes ++ bytesArray (acts.map (·.params))

/-- The parameters of a decrease: the token, the amount, minima `0` and `0`, no hook data. -/
def Lp.decreaseParams (t : U256) (x : Nat) : Bytes :=
  t.toBytes ++ wordOf x ++ wordOf 0 ++ wordOf 0 ++ wordOf 160 ++ wordOf 0

/-- The parameters of a take of the pair. -/
def Lp.takePairParams (c0 c1 r : Address) : Bytes := addrWord c0 ++ addrWord c1 ++ addrWord r

/-- The two actions: `DECREASE_LIQUIDITY` (`0x01`), then `TAKE_PAIR` (`0x11`). -/
def Lp.actions : Bytes := [0x01, 0x11]

/-- `abi.encode(actions, [decrease, takePair])`. -/
def Lp.unlockData (t : U256) (x : Nat) (c0 c1 r : Address) : Bytes :=
  let p0 := Lp.abiBytes (Lp.decreaseParams t x)
  let p1 := Lp.abiBytes (Lp.takePairParams c0 c1 r)
  wordOf 64 ++ wordOf 128 ++ Lp.abiBytes Lp.actions ++ (wordOf 2 ++ wordOf 64 ++ wordOf (64 + p0.length) ++ p0 ++ p1)

/-- `modifyLiquidities(bytes,uint256)`. -/
def selModifyLiquidities : Nat := selector "modifyLiquidities(bytes,uint256)"

/-- **The withdrawal request** for the token, the amount and the recipient: `modifyLiquidities` with
the two actions and the largest deadline there is. -/
def Lp.withdrawal (w : World) (t : U256) (x : Nat) (r : Address) : Bytes :=
  (wordOf selModifyLiquidities).drop 28 ++ wordOf 64 ++ wordOf (2 ^ 256 - 1) ++
    Lp.abiBytes (Lp.unlockData t x (Lp.currency w t 0) (Lp.currency w t 1) r)

/-- The parameters of a decrease with minima: the token, the amount, the least principal of
currency 0 and of currency 1, no hook data. -/
def Lp.decreaseParamsWith (t : U256) (x min0 min1 : Nat) : Bytes :=
  t.toBytes ++ wordOf x ++ wordOf min0 ++ wordOf min1 ++ wordOf 160 ++ wordOf 0

/-- `abi.encode(actions, [decrease, takePair])`, the decrease with minima. -/
def Lp.unlockDataWith (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) : Bytes :=
  let p0 := Lp.abiBytes (Lp.decreaseParamsWith t x min0 min1)
  let p1 := Lp.abiBytes (Lp.takePairParams c0 c1 r)
  wordOf 64 ++ wordOf 128 ++ Lp.abiBytes Lp.actions ++ (wordOf 2 ++ wordOf 64 ++ wordOf (64 + p0.length) ++ p0 ++ p1)

/-- **The withdrawal request with its terms**: `modifyLiquidities` with the two actions, the
deadline, the minima, and the recipient word `rword` (an address, or `1`, the position manager's
alias for the sender). -/
def Lp.withdrawalWith (w : World) (t : U256) (x deadline min0 min1 : Nat) (rword : Address) : Bytes :=
  (wordOf selModifyLiquidities).drop 28 ++ wordOf 64 ++ wordOf deadline ++
    Lp.abiBytes (Lp.unlockDataWith t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) rword)

theorem Lp.unlockDataWith_zero (t : U256) (x : Nat) (c0 c1 r : Address) :
    Lp.unlockDataWith t x 0 0 c0 c1 r = Lp.unlockData t x c0 c1 r := rfl

/-- The request of the earlier statements is the one with no deadline, no minima, a plain word. -/
theorem Lp.withdrawalWith_canonical (w : World) (t : U256) (x : Nat) (r : Address) :
    Lp.withdrawalWith w t x (2 ^ 256 - 1) 0 0 r = Lp.withdrawal w t x r := rfl

/-! ### Eligibility, as the walk of the position manager states it -/

/-- **Eligibility**: the premises of a withdrawal about the moment `w`, the token, the sender and
the inputs. -/
structure Lp.Eligible (w : World) (t : U256) (a : Address) (x : Nat) (r : Address) : Prop where
  /-- The position manager's code is in place, read from the state at the moment (goal row I1's
  fallback: no history cut at its creation and no account proof for it). -/
  placed : w.state.getCode Posm.addr = Posm.code
  side : Lp.ApprovedOrOwner w a t
  /-- The token's position holds liquidity. -/
  holds : 0 < Lp.liquidity w t
  part : x ≤ Lp.liquidity w t
  admits : Lp.Admits r
  quiet : Lp.NoRemovalHook (Lp.poolKey w t)
  sub : Lp.hasSubscriber w t = true → Lp.SubscriberCallable w t
  /-- Neither currency is one of the two contracts. -/
  cur : ∀ i, Lp.currency w t i ≠ manager ∧ Lp.currency w t i ≠ Posm.addr
  fits : ∀ i, Lp.owed w t x i < 2 ^ 127

/-- **The gas given to the paying call for each of a pool's two currencies.** -/
structure Lp.PayGas where
  /-- For the payment in currency 0. -/
  forCurrency0 : Nat
  /-- For the payment in currency 1. -/
  forCurrency1 : Nat

/-- The gas given to the paying call on a side. -/
def Lp.PayGas.forSide (gas : Lp.PayGas) : Side → Nat
  | .token0 => gas.forCurrency0
  | .token1 => gas.forCurrency1

/-! ### The run -/

/-- The world a run returns to, when it settles successfully. -/
def Lp.returned? (execution : TopLevel.Execution) : Option World :=
  match execution.settled with
  | .ok (.success _ _ _ w _ _) => some w
  | _ => none

/-- A frame runs one of the two contracts: as its account, with its code. -/
def Lp.Ours (ctx : CallContext) : Prop :=
  (ctx.recipient = manager ∧ ctx.code = managerCode) ∨ (ctx.recipient = Posm.addr ∧ ctx.code = Posm.code)

/-- A frame runs the position manager. -/
def Lp.RunsPosm (ctx : CallContext) : Prop := ctx.recipient = Posm.addr ∧ ctx.code = Posm.code

/-- `take(address,address,uint256)`. -/
def selTake : Nat := selector "take(address,address,uint256)"

open Classical in
open Classical in
/-- A token's reply the manager accepts: empty, or at least a word whose first word is one. -/
def Lp.Accepted (out : Bytes) : Prop := out = [] ∨ (32 ≤ out.length ∧ replyWord out 0 = 1)

/-- The calldata of `transfer(r, x)`. -/
def Lp.transferCalldata (r : Address) (x : Nat) : Bytes := (wordOf selTransfer).drop 28 ++ addrWord r ++ wordOf x

/-! ### The words a withdrawal reads -/

/-- The position manager's watched slots, with the owner and the filed key's preimage
taken from the reading. -/
def Posm.tokenPreimages (t : U256) (owner a : Address) (filed : Bytes) : List Bytes :=
  [Posm.tokenPre t Posm.ownerOfBase, Posm.tokenPre t Posm.approvedBase, Posm.tokenPre t Posm.subscriberBase,
    Posm.tokenPre t Posm.infoBase, Posm.operatorInnerPre owner, Posm.operatorPre owner a, filed]

/-- The preimages at a point in the execution. -/
def Posm.listedPre (w : World) (t : U256) (a : Address) : List Bytes :=
  Posm.tokenPreimages t (Lp.owner w t) a (Posm.poolKeyPre w t)

/-- The preimages read from the state in an account proof. -/
def Posm.listedPreAt (s : State) (t : U256) (a : Address) : List Bytes :=
  Posm.tokenPreimages t (Lp.ownerAt s t) a (Posm.poolKeyPreAt s t)

/-! ### A transaction that carries the request -/

/-- A fee-market (EIP-1559) transaction. -/
def Lp.FeeMarket (tx : Jaune.Transaction) : Prop :=
  match tx.type with
  | .eip1559 .. => True
  | _ => False

/-- The transaction carries the request: to the position manager, no value, the request as data. -/
def Lp.Carries (tx : Jaune.Transaction) (cd : Bytes) : Prop :=
  tx.type.to? = some Posm.addr ∧ tx.value = 0 ∧ tx.data = cd

/-- **The prepared transaction**: the admitted transaction `tx`, starting on `σ` in `block`, is
prepared (`Transaction.prepare`: its nonce and fee taken) as `prep`, and its top-level input
prepares the frame `f`. These are the steps of `Transaction.run` before any code runs. -/
def Lp.Prepares (block : BlockContext) (σ : State) (tx : Jaune.Transaction) (adm : Transaction.Admitted)
    (prep : Transaction.Prepared) (f : Frame) : Prop :=
  Transaction.prepare block σ adm tx = .ok prep ∧
    ∃ refund, TopLevel.prepare prep.input = .ok (.frame f.message f.checkpoint refund)

/-! ### Checks of the constants the bytes fix -/

-- The lock slot is the runtime's `PUSH32` operand (pc `0x20fd`, read by the `TLOAD` at `0x211e` and
-- masked by the `AND` at `0x211f`, on the withdrawal's path; pc `0x152d` and `0x154e` are the same
-- read in `modifyLiquiditiesWithoutUnlock`).
#guard Posm.lockSlot = 0x0aedd6bde10e3aa2adec092b02a3e3e805795516cda41f27aa145b8f300af87a

-- The certified runtime has the deployed length.
#guard Posm.code.size = 23877

-- The selectors, against their ABI derivation (`scripts/keccak.py`'s `selector` of the same
-- signatures gives the same words), and where the certified runtime holds them: the incoming one in
-- the dispatcher (`PUSH4` at byte 436), the outgoing ones as left-aligned `PUSH32` operands (bytes
-- 16,156 and 17,123).
#guard selModifyLiquidities = 0xdd46508f
#guard selTake = 0x0b0d9c09
#guard selModifyLiquidity = 0x5a6bcfda
#guard (Posm.code.toList.drop 436).take 5 = 0x63 :: (wordOf selModifyLiquidities).drop 28
#guard (Posm.code.toList.drop 16156).take 33 = 0x7f :: (wordOf (selTake * 2 ^ 224))
#guard (Posm.code.toList.drop 17123).take 33 = 0x7f :: (wordOf (selModifyLiquidity * 2 ^ 224))

-- The actions' codes are constants of the runtime's action dispatch (`PUSH1 code DUP2 SUB PUSH2 _
-- JUMPI`, the test `action == code`): `0x01` at byte `0x3847`, `0x11` at byte `0x3934`.
#guard Lp.actions = [0x01, 0x11]
#guard (Posm.code.toList.drop 0x3847).take 4 = [0x60, 0x01, 0x81, 0x03]
#guard (Posm.code.toList.drop 0x3934).take 4 = [0x60, 0x11, 0x81, 0x03]

-- Each mapping base the statements use is hashed by the runtime: `PUSH1 base PUSH1 0x20 MSTORE`,
-- before a `KECCAK256` (a linear sweep finds exactly the bases 2, 3, 4, 5, 6, 7, 9 and 10).
#guard ((Posm.code.toList.drop 0xb30).take 5).map UInt8.toNat = [0x60, Posm.ownerOfBase, 0x60, 0x20, 0x52]
#guard ((Posm.code.toList.drop 0xc4b).take 5).map UInt8.toNat = [0x60, Posm.approvedBase, 0x60, 0x20, 0x52]
#guard ((Posm.code.toList.drop 0x8b4).take 5).map UInt8.toNat = [0x60, Posm.operatorBase, 0x60, 0x20, 0x52]
#guard ((Posm.code.toList.drop 0xefe).take 5).map UInt8.toNat = [0x60, Posm.subscriberBase, 0x60, 0x20, 0x52]
#guard ((Posm.code.toList.drop 0xcac).take 5).map UInt8.toNat = [0x60, Posm.infoBase, 0x60, 0x20, 0x52]
#guard ((Posm.code.toList.drop 0x26c1).take 5).map UInt8.toNat = [0x60, Posm.poolKeysBase, 0x60, 0x20, 0x52]

end Blanc.V4
