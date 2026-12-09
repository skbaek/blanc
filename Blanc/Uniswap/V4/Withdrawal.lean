import Blanc.Uniswap.V4.Solvency
import Blanc.Lift.UniswapV4.PositionManager.Cert
import Blanc.Chain.PremiseAlong

/-!
# Withdrawal by a liquidity provider (F5), as a statement

A **draft for the user to freeze**; nothing here is proved, and no proof starts before the freeze
(fixed decision 2). Each `def … : Prop` below is the statement or one of the definitions it reads;
each definition is written from the two contracts' storage, Jaune's frame runs and the history's
points, never from the conclusion it serves.

**The surface** (goal section 3.1). *Take a position token that holds liquidity, an amount from
nothing up to all of it, and a recipient. There is a withdrawal request for them, fixed by the
token, the amount and the recipient (`Lp.withdrawal`). At any observed moment when the manager is
locked and no request is in progress, an account on the holder's side can send it, and the call
succeeds. The recipient is paid, in each currency in which something is owed, exactly what the
token is owed for that part. When the call returns, the token's liquidity is lower by exactly the
amount, and the fees owed to the token are counted afresh from the removal.* The transaction form:
any fee-market transaction from an account on the holder's side that carries the request, and that
the block admits, succeeds in the same way.

**The headlines.**

* `v4_withdraws G`, the call form, whose outcome `Lp.Withdrawn` says the liquidity fact when the
  call returns;
* `v4_withdraws_tx G`, the transaction form, with the same outcome.

Two weaker forms are kept as lemma targets and are **not offered for freeze**:
`Lp.withdrawsAtRemoval G` and `Lp.withdrawsTxAtRemoval G`, whose outcome `Lp.Paid` says the
liquidity fact only where the books are updated for the removal, not again when the call returns.
The headlines are proved from them and a lemma about the position manager's lock (goal row F5).

`G` is the **gas figure** (`Lp.GasFigure`): one number per fork for the whole call, as a function of
whether the token has a subscriber and of the outside code's costs. It is a parameter because it
is not yet computed: the walk (W12) owes it. **Nothing here is frozen yet.** F5 is frozen only once
the walk delivers the figure `withdrawGas` as a closed term, checked to sit under the
per-transaction gas cap of every covered fork that has one; what is then frozen is
`v4_withdraws withdrawGas` and `v4_withdraws_tx withdrawGas`. `∀ G, v4_withdraws G` is false (take
`G = 0`).

**Clause by clause** (the row F5 of the goal, its words on the left, the Lean on the right).

| The row | The statement |
|---|---|
| "at any observed moment when the manager is locked" | `hist.Observed q`, `Locked (hist.world q)` |
| "and the position manager's own lock is clear" | `Lp.NoRequest (hist.world q)`: the lock word's low 160 bits are zero, as the bytecode reads it (`TLOAD` at pc `0x211e`, then `AND` with `2^160 − 1` at pc `0x211f`) |
| "the holder of a position token …, or a caller it has approved … its holder, the address approved for it, or an operator of the holder; it may be a contract. It is not the zero address" | `Lp.Eligible.side : Lp.OnHolderSide w a t` |
| "whose position holds liquidity" | `Lp.Eligible.holds : 0 < Lp.liquidity w t` |
| "a decrease of that position by any amount, from nothing up to all of its liquidity" | `x ≤ Lp.liquidity w t` (`Lp.Eligible.part`), and the request `Lp.withdrawal w t x r` |
| "followed by a take of the pair to a recipient" | the request's second action (`Lp.takePairParams`) |
| "The recipient is neither of the two contracts … those two values [1 and 2] are not recipients the statement admits" | `Lp.Eligible.admits : Lp.Admits r` |
| "The request sets its deadline and its minimum amounts so that neither can fail" | `Lp.withdrawal`: deadline `2^256 − 1`, minima `0` |
| "The pool's hook has no removal-time callback" | `Lp.Eligible.quiet : Lp.NoRemovalHook (Lp.poolKey w t)` |
| "Each token is well behaved over the history and over this transaction … every step of it" | `Token.HonestAlong manager (R i) span p` for each currency that is a token, `span` the history's points up to the moment followed by every point of the call's run (on the history's points alone it is F4's `Token.HonestOn`: `Token.honestOn_iff_honestAlong`) |
| "and so is the hash premise" | `Lp.Apart w t a span p`, over `SlotsApartAlong` (F4's `SlotsApart` on the history's points: `slotsApart_iff_slotsApartAlong`) |
| "The code being paid cooperates … conditional" | `Lp.Asks … c` for every call `c` of the run; `Lp.Cooperates` for a paying call, `Lp.SubscriberAnswers` for the notice, nothing for any other |
| "A subscriber, if the position has one, is neither of the two contracts and has code in the state the call starts from" | `Lp.Eligible.sub` |
| "The amounts fit the manager's integer widths" | `Lp.Eligible.fits : ∀ i, Lp.owed w t x i < 2^127` |
| "the call is given a stated gas, one figure for the whole transaction" | `G fork (Lp.hasSubscriber w t) g gs ≤ f.message.gas`, and the stated depth `Lp.withdrawDepth d ds ≤ f.message.context.depthLeft` |
| "What the position manager records for the token … are read from the state at that moment" | every `Lp.` reader takes `w = hist.world q` |
| "That the position manager's code is at its address follows from the histories the statement ranges over (I1)" | goal row I1's fallback: the code is read from the state at the moment, `Lp.Eligible.placed : w.state.getCode Posm.addr = Posm.code`, inside the eligibility bundle, so that no history cut and no account proof is needed and the headline does not name the position manager |
| "Solvency supplies the funds … no premise is made about the manager's balance" | no premise on any balance |
| "Success means that the call returns with the manager locked again" | `Lp.Paid` (inside `Lp.Withdrawn`): `Lp.returned? root = some w'`, `Locked w'` (and `Lp.NoRequest w'`) |
| "for each currency owed a positive amount the manager made its payment … exactly one … named by its place in the execution" | `List.Forall₂ (Lp.Pays …) (Lp.owedSides w t x) (Lp.payments root)` |
| "For ether the payment is the value the call to the recipient carries. For a token it is the `transfer` … whose reply it accepted … The conclusion states that the recipient was credited the amount at the paying call" | `Lp.PaysEther`, `Lp.PaysToken` (with `Lp.Accepted` and the credit under the token's reader; item E's reading) |
| "Where the manager updates its books for this removal, the recorded liquidity falls by exactly the amount removed and, if liquidity remains, the fee snapshot is set to the growth inside the range as the books stand at that update" | `Lp.Removed`: the run's one `modifyLiquidity` call from the position manager, kept, at the world it returns |
| "the frozen headline says that when the call returns the token's liquidity is lower by exactly the amount" | `Lp.Withdrawn`: `Lp.Paid` and `Lp.liquidity w' t = Lp.liquidity w t − x` at the returned world (absent from the lemma target's `Lp.Paid`) |
| "*The transaction form* … processed and makes the same payments … for a block in progress … fee-market transactions … the gas asked for is what is left after the transaction's intrinsic cost" | `v4_withdraws_tx` over `Lp.Ahead hist`, `Transaction.admit … = .ok adm`, `adm.sender = a`, `Lp.FeeMarket tx`, `Lp.Carries tx …`, `G … ≤ (allocateEvmGas …).executionGas`; the premises on outside code are stated over the root the prepared transaction enters (`Lp.Prepares`, `Lp.topRoot`), and `Transaction.run … = .ok …` is concluded under them |

**Owed objects** (none is an axiom or an `opaque`; each is a definition or a parameter).

* The gas figure `G` (a parameter: the walk's deliverable).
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

/-- The preimage of a token-keyed mapping entry at `base`. -/
def Posm.tokenPre (t : U256) (base : Nat) : Bytes := mapPre (wordOf t.toNat) base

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

/-- The token's holder (`_ownerOf[t]`); zero when the token does not exist. -/
def Lp.holder (w : World) (t : U256) : Address :=
  wordAddr (sload Posm.addr w (hashSlot (Posm.tokenPre t Posm.ownerOfBase) 0))

/-- The address approved for the token (`getApproved[t]`). -/
def Lp.approved (w : World) (t : U256) : Address :=
  wordAddr (sload Posm.addr w (hashSlot (Posm.tokenPre t Posm.approvedBase) 0))

/-- `a` is an operator of `h` (`isApprovedForAll[h][a]`, a `bool`). -/
def Lp.IsOperator (w : World) (h a : Address) : Prop :=
  bits (sload Posm.addr w (hashSlot (Posm.operatorPre h a) 0)) 0 8 ≠ 0

/-- **The holder's side**: the token exists, `a` is not the zero address, and `a` is its holder,
the address approved for it, or an operator of the holder. -/
def Lp.OnHolderSide (w : World) (a : Address) (t : U256) : Prop :=
  Lp.holder w t ≠ 0 ∧ a ≠ 0 ∧ (a = Lp.holder w t ∨ a = Lp.approved w t ∨ Lp.IsOperator w (Lp.holder w t) a)

/-- **No request is in progress**: the position manager's lock is clear, read as its bytecode reads
it (the low 160 bits of the lock word). -/
def Lp.NoRequest (w : World) : Prop := bits (tload Posm.addr w Posm.lockSlot) 0 160 = 0

/-- The pool the token's record names: the key filed under its id's first 25 bytes
(`| currency0 |`, `| tickSpacing | fee | currency1 |`, `| hooks |`). -/
def Lp.poolKey (w : World) (t : U256) : PoolKey :=
  let s := hashSlot (Posm.poolKeyPre w t) 0
  let w1 := sload Posm.addr w ((s + 1) % 2 ^ 256)
  { currency0 := wordAddr (sload Posm.addr w s)
    currency1 := wordAddr w1
    fee := ⟨bits w1 160 24, Nat.mod_lt _ (Nat.two_pow_pos 24)⟩
    tickSpacing := TickIndex.ofInt (Blanc.CL.wrapI 24 (bits w1 184 24))
    hooks := wordAddr (sload Posm.addr w ((s + 2) % 2 ^ 256)) }

/-- The position the token's record names: in that pool, owned by the position manager, at the
record's range, with the token id as salt. -/
def Lp.position (w : World) (t : U256) : Pos where
  key := Lp.poolKey w t
  owner := Posm.addr
  lo := TickIndex.ofInt (Blanc.CL.wrapI 24 (bits (Posm.info w t) 8 24))
  hi := TickIndex.ofInt (Blanc.CL.wrapI 24 (bits (Posm.info w t) 32 24))
  salt := t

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

/-- The sides on which something is owed, in the order the position manager takes them. -/
def Lp.owedSides (w : World) (t : U256) (x : Nat) : List (Fin 2) :=
  ([0, 1] : List (Fin 2)).filter fun i => 0 < Lp.owed w t x i

/-- The token has a subscriber (the record's flag). -/
def Lp.hasSubscriber (w : World) (t : U256) : Bool := bits (Posm.info w t) 0 8 ≠ 0

/-- The token's subscriber. -/
def Lp.subscriber (w : World) (t : U256) : Address :=
  wordAddr (sload Posm.addr w (hashSlot (Posm.tokenPre t Posm.subscriberBase) 0))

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

/-- The parameters of a decrease: the token, the amount, minima `0` and `0`, no hook data. -/
def Lp.decreaseParams (t : U256) (x : Nat) : Bytes :=
  wordOf t.toNat ++ wordOf x ++ wordOf 0 ++ wordOf 0 ++ wordOf 160 ++ wordOf 0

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

/-! ### The premises on the moment and the inputs -/

/-- **Eligibility**: the premises of a withdrawal about the moment `w`, the token, the sender and
the inputs. -/
structure Lp.Eligible (w : World) (t : U256) (a : Address) (x : Nat) (r : Address) : Prop where
  /-- The position manager's code is in place, read from the state at the moment (goal row I1's
  fallback: no history cut at its creation and no account proof for it). -/
  placed : w.state.getCode Posm.addr = Posm.code
  side : Lp.OnHolderSide w a t
  /-- The token's position holds liquidity. -/
  holds : 0 < Lp.liquidity w t
  part : x ≤ Lp.liquidity w t
  admits : Lp.Admits r
  quiet : Lp.NoRemovalHook (Lp.poolKey w t)
  sub : Lp.hasSubscriber w t = true → Lp.SubscriberCallable w t
  /-- Neither currency is one of the two contracts. -/
  cur : ∀ i, Lp.currency w t i ≠ manager ∧ Lp.currency w t i ≠ Posm.addr
  fits : ∀ i, Lp.owed w t x i < 2 ^ 127

/-- **The call**: a message call from `a` to the position manager running its code, with calldata
`cd`, no value, not static, entered from world `w`, under a covered fork. -/
structure Lp.Sends (f : Frame) (a : Address) (cd : Bytes) (w : World) : Prop where
  kind : f.message.kind = .call
  caller : f.message.context.caller = a
  recipient : f.message.context.recipient = Posm.addr
  target : f.message.target = some Posm.addr
  codeAddress : f.message.codeAddress = some Posm.addr
  code : f.message.context.code = w.state.getCode Posm.addr
  value : f.message.context.value = 0
  calldata : f.message.context.calldata = cd
  notStatic : f.message.context.isStatic = false
  world : f.checkpoint.world = w
  fork : f.message.context.block.fork ∈ managerForks

/-- The gas figure: one number per fork for the whole call, from whether the token has a
subscriber, the gas `g i` each paying call is given and the gas `gs` the notice is given. -/
abbrev Lp.GasFigure : Type := Fork → Bool → (Fin 2 → Nat) → Nat → Nat

/-- The stated depth: the call's depth left covers the four frames down to a paying call (the
position manager, the manager's `unlock`, the callback, the manager's `take`) and the three down to
the notice. -/
def Lp.withdrawDepth (d : Fin 2 → Nat) (ds : Nat) : Nat := max (4 + max (d 0) (d 1)) (3 + ds)

/-! ### The run -/

/-- The run of the call, when it enters code. -/
def Lp.root (f : Frame) : Option Root :=
  match enter f with
  | .run r => some (Root.ofEntry f r)
  | .done _ => none

/-- The world a run returns to, when it settles successfully. -/
def Lp.returned? (root : Root) : Option World :=
  match root.settled with
  | .ok (.success _ _ _ w _ _) => some w
  | _ => none

/-- The world a call hands back, when it succeeded. -/
def Lp.callWorld? (c : Frame.Run.Call) : Option World :=
  match c.result with
  | .ok (.success _ _ _ w _ _) => some w
  | _ => none

/-- A frame runs one of the two contracts: as its account, with its code. -/
def Lp.Ours (ctx : CallContext) : Prop :=
  (ctx.recipient = manager ∧ ctx.code = managerCode) ∨ (ctx.recipient = Posm.addr ∧ ctx.code = Posm.code)

/-- A frame runs the position manager. -/
def Lp.RunsPosm (ctx : CallContext) : Prop := ctx.recipient = Posm.addr ∧ ctx.code = Posm.code

/-- A call made in the two contracts' own layer: its caller and every frame enclosing it run one of
the two contracts (no outside code stands between it and the call's root). -/
def Lp.OwnLayer (c : Frame.Run.Call) : Prop :=
  Lp.Ours c.site.node.start.context ∧ ∀ ctx ∈ c.site.enclosing, Lp.Ours ctx

/-- `take(address,address,uint256)`. -/
def selTake : Nat := selector "take(address,address,uint256)"

/-- `modifyLiquidity((address,address,uint24,int24,address),(int24,int24,int256,bytes32),bytes)`. -/
def selModifyLiquidity : Nat := selector ("modifyLiquidity(" ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")

/-- A call of the position manager, in the own layer, to the manager, selecting `sel`. -/
def Lp.PosmCalls (sel : Nat) (c : Frame.Run.Call) : Prop :=
  Lp.OwnLayer c ∧ Lp.RunsPosm c.site.node.start.context ∧ c.child.message.context.recipient = manager ∧
    calldataSelector c.child.message.context.calldata = sel

/-- A call made by the frame of one of the run's takes (the manager's paying calls). -/
def Lp.FromTake (root : Root) (c : Frame.Run.Call) : Prop :=
  Lp.OwnLayer c ∧ ∃ tk ∈ root.run.calls, Lp.PosmCalls selTake tk ∧ c.site.path = tk.path

/-- A call made by the frame of one of the run's takes of currency `cur` (the take's first argument
is `cur`). -/
def Lp.FromTakeOf (root : Root) (cur : Address) (c : Frame.Run.Call) : Prop :=
  Lp.OwnLayer c ∧ ∃ tk ∈ root.run.calls, Lp.PosmCalls selTake tk ∧
    calldataWord tk.child.message.context.calldata 0 = cur.toU256.toNat ∧ c.site.path = tk.path

open Classical in
/-- **The withdrawal's payments**, named by their place: the calls the frames of the run's own takes
make, in execution order. -/
noncomputable def Lp.payments (root : Root) : List Frame.Run.Call :=
  root.run.calls.filter fun c => decide (Lp.FromTake root c)

open Classical in
/-- The removals: the position manager's calls of the manager's `modifyLiquidity` in the own layer. -/
noncomputable def Lp.removals (root : Root) : List Frame.Run.Call :=
  root.run.calls.filter fun c => decide (Lp.PosmCalls selModifyLiquidity c)

/-- A token's reply the manager accepts: empty, or at least a word whose first word is one. -/
def Lp.Accepted (out : Bytes) : Prop := out = [] ∨ (32 ≤ out.length ∧ replyWord out 0 = 1)

/-- The calldata of `transfer(r, x)`. -/
def Lp.transferCalldata (r : Address) (x : Nat) : Bytes := (wordOf selTransfer).drop 28 ++ addrWord r ++ wordOf x

/-- **A payment of `x` wei to `r`**: the manager's call to `r` carrying the value, which succeeded
and was kept. -/
def Lp.PaysEther (c : Frame.Run.Call) (r : Address) (x : Nat) : Prop :=
  c.child.message.kind = .call ∧ c.child.message.context.caller = manager ∧
    c.child.message.context.recipient = r ∧ c.child.message.transfersValue = true ∧
    c.child.message.context.value.toNat = x ∧ (Lp.callWorld? c).isSome ∧ c.site.kept = true

/-- **A payment of `x` of token `R` to `r`**: the manager's `transfer(r, x)` to the token, which
succeeded with a reply the manager accepts, credited `r` with `x` under the token's reader across the
call, and was kept. -/
def Lp.PaysToken (R : Token) (c : Frame.Run.Call) (r : Address) (x : Nat) : Prop :=
  c.child.message.kind = .call ∧ c.child.message.context.caller = manager ∧
    c.child.message.context.recipient = R.addr ∧ c.child.message.context.value = 0 ∧
    c.child.message.context.calldata = Lp.transferCalldata r x ∧
    (∃ out gl sg w' sub tr, c.result = .ok (.success out gl sg w' sub tr) ∧ Lp.Accepted out ∧
      R.balance w' r = R.balance c.child.checkpoint.world r + x) ∧
    c.site.kept = true

/-- The payment on side `i`: of what the token is owed there, in its currency. -/
def Lp.Pays (R : Fin 2 → Token) (w : World) (t : U256) (x : Nat) (r : Address) (i : Fin 2)
    (c : Frame.Run.Call) : Prop :=
  if Lp.currency w t i = 0 then Lp.PaysEther c r (Lp.owed w t x i) else Lp.PaysToken (R i) c r (Lp.owed w t x i)

/-- **The removal left the position as it should**: the run makes exactly one removal, it succeeded
and was kept, and at the world it hands back the recorded liquidity is lower by exactly `x` and, if
liquidity remains, the fee snapshot on each side is the growth inside the range there. -/
def Lp.Removed (root : Root) (w : World) (t : U256) (x : Nat) : Prop :=
  let p := Lp.position w t
  ∃ c wr, Lp.removals root = [c] ∧ Lp.callWorld? c = some wr ∧ c.site.kept = true ∧
    positionLiquidity wr p = Lp.liquidity w t - x ∧
    (x < Lp.liquidity w t → ∀ i, positionLast wr p i = feeGrowthInsideAt wr p.key i p.lo p.hi)

/-- An outcome of a withdrawal: of the token readers, the moment's world, the token, the amount, the
recipient and the run. -/
abbrev Lp.Outcome : Type := (Fin 2 → Token) → World → U256 → Nat → Address → Root → Prop

/-- **The withdrawal is paid**: the call returns with the manager locked again and no request in
progress; the recipient is paid, once for each side owed something and in order, exactly what is
owed; and the removal left the position as it should, where the books were updated for it. -/
def Lp.Paid : Lp.Outcome := fun R w t x r root =>
  ∃ w', Lp.returned? root = some w' ∧ Locked w' ∧ Lp.NoRequest w' ∧
    List.Forall₂ (Lp.Pays R w t x r) (Lp.owedSides w t x) (Lp.payments root) ∧
    Lp.Removed root w t x

/-- **The withdrawal is made**: it is paid (`Lp.Paid`), and when the call returns the token's
liquidity is lower by exactly `x`. -/
def Lp.Withdrawn : Lp.Outcome := fun R w t x r root =>
  Lp.Paid R w t x r root ∧ ∀ w', Lp.returned? root = some w' → Lp.liquidity w' t = Lp.liquidity w t - x

/-! ### What is asked of outside code -/

/-- A paying call on side `i`: made by the frame of a take of side `i`'s currency to code other than
the two contracts, to the recipient for ether, to the currency for a token. -/
def Lp.PaymentOn (root : Root) (w : World) (t : U256) (r : Address) (i : Fin 2) (c : Frame.Run.Call) : Prop :=
  Lp.FromTakeOf root (Lp.currency w t i) c ∧ ¬ Lp.Ours c.child.message.context ∧
    c.child.message.context.recipient = (if Lp.currency w t i = 0 then r else Lp.currency w t i)

/-- The amount a paying call moves: its value for ether, its `transfer` amount for a token. -/
def Lp.paidAmount (w : World) (t : U256) (i : Fin 2) (c : Frame.Run.Call) : Nat :=
  if Lp.currency w t i = 0 then c.child.message.context.value.toNat else calldataWord c.child.message.context.calldata 1

/-- **Cooperation of a paying call** (conditional, J3): if it is given at least `g i` gas and `d i`
depth, is not static and, for a token, finds the manager holding at least the amount in the world it
is entered in, then it succeeds within `g i` gas; for a token its reply is accepted and the
recipient is credited exactly the amount across it; and every delta in the manager is as it was. -/
def Lp.Cooperates (R : Fin 2 → Token) (w : World) (t : U256) (r : Address) (g d : Fin 2 → Nat) (i : Fin 2)
    (c : Frame.Run.Call) : Prop :=
  let m := c.child.message
  let w₀ := c.child.checkpoint.world
  g i ≤ m.gas → d i ≤ m.context.depthLeft → m.context.isStatic = false →
    (Lp.currency w t i ≠ 0 → Lp.paidAmount w t i c ≤ (R i).balance w₀ manager) →
    ∃ out gl sg w' sub tr, c.result = .ok (.success out gl sg w' sub tr) ∧ m.gas ≤ gl + g i ∧
      (Lp.currency w t i ≠ 0 → Lp.Accepted out ∧ (R i).balance w' r = (R i).balance w₀ r + Lp.paidAmount w t i c) ∧
      ∀ a cur, delta w' a cur = delta w₀ a cur

/-- The notice to the token's subscriber: the position manager's call, in the own layer, to the
subscriber, which is neither contract. -/
def Lp.Notice (w : World) (t : U256) (c : Frame.Run.Call) : Prop :=
  Lp.OwnLayer c ∧ Lp.RunsPosm c.site.node.start.context ∧ ¬ Lp.Ours c.child.message.context ∧
    c.child.message.context.recipient = Lp.subscriber w t

/-- **What is asked of the subscriber**: given at least `gs` gas and `ds` depth, not static, it
returns successfully within `gs` and leaves every delta in the manager as found. -/
def Lp.SubscriberAnswers (gs ds : Nat) (c : Frame.Run.Call) : Prop :=
  let m := c.child.message
  let w₀ := c.child.checkpoint.world
  gs ≤ m.gas → ds ≤ m.context.depthLeft → m.context.isStatic = false →
    ∃ out gl sg w' sub tr, c.result = .ok (.success out gl sg w' sub tr) ∧ m.gas ≤ gl + gs ∧
      ∀ a cur, delta w' a cur = delta w₀ a cur

/-- **What is asked of one call of the run** (OUTSIDE): cooperation of a paying call, the answer of
the notice, and nothing of any other call. -/
def Lp.Asks (R : Fin 2 → Token) (w : World) (t : U256) (r : Address) (g d : Fin 2 → Nat) (gs ds : Nat)
    (root : Root) (c : Frame.Run.Call) : Prop :=
  (∀ i, Lp.PaymentOn root w t r i c → Lp.Cooperates R w t r g d i c) ∧ (Lp.Notice w t c → Lp.SubscriberAnswers gs ds c)

/-! ### The premises over the span: tokens and hashes

The token premise is `Blanc.Chain.Token.HonestAlong` and the hash premise is built on
`Blanc.Chain.SlotsApartAlong` (`Blanc/Chain/PremiseAlong.lean`): F4's `Token.HonestOn` and
`SlotsApart` over a list of points that goes on past the history, into the withdrawal's run. -/

/-- The position manager's words a withdrawal reads, by their preimages. -/
def Posm.listedPre (w : World) (t : U256) (a : Address) : List Bytes :=
  [Posm.tokenPre t Posm.ownerOfBase, Posm.tokenPre t Posm.approvedBase, Posm.tokenPre t Posm.subscriberBase,
    Posm.tokenPre t Posm.infoBase, Posm.operatorInnerPre (Lp.holder w t), Posm.operatorPre (Lp.holder w t) a,
    Posm.poolKeyPre w t]

/-- **The hash premise of a withdrawal** (HASH): for the manager, over its words for the position in
both currencies; for the position manager, over its words for the token and the sender, its lock's
constant and its eleven plain slots. -/
def Lp.Apart (w : World) (t : U256) (a : Address) (pts : List Point) (p : Nat) : Prop :=
  SlotsApartAlong manager constantPres plainSlots pts p
      (listedPre (Lp.currency w t 0) ∅ {Lp.position w t} ∪ listedPre (Lp.currency w t 1) ∅ {Lp.position w t}).toList ∧
    SlotsApartAlong Posm.addr [asciiBytes "LockedBy"] Posm.plainSlots pts p (Posm.listedPre w t a)

/-! ### The call form -/

/-- **The call form, for an outcome `Out`.** For every covered history, place `p` at which the
manager is rooted, and observed place `q` after it at which the manager is locked and no request is
in progress; for every token `t`, sender `a`, amount `x` and recipient `r` eligible at `q`'s world
`w` (`Lp.Eligible`); for every choice of token readers `R` for its currencies, and, where one is
ether, the ether premise; for every gas and depth the outside code is to be given; and for every
call `f` that sends the withdrawal request `Lp.withdrawal w t x r` from `a` in `w` (`Lp.Sends`)
with at least the stated gas and depth: the call enters code, and if the tokens are honest and the
hashes apart over the history up to `q` followed by every point of the call's run, and every call
of the run is answered as `Lp.Asks` asks, then `Out` holds of the run. -/
def Lp.CallForm (G : Lp.GasFigure) (Out : Lp.Outcome) : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p q : hist.Place),
    ManagerRooted hist p → p ≤ q →
    hist.Observed q → Locked (hist.world q) → Lp.NoRequest (hist.world q) →
    ∀ (t : U256) (a r : Address) (x : Nat), Lp.Eligible (hist.world q) t a x r →
    ∀ (R : Fin 2 → Token), (∀ i, Lp.currency (hist.world q) t i ≠ 0 → (R i).addr = Lp.currency (hist.world q) t i) →
    ((∃ i, Lp.currency (hist.world q) t i = 0) → hist.EtherBelowFrom p) →
    ∀ (g d : Fin 2 → Nat) (gs ds : Nat) (f : Frame),
      Lp.Sends f a (Lp.withdrawal (hist.world q) t x r) (hist.world q) →
      G f.message.context.block.fork (Lp.hasSubscriber (hist.world q) t) g gs ≤ f.message.gas →
      Lp.withdrawDepth d ds ≤ f.message.context.depthLeft →
      ∃ root, Lp.root f = some root ∧
        let span := hist.points.take (q.val + 1) ++ rootPoints (hist.pt q).block root
        (∀ i, Lp.currency (hist.world q) t i ≠ 0 → Token.HonestAlong manager (R i) span p.val) →
        Lp.Apart (hist.world q) t a span p.val →
        (∀ c ∈ root.run.calls, Lp.Asks R (hist.world q) t r g d gs ds root c) →
        Out R (hist.world q) t x r root

/-- **F5, withdrawal, the call form** (`v4_withdraws G`). For every covered history, place at which
the manager is rooted, and observed moment after it at which the manager is locked and no request
is in progress; for every position token holding liquidity, account on its holder's side, amount
from nothing up to all of its liquidity, and admitted recipient, eligible at that moment; for every
call that sends the withdrawal request for them from that account with at least the stated gas and
depth: the call enters code, and if the tokens are honest and the hashes apart over the history and
the call, and the outside code the call reaches answers as asked, then the withdrawal is made
(`Lp.Withdrawn`): the call returns with the manager locked and no request in progress, the
recipient is paid exactly what the token is owed in each currency owed something, the removal
updated the books as it should, and the token's liquidity at the return is lower by exactly the
amount. -/
def v4_withdraws (G : Lp.GasFigure) : Prop := Lp.CallForm G Lp.Withdrawn

/-- The call form with the weaker outcome `Lp.Paid` (the liquidity fact at the removal's update
only). **A lemma target, not offered for freeze**: `v4_withdraws` is proved from it. -/
def Lp.withdrawsAtRemoval (G : Lp.GasFigure) : Prop := Lp.CallForm G Lp.Paid

/-! ### The transaction form -/

/-- **A block in progress on the history**: any block context under a covered fork, whose
pre-execution system calls and first transactions have run from the history's last state. -/
structure Lp.Ahead (hist : History) where
  block : BlockContext
  fork_mem : block.fork ∈ managerForks
  pre : Body.Phase
  preRan : PreRoots block hist.now.state pre
  earlier : List Jaune.Transaction
  txs : Body.Phase
  txsRan : txs.Ran block pre.final (Jaune.Body.transactionOperations earlier)

/-- The state where the next transaction of the block in progress starts. -/
def Lp.Ahead.state {hist : History} (h : Lp.Ahead hist) : State := h.txs.final.state

/-- The points of the block in progress so far. -/
def Lp.Ahead.points {hist : History} (h : Lp.Ahead hist) : List Point :=
  opsPoints hist.runs.length hist.now.state (h.pre.records ++ h.txs.records)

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

/-- The root a top-level frame enters, as `Frame.runTopWithRoot` enters it (from its checkpoint),
when it enters code. -/
def Lp.topRoot (f : Frame) : Option Root :=
  match enterWith f f.checkpoint with
  | .run r => some (Root.ofEntry f r)
  | .done _ => none

/-- The points of a transaction from its start to the end of its root, as `txPoints` lists them:
the state it starts from, the world after its nonce and fee are taken, the top frame's checkpoint,
then the root's points. -/
def Lp.txHeadPoints (b : Nat) (σ : State) (prep : Transaction.Prepared) (root : Root) : List Point :=
  { world := stateWorld σ, block := b } :: { world := prep.input.checkpoint.world, block := b } ::
    { world := root.frame.checkpoint.world, block := b } :: rootPoints b root

/-- **The transaction form, for an outcome `Out`.** For every covered history rooted for the manager
at `p`, every block in progress on it, every token, sender, amount and recipient eligible at the
state where the next transaction starts, and every fee-market transaction carrying the request that
the block admits with sender `a` and whose gas left after its intrinsic cost covers the figure: the
transaction is prepared and its top frame enters code; and if the tokens are honest and the hashes
apart over the history, the block so far and the transaction's points up to the end of that root,
and every call of the root is answered as `Lp.Asks` asks, then the transaction runs (`Transaction.run
… = .ok`), that root is the one its run enters, and `Out` holds of it. Neither lock is asked about:
both are clear when a transaction starts. -/
def Lp.TxForm (G : Lp.GasFigure) (Out : Lp.Outcome) : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p : hist.Place), ManagerRooted hist p →
    ∀ (h : Lp.Ahead hist) (t : U256) (a r : Address) (x : Nat), Lp.Eligible (stateWorld h.state) t a x r →
    ∀ (R : Fin 2 → Token),
      (∀ i, Lp.currency (stateWorld h.state) t i ≠ 0 → (R i).addr = Lp.currency (stateWorld h.state) t i) →
    ((∃ i, Lp.currency (stateWorld h.state) t i = 0) →
      hist.EtherBelowFrom p ∧ totalEther hist.now.state < 2 ^ 256) →
    ∀ (g d : Fin 2 → Nat) (gs ds : Nat) (tx : Jaune.Transaction) (adm : Transaction.Admitted),
      Transaction.admit h.block h.state h.txs.final.toBlockOutput tx h.earlier.length = .ok adm →
      adm.sender = a → Lp.FeeMarket tx → Lp.Carries tx (Lp.withdrawal (stateWorld h.state) t x r) →
      G h.block.fork (Lp.hasSubscriber (stateWorld h.state) t) g gs ≤
        (allocateEvmGas h.block.rules tx.gasLimit adm.intrinsicGas).executionGas →
      Lp.withdrawDepth d ds ≤ 1024 →
      ∃ (prep : Transaction.Prepared) (f : Frame) (root : Root),
        Lp.Prepares h.block h.state tx adm prep f ∧ Lp.topRoot f = some root ∧
        let span := hist.points ++ h.points ++ Lp.txHeadPoints hist.runs.length h.state prep root
        (∀ i, Lp.currency (stateWorld h.state) t i ≠ 0 → Token.HonestAlong manager (R i) span p.val) →
        Lp.Apart (stateWorld h.state) t a span p.val →
        (∀ c ∈ root.run.calls, Lp.Asks R (stateWorld h.state) t r g d gs ds root c) →
        ∃ run bout, Transaction.run h.block h.state h.txs.final.toBlockOutput tx h.earlier.length = .ok (run, bout) ∧
          run.message.enteredRoot = some root ∧ Out R (stateWorld h.state) t x r root

/-- **F5, withdrawal, the transaction form** (`v4_withdraws_tx G`). For every covered history from a
place at which the manager is rooted, every block in progress on it, every position token, account
on its holder's side, amount and recipient eligible where the next transaction starts, and every
fee-market transaction from that account carrying the withdrawal request that the block admits,
with gas enough after its intrinsic cost: if the tokens are honest and the hashes apart over the
history, the block so far and the transaction, and the outside code the transaction reaches answers
as asked, then the transaction is processed and the withdrawal is made (`Lp.Withdrawn`). -/
def v4_withdraws_tx (G : Lp.GasFigure) : Prop := Lp.TxForm G Lp.Withdrawn

/-- The transaction form with the weaker outcome `Lp.Paid`. **A lemma target, not offered for
freeze**: `v4_withdraws_tx` is proved from it. -/
def Lp.withdrawsTxAtRemoval (G : Lp.GasFigure) : Prop := Lp.TxForm G Lp.Paid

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
