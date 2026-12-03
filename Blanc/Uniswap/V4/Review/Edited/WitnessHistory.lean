import Blanc.Uniswap.V4.CreationCode
import Blanc.Chain.History
import Blanc.Uniswap.V4.Exec.WitnessData
import Blanc.Uniswap.V4.Exec.Hook
import Blanc.Uniswap.V4.Exec.Cases
import Blanc.Uniswap.V4.Exec.Claims
import Blanc.Uniswap.V4.Exec.HookFail

/-! COPY of `Blanc/Uniswap/V4/Exec/WitnessHistory.lean` at Blanc `9e21dc644`, made on 2026-12-04 for
`Review/WitnessFees.lean`. Two changes only: the import of `Exec.WitnessKit` (which the file does
not use, and which pulls in the creation walk's heavy modules) is replaced by the two imports the
file needs, and the namespace is `Blanc.V4.WitnessCopy` (with `Blanc.V4.Witness` opened for the data). The history built is the same. -/

/-!
# The witness history: the manager created by mainnet's own transaction, then used

The blocks of the full witness (design note `witness/design.md` in the Plans evidence):

1. the **creation block** (number 21,688,329, Cancun): mainnet's signed transaction
   `0x747e…8528` from `0x6b93…82c1` to the factory `0x48e5…98cb`, run on a start state holding the
   factory's real runtime and its slot-0 salt;
2. the **pool block** (Cancun): from a throwaway test key, a router session that initialises an
   ether/token pool with a hook, adds `10^18` on `[-600, 1200)`, mints ether and token claims to
   the router and settles; then the owner's address (which holds the harness's router code in the
   fixture) makes the router the protocol-fee controller, and the router sets a protocol fee;
3. the **swap block** (Prague, at mainnet's activation timestamp): a transaction that **fails**
   (an unsettled swap session), then a settled exact-input ether-for-token swap session that also
   makes a **swallowed swap whose frame reverts** after writing the pool (the hook rejects its
   second `afterSwap` with a 31-byte reply);

and, for the controls, a **burn block** (all the position's liquidity removed) and a start state
whose token lies in `balanceOf`.

Nothing here runs at elaboration: the history is built by `witnessHistory?` when the checks
module evaluates it. **The key `testKey` is test data**, generated for this fixture alone and
used for nothing else.
-/

namespace Blanc.V4.WitnessCopy

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Exec Blanc.V4.Witness

/-! ### Signing with the test key -/

/-- **TEST DATA**: a throwaway secp256k1 private key generated for this fixture alone
(`secrets.randbits(256)`, 2026-11-28). It controls nothing on any chain. -/
def testKey : Nat := 0x538367117cdabe1dec4ad56c192adf769f8df11c74af6665d0ccce6b0212f53a

/-- The address of a private key: the last 20 bytes of the Keccak of its public point. -/
def addressOfKey (d : Nat) : Address :=
  let Q : secp256k1.Point := EllipticCurve.mulBy secp256k1.generator d
  let h := Bytes.keccak (Q.x.val.toU256.toBytes ++ Q.y.val.toU256.toBytes)
  (Bytes.toAddress? (h.toBytes.drop 12)).getD 0

/-- The test key's account. -/
def testEOA : Address := addressOfKey testKey

/-- An ECDSA signature `(r, s, yParity)` of the 256-bit digest `z` with key `d`, low `s`, with a
deterministic nonce (a Keccak of the key and the digest). -/
def sign (d z : Nat) : Nat × Nat × Nat :=
  let n := secp256k1.curveOrder
  let k := keccakN (wordOf d ++ wordOf z) % (n - 1) + 1
  let R : secp256k1.Point := EllipticCurve.mulBy secp256k1.generator k
  let r := R.x.val % n
  let kinv := (FieldElement.inv (FieldElement.ofNat k : FieldElement n)).val
  let s := kinv * ((z + r * d) % n) % n
  let par := R.y.val % 2
  if n / 2 < s then (r, n - s, 1 - par) else (r, s, par)

/-- A type-2 transaction type on chain 1 to `dst`, empty access list. -/
def eip1559Of (maxPrio maxFee : Nat) (dst : Address) : TransactionType := .eip1559 1 maxPrio maxFee (some dst) []

/-- A type-2 transaction on chain 1 to `dst`, signed with the test key. -/
def signedTx (nonce gas : Nat) (dst : Address) (value : Nat) (data : Bytes) (maxPrio maxFee : Nat) :
    Transaction :=
  let u : Transaction := ⟨nonce.toUInt64, gas, value, data, 0, [], [], eip1559Of maxPrio maxFee dst⟩
  let z := (u.signingHash.map (·.toNat)).getD 0
  let (r, s, v) := sign testKey z
  { u with v := v, r := wordOf r, s := wordOf s }

/-! ### Mainnet's creation transaction and the factory -/

/-- A hex literal's bytes; every literal used here is checked to parse (`#guard`s below), so the
fallback is never taken. -/
def hexBytes (s : String) : Bytes := (Hex.toBytes s).getD []

#guard (Hex.toBytes Data.factoryRuntimeHex).isSome
#guard (Hex.toBytes Data.txInputHex).isSome
#guard (Hex.toBytes Data.blockExtraDataHex).isSome

/-- The factory, `0x48e516b3…98cb`. -/
def factory : Address := Data.txTo.toAddress
/-- Mainnet's creation transaction's sender, `0x6b93e3bb…82c1`. -/
def deployer : Address := Data.txFrom.toAddress
/-- The factory's storage slot 0, the salt of its `CREATE2` (`w1b` §2). -/
def factorySalt : Nat := 0x72bed203c9a5eff37e1f55be91f742def6e0e5c7bd40398de517b6047b87ee78
def factoryRuntime : ByteArray := ⟨⟨hexBytes Data.factoryRuntimeHex⟩⟩

-- The factory's runtime is `w1b`'s record: 2,668 bytes, SHA-256 `08f13092…2fb3`.
#guard factoryRuntime.size = 2668
#guard Bytes.sha256 factoryRuntime.toList =
  0x08f13092761361388c8c3cfea5e407a95d34e40f78a6ae73b36ddfdfec692fb3
-- The transaction's input carries exactly `managerCreation` as its `bytes` argument.
#guard (hexBytes Data.txInputHex).length = 24324
#guard ((hexBytes Data.txInputHex).drop 68).take 24226 = managerCreation.toList

/-- **Mainnet's signed creation transaction**, field for field (`w1b/data/mgr-tx.json`). -/
def creationTx : Transaction :=
  ⟨Data.txNonce.toUInt64, Data.txGas, Data.txValue, hexBytes Data.txInputHex, Data.txYParity,
    wordOf Data.txR, wordOf Data.txS,
    .eip1559 1 Data.txMaxPriorityFee Data.txMaxFee (some factory) []⟩

/-- The address `CREATE2` derives from the factory, the salt and the init code, computed here. -/
def derivedAddress : Address :=
  ((Bytes.keccak ([0xff] ++ factory.toBytes ++ wordOf factorySalt ++
    (Bytes.keccak managerCreation.toList).toBytes)).toBytes.drop 12 |> Bytes.toAddress?).getD 0

/-! ### The start state -/

/-- The pool's hook: the harness's hook with `afterAddLiquidity`, `beforeSwap`, `afterSwap`. -/
def hookW : Address := hookAt (fAfterAdd + fBeforeSwap + fAfterSwap)

/-- The pool: native ether and the harness token, fee 3000, spacing 60, the hook. -/
def keyW : PoolKey := ⟨0, token, 3000, tickIx 60, hookW⟩
def loW : Int := -600
def hiW : Int := 1200
def liqW : Nat := 10 ^ 18
def posW : Pos := ⟨keyW, router, tickIx loW, tickIx hiW, 0⟩
def sqrtW : Nat := Blanc.CL.TickMath.sqrtPriceAtTick 300 + 777
def mintW : Nat := 3 * 10 ^ 15
/-- The protocol fee set on the pool: 1000 pips on each side (`0` to `1` in the low 12 bits). -/
def protocolFeeW : Nat := 1000 + 1000 * 4096
def swapInW : Nat := 10 ^ 16

/-- The token with its `balanceOf` answering one more than it holds: **the lying token** of the
controls (the harness token's bytes with `PUSH1 1 ADD` after the balance's `SLOAD`, jumps moved). -/
def lyingTokenHex : String :=
  "5f3560e01c806370a082311461001d5763a9059cbb1461002b575f5ffd5b60043554600101" ++
  "5f5260205ff35b335460243580821061004f5780820333556004355401600435555060015f5260205ff35b5f5ffd"

def acct (nonce bal : Nat) (st : List (Nat × Nat)) (code : ByteArray) : Account :=
  ⟨nonce.toUInt64, bal.toU256, storageOf st, code⟩

/-- The hook's storage: every callback's no-delta default, except its second `afterSwap`, which
replies 31 bytes (the manager then reverts with `InvalidHookResponse`). -/
def hookEntries : List (Nat × Nat) :=
  (hookSels.map fun s => cfgEntries s defaultCnt { ret := zeroResponse s }).flatten ++
    cfgEntries selAfterSwap 1 { ret := (zeroResponse selAfterSwap).take 31 }

/-- The start state; `tokenCode'` is the token's code (the harness token, or the lying one). -/
def startState (tokenCode' : ByteArray) : State :=
  (((((((((((Std.TreeMap.empty : State)
    |>.insert factory (acct 1 0 [(0, factorySalt)] factoryRuntime))
    |>.insert deployer (acct 1 (10 ^ 18) [] ByteArray.empty))
    |>.insert testEOA (acct 0 (10 ^ 18) [] ByteArray.empty))
    |>.insert router (acct 1 routerFunds [] routerCode))
    |>.insert token (acct 1 0 [(router.toU256.toNat, routerFunds)] tokenCode'))
    |>.insert hookW (acct 1 0 hookEntries hookCode))
    |>.insert owner (acct 1 0 [] routerCode))
    |>.insert swallower (acct 1 0 [] swallowCode))
    |>.insert withdrawalRequestPredeployAddress (acct 1 0 [] ⟨#[0]⟩))
    |>.insert consolidationRequestPredeployAddress (acct 1 0 [] ⟨#[0]⟩))

/-! ### Headers and blocks -/

/-- The fixture parent of the creation block. -/
def parentHeader : Header :=
  { parentHash := 0, ommersHash := emptyOmmerHash, coinbase := Data.blockCoinbase.toAddress,
    stateRoot := 0, transactionsRoot := 0, receiptsRoot := 0, logsBloom := List.replicate 256 0,
    difficulty := 0, number := Data.blockNumber - 1, gasLimit := Data.blockGasLimit,
    gasUsed := Data.blockGasLimit / 2, timestamp := Data.blockTimestamp - 12, extraData := [],
    prevRandao := 0, nonce := 0, baseFeePerGas := some Data.blockBaseFee, withdrawalsRoot := some 0,
    blobGasUsed := some 0x60000, excessBlobGas := some Data.blockExcessBlobGas,
    parentBeaconBlockRoot := some (0 : Nat).toU256, requestsHash := none, blockAccessListHash := none,
    slotNumber := none }

def startChain (tokenCode' : ByteArray) : BlockChain :=
  ⟨[⟨parentHeader, [], [], []⟩], startState tokenCode', 1⟩

/-- A block's header before its commitments, on its parent. -/
def draftHeader (fork : Fork) (parent : Header) (ts : Nat) (beacon prevRandao : Nat) (extra : Bytes) :
    Header :=
  let rules := fork.ruleSet
  let fee := (calculateBaseFeePerGas Data.blockGasLimit parent.gasLimit parent.gasUsed
    (parent.baseFeePerGas.getD 0)).toOption.getD 0
  { parentHash := parent.hash, ommersHash := emptyOmmerHash, coinbase := Data.blockCoinbase.toAddress,
    stateRoot := 0, transactionsRoot := 0, receiptsRoot := 0, logsBloom := List.replicate 256 0,
    difficulty := 0, number := parent.number + 1, gasLimit := Data.blockGasLimit, gasUsed := 0,
    timestamp := ts, extraData := extra, prevRandao := prevRandao.toU256, nonce := 0,
    baseFeePerGas := some fee, withdrawalsRoot := some 0, blobGasUsed := some 0,
    excessBlobGas := some (calcExcessBlobGas rules.blob parent), parentBeaconBlockRoot := some beacon.toU256,
    requestsHash := if rules.header.requestsHash then some 0 else none, blockAccessListHash := none,
    slotNumber := none }

/-- The block with its commitments filled in from a run of its draft on `chain`. Each transaction
enters as its typed envelope (`0x02 ‖ rlp`), the wire form Jaune decodes. -/
def sealBlock (chain : BlockChain) (ts beacon prevRandao : Nat) (extra : Bytes) (txs : List Transaction) :
    Except String Block := do
  let parent ← (chain.window.getLast?).toExcept "no parent"
  let fork ← (mainnetChainConfig.forkAt (parent.header.number + 1) ts).mapError fun _ => "fork"
  let slots ← txs.mapM fun tx => (tx.toTypedEnvelope?.map BlockTransactionSlot.entry).toExcept "not typed"
  let draft : Block := ⟨draftHeader fork parent.header ts beacon prevRandao extra, slots, [], []⟩
  let run ← (Block.runBodyRecorded fork chain draft).mapError fun e => s!"draft run: {repr e |>.pretty}"
  let c := Block.Commitments.ofPrefix fork.ruleSet run.final
  pure { draft with header := { draft.header with
    gasUsed := c.gasUsed, transactionsRoot := c.transactionsRoot, stateRoot := c.stateRoot,
    receiptsRoot := c.receiptsRoot, logsBloom := c.logsBloom, withdrawalsRoot := some c.withdrawalsRoot,
    blobGasUsed := some c.blobGasUsed, requestsHash := c.requestsHash } }

/-! ### The use transactions -/

/-- The pool session's calls before the settlement the dry run fixes: the mint's ether is paid in the
session itself (`settle` with value for ether; `sync`, `transfer`, `settle` for the token). -/
def poolOps : List Exec.Op :=
  [mgr (callInitialize keyW sqrtW), mgr (callModify keyW loW hiW liqW 0) (delta := true),
   mgr (callMint router (currencyId 0) mintW), ({ target := manager, value := mintW, data := callSettle } : Exec.Op),
   mgr (callMint router (currencyId token) mintW), mgr (callSync token),
   ({ target := token, data := callTransfer manager mintW } : Exec.Op), mgr callSettle]

/-- The swap: exact input of `swapInW` wei for the token. -/
def swapCall : Bytes := callSwap keyW true (-(swapInW : Int)) (Blanc.CL.TickMath.sqrtPriceAtTick (-600))

/-- The swap session's calls before settlement: the swap, then the same swap through the
swallower, whose manager frame reverts at the hook's second `afterSwap` (the swallower succeeds
regardless, so the session goes on). -/
def swapOps : List Exec.Op :=
  [mgr swapCall (delta := true), ({ target := swallower, data := swapCall } : Exec.Op)]

/-- The failing transaction's calldata: an unsettled swap session (the manager's `unlock` reverts
with `CurrencyNotSettled`, so does the transaction's root). -/
def failData : Bytes := callUnlock (script [mgr swapCall (delta := true)] false)

/-- The burn session (control): all the position's liquidity removed. -/
def burnOps : List Exec.Op := [mgr (callModify keyW loW hiW (-(liqW : Int)) 0) (delta := true)]

/-- A settled session's calldata for the router: the dry run (the harness's `session`) on the
world the transaction starts from fixes the settlement. -/
def sessionData (σ : State) (ops : List Exec.Op) : Except String Bytes := do
  let s ← session (stateWorld σ) ops
  pure (callUnlock (script s.ops false))

def useGas : Nat := 3000000
def useMaxFee : Nat := 10 ^ 11
def useTip : Nat := 10 ^ 9

/-! ### The histories -/

/-- Extend a Jaune `History` by one block, formatting run errors as strings. -/
def extendHistory (hist : History) (b : Block) : Except String History :=
  (hist.extend b).mapError fun
    | .rules _ => "block run: rules error"
    | .block _ => "block run: transition error"

/-- The chain of blocks: creation, pool, swap, and `burn` the control block. -/
def buildChain (tokenCode' : ByteArray) (burn : Bool) : Except String History := do
  let c0 := History.empty mainnetChainConfig (startChain tokenCode')
  let b1 ← sealBlock c0.now Data.blockTimestamp Data.blockBeaconRoot Data.blockPrevRandao
    (hexBytes Data.blockExtraDataHex) [creationTx]
  let c1 ← extendHistory c0 b1
  let d2 ← sessionData c1.now.state poolOps
  let t2 := signedTx 0 useGas router 0 d2 useTip useMaxFee
  let t2b := signedTx 1 useGas owner 0 (callSetController router) useTip useMaxFee
  let t2c := signedTx 2 useGas router 0 (callSetProtocolFee keyW protocolFeeW) useTip useMaxFee
  let b2 ← sealBlock c1.now (Data.blockTimestamp + 12) 2 2 [] [t2, t2b, t2c]
  let c2 ← extendHistory c1 b2
  let tf := signedTx 3 useGas router 0 failData useTip useMaxFee
  let d3 ← sessionData c2.now.state swapOps
  let t3 := signedTx 4 useGas router 0 d3 useTip useMaxFee
  let b3 ← sealBlock c2.now mainnetPragueTimestamp 3 3 [] [tf, t3]
  let c3 ← extendHistory c2 b3
  if burn then
    let d4 ← sessionData c3.now.state burnOps
    let t4 := signedTx 5 useGas router 0 d4 useTip useMaxFee
    let b4 ← sealBlock c3.now (mainnetPragueTimestamp + 12) 4 4 [] [t4]
    extendHistory c3 b4
  else pure c3

/-- **The witness history**. -/
def witnessHistory? : Except String History := buildChain tokenCode false

/-- The control with the position burned in a fourth block. -/
def burnedHistory? : Except String History := buildChain tokenCode true

/-- The control whose token lies in `balanceOf`. -/
def lyingHistory? : Except String History := buildChain ⟨⟨hexBytes lyingTokenHex⟩⟩ false

end Blanc.V4.WitnessCopy
