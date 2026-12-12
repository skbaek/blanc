import Blanc.Chain.SystemCallsQuiet
import Blanc.Composition.Uniswap.V4.Headline.Conduct
import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems

/-!
# The block in progress: its system calls touch neither contract and no USDC role

Goal `blanc-uniswap-line-v1`, section 8 ("One application"), flag F6. What a block in progress has
done before a transaction (`didSoFar`) starts with what its pre-execution system calls did
(EIP-4788's beacon-roots call, EIP-2935's history-storage call). The withdrawal's conduct premises
and USDC's role premise are asked of that stretch too. This file discharges them there.

The one premise is `SystemCodesQuiet`: where the history ends, the code at each of the two
system contracts is call-free (no byte is a `CALL`-family or `CREATE`-family opcode), nonempty and
no delegation designator. How it is settled: read, the two codes at the end of the history's last
block (an account proof of each code hash) and the bytes checked. The mainnet codes of EIP-4788 and
EIP-2935 have none of the six opcode bytes, push data included.

Under it, every call among what the system calls did is a top-level call from the system address
to one of the two system contracts (`preDid_calls`): no call runs the position manager's code and
no call enters USDC. So each premise below holds of that stretch with nothing to be about, and a
premise asked of `didSoFar` follows from the same premise asked of the earlier transactions alone
(`*_didSoFar`). An account that is neither system contract, with a nonzero nonce or code, keeps its
nonce, code and storage across the system calls (`preExecution_keeps`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- **What a block in progress's system calls did**: their top-level calls, in order. -/
def preDid {hist : History} (landing : BlockInProgress hist) : List Item :=
  landing.pre.executions.map executionDid

/-- **What a block in progress's earlier transactions did**: their top-level calls, in order. -/
def txsDid {hist : History} (landing : BlockInProgress hist) : List Item :=
  landing.txs.executions.map executionDid

/-- What a block in progress did so far is what its system calls did, then what its earlier
transactions did. -/
theorem didSoFar_eq {hist : History} (landing : BlockInProgress hist) :
    didSoFar landing = preDid landing ++ txsDid landing := by
  unfold didSoFar preDid txsDid
  exact List.map_append

/-- **The two system contracts hold quiet code where the history ends.** How it is settled: read,
by an account proof of each code at the end of the history's last block, and the bytes checked. -/
def SystemCodesQuiet (hist : History) : Prop :=
  QuietSystemCode (hist.now.state.getCode beaconRootsAddress) ∧
    QuietSystemCode (hist.now.state.getCode historyStorageAddress)

/-- A block in progress runs under a fork without state gas whose `SELFDESTRUCT` schedules only
an account created in the same transaction. -/
theorem BlockInProgress.codePersists {hist : History} (landing : BlockInProgress hist) :
    CodePersistsFork landing.block.fork := by
  have h := landing.fork_mem
  unfold managerForks at h
  exact codePersistsFork_of_mem h

/-- **Every call among what the system calls did is one of them**: a top-level call from the
system address, as a call, to the beacon-roots or the history-storage contract. -/
theorem preDid_calls {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (preDid landing) →
      made.caller = none ∧ made.message.context.caller = systemAddress ∧
        made.message.kind = .call ∧ made.message.target = some made.message.context.recipient ∧
        (made.message.context.recipient = beaconRootsAddress ∨
          made.message.context.recipient = historyStorageAddress) :=
  preExecution_calls landing.codePersists.1 landing.codePersists.2 quiet.1 quiet.2 landing.preRan

/-- **No call among what the system calls did runs the position manager's code.** -/
theorem preDid_not_runsPosm {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (preDid landing) →
      ¬ Lp.RunsPosm made.message.context := by
  intro made inside after seen posm
  obtain ⟨-, -, -, -, at2⟩ := preDid_calls landing quiet made inside after seen
  rw [posm.1] at at2
  rcases at2 with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- **No call among what the system calls did enters USDC.** -/
theorem preDid_not_entersUsdc {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (preDid landing) →
      entersToken usdc made = false := by
  intro made inside after seen
  obtain ⟨-, -, kind, -, at2⟩ := preDid_calls landing quiet made inside after seen
  unfold entersToken
  rw [kind]
  simp only [decide_eq_false_iff_not, not_and]
  intro _ hrec
  rw [hrec] at at2
  rcases at2 with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-! ## Each premise, of the system calls' stretch -/

/-- `KeptBy` holds of what the system calls did. -/
theorem keptBy_preDid {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) (read : World) (t : U256) (run : List Item) :
    KeptBy hist read t run (preDid landing) :=
  fun made inside after seen posm => (preDid_not_runsPosm landing quiet made inside after seen posm).elim

/-- `NoPermitAccepted` holds of what the system calls did. -/
theorem noPermitAccepted_preDid {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) (owner : Address) (t : U256) :
    NoPermitAccepted owner t (preDid landing) :=
  fun made inside after seen accepted =>
    preDid_not_runsPosm landing quiet made inside after seen accepted.1

/-- `OwnersSideSendsNothing` holds of what the system calls did. -/
theorem ownersSideSendsNothing_preDid {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) (read : World) (t : U256) :
    OwnersSideSendsNothing read t (preDid landing) :=
  fun made inside after seen posm => (preDid_not_runsPosm landing quiet made inside after seen posm).elim

/-- `NoCallFromZero` holds of what the system calls did. -/
theorem noCallFromZero_preDid {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) : NoCallFromZero (preDid landing) :=
  fun made inside after seen posm => (preDid_not_runsPosm landing quiet made inside after seen posm).elim

/-- `CallersSlotsApartIn` holds of what the system calls did. -/
theorem callersSlotsApartIn_preDid {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) (read : World) (t : U256) (run : List Item) :
    CallersSlotsApartIn hist read t run (preDid landing) :=
  fun made inside after seen posm => (preDid_not_runsPosm landing quiet made inside after seen posm).elim

/-- `LeftAlone` holds of what the system calls did. -/
theorem leftAlone_preDid {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) (t : U256) : LeftAlone t (preDid landing) :=
  fun made inside after seen posm => (preDid_not_runsPosm landing quiet made inside after seen posm).elim

/-- `UsdcRolesSendNothing` holds of what the system calls did. -/
theorem usdcRolesSendNothing_preDid {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) (r : Address) : UsdcRolesSendNothing r (preDid landing) := by
  intro made inside after seen enters
  rw [preDid_not_entersUsdc landing quiet made inside after seen] at enters
  cases enters

/-! ## Each premise of `didSoFar`, from the earlier transactions alone -/

/-- A premise that asks something of every call listed at any depth holds of `didSoFar` when it
holds of the system calls' stretch and of the earlier transactions'. -/
theorem everywhere_didSoFar {hist : History} (landing : BlockInProgress hist)
    {Q : Call → List Item → World → Prop}
    (onPre : ∀ made inside after, Item.call made inside after ∈ everywhere (preDid landing) →
      Q made inside after)
    (onTxs : ∀ made inside after, Item.call made inside after ∈ everywhere (txsDid landing) →
      Q made inside after) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (didSoFar landing) →
      Q made inside after := by
  intro made inside after seen
  rw [didSoFar_eq] at seen
  rcases CallView.mem_everywhere_append.mp seen with h | h
  · exact onPre made inside after h
  · exact onTxs made inside after h

/-- `KeptBy` of `didSoFar`, from the earlier transactions. -/
theorem keptBy_didSoFar {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) {read : World} {t : U256} {run : List Item}
    (txs : KeptBy hist read t run (txsDid landing)) : KeptBy hist read t run (didSoFar landing) :=
  everywhere_didSoFar landing (keptBy_preDid landing quiet read t run) txs

/-- `NoPermitAccepted` of `didSoFar`, from the earlier transactions. -/
theorem noPermitAccepted_didSoFar {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) {owner : Address} {t : U256}
    (txs : NoPermitAccepted owner t (txsDid landing)) :
    NoPermitAccepted owner t (didSoFar landing) :=
  everywhere_didSoFar landing (noPermitAccepted_preDid landing quiet owner t) txs

/-- `OwnersSideSendsNothing` of `didSoFar`, from the earlier transactions. -/
theorem ownersSideSendsNothing_didSoFar {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) {read : World} {t : U256}
    (txs : OwnersSideSendsNothing read t (txsDid landing)) :
    OwnersSideSendsNothing read t (didSoFar landing) :=
  everywhere_didSoFar landing (ownersSideSendsNothing_preDid landing quiet read t) txs

/-- `NoCallFromZero` of `didSoFar`, from the earlier transactions. -/
theorem noCallFromZero_didSoFar {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) (txs : NoCallFromZero (txsDid landing)) :
    NoCallFromZero (didSoFar landing) :=
  everywhere_didSoFar landing (noCallFromZero_preDid landing quiet) txs

/-- `CallersSlotsApartIn` of `didSoFar`, from the earlier transactions. -/
theorem callersSlotsApartIn_didSoFar {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) {read : World} {t : U256} {run : List Item}
    (txs : CallersSlotsApartIn hist read t run (txsDid landing)) :
    CallersSlotsApartIn hist read t run (didSoFar landing) :=
  everywhere_didSoFar landing (callersSlotsApartIn_preDid landing quiet read t run) txs

/-- `LeftAlone` of `didSoFar`, from the earlier transactions. -/
theorem leftAlone_didSoFar {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) {t : U256} (txs : LeftAlone t (txsDid landing)) :
    LeftAlone t (didSoFar landing) :=
  everywhere_didSoFar landing (leftAlone_preDid landing quiet t) txs

/-- `UsdcRolesSendNothing` of `didSoFar`, from the earlier transactions. -/
theorem usdcRolesSendNothing_didSoFar {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) {r : Address} (txs : UsdcRolesSendNothing r (txsDid landing)) :
    UsdcRolesSendNothing r (didSoFar landing) :=
  everywhere_didSoFar landing (usdcRolesSendNothing_preDid landing quiet r) txs

/-! ## What the system calls keep -/

/-- **The system calls keep every other protected account**: an account that is neither system
contract, with a nonzero nonce or code where the history ends, has the same nonce, code and
storage where the block's transactions start. -/
theorem preExecution_keeps {hist : History} (landing : BlockInProgress hist)
    (quiet : SystemCodesQuiet hist) {a : Address} (notBeacon : a ≠ beaconRootsAddress)
    (notHistory : a ≠ historyStorageAddress) (prot : hist.now.state.Protected a) :
    (landing.pre.final.state.get a).nonce = (hist.now.state.get a).nonce ∧
      (landing.pre.final.state.get a).code = (hist.now.state.get a).code ∧
      (landing.pre.final.state.get a).storage = (hist.now.state.get a).storage :=
  preExecution_accountKept (p := .init hist.now.state) landing.codePersists.1
    landing.codePersists.2 quiet.1 quiet.2 notBeacon notHistory prot landing.preRan

end Blanc.V4.Headline
