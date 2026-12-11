import Blanc.Chain.CodeHistoryBody
import Blanc.Chain.MainnetForks

/-!
# Histories from Byzantium: the fork interface and code that stays

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC pre-Cancun history, "D3"). A history
that starts in 2018 runs under every mainnet record from Byzantium on. This file states what the
`Blanc/Chain` history lemmas need of a fork, proves it of each of Jaune's concrete mainnet records,
and proves the first persistence theorem on top of it.

## Inventory: which history lemma families hold from Byzantium

Each family below is named with the fork hypothesis it takes. "Verbatim" means its statement
holds, as written, for every mainnet record Byzantium..BPO2, because that is the only hypothesis.

* **Frame sizes** (`HistoryFrameSizes`, `HistoryFrames.visit_noStateGas`): `stateGas = none`.
  Verbatim.
* **Pending deletions through a frame run** (`CodeHistoryNoDeletion.frame_raw_noDeletion`): an
  account is never scheduled for deletion if no visit running as it executes `SELFDESTRUCT`;
  `stateGas = none`. Verbatim.
* **Code through a top-level message, a transaction, a system call and a body operation, without
  deletion** (`CodeHistoryEffects.topLevel_settlement_code_noDeletion`,
  `CodeHistoryBody.stepRun_code_noDeletion`): nonempty, non-designator code survives and the
  account is off the deletion set, given the same visit premise; `stateGas = none`. Verbatim:
  the EIP-7702 step keeps contract code on every fork (`CodeHistoryTop`), and an empty
  authorization list is the pre-Prague case.
* **Settlement** (`CodeHistoryBody.txSettledState_keep_code`, `WordsHistorySettlement`): fee
  credits, the deletion scan and the touched-empty sweep keep an account with code and its storage;
  no fork hypothesis. Verbatim: the sweep (`touchedSweep`, true before Paris) erases only empty
  accounts, and an account with code is never empty.
* **Block operations** (the `stepRun_*` lemmas): pre-merge rewards with ommer credits, withdrawals
  (an empty list before Shanghai) and system calls (none before Cancun) are credits or messages,
  each covered above; `stateGas = none`. Verbatim.
* **Steady-code identity** (`CodeHistoryVisits`, `CodeHistoryPlaces.code_at_or_after_root`,
  `SteadyCode`): every frame running as the account runs its code, at every place after a quiet
  root; `stateGas = none`. Verbatim.
* **Storage words through messages and settlement** (`WordsHistoryMessage`, `WordsHistoryScans`,
  `WordsHistorySettlement`): `stateGas = none`. Verbatim.
* **Code persistence whatever the code does** (`CodePersists`, `CodePersistsFork`) and **nonce
  persistence** (`PlainHistory`, `PlainPersists`, `PlainKept`, `PlainBalance`): `stateGas = none`
  and the EIP-6780 restriction `selfdestructOnlyCreated = true`, the nonce lemmas also EIP-7702
  (`NoAuthorizationBy`). **Not verbatim**: before Cancun `SELFDESTRUCT` schedules any account
  that runs it. They hold from Byzantium only for an account whose own storage context never runs
  `SELFDESTRUCT`, which is the premise of the theorems below.
* **Quiet system calls** (`SystemCallsQuiet`): `selfdestructOnlyCreated = true`. Not needed
  before Cancun, where a block makes no system call; the statement is not verbatim.
* **Mainnet fork scope** (`MainnetForks`, `UnderManagerForks` in the v4 statements): Cancun
  floor. Not verbatim; replaced here by `mainnetHistoryForks`.

The fork-dependent differences that survive the interface, and stay inside Jaune's records:

* unrestricted `SELFDESTRUCT` before Cancun (scheduled accounts are erased at transaction end,
  `selfDestructStep`); the theorems below exclude it at the accounts they are about;
* the touched-empty sweep before Paris versus immediate erasure from Paris
  (`touchedSweep`, `eraseEmptyOnModify`), which concern empty accounts only;
* PoW block rewards and ommer credits before Paris, withdrawals from Shanghai, the beacon-roots
  system call from Cancun: balance credits or messages, never code;
* opcode availability (`PUSH0`, `MCOPY`, transient storage, `BASEFEE`, ...) and the precompile
  set: an opcode a record lacks faults, and the fault rolls the frame back. Any statement about
  what a contract's code does must be read under the record active at its block.

The occupied-address creation rule (EIP-684, Jaune's collision test in `prepareCreate.step` and
`TopLevel.prepare`) is on every record: an account holding code cannot be recreated.

## The interface

`HistoryFork f` is `f.ruleSet.stateGas = none`: the one rule-field fact every family marked
verbatim uses. `historyFork_of_mem` proves it of each record in `mainnetHistoryForks` by
reduction, and `History.mainnet_forksSatisfy` of every block of any history under
`mainnetChainConfig` (whose schedule is exactly that list). It is a fact about Jaune's records,
not an assumption.

## The theorem

`isHistory_code_from_start`, `history_code_from_start`: an account holding nonempty
non-designator code where a history starts keeps exactly that code at the start and end of every
block, and is on no operation's deletion set, if no visit running as it (in its storage context)
is at `SELFDESTRUCT`. `DelegateClosed.history_member_codes` proves the same conclusion for a
delegation-closed set of accounts (a proxy, its implementations, their libraries), from a premise
read code by code at the visits that execute the members' codes.
-/

namespace Blanc.Chain

open Jaune

/-! ## 1. The fork interface -/

/-- **The forks the history lemmas run under**: no state gas. Every mainnet record from Byzantium
through BPO2 (`historyFork_of_mem`). -/
def HistoryFork (f : Fork) : Prop := f.ruleSet.stateGas = none

/-- Mainnet's scheduled records, Byzantium through BPO2, in activation order. Mainnet selects
Petersburg, not Constantinople, at the Constantinople block. -/
def mainnetHistoryForks : List Fork :=
  [.byzantium, .petersburg, .istanbul, .muirGlacier, .berlin, .london, .arrowGlacier, .grayGlacier,
    .paris, .shanghai, .cancun, .prague, .osaka, .bpo1, .bpo2]

/-- The list is exactly mainnet's schedule. -/
theorem mainnet_activation_forks :
    mainnetChainConfig.activations.map ForkActivation.fork = mainnetHistoryForks := rfl

/-- Every mainnet record from Byzantium through BPO2 has no state gas. -/
theorem historyFork_of_mem {f : Fork} (hf : f ∈ mainnetHistoryForks) : HistoryFork f := by
  simp only [mainnetHistoryForks, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> rfl

/-- Every fork mainnet's configuration selects is in the list. -/
theorem mainnet_forkAt_mem {number timestamp : Nat} {f : Fork}
    (h : mainnetChainConfig.forkAt number timestamp = .ok f) : f ∈ mainnetHistoryForks := by
  unfold ChainConfig.forkAt at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  split at h
  · rename_i g hg
    cases h
    unfold ChainConfig.forkAt? at hg
    obtain ⟨act, hlast, rfl⟩ := Option.map_eq_some_iff.mp hg
    rw [← mainnet_activation_forks]
    exact List.mem_map_of_mem (List.mem_filter.mp (List.mem_of_getLast? hlast)).1
  · cases h

/-- **Every block of a mainnet history runs under a history fork.** -/
theorem History.mainnet_forksSatisfy (hist : History) (hcfg : hist.cfg = mainnetChainConfig) :
    hist.ForksSatisfy HistoryFork := by
  obtain ⟨cfg, start, runs, now, h⟩ := hist
  dsimp only at hcfg
  subst hcfg
  intro r _
  exact historyFork_of_mem (mainnet_forkAt_mem r.forkAt_eq)

/-! ## 2. Code that stays, given no `SELFDESTRUCT` in its storage context -/

/-- **No visit running as `a` is at `SELFDESTRUCT`**, in any of the given roots, kept or not. -/
def NoSelfdestructAs (a : Address) (roots : List TopLevel.Execution) : Prop :=
  ∀ root ∈ roots, ∀ v ∈ root.run.visits, v.node.start.context.recipient = a →
    v.node.start.getOp ≠ some (.halt .selfdestruct)

/-- A recorded run of body operations keeps nonempty non-designator code, and the account is on no
operation's deletion set, if no visit of its roots running as the account is at `SELFDESTRUCT`. -/
theorem body_code_noDeletion {block : BlockContext} {q : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none) (hc : q.state.getCode a = code)
    (h : Body.runRecorded block q ops = .ok res)
    (safe : NoSelfdestructAs a (res.records.filterMap Body.OperationResult.execution?)) :
    res.final.state.getCode a = code ∧ ∀ rec ∈ res.records, a ∉ operationDeletions rec := by
  induction ops generalizing q res with
  | nil =>
    cases h
    exact ⟨hc, fun _ hm => (nomatch hm)⟩
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    have hhead := stepRun_code_noDeletion hsize hnd hn hc hstep (fun root hr =>
      safe root (List.mem_filterMap.mpr ⟨rec, List.mem_cons_self, hr⟩))
    obtain ⟨hfinal, htail⟩ := ih (res := ⟨tail, endPrefix⟩) hhead.1 hbody (fun root hr =>
      safe root (List.mem_filterMap.mpr (by
        obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.mp hr
        exact ⟨x, List.mem_cons_of_mem _ hx, hxr⟩)))
    refine ⟨hfinal, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hhead.2
    · exact htail r hr

/-- A block keeps nonempty non-designator code from its parent's state to its own, and the account
is on none of its operations' deletion sets, if no visit of its roots running as the account is at
`SELFDESTRUCT`. -/
theorem blockRun_code_noDeletion {cfg : ChainConfig} (r : Block.Run cfg) {a : Address}
    {code : ByteArray} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hf : HistoryFork r.fork) (hc : r.parent.state.getCode a = code)
    (safe : NoSelfdestructAs a r.body.executions) :
    r.post.state.getCode a = code ∧ ∀ rec ∈ r.body.operationResults, a ∉ operationDeletions rec := by
  have hb := r.run_eq
  unfold Block.runBodyRecorded at hb
  obtain ⟨_, _, hb⟩ := Except.bind_eq_ok hb
  obtain ⟨⟨records, final⟩, hbody, hb⟩ := Except.bind_eq_ok hb
  have hr := (Except.ok.inj hb).symm
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf
  have hstate := r.post_state
  rw [hr] at hstate safe
  rw [← hstate, hr]
  exact body_code_noDeletion (res := ⟨records, final⟩) hsize hnd hn hc hbody safe

/-- **An account that never runs `SELFDESTRUCT` keeps its code through a history, from where the
history starts**: at the start and end of every block, and where the history ends; and it is on
no operation's deletion set. -/
theorem isHistory_code_from_start {cfg : ChainConfig} {start now : BlockChain}
    {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now)
    (covered : ∀ r ∈ runs, HistoryFork r.fork) {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (safe : ∀ r ∈ runs, NoSelfdestructAs a r.body.executions)
    (hc : start.state.getCode a = code) :
    (∀ r ∈ runs, r.parent.state.getCode a = code ∧ r.post.state.getCode a = code ∧
      ∀ rec ∈ r.body.operationResults, a ∉ operationDeletions rec) ∧
      now.state.getCode a = code := by
  induction h with
  | refl => exact ⟨fun _ hm => (nomatch hm), hc⟩
  | @step runs last hpre ih =>
    obtain ⟨hks, hnow⟩ := ih (fun r hm => covered r (List.mem_append_left _ hm))
      (fun r hm => safe r (List.mem_append_left _ hm))
    have hlast := List.mem_append_right runs (List.mem_singleton_self last)
    obtain ⟨hpost, hdel⟩ := blockRun_code_noDeletion last hsize hnd (covered last hlast) hnow
      (safe last hlast)
    refine ⟨fun r hr => ?_, hpost⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hks r hr
    · rw [List.mem_singleton.mp hr]
      exact ⟨hnow, hpost, hdel⟩

/-- **An account that never runs `SELFDESTRUCT` keeps its code through a history**, under the
forks without state gas (every mainnet record from Byzantium, `History.mainnet_forksSatisfy`): if
it holds nonempty non-designator code where the history starts and no visit of the history running
as it is at `SELFDESTRUCT`, it holds exactly that code at the start and end of every block and
where the history ends, and it is never scheduled for deletion, so never deleted. -/
theorem history_code_from_start (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    {a : Address} {code : ByteArray} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hc : hist.start.state.getCode a = code)
    (safe : NoSelfdestructAs a hist.executions) :
    (∀ r ∈ hist.runs, r.parent.state.getCode a = code ∧ r.post.state.getCode a = code ∧
      ∀ rec ∈ r.body.operationResults, a ∉ operationDeletions rec) ∧
      hist.now.state.getCode a = code :=
  isHistory_code_from_start hist.isHistory hcov hsize hnd
    (fun r hr root hroot => safe root (List.mem_flatMap.mpr ⟨r, hr, hroot⟩)) hc

end Blanc.Chain
