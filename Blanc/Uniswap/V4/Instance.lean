import Blanc.Uniswap.V4.Creation
import Blanc.Chain.HistoryFrames
import Blanc.Chain.MainnetForks

/-!
# The manager on mainnet (outcome I1): what is proved of the actual history

The frozen statements (`v4_solvent`, `v4_solvent_ether`, `v4_fees_accrue`) range over every
history and every place `p` with `ManagerRooted hist p`. Outcome I1 ties them to mainnet. Since the
user's decision of 2026-11-28 (goal section 0, item F) the root is the manager's creation: the place
is the return boundary of the factory's `CREATE2` in transaction 175 of block 21,688,329, and the
creation lemma (`creation_roots_manager`, `Creation.lean`) shows such a place rooted.

This module removes, for an **actual** call site of a history, the one hypothesis of the creation
lemma that was a fact about the chain's configuration and not about the creation:

* `creation_roots_manager_of_visit`: when the creator's call site is a visit of the history (it is
  the point of some place, as every visit of an accepted root is), the fork clause is dropped. Every
  actual visit runs on a fork without state gas (`History.visit_noStateGas`, from the history's
  `covered` field), which is all the lemma used the fork for. The "fork tie" the creation lemma's
  sheet listed as owed is therefore not needed.
* `creation_roots_manager_top`: when, in addition, the creator is the transaction's top-level frame
  (no enclosing frame, no open call site outside it), the two hypotheses about enclosing frames are
  discharged. That is mainnet's case: the transaction is sent to the factory, whose own frame runs
  the `CREATE2` (header: the transaction's `to`; the factory's code: a provider's word).

What remains for mainnet, the creator side of transaction 175 (each with its evidence in Plans
`evidence/blanc-uniswap-line-v1/creation/instance.md`): that the place is the factory frame's
`CREATE2` exit, that the spawned frame is a creation at `manager` with `managerCreation` and commits,
that the place is kept, that the self-destruct set and the manager's transient storage are empty at
the spawn. They rest on the factory's runtime and salt (a provider's word) and the factory's
`deploy` path (argued, not lifted); the executed witness (`Exec/WitnessChecks.lean`) decides each of
them on a run of the real signed transaction through the real factory runtime.

The manager's fork list covers mainnet from Cancun under the schedules defined in Jaune.
`managerHistoryOfMainnet` supplies the fork premise for such a history. The creation block is
a Cancun block. Amsterdam lies outside the manager's fork list.

**Controls** (`not_managerRooted_of_code`, `not_managerRooted_of_slot`): the rooting premise fails
at a place where the manager's code is not the lifted runtime (before its creation) and at one where
a slot other than the owner's holds a nonzero word (once the storage has grown). The witness run
decides both on its own history.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- **Every mainnet block from Cancun's activation on runs under one of the manager's forks.**
Mainnet's configuration schedules nothing after BPO2. -/
theorem mainnet_forkAt_mem_managerForks {n t : Nat} {f : Fork} (ht : mainnetCancunTimestamp ≤ t)
    (h : mainnetChainConfig.forkAt n t = .ok f) : f ∈ managerForks := by
  have hidx := ChainConfig.forkAt_index_mono (Nat.zero_le n) ht mainnet_forkAt_cancun_floor h
  by_cases hc : Fork.cancun = f
  · rw [← hc]
    exact List.mem_cons_self
  · obtain ⟨a, ha, haf, -, -⟩ :=
      ChainConfig.forkAt_change (Nat.zero_le n) ht mainnet_forkAt_cancun_floor h hc
    subst haf
    revert hidx
    simp only [mainnetChainConfig, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> decide

/-- **A history of mainnet's blocks from the Cancun era on runs under the manager's forks**, whatever fork
boundaries it crosses. -/
theorem mainnet_underManagerForks (hist : History) (hcfg : hist.cfg = mainnetChainConfig)
    (hts : ∀ r ∈ hist.runs, mainnetCancunTimestamp ≤ r.block.header.timestamp) :
    UnderManagerForks hist := by
  intro r hr
  obtain ⟨cfg, start, runs, now, isH⟩ := hist
  dsimp only at hcfg hr
  cases hcfg
  exact mainnet_forkAt_mem_managerForks (hts r hr) r.forkAt_eq

/-- The history of a run of mainnet's blocks from the Cancun era on, with its coverage proof. -/
def managerHistoryOfMainnet {start now : BlockChain} {runs : List (Block.Run mainnetChainConfig)}
    (h : IsHistory mainnetChainConfig start runs now)
    (hts : ∀ r ∈ runs, mainnetCancunTimestamp ≤ r.block.header.timestamp) :
    { hist : History // UnderManagerForks hist } :=
  let hist := Blanc.Chain.History.ofMainnet h
  ⟨hist, mainnet_underManagerForks hist rfl hts⟩

/-- **The PoolManager's creation block is a Cancun block**: block 21,688,329, timestamp
1,737,649,007 (its header, authenticated by its hash; Plans `evidence/blanc-uniswap-line-v1/w1b/`). -/
theorem mainnet_creationBlock_fork : mainnetChainConfig.forkAt 21688329 1737649007 = .ok .cancun :=
  rfl

/-- **Where the coverage ends**: Amsterdam, the next fork Jaune knows, is not one of the statements'
forks; a block under it cannot satisfy the manager's fork premise. -/
theorem amsterdam_not_mem_managerForks : Fork.amsterdam ∉ managerForks := by decide

/-- **Control**: the last second before Cancun's activation runs Shanghai, which is not covered. -/
theorem mainnet_shanghai_not_covered :
    mainnetChainConfig.forkAt 0 (mainnetCancunTimestamp - 1) = .ok .shanghai ∧ Fork.shanghai ∉ managerForks :=
  ⟨rfl, by decide⟩

/-- **The creation lemma at an actual call site.** The fork clause of `creation_roots_manager` is
dropped: the call site `caller` is a visit at some place `j` of the history, and every such visit runs
on a fork without state gas. -/
theorem creation_roots_manager_of_visit (hist : History) (hcov : UnderManagerForks hist) (p j : hist.Place) (b : Nat)
    (commits : Bool) (outer : List (List Address)) (caller : Frame.Run.Visit) (f : Frame)
    (cr : Frame.Running) (raw : Except Fault Frame.Exit) (pc : Nat) (s : Frame.State)
    (hvisit : (hist.pt j).visit = some caller)
    (hpt : hist.pt p = (eventPoint b commits outer (.exit caller)).1)
    (hhead : caller.node.head = .callRan f cr raw pc s)
    (hk : f.message.kind = .create) (hrec : f.message.context.recipient = manager)
    (hcode : f.message.context.code = managerCreation)
    (hcommit : Frame.settlementCommits f raw = true) (hkept : (hist.pt p).kept = true)
    (hencl : ∀ ctx ∈ caller.enclosing, ctx.recipient ≠ manager)
    (hdel : manager ∉ selfDestructsOf f.checkpoint) (hdelout : ∀ l ∈ outer.tail, manager ∉ l)
    (htr : ∀ k < 2 ^ 256, tload manager f.checkpoint.world k = 0) :
    ManagerRooted hist p :=
  creation_roots_manager_of_noStateGas hist p b commits outer caller f cr raw pc s hpt hhead hk hrec
    hcode (hist.visit_noStateGas hcov.noStateGas hvisit) hcommit hkept hencl hdel hdelout htr

/-- **The creation lemma for a creation made by a transaction's top-level frame** (mainnet's case:
the factory's own frame runs the `CREATE2`). The hypotheses left are the creation's own (place,
kind, address, code, settlement), the place's being kept, and the creator's self-destruct set and
the manager's transient storage at the spawn. -/
theorem creation_roots_manager_top (hist : History) (hcov : UnderManagerForks hist) (p j : hist.Place) (b : Nat)
    (commits : Bool) (outer : List (List Address)) (caller : Frame.Run.Visit) (f : Frame)
    (cr : Frame.Running) (raw : Except Fault Frame.Exit) (pc : Nat) (s : Frame.State)
    (hvisit : (hist.pt j).visit = some caller)
    (hpt : hist.pt p = (eventPoint b commits outer (.exit caller)).1)
    (hhead : caller.node.head = .callRan f cr raw pc s)
    (htop : caller.enclosing = []) (houter : outer.tail = [])
    (hk : f.message.kind = .create) (hrec : f.message.context.recipient = manager)
    (hcode : f.message.context.code = managerCreation)
    (hcommit : Frame.settlementCommits f raw = true) (hkept : (hist.pt p).kept = true)
    (hdel : manager ∉ selfDestructsOf f.checkpoint)
    (htr : ∀ k < 2 ^ 256, tload manager f.checkpoint.world k = 0) :
    ManagerRooted hist p :=
  creation_roots_manager_of_visit hist hcov p j b commits outer caller f cr raw pc s hvisit hpt hhead hk
    hrec hcode hcommit hkept (by rw [htop]; exact fun _ hm => absurd hm List.not_mem_nil) hdel
    (by rw [houter]; exact fun _ hm => absurd hm List.not_mem_nil) htr

/-- **Control**: where the manager's code is not the lifted runtime (before its creation, its code
is empty), the manager is not rooted. -/
theorem not_managerRooted_of_code {hist : History} {p : hist.Place}
    (h : (hist.world p).state.getCode manager ≠ managerCode) : ¬ ManagerRooted hist p :=
  fun hr => h hr.1.1

/-- **Control**: where a slot of the manager other than the owner's holds a nonzero word (once its
storage has grown), the manager is not rooted. -/
theorem not_managerRooted_of_slot {hist : History} {p : hist.Place} {k : Nat} (hk : k < 2 ^ 256)
    (hne : k ≠ ownerSlot) (hx : sload manager (hist.world p) k ≠ 0) : ¬ ManagerRooted hist p :=
  fun hr => (hr.1.2.1 k hk).elim hne hx

end Blanc.V4
