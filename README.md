# Blanc: A Verification Stack for EVM Smart Contracts in Lean 4

[![CI](https://github.com/skbaek/blanc/actions/workflows/ci.yml/badge.svg)](https://github.com/skbaek/blanc/actions/workflows/ci.yml)

Blanc proves properties of deployed Ethereum bytecode in Lean 4, using
[Jaune](https://github.com/skbaek/jaune) to execute EVM instructions.

## Uniswap v4

**What can a liquidity provider withdraw?** Start with a position read at
block end. A qualifying signed request admits a run in which, under the
stated conditions, the recipient gets principal at the price and tick at
removal, plus fees on the full position even for a partial withdrawal.
Growth at the reading and intervening credits combine as a 256-bit word
before multiplication and rounding down. An ether payment is a successful
call carrying the amount. A token payment requires the recipient's balance
to increase by that amount across the transfer.

- [PositionManager](docs/claim-map/uniswap-v4-position-manager.md) covers
  the signed transaction, the matching-key corollary and the owner's call.
  A matching secp256k1 key suffices for a signature on the chosen request.
  This existence proof guarantees neither key custody nor inclusion.
  **Never use the proof's fixed nonces to sign a real transaction.**
  For a subscribed position, the proof derives the subscriber record from
  history under the stated deployment order and zero-address conditions.
- [PoolManager](docs/claim-map/uniswap-v4-pool-manager.md) covers solvency
  at locked observations and fee accrual between pool operations.
  Token solvency requires conditions on the manager's account.
- [USDC](docs/claim-map/uniswap-v4-usdc.md) gives a concrete argument for
  the deployed proxy, implementation and signature library under conditions
  on balances, allowances and privileged accounts. The initial balances
  and allowances use a separate argument about the upgrade history.
- [ALMProxy](docs/claim-map/alm-proxy.md) covers a controller's direct call
  for a position the proxy owns. The guarantee extends through proxy return.

The payment results require specific contract and position readings, owner
conduct, currency behavior, gas, minima and storage separation. The ETH/USDC
example for position 484266 shows how those premises fit together. The
recorded withdrawal alone cannot establish the full execution history.

Read the [deployed-bytecode claim map](docs/DEPLOYED_BYTECODE_CLAIM_MAP.md)
and [contract results](docs/PROTOCOL_CONTRACT_CORPUS.md) for the precise
statements, proofs and limits. The theorems concern execution in the model.
See [SECURITY.md](SECURITY.md) for the limits of that assurance.

## Building

The first checkout on a host may fetch the pinned dependency artifacts and
then build Blanc:

```
lake exe cache get
lake build
```

For certification, also build the additional targets specified in the
[gate catalogue](scripts/GATES.md) and [CI workflow](.github/workflows/ci.yml).
Then run these commands together in order.

```
scripts/check-lake-artifact-cache.sh
scripts/check-gates.sh --certify-build
```

Blanc also enables Lake's local artifact cache. Later fresh worktrees normally
need only `lake build`: Lake restores immutable artifacts by build identity
while each worktree keeps its own `.lake`, traces, hashes, certificates,
reports, and gate state. Do not share or symlink a writable `.lake`, and do not
repeat `lake exe cache get` merely to reuse artifacts already present in the
local cache.

Before certifying a restored build, the integrity check above recomputes Lake's
own artifact hash for the cache and materialized outputs; ordinary restore,
`--no-build`, and `--rehash` do not authenticate those bytes. The check detects
accidental corruption and wrong-name restores, with collision resistance of
Lake's 64-bit non-cryptographic hash explicitly remaining inside the local
trust boundary. It does not authenticate Lake's separate input-hash-to-output
mapping files, and certification does not invoke it automatically; the two
commands above are therefore one required operator sequence within the
same-user trust boundary. If a restore is suspect, preserve the failure
evidence, run `lake cache clean`, and rebuild. Setting
`LAKE_ARTIFACT_CACHE=false` for that rebuild disables local artifact-cache
restore without changing the repository configuration.

Cache garbage collection is a coordinated maintenance operation: Lake does not
honor the collector's lock, so it runs while no other Lake process uses the
cache (under the optional Creme workflow, under the exclusive host semaphore).
Preview and then execute it with:

```
scripts/gc-lake-artifact-cache.py
scripts/gc-lake-artifact-cache.py --execute --ack-exclusive-semaphore
```

The collector keeps artifacts referenced by every live cache-participating
worktree, reports nonparticipants, and fails closed on participant state it
cannot interpret. `scripts/GATES.md` is the authoritative trust, recovery, and
verification contract.

Authors changing Python evidence scripts should use the shared hash, format,
fixture, and checkout primitives in [the evidence toolkit](docs/EVIDENCE_TOOLKIT.md).

Authoring tools (simp migration, discharge trace, census tools) and a tactic table are in
[the tools page](docs/TOOLS.md).

## Optional enhanced agent workflow

Blanc is standalone: its pinned Jaune dependency is fetched by Lake, and Creme
is not a build dependency. For the optional shared Jaune/Blanc agent workflow,
clone the public Creme repository alongside Blanc (and Jaune when needed),
launch the agent client with Creme as its project directory, and follow
`../creme/docs/guides/execution.md` for host setup and coordination. Blanc's
repository-specific commands and pass criteria remain in `scripts/GATES.md`.

## Source guide

- [Blanc.lean](Blanc.lean) collects the library imports. The
  [module inventory](docs/MODULE_INVENTORY.md) indexes the shared modules.
- [Chain](Blanc/Chain/) follows the states and calls of a
  [history](Blanc/Chain/History.lean) through execution and settlement.
  The distinction between an attempted call and its retained effects
  matters whenever a caller can revert.
- [Concentrated liquidity](Blanc/CL/) contains the arithmetic of prices,
  ticks, [principal](Blanc/CL/Principal.lean) and fee growth.
- [Lift](Blanc/Lift/) connects deployed code to the programs used in proofs.
  The [producer](scripts/lift/lift.py) reads the bytecode and proposes a
  certificate. Lean checks the certificate against the bytes.
  The [lifting theorem](Blanc/Lift/Sound.lean) covers runs from program
  counter zero ending in a stop or revert under its stated conditions.
  A lift alone does not prove that a request succeeds.
- The [certificate registry](scripts/lift/certificates.json) identifies
  the input files and their provenance. See the
  [lifting workflow](docs/LIFT_WORKFLOW.md) for the producer and checker.

## Module hierarchy: contracts are siblings

A contract's modules may use shared facilities and modules in the same
family. They may not import another contract family. Shared modules must
remain independent of the contracts that use them.

A proof that needs a generic definition from another family is a reason
to move that definition upstream. Give it a contract-neutral name and
place it in a shared module both families can import. The
[common API registry](docs/COMMON_API.md) is the starting point for
finding and extending these facilities.

[`scripts/check-layering.sh`](scripts/check-layering.sh) reads the actual Lean
module header. It recognizes local imports
in the complete command shape `public? meta? import all? ident`, after the
optional bare `module` and `prelude` directives. The elaborating modifier cases
are plain `import`; with `module`, `public import`, `meta import`, `import all`,
`public meta import`, and `meta import all`. Identifiers may use quoted
components such as `«Main»` and Lean's unquoted letter-like Unicode characters;
whitespace and nested comments may occur between the pieces, an import may span
lines, and a trailing line comment is trivia.
`public`, `meta`, and `all` require a `module` header. `public import all` and
the reversed `meta public import` modifier order are rejected because Lean
rejects those combinations. A partial trailing dot
(`import Blanc.`) is an editor-completion parse shape, not an elaborating
import, so the gate rejects it closed as it does an unterminated header comment
or string.

The reader stops at the first non-header command. Thus an `import`-shaped line
in a declaration, string literal, or later comment is never mistaken for a
module dependency. It fails on a cross-contract import, on a shared module
importing a contract (the same break, other direction), and on any module
missing from its classification — so a new contract cannot escape the rule by
never being listed. Import recognition is category-agnostic: `imports_of`
returns a local-looking module name before, and without, consulting the
classification table, so a category added later receives the same complete
header reading. It needs no Lean toolchain and runs ahead of the build in CI;
[`scripts/check-layering-controls.py`](scripts/check-layering-controls.py)
separately pairs the accepted forms with real Lean elaboration.

### The composition stratum

A theorem about multiple contracts belongs in a downstream composition
module. The classification in [the layering checker](scripts/check-layering.py)
determines which families the module may use.

- Each composition declares its participating families in `COMPOSITION`.
  Every direct contract import must belong to that declaration. An imported
  composition may involve only a subset of the declared families.
- A composition can use shared modules. Neither a shared module nor a
  contract module may depend on a composition.
- Roots aggregate the library. Place cross-family proofs in classified
  modules so their imports are checked.

## Proof recipe lookup

Before a manual multi-step walk or inversion, consult the generated
[proof recipe index](docs/PROOF_RECIPES.md) or run
[`blanc_suggest`](Blanc/ProofRecipeTactic.lean) for recipes and symbols.
Edit [the registry](scripts/proof-recipes.toml) and regenerate both outputs
with `python3 scripts/generate-proof-recipes.py --write`.

Every registry module name is validated as raw text before a path object is
constructed. The accepted language begins with the literal `Blanc/`, ends with
the literal `.lean`, and has only nonempty NFC Unicode-identifier components;
empty, `.`, `..`, absolute, trailing-separator, backslash, whitespace-alias,
and non-NFC spellings are rejected. Dereferencing then requires every directory
entry to have the exact requested spelling, forbids file and component
symlinks, forbids multiply linked files, and verifies canonical containment
under the repository root. This deliberately rejects wrong-case and Unicode
normalization aliases on hosts that resolve them. The checked census in
`scripts/module-path-dereference-census.json` binds that policy to the module
size walk, both proof-recipe corpus consumers, Git/import-derived source reads,
all registry module/owner/example reads, and both generated-output bindings; a
zero-module walk fails closed.

For declaration discovery without a goal matcher, start at the
[common API registry](docs/COMMON_API.md). Its branches cover execution,
invariance, state updates, memory, settlement, deployment and concentrated
liquidity. The leaves point to shared modules and named declarations.

Follow its [common-library-first workflow](docs/COMMON_API.md#common-library-first-workflow)
before adding a contract-local helper. Look for an existing declaration to
use or generalize. Move an existing generic declaration to a shared module
before reusing it. Put a new generic declaration there from the outset.
Update the registry and recipe discovery in the same change.

## Proof-performance conventions: defeq, wide-record updates, state towers, and walk term size

The [archived performance notes](https://github.com/skbaek/blanc/blob/e639011289b6edb1f57131d1da32f7d4f1f7b287/README.md#proof-performance-conventions-defeq-wide-record-updates-state-towers-and-walk-term-size)
record the original worked examples, including compiler-specific proofs,
measurements and failed alternatives. For a whole-tree study, read the
[post-cure offender catalogue](docs/offender-catalogue.md) for the prior
scope, budget comparison and protocol for a new independent census. Those
measurements apply to the revisions studied.

### Avoiding large definitional-equality checks

**The predictor.** Call a definition a *wide-recursion state constructor* when
its right-hand side uses its own state/accumulator argument more than once
(for example, a storage-write state builder that mentions its base state in a
refund computation, a current-value read, and the write itself). Nesting k
layers of such a definition unfolds geometrically. The hazard is therefore any
step that leaves a **definitional-equality obligation spanning one or more
layers the tactic did not name**. Typical examples include

- a bare `exact`, `assumption`, `change`, `show`, or `rfl` whose stated type
  differs from the goal by tower unfolding;
- a **partial** `simp only`/`dsimp only` — one that unfolds some layers of the
  tower but leaves an inner layer (often a `let`-bound intermediate state)
  opaque, so the following `exact` has to cross it by defeq;
- instantiating a lemma's abstract state variable with a concrete tower and
  leaving the normalization to unification.

Check whether `simp only` names **every** intermediate needed for the
projection. Omitting even one can leave a costly reduction to the closing
step. The number of lemmas in the set alone tells you little.

1. Prefer **one-layer projection lemmas over an abstract base**. Prove the
   projection by `rfl` while the base is still a variable. Unfold only the
   local `let` binding and apply the lemma by `rw`. This keeps each check
   small as more layers are added.
2. If a direct unfold is simpler, name **every layer**, including the
   `let`-bound intermediates. Both sides should normalize before the closing
   step. Recheck the set whenever you add an intermediate.

A proof by `rfl` over an abstract state can still be expensive to reproduce
by reduction over a concrete state. Similarly, the kernel can eagerly
evaluate `Nat` operations over a closed program-sized term. Use a named
lemma to expose the result needed at the call site.

### Projecting through a wide record update

For an N-field record, `{r with f := v}` is a fresh N-argument constructor
application. Projecting the changed field across that update can therefore
leave the checker comparing two applications of the same constructor head. It
tries congruence first and must evaluate the concrete payload before it can
discover that congruence fails; projections of unchanged slots through other
update layers stay syntactic and cheap. This is why the shape is deceptive:
the expensive line can be a bare `change`, `show`, `rfl`, or `exact` after the
real effect tower was already constructed elsewhere.

Use an update-specific projection lemma proved over an abstract base.
If a branch test would consume the entire concrete tower, prove the
branch fact separately and rewrite with that result. Inspect kernel time
even if the elaborator accepted the proof with its normal budgets.

### Controlling the size of a forward walk

A walk over a large concrete body builds an intermediate term at every
step. If each step carries the remaining program, the memory image and
the values written so far, the cost can grow along the walk. A sequence
of memory writes that needs extra recursion depth or heartbeats is a
reason to inspect the terms.

Factor a costly sequence into named subproofs. Abstract each over the
memory or value it threads, prove a step over the variable, and use
top-level lemmas to supply the concrete facts. For example, express the
effect of the next store on a memory satisfying an invariant, then prove
that the next memory satisfies the invariant for the following store.

Measure each certificate separately. A short walk may be cheaper to
leave concrete. When evaluating an abstraction, include the modules
that now have to import it. A faster isolated proof can still make a
change to the code it depends on slower to check.

**Type route data early.** In a long chain of list appends the elaborator
may repeatedly postpone resolving constructors against an unknown element
type. Give a repeated segment a helper with an explicit list result type,
or fully qualify the constructors. Measure the owning module before
applying the change to other files.

### Avoiding repeated work

**Multiple kernel decisions on the same subject.** A closed structural
inventory may require a traversal of a large recursive value to expose a
small observation. If several decisions inspect the same subject, bind it
once and decide a tuple or conjunction of observations, then project the
results. When one normalized equality already exists, derive other views
with `congrArg`.

Measure whether the decisions actually share evaluation. Combining
unrelated facts can cost the sum of their separate normalizations.
`decide +kernel` moves evaluation outside the elaborator, so ordinary
heartbeat budgets cannot reveal that cost.

**Failed alternatives.** `first | tac₁ | tac₂ | …`, `try` and `all_goals`
charge for every alternative attempted. When alternatives differ only
in an implicit argument that must be unified against a large term, name
the goal and apply the lemma that fits. Repeated `case <tag> =>` blocks
consume identically tagged goals in emission order.

### Managing resource ceilings

**Why budgets do not save you.** Inside `simp`'s defeq discharging the work is
not heartbeat-metered, and the kernel's certificate check ignores
`maxHeartbeats` entirely — a generous budget that has "never fired" is not
evidence of health. Language-server diagnostics are equally unable to detect
this class: on a file whose elaboration outruns the client's inactivity
window, an empty diagnostics list with a failed completion flag is a timeout,
not a verdict.

**An unmeasured resource ceiling.** A raised limit can cost no
time itself while hiding the next regression inside a declaration whose need
was never measured; timing instruments cannot identify that ceiling-only
offender. The two resources are asymmetric. `maxRecDepth` is a shape budget and
costs nothing when unused. A necessary `maxHeartbeats` raise is evidence of a
lower bound on elaborator work, but heartbeats cannot be converted to seconds,
and the kernel ignores them entirely.

Treat an existing ceiling as a hypothesis. Read its source history, establish a
biting anti-vacuity control for the family, and run deletion probes in an
isolated worktree with a cloned cache. Probe depth and heartbeats separately,
restore exact values after a failing arm, and confirm a passing heartbeat
deletion twice. Language-server checks on exact source prefixes are useful for
fast midpoint search, but the final source owns the verdict: where an exact
minimum is claimed, its immediate predecessor is red and the value itself is
green on the complete real file. Record every deletion, narrowing,
right-sizing, or named load-bearing restore with its reopen condition.

New ceilings are never ambient, file-wide, namespace-wide, unlimited,
unexplained, or “just in case.” Use the smallest measured finite value on the
exact command or tactic-local owner and record the probe, justification, and
reopen condition with the raise. The proof-debt gate blocks every unexcepted
new or increased ceiling. Its permanent writer admission names an exact stable
ID and is limited to a reviewed new/null command- or tactic-local scope at its
observed value. A temporary need or an increase of an existing finite ceiling
uses an exact owned, evidence-bearing, expiring exception with a removal
condition; no ambient or wildcard exception is accepted.

### Finding the expensive step

**Bisection in a disposable copy.** Compile a file prefix once into an
importable `.olean`, removing `private` so probe segments can reference it.
Compile each suspect segment as its own module importing the previous
probe's result under a wall-clock cap. Truncate inside a slow theorem
with `sorry` in that copy only. Bisect to a single tactic and confirm
the finding on the complete file with the original visibility and all
proofs restored.

**The routine instrument.** The bisection above is for a file that has already
stopped responding. To catch the same class *before* it becomes a hang, profile
the module. Begin with declaration attribution.

```
lake env lean -Dtrace.profiler=true -Dtrace.profiler.threshold=2000 Blanc/<Module>.lean
```

Read `[Elab.definition.value]` and `[Elab.command]` alongside
`[Elab.async]`. Looking only at asynchronous rows can miss the expensive
declaration. Use `-Dprofiler=true` for individual tactic durations once
you know which declaration to inspect.

A large `[Kernel]` row on a `structure` or `inductive` may include time
waiting for preceding asynchronous checks. To test this, compare the
same workload with `-DElab.async=false`. Check whether the earlier
theorems still account for the work when the apparent cost of the
structure disappears.

To recognize a serialized cumulative cohort, sort rows in source order and
count adjacent inversions: zero inversions across at least eight rows means to
read staircase deltas, not the cumulative values. Also compare the sum of
`[Kernel]` rows divided by available cores with module wall time; an impossible
sum exposes overlapping waits. Per-declaration profiler figures are ordinal
evidence and must never be summed as cardinal seconds.

Inspect long entries for `exact`, `assumption`, `rfl`, `apply` or
`change` for definitional-equality work. Tactics such as `simp`, `omega`
and `decide` can spend substantial time on their own computations.
When a slow cluster repeats, look for a shared cause before changing
individual call sites.

## Proof-module size and partition

The [module-size check](scripts/check-proof-module-size.sh) records
structural limits. Use the dependency graph to decide where to split a
module and measure the cost of the edit that the split should improve.

### Historical threshold evidence

On 2026-08-22, using Lean 4.32.1
at Blanc commit `159b75f4f1c09b5a6c3b596da9e933e1881a5cbd`, a serialized
fresh-server protocol measured cold open, warm goal, matching-version
whole-file diagnostics, and harmless tail and line-1 edits three times on eight
modules. An independent 135-unit reproduction repeated the result. The
1,244-line `LidoCircuitBreakerRegistryModel.lean` cold-open median was 1.971 s
(2.069 s reproduction). The earlier estimate of about 21 s was incorrect.
Three modules over 8,000 lines had cold medians of 71.835, 8.566 and
10.815 s (71.393, 8.719 and 10.981 s reproduction). The 1,250-line
warning and 8,000-line hard cap are structural policy thresholds.
Those measurements do not establish either as a latency boundary.

Cold-open and line-1-edit medians correlated with committed batch elaboration
cost at Spearman 1.000 and with physical lines at 0.119. A 722-line module cost
about 48 s while a 5,528-line module cost about 7 s. Tail edits remained
0.074–1.738 s, real warm goals 0.0007–0.0041 s, and current full-file
diagnostics 0.00018–0.00094 s.

The experiment did not split a module. Use the mechanical dependency partition
below as a candidate construction, then measure the same practical upstream
edit before and after. Do not claim that a shorter file improves the edit loop
until the isolated elaboration/import closure is actually faster.

### Choosing a partition

**Compute the partition.** Extract each declaration's dependencies,
take the public results of each independent case as roots, and place a
declaration in the shared module if multiple roots or no roots reach it.
A declaration with a single root goes in the corresponding case module.
Check whether unreachable declarations can be removed.
Verify that the shared module imports no case module and that no case
module depends on another.

**Give generic declarations neutral names.** A case-specific name for a
shared state builder or memory image can lead to a misplaced definition.
Rename it as part of the move upstream, before any gate pins the name.
This applies the [sibling-module discipline](#module-hierarchy-contracts-are-siblings)
within a contract.

**Re-check reachability after deduplication.** Replacing several parallel
walks with one generic walk can leave their intermediate proofs behind.
Look for unused private theorems that still cost time on every build.

## Verification status

**Which execution model?** [`lakefile.lean`](lakefile.lean) pins Jaune.
Read [Jaune's trust document at that revision](https://github.com/skbaek/jaune/blob/42a5f349b6e8b147a6653a98d559afd8de79c518/TRUSTED.md)
for the kernel, dependency pins, exceptions and the boundary between
testing and proof. Lake fetches the pinned code independently of any
sibling checkout.

**Which axioms?** [The axiom audit](scripts/AxiomCheck.lean) follows
dependencies from every constant of every imported Blanc module in one
walk. It fails if any module escapes coverage or if the walk reaches an
axiom outside `propext`, `Classical.choice` and `Quot.sound`. In particular,
that excludes `sorryAx`, `ofReduceBool`, `ofReduceNat` and auxiliary axioms
introduced by `native_decide` or `bv_decide`.

The leaf search identifies the theorems no other theorem uses. The same
walk covers these results. [The count](scripts/leaf-count.json) is generated.
The review ledger records the last review, and the audit reports new or
changed leaves. For a checked build, run `scripts/check.sh --no-build`
and record its result with `git rev-parse HEAD`.

**Which source?** [The trust-surface check](scripts/check-trust-surface.sh)
traverses the transitive local import closure of `Blanc.lean`. It checks
`sorry`, bespoke `axiom`, `opaque`, `@[extern]`, `implemented_by`,
`native_decide`, object-level `partial def` and `dbg_trace` against exact
reviewed occurrences. Unimported helpers and generators stay outside
this source check. Importing one brings it into scope.

**Which statements?** Read the statements and assumptions linked in the
[claim map](docs/DEPLOYED_BYTECODE_CLAIM_MAP.md). The axiom audit alone
cannot tell whether a theorem states the intended property.
[`scripts/check-claims.sh`](scripts/check-claims.sh) checks the pinned
statements, concrete arguments and fork controls with Lean.
[`scripts/check-claim-hash.sh`](scripts/check-claim-hash.sh) checks for
changes to the definitions those statements depend on. The
[gate catalogue](scripts/GATES.md) gives prerequisites and pass criteria.

## Archived fixture and assurance exhibits

The [live set](scripts/live-set.toml) identifies the current families.
For the previous protocol contracts, see the [claim map at `e63901128`](https://github.com/skbaek/blanc/blob/e639011289b6edb1f57131d1da32f7d4f1f7b287/docs/DEPLOYED_BYTECODE_CLAIM_MAP.md).
The [source guide at that revision](https://github.com/skbaek/blanc/blob/e639011289b6edb1f57131d1da32f7d4f1f7b287/README.md)
describes the Blanc language, compiler and associated proofs.
The [earlier corpus](https://github.com/skbaek/blanc/blob/corpus-v1-20261105/docs/DEPLOYED_BYTECODE_CLAIM_MAP.md)
includes WETH9, Lido, earlier Uniswap work and contracts written in Blanc.
Use each archive's dependency pin. Its proofs need not build against a
later revision.

## Contact

Blanc is maintained by one person, [skbaek](https://github.com/skbaek)
(<seulkeebaek@gmail.com>). There is no team behind it and no service-level
promise; expect a reply within about a week.

The most useful thing you can send is **a claim on this page, in a module
docstring, or on [the site](https://skbaek.github.io/blanc/) that outruns the
theorem behind it.** This repository is built around the discipline of never
saying more than has been proved, and an outside reader finding a place where
it slipped is the strongest available evidence that the discipline is real.
Open an issue; it will be treated as a defect, not a disagreement.

Other useful reports include a divergence from deployed code missing
from the live register or claim map, or a gate that passes when it
should fail. [SECURITY.md](SECURITY.md) lists the issues to report
privately and the address to use.

If you have a contract with an invariant worth proving and are wondering
whether this stack could reach it, that conversation is welcome — including
the answer "not yet, and here is what would have to exist first."
