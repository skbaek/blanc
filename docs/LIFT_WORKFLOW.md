# Lifting a deployed contract: producer, certificate, checker

How the runtime bytes of an already-deployed contract become a kernel-checked `SFunc` program that Blanc proofs are
stated over, and what to touch when you add one. Everything here was read from `scripts/lift/lift.py`,
`scripts/lift/certificates.json` and the checked-in generated modules; where the producer's code and this page
disagree, the code wins. The proof kits that come after the checker are indexed in `docs/COMMON_API.md` section C9, and
tools and tactics in `docs/TOOLS.md`. The recipe registry (`scripts/proof-recipes.toml`) covers few lifted-program
goals: `blanc_suggest` prints nothing for a general `SFunc.RunExact`, `SProg.RunExact` or `SFunc.RunP` goal.

## The trust boundary

- The producer (`scripts/lift/lift.py`) is **untrusted**. It reads the runtime bytes and writes a certificate
  `Cert` (frame-relative control structure: one `Entry` per control context, each a tree of `SFunc` nodes), and
  optionally the Lean modules that decide it. It proves nothing.
- Acceptance is Lean's: `Cert.check code cert = true` (or `Cert.checkM code cert mems b = true` in memory mode), decided
  by the kernel in a `Check.lean`, plus `Cert.jumpsOk` for jump destinations. A wrong certificate is a failed build.
- `lift_sound` (`Blanc/Lift/Sound.lean`) turns every real `Exec` of that code into a run of the lifted program;
  `lift_exact` (`Blanc/Lift/Exact.lean`) is the gas-exact converse. Contract properties are proved over those runs.
- The registry (`scripts/lift/certificates.json`, schema `blanc-lift-certificates-v1`) pins each input by hash and
  records the committed outputs; `scripts/check-lift-certificates.sh` regenerates all of them and byte-compares.

## Pipeline, step by step

### 1. The input

- Put the runtime as hex text in `scripts/lift/inputs/<name>-runtime.hex` (a creation input goes in
  `<name>-creation.hex` and is a separate registry row). A leading `0x` is allowed.
- Record provenance: chain, address, the node(s) `eth_getCode` came from and the date, and for the deployed-bytecode claim
  map the creation transaction, block, deployer and nonce. `scripts/check-deployed-claim-map.sh` recomputes the byte
  count and keccak-256 from the file and requires the creation data to appear in the row's `provenance`.
- Two hashes are registered: `file_sha256` of the hex file and `runtime_sha256` of the decoded bytes
  (`runtime_bytes` is its length).

### 2. Probe the producer in lift mode (no registry)

```
python3 -B scripts/lift/lift.py --hex scripts/lift/inputs/X-runtime.hex --sha256 <runtime_sha256> \
  --namespace Blanc.Lift.X --cert-out /tmp/Cert.lean --check-out /tmp/Check.lean --report-dir /tmp/report
```

- It prints `Counts: entries=N, calls=…, nodes=…, loops=…, ext_calls=…, largest_entry=PC:NODES` and
  `Self-check verdict: PASS`. The verdict is the producer's own Python mirror of the checker; only Lean decides acceptance.
- `largest_entry` and `nodes` choose `ranges` and `split_nodes` (step 4); `--report-dir` writes
  `cert.json` and `cfg.json` for inspection.
- An opcode without a lifted transfer fails the run: the producer checks its opcode table (`LEAN_REG`) on every run
  against the arms of `ninstTransfer`/`liftRegularTransfer` (`Blanc/Lift/Transfer.lean`) and `regularTransfer`
  (`Blanc/AbstractStackTransfer.lean`). There is no way to assume one; extend the Lean transfer first.
- Everything below is also a registry key: `options` for producer behaviour, `check`, `jumps`, `tries`, `lock`, `fp`, `ws`
  for the generated modules, `code_*` for where the bytes live.

### 3. Producer options (registry `options` key; flag in parentheses)

All are off by default, so every row that omits them regenerates byte-identically.

- `fold` (`--fold`): fold ADD, MUL, SUB, LT, GT, EQ, AND, ISZERO over constant operands exactly as `foldConst` in
  `Blanc/Lift/Check.lean`. Used by solc-optimised code (the USDC and Uniswap V2 Pair rows). `fold_div_or`
  (`--fold-div-or`, needs `fold`) also folds unsigned DIV (zero divisor included) and OR.
- `pc` (`--pc`): accepted for older rows; PC is always lifted, as `SFunc.pcAt` (it pushes the node's own pc). `decide_jumpi` (`--decide-jumpi`): a JUMPI with a
  constant condition keeps its live side and the dead side is `.undefined`, which `checkNode` does not check.
- `zero_tests` (`--zero-tests`, regular mode): also turns on `fold` and `decide_jumpi`, keeps the constant zero as
  `retain_constants: [0]` does, and follows `DUP1; ISZERO; PUSH t; JUMPI` with the copied word known to be zero on the
  taken side and nonzero on the fallthrough. `checkNode` checks such a test of an unknown word
  once for zero and once for a nonzero word (`nextFrames` in `Blanc/Lift/Check.lean`), in every certificate. Use it for
  legacy (non-via-IR) solc `try`/`catch`, whose success and failure paths meet with stacks of different heights. An entry
  frame cannot say that a word is nonzero, so that fact ends at a join; another constant that must survive a join needs
  `retain_constants`. The free-pointer analysis (`Blanc/Lift/FreePtr.lean`) does not follow zero tests, so it can refuse
  a certificate that `Cert.check` accepts.
- `split_control` (`--split-control`, regular mode; needs `fold`): keeps control states with different jump destinations
  apart. A join whose incoming frames hold different destinations at one position is not merged, so the code after it is
  lifted once per destination, and a revisit of a pc under other destinations is not taken for a loop. solc's internal
  function pointers need it: `impl = f` on several branches, then `impl(...)`, which masks the pointer with `0xffffffff`
  (folded by `fold`) and jumps. Each value of the pointer becomes a `callNext` of its function. In use: the four Nitro
  one-step provers.
- `max_run` (`--max-run N`): name the rest of a straight-line `.next` run after N nodes; a long run of unoptimised code
  otherwise exceeds the elaborator's recursion depth (USDC V1 rows use 128).
- `join_entries: false` (`--no-join-entries`) and `wrapper_order: "fall-first"`: solc-w3 exploration switches, kept
  only so WETH9 regenerates byte-identically.
- `qualified_refs` (`--qualified-refs`): write the certificate's own `code`/`cert`/`mems`/`codeTries` fully qualified in the
  generated Check, CheckPart, CheckTries and Jumps modules (the Curve 3pool rows).
- Memory-tracking mode, Vyper-shaped code whose return tags travel through memory: `memret: "callnext"` (`--memret`),
  with `const_mem: true`, `entry_cap: K` and `widen: "agree"`. The map is a constant memory map whose transfer is exactly
  `absMem`/`memTop` (`Blanc/Lift/CheckMem.lean`); entries are keyed by constant state, at most K per control context (then
  widened to the constants all agree on); the producer also writes a `mems` list and a Check that proves `Cert.checkM` and
  `Cert.jumpsOkM`, which `lift_soundM`/`lift_exactM` consume. Note the defaults differ: the command line's
  `--entry-cap` defaults to 4, a registry row's `entry_cap` to 2; set it explicitly.
  - `frame_loops: true` (`--frame-loops`, with `const_mem`): unroll a Vyper 0.2.x frame save/restore loop, whose stack
    height changes every iteration. A back edge is then a revisit of the same pc at the same stack height, a constant
    JUMPI condition is decided in the pre-pass, and callee exploration follows a decided loop to its exit. Without it such
    a loop is closed as a loop entry. In use: the Curve 3pool row.
  - `mem_calls: true` (`--mem-calls`, memory mode): mirror `absMem`'s GAS and constant-output-window STATICCALL arms
    (GAS keeps the memory map; STATICCALL with a constant output window forgets only that window). Without it the map is
    forgotten there, which the checker accepts as a coarser map.
- Where the bytes live (`code_import`/`code_ref`, optionally `code_out`/`code_header`/`omit_code_def`): reference an
  existing canonical `ByteArray` instead of emitting another literal. The hex is still analysed; the kernel checks the
  referenced definition. `code_ref` must be qualified; `code_out` (with `code_header` and `omit_code_def`, only together
  with the reference pair) moves the literal into a generated data module. A single byte literal is emitted up to 6358 bytes
  (`CODE_LITERAL_MAX`, the largest that elaborates); larger runtimes become `++`-joined list chunks of 4096 bytes.

### Selective constant retention in regular certificates

The direct CLI flag --retain-constant UINT256 is repeatable. Decimal 7 and
hexadecimal 0x7 request the same value; duplicate requests are coalesced.
Add, for example, --retain-constant 7 to the direct lift-mode command above.
Values must be integers in [0, 2^256); negative, too-wide and malformed words
are rejected.

The corresponding registry schema is a JSON integer list under options:

~~~json
"options": {
  "retain_constants": [7]
}
~~~

Use the row's options.retain_constants in registry mode; a global
--retain-constant supplied with --registry is rejected. JSON null, a scalar,
strings, booleans, negative integers and integers at least 2^256 are rejected
before registered outputs can be replaced.

Omitting the key or setting it to [] preserves the existing default output
route. A nonempty policy is supported only in regular mode (--memret off);
it is rejected with --memret callnext or inline. An empty policy leaves
existing memory-mode behavior unchanged.

The regular producer retains requested known values at entry generalization
and unanimous joins alongside its existing control constants. It does not
make unknown callee arguments known or add another certificate/refinement
layer. The generated certificate still needs ordinary Cert.check and jump
checks in Lean. An opt-in report records producer_options.retain_constants and
pre_incoming_frames for inspection; the Python report is not proof evidence.

The registry and symcore annotation loader forward the same per-row policy.
Use the registered writer to regenerate outputs; do not edit the resulting
certificate by hand. This option changes neither input hashes nor the trust
boundary and carries no general performance guarantee.

### 4. The `check` key: how `cert_check` is assembled

`check.path`/`check.header` name the generated `Check.lean`. Options of the generated checker:

- `batch_nodes: N`: the form in use since the kernel rebase. Each entry is one decision on the trie-reading `checkNodeD`,
  and the entries are grouped in order into `CheckBatch<i>.lean` modules of at most N checked nodes (join references
  expanded), beside `CheckTrie.lean`. The current rows use 4000. The producer refuses `ranges`, `parts`, `split_nodes`,
  `literal_tries`, generated `jumps` and the memory-tracking Check described below: they are not rebased.
- `split_nodes: N`: decide an entry above N nodes block by block (at unknown-condition branches). The producer's piece size
  is `CHECK_SPLIT_NODE_BUDGET` = 1000 nodes, the size a `decide +kernel` peaks under about 4 GiB at.
- `parts: N` (N ≥ 2): split into `CheckTries`, `CheckPart0..N-1` and an assembling `Check`.
- `ranges: B`: decide the entries in contiguous ranges of at most B summed tree nodes (an entry above B alone), one
  `Cert.rangeOk` decision per range with the node and jump checks fused, chained by `Cert.rangeOk_drop_take` into
  `cert_rangeOk` (`Blanc/Lift/CheckRange.lean`); there are no per-entry theorems. It refuses an entry above
  `split_nodes` and is required in memory mode and for a generated `jumps` module. `entries: [i, ...]` (memory mode)
  re-exports `entry_i` for a consumer that names one entry; `fuse_jumps: true` runs the jump checks in the ranges
  for a hand-written `Jumps` module (`jumps_ok := Cert.jumpsOk_of_rangeOk cert_rangeOk`). Measured budgets: 600 (Curve3Pool, USDC), 200 (USDC upgraders), 1000 (0x6326).
- `literal_tries: true`: emit the code tries as data checked once against `LTrie.ofList`; `trie_build: true` (needs
  `literal_tries`): check each by one linear `LTrie.build` pass (`Blanc/Lift/CodeTriesBuild.lean`).
- Without `ranges` (only a certificate with an entry above `split_nodes`, 0x847e) the per-entry decisions combine into
  `cert_check` by the generic conjunction, one membership case split.
- `jumps` (regular mode, needs `check.ranges`): `jumps.path`, `jumps.header`; the jump checks run inside the range
  decisions and `Jumps` derives `jumps_ok` from `cert_rangeOk`. Memory mode has its jump checks inside the Check.
- `tries` alone (no generated Check): a standalone `CheckTries.lean` beside a handwritten Check/Jumps (the beacon deposit
  contract). It cannot be combined with `check.parts ≥ 2`.
- A registry row with no `check` key has no generated Check: its Check is handwritten (the WETH9 and Curve 3Crv rows, per
  the registry's own note) or the row has none. The generated names the rest of the library uses are
  `cert_check`/`cert_checkM`, `entry_i`, `jumps_i`.

Cost, host-independent facts from the library's own docs: a 1,474-node entry of the 6,358-byte beacon deposit contract passed
16 GiB with plain byte reads and decides in 6 s / 3.4 GiB on the trie-reading copies `checkNodeT`/`jumpsOkNodeT`
(`Blanc/Lift/CheckFast.lean`, `docs/COMMON_API.md` C9). So every non-tiny certificate decides per entry with
`decide +kernel` through the tries; never one decision over a whole real contract.

### 5. Annotation producers (optional per row)

- `lock`: reentrancy-lock annotations (`scripts/lift/lockann.py`, checked by `Blanc/Lift/LockCheck.lean`'s `lockCert`);
  `spec` (slot, locked value, body and set/release pcs), `spec_module` (a handwritten `lockSpec`), `ann`, `check`, `header`.
- `fp`: free-pointer annotations (`scripts/lift/fp_annot.py`, `Blanc/Lift/FreePtr.lean`'s `fpCert`) and `ws`: write-site
  annotations (`scripts/lift/ws_annot.py`, `Blanc/Lift/WriteSite.lean`'s `wsCert`). Each gives `producer`, `namespace`,
  `ann`, and optionally `check_dir` with `parts` for the per-entry kernel-decision modules. The soundness theorems are
  `lift_sound_fp` and `lift_sound_ws`. All three producers are untrusted in the same way as `lift.py`.

### 6. Write, verify, build

```
python3 -B scripts/lift/lift.py --registry scripts/lift/certificates.json --write  --only <id>   # regenerate committed files
scripts/check-lift-certificates.sh                                                            # all rows, byte-compare, no Lean
```

Then build the family's `Check` module through your build wrapper (the kernel decides `cert_check` there). A row is
pure data: never hand-edit a `Cert.lean`, a registered `Check*.lean`, `Jumps.lean`, `LockAnn`/`LockCheck`, a `*/Ann.lean`
or a `Code.lean`; change the row or the producer and regenerate.

## Adding a family: what to touch, in order

1. Input hex, provenance, hashes (step 1); registry rows for the runtime and, if the creation is lifted, the creation input.
2. Probe (step 2), choose options (step 3) and the `check` shape (step 4); `--write --only <id>`.
3. Handwritten modules beside the generated ones: the `Jumps` for rows without `jumps`, the `Lift`/`Spec`/walk modules
   the family needs. Find a sibling of the same compiler and copy its shape: solc (`ExactWalkSolc`, Weth9, Uniswap V2
   Pair, USDC), Vyper 0.3.x with a lock (`VyperNonreentrantDeployed`, `VyperCallee`), Vyper 0.2.x memory mode
   (Curve3Pool, `VyperFrameLoop`), system contracts (`SystemContracts`, `WithdrawalRequest`).
4. Classification: every module must appear in `scripts/check-layering.py` (the family's `CONTRACTS` key; shared kits in
   `SHARED`), or `scripts/check-layering.sh` fails on an unclassified module.
5. Reachability: each module is in the import closure of `Blanc.lean` or listed in `scripts/AxiomCheck.lean`, which
   `scripts/axiom_audit.py` requires to import every Blanc module (so the union axiom walk sees it).
6. Docs and gates that name families: `scripts/GATES.md` (the `check-lift-certificates.sh` row lists the families; the
   self-counts are read by `scripts/check-doc-counts.sh`), the claim map `docs/DEPLOYED_BYTECODE_CLAIM_MAP.md`
   (artifact row, headline theorems; checked by `scripts/check-deployed-claim-map.sh`), the headline pins in
   `scripts/ClaimCheck.lean` (gate `scripts/check-claims.sh`). The README's lift bullet, the claim map and the site are
   published wording: a change to them is a change to a public claim, not a routine edit.
7. Run: `scripts/check-lift-certificates.sh`, the family's `cert_check` builds, `scripts/check-layering.sh`,
   `scripts/check-doc-counts.sh`, `scripts/check-deployed-claim-map.sh`, then the full set from `scripts/GATES.md`.
   A new declaration nothing uses is a leaf: delete it or justify it (`scripts/GATES.md`, "Leaf audit").

## Tests of the producer itself

`python3 scripts/lift/test-code-reference.py` runs the source-emission and malformed-option controls for `code_import`/
`code_ref` (no Lean). The registry run is the real regression test for every other option.

`python3 -B scripts/lift/test-zero-tests.py` runs the controls of `zero_tests` on a 22-byte program that lifts only with
it (no Lean); `Blanc/Lift/LiftControls.lean` checks that program's certificate.

`python3 -B scripts/lift/test-split-control.py` runs the controls of `split_control` on two small programs, a call
through a pointer and a block shared under two continuations (no Lean).

python3 -B scripts/lift/test-retain-constants.py exercises real regular-mode
output, omitted/empty default identity, numeric/schema and mode refusals,
registry forwarding, and annotation alignment. It invokes no Lean and asserts
no contract-specific external-call property. Full registered regeneration
remains the population-wide default-output check.
