#!/usr/bin/env python3
"""Canonical lift-certificate producer for deployed EVM bytecode (untrusted).

This is Blanc's one registered generator of `Blanc/Lift/**/Cert.lean` (and, where
registered, the matching per-entry `Check.lean` and `Jumps.lean`).  It recovers a certificate of
frame-relative control structure from raw runtime bytes; it proves nothing.  The
only trust boundary is Lean: `Cert.check code cert = true`, decided by the kernel
in the generated or hand-written `Check.lean`, is what a lift theorem consumes.

`--code-import MODULE --code-ref QUALIFIED_NAME` (paired registry options
`code_import`/`code_ref`) references an existing canonical ByteArray definition
instead of emitting another byte literal. The hex input is still checked and
analyzed normally; the kernel certificate checks the referenced definition.
Both names use unquoted ASCII Lean identifier components; the reference must
be qualified. Omitting the pair preserves the historical literal output.
With `--code-out FILE --code-header TEXT --omit-code-def` (paired registry
options `code_out`/`code_header`/`omit_code_def`, only together with the
reference pair) the literal bytes move to the emitted code-data module under
the row's namespace, and the certificate only imports it. The registry
byte-compares the data module the same way.

`--tries-out FILE` (registry `tries.path`/`tries.header`) emits checked literal
tries under the certificate namespace's `TrieData` subnamespace, independently
of a handwritten Check/Jumps pair. Omitted by default; existing outputs do not change.

Provenance.  This file is the union of the historical producer forks kept as
Plans evidence (`solc-bytecode-v1/w3/lift.py`, `beacon-deposit-bytecode-v1/w0/lift.py`,
`vyper-3crv-bytecode-v1/v1/lift.py`) and the deployed Lido adaptation
(`deployed-lido-vyper-v1/certificate/generate.py`: PUSH0, TLOAD/TSTORE, SLT,
EXTCODESIZE, compatible-join repair, join-aware call continuations).  The two
exploration differences of the solc-w3 fork are options (`--no-join-entries`,
`--wrapper-order fall-first`), not code paths per contract.  `--fold` (registry
option `"fold": true`) folds ADD, MUL, SUB, LT, GT, EQ, AND and ISZERO over constant
operands exactly as `foldConst` in `Blanc/Lift/Check.lean`; off by default, so
every certificate registered without it regenerates byte-identically.  `PC` is
lifted as `SFunc.pcAt pc`, pushing the node's own pc.  `--decide-jumpi` (registry option `"decide_jumpi":
true`) emits a JUMPI with a constant condition with its dead side `.undefined`,
which `checkNode` does not check (`AVal.jumps?`); off by default.
`--zero-tests` (registry option `"zero_tests": true`, regular mode) also turns on the
eight folds and `--decide-jumpi`, keeps the constant zero at entries and joins, and follows
`DUP1; ISZERO; PUSH t; JUMPI` with the copied word known to be zero on the taken side and
nonzero on the fallthrough, as `nextFrames` in `Blanc/Lift/Check.lean` lets the checker do.  solc's legacy `try`/`catch` needs it; off by default.
`--split-control` (registry option `"split_control": true`, regular mode) keeps control states with
different jump destinations apart: a join whose incoming frames hold different destinations at one
position is not merged, and a revisit of a pc under other destinations is not a loop.  Code that
jumps through a solc internal function pointer needs it, with `fold` (the pointer is masked with
0xffffffff before the JUMP); off by default.
`--fold-div-or` (registry option `"fold_div_or": true`, requiring `"fold": true`)
also folds unsigned DIV (including a zero divisor) and bitwise OR.  This separate
opt-in preserves the historical eight-operation fold path for existing rows.
`--frame-loops` (registry option `"frame_loops": true`, with the memory-tracking mode below)
unrolls Vyper 0.2.x frame save/restore loops, whose stack height changes every iteration: a
back edge is a revisit of the same pc at the same stack height, a constant JUMPI condition is
decided in the pre-pass too, and callee exploration follows a decided loop to its exit; off by
default.  `--mem-calls` (registry option `"mem_calls": true`, memory-tracking mode) mirrors
`absMem`'s GAS and constant-output-window STATICCALL arms; without it the producer forgets the
map there, which the checker accepts as a coarser map; off by default.
`--memret callnext --const-mem --entry-cap K --widen agree` (registry option
`"memret": "callnext", "const_mem": true, "entry_cap": K`) is the memory-tracking
mode ported from Plans evidence/deployed-lido-vyper-v1/memret-probe/lift_memret.py:
PC, the eight folds and decided JUMPIs, a constant memory map whose transfer is
exactly `absMem`/`memTop` (`Blanc/Lift/CheckMem.lean`), entries keyed by constant
state with at most K per control context (then widened to the constants all agree
on), a `mems` list beside `cert`, and a generated Check proving `Cert.checkM` and
`Cert.jumpsOkM` (what `lift_soundM`/`lift_exactM` consume).

Supported opcodes.  `LEAN_REG` maps each non-jump opcode the producer may emit to its
Lean `NextOp`; on each run the table, with its `OPCODE_EFFECTS` stack shapes, must be exactly
the Lean table `producerShapes` (`Blanc/Lift/Transfer.lean`), whose rows `producerShapes_ok`
checks against the shapes Jaune's instruction table gives (`nextShape`).  An opcode without a
Lean row is reported and the run fails; there is no way to assume one.

Rebased kernel (goal branch).  The certificate is written in the landed Jaune's names
(`NextOp.plain`/`.message`, `HaltOp`, `Nat.toU256`).  In regular mode the self-check mirrors
Lean's `checkNode` exactly (`jaune_decode` is Jaune's `ByteArray.getOp`, `lean_abs_next` is
`absNext` with `foldConst`'s ten folds), and `--check-out` emits the fast-checker Check
(`fast_check_files`: a literal byte trie, one kernel decision per entry on `checkNodeD`,
optionally batched with `--check-batch-nodes`).  The pre-rebase Check forms (ranges, parts,
split entries, instruction-start tries, jump checks) and the memory-tracking checker are not
rebased and are refused.

Modes.
  lift:      --hex FILE --sha256 DIGEST --namespace NS --cert-out FILE [--check-out FILE] ...
             [--lock-spec JSON --lock-spec-module MOD --lock-ann-out FILE --lock-check-out FILE]
  registry:  --registry scripts/lift/certificates.json (--verify | --write) [--only ID]
The lock options also emit reentrancy-lock annotations for the certificate
(`scripts/lift/lockann.py`, checked by `Blanc/Lift/LockCheck.lean`'s `lockCert`)
and their per-entry kernel decisions.
The registry mode regenerates every registered certificate from its committed
input and byte-compares (`--verify`, used by `scripts/check-lift-certificates.sh`)
or rewrites (`--write`) the committed Lean files.
"""

from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from typing import Dict, List, Optional, Set, Tuple, Any

sys.setrecursionlimit(50000)
MAX_NODES = 80000
MAX_ENTRIES = 8000

SCRIPT = Path(__file__).resolve()
DEFAULT_ROOT = SCRIPT.parents[2]
DEFAULT_HEADER = "GENERATED by scripts/lift/lift.py -- do not edit."
# The largest committed single-literal runtime is 6358 bytes; a 6633-byte literal (the beacon
# deposit creation input) and an 18320-byte literal
# exceed the elaborator's recursion depth.
CODE_LITERAL_MAX = 6358
CODE_CHUNK = 4096
# Certificate/map list literals longer than this are emitted as `++`-joined chunks.
CERT_LIST_MAX = 256
CERT_LIST_CHUNK = 128

# EVM opcode table: (name, pops, pushes)
OPCODE_EFFECTS: Dict[int, Tuple[str, int, int]] = {
    0x00: ("STOP", 0, 0),
    0x01: ("ADD", 2, 1),
    0x02: ("MUL", 2, 1),
    0x03: ("SUB", 2, 1),
    0x04: ("DIV", 2, 1),
    0x05: ("SDIV", 2, 1),
    0x06: ("MOD", 2, 1),
    0x07: ("SMOD", 2, 1),
    0x08: ("ADDMOD", 3, 1),
    0x09: ("MULMOD", 3, 1),
    0x0a: ("EXP", 2, 1),
    0x0b: ("SIGNEXTEND", 2, 1),
    0x10: ("LT", 2, 1),
    0x11: ("GT", 2, 1),
    0x12: ("SLT", 2, 1),
    0x13: ("SGT", 2, 1),
    0x14: ("EQ", 2, 1),
    0x15: ("ISZERO", 1, 1),
    0x16: ("AND", 2, 1),
    0x17: ("OR", 2, 1),
    0x18: ("XOR", 2, 1),
    0x19: ("NOT", 1, 1),
    0x1a: ("BYTE", 2, 1),
    0x1b: ("SHL", 2, 1),
    0x1c: ("SHR", 2, 1),
    0x1d: ("SAR", 2, 1),
    0x1e: ("CLZ", 1, 1),
    0x20: ("KECCAK256", 2, 1),
    0x30: ("ADDRESS", 0, 1),
    0x31: ("BALANCE", 1, 1),
    0x32: ("ORIGIN", 0, 1),
    0x33: ("CALLER", 0, 1),
    0x34: ("CALLVALUE", 0, 1),
    0x35: ("CALLDATALOAD", 1, 1),
    0x36: ("CALLDATASIZE", 0, 1),
    0x37: ("CALLDATACOPY", 3, 0),
    0x38: ("CODESIZE", 0, 1),
    0x39: ("CODECOPY", 3, 0),
    0x3a: ("GASPRICE", 0, 1),
    0x3b: ("EXTCODESIZE", 1, 1),
    0x3c: ("EXTCODECOPY", 4, 0),
    0x3d: ("RETURNDATASIZE", 0, 1),
    0x3e: ("RETURNDATACOPY", 3, 0),
    0x3f: ("EXTCODEHASH", 1, 1),
    0x40: ("BLOCKHASH", 1, 1),
    0x41: ("COINBASE", 0, 1),
    0x42: ("TIMESTAMP", 0, 1),
    0x43: ("NUMBER", 0, 1),
    0x44: ("PREVRANDAO", 0, 1),
    0x45: ("GASLIMIT", 0, 1),
    0x46: ("CHAINID", 0, 1),
    0x47: ("SELFBALANCE", 0, 1),
    0x48: ("BASEFEE", 0, 1),
    0x49: ("BLOBHASH", 1, 1),
    0x4a: ("BLOBBASEFEE", 0, 1),
    0x50: ("POP", 1, 0),
    0x51: ("MLOAD", 1, 1),
    0x52: ("MSTORE", 2, 0),
    0x53: ("MSTORE8", 2, 0),
    0x54: ("SLOAD", 1, 1),
    0x55: ("SSTORE", 2, 0),
    0x56: ("JUMP", 1, 0),
    0x57: ("JUMPI", 2, 0),
    0x58: ("PC", 0, 1),
    0x59: ("MSIZE", 0, 1),
    0x5a: ("GAS", 0, 1),
    0x5b: ("JUMPDEST", 0, 0),
    0x5c: ("TLOAD", 1, 1),
    0x5d: ("TSTORE", 2, 0),
    0x5e: ("MCOPY", 3, 0),
    0x5f: ("PUSH0", 0, 1),
    0xf0: ("CREATE", 3, 1),
    0xf1: ("CALL", 7, 1),
    0xf2: ("CALLCODE", 7, 1),
    0xf3: ("RETURN", 2, 0),
    0xf4: ("DELEGATECALL", 6, 1),
    0xf5: ("CREATE2", 4, 1),
    0xfa: ("STATICCALL", 6, 1),
    0xfd: ("REVERT", 2, 0),
    0xfe: ("INVALID", 0, 0),
    0xff: ("SELFDESTRUCT", 1, 0),
}
for _i in range(1, 33):
    OPCODE_EFFECTS[0x5f + _i] = (f"PUSH{_i}", 0, 1)
for _i in range(1, 17):
    OPCODE_EFFECTS[0x7f + _i] = (f"DUP{_i}", _i, _i + 1)
for _i in range(1, 17):
    OPCODE_EFFECTS[0x8f + _i] = (f"SWAP{_i}", _i + 1, _i + 1)
for _i in range(0, 5):
    OPCODE_EFFECTS[0xa0 + _i] = (f"LOG{_i}", _i + 2, 0)

# Regular (non-control, non-push/dup/swap) opcodes the producer may emit, with
# their Lean `Ninst`.  Each row must have a lifted transfer of the same stack
# shape (checked by `check_lean_transfers`).
LEAN_REG: Dict[int, str] = {
    0x01: ".plain .add", 0x02: ".plain .mul", 0x03: ".plain .sub", 0x04: ".plain .div",
    0x05: ".plain .sdiv", 0x06: ".plain .mod", 0x07: ".plain .smod", 0x08: ".plain .addmod", 0x09: ".plain .mulmod",
    0x0a: ".plain .exp", 0x0b: ".plain .signextend",
    0x10: ".plain .lt", 0x11: ".plain .gt", 0x12: ".plain .slt", 0x13: ".plain .sgt",
    0x14: ".plain .eq", 0x15: ".plain .iszero", 0x16: ".plain .and", 0x17: ".plain .or",
    0x18: ".plain .xor", 0x19: ".plain .not", 0x1a: ".plain .byte", 0x1b: ".plain .shl",
    0x1c: ".plain .shr", 0x1d: ".plain .sar", 0x1e: ".plain .clz", 0x20: ".plain .keccak256", 0x30: ".plain .address",
    0x31: ".plain .balance", 0x32: ".plain .origin", 0x33: ".plain .caller",
    0x34: ".plain .callvalue", 0x35: ".plain .calldataload", 0x36: ".plain .calldatasize",
    0x37: ".plain .calldatacopy", 0x38: ".plain .codesize", 0x39: ".plain .codecopy", 0x3a: ".plain .gasprice", 0x3b: ".plain .extcodesize", 0x3c: ".plain .extcodecopy", 0x3f: ".plain .extcodehash",
    0x3d: ".plain .returndatasize", 0x3e: ".plain .returndatacopy",
    0x40: ".plain .blockhash", 0x41: ".plain .coinbase", 0x42: ".plain .timestamp",
    0x43: ".plain .number", 0x44: ".plain .prevrandao", 0x45: ".plain .gaslimit",
    0x46: ".plain .chainid", 0x47: ".plain .selfbalance", 0x48: ".plain .basefee",
    0x49: ".plain .blobhash", 0x4a: ".plain .blobbasefee", 0x50: ".plain .pop",
    0x51: ".plain .mload", 0x52: ".plain .mstore", 0x53: ".plain .mstore8",
    0x54: ".plain .sload", 0x55: ".plain .sstore", 0x59: ".plain .msize", 0x5a: ".plain .gas",
    0x5c: ".plain .tload", 0x5d: ".plain .tstore", 0x5e: ".plain .mcopy",
    0xa0: ".plain (.log 0)", 0xa1: ".plain (.log 1)", 0xa2: ".plain (.log 2)",
    0xa3: ".plain (.log 3)", 0xa4: ".plain (.log 4)",
    0xf0: ".message .create", 0xf1: ".message .call", 0xf2: ".message .callcode", 0xfa: ".message .staticcall", 0xf5: ".message .create2",
    0xf4: ".message .delegatecall",
}

# Opcodes the certificate grammar expresses directly: halts (`.last`), jumps
# (`.jump`/`.branch*`/`.callNext`/`.ret`), `.dest`, `.undefined`, pushes and the
# stack permutations (`regularTransfer`'s `.dup`/`.swap` arms).
STRUCTURAL_OPS: Set[int] = {
    0x00, 0xf3, 0xfd, 0xff, 0x56, 0x57, 0x5b, 0xfe,
    *range(0x5f, 0x80), *range(0x80, 0x90), *range(0x90, 0xa0),
}
BASE_SUPPORTED_OPS: Set[int] = STRUCTURAL_OPS | set(LEAN_REG)


def check_lean_transfers(root: Path) -> None:
    """Fail unless `LEAN_REG` with its `OPCODE_EFFECTS` shapes is exactly the Lean table
    `producerShapes` (`Blanc/Lift/Transfer.lean`), whose rows `producerShapes_ok` checks against
    the shapes Jaune's instruction table gives (`nextShape`)."""
    transfer_path = root / "Blanc/Lift/Transfer.lean"
    transfer = transfer_path.read_text()
    header = "def producerShapes : List (NextOp × Nat × Bool) := ["
    if transfer.count(header) != 1 or "theorem producerShapes_ok" not in transfer:
        raise SystemExit(f"lift: cannot locate `producerShapes` and `producerShapes_ok` in {transfer_path}")
    body = transfer[transfer.index(header) + len(header):].split("\n]\n", 1)[0]
    lean_rows: Dict[str, Tuple[int, int]] = {}
    for line in body.splitlines():
        if not line.strip():
            continue
        m = re.match(r"^\s*\((.+), (\d+), (true|false)\),?\s*(--.*)?$", line)
        if m is None:
            raise SystemExit(f"lift: unreadable producerShapes row in {transfer_path}: {line!r}")
        if m.group(1) in lean_rows:
            raise SystemExit(f"lift: duplicate producerShapes row `{m.group(1)}`")
        lean_rows[m.group(1)] = (int(m.group(2)), 1 if m.group(3) == "true" else 0)
    errors = []
    for op, lean in sorted(LEAN_REG.items()):
        name, pops, pushes = OPCODE_EFFECTS[op]
        shape = lean_rows.pop(lean, None)
        if shape is None:
            errors.append(f"{name} (0x{op:02x}) `{lean}`: no producerShapes row")
        elif shape != (pops, pushes):
            errors.append(f"{name} (0x{op:02x}) `{lean}`: Lean shape {shape} != producer ({pops}, {pushes})")
    for lean in lean_rows:
        errors.append(f"`{lean}`: producerShapes row with no producer opcode")
    if errors:
        raise SystemExit("lift: producer opcode table disagrees with the Lean transfer set:\n  " + "\n  ".join(errors))


def code_reference_error(code_import: Any, code_ref: Any) -> Optional[str]:
    """Validate the paired external-code names before emitting Lean source."""
    if (code_import is None) != (code_ref is None):
        return "--code-import and --code-ref must be supplied together"
    if code_import is None:
        return None
    component = r"[A-Za-z_][A-Za-z0-9_']*"
    for name, value, qualified in (("--code-import", code_import, False),
                                   ("--code-ref", code_ref, True)):
        if (not isinstance(value, str)
                or re.fullmatch(component + r"(?:\." + component + r")*", value) is None
                or "_" in value.split(".") or (qualified and "." not in value)):
            return f"{name} must be {'a qualified' if qualified else 'an'} unquoted ASCII Lean name"
    return None


def uint256_argument(text: str) -> int:
    """One literal EVM word, decimal or hexadecimal, for selective retention."""
    try:
        value = int(text, 16 if text.lower().startswith("0x") else 10)
    except ValueError:
        raise argparse.ArgumentTypeError("retained constant must be a decimal or hexadecimal uint256")
    if not 0 <= value < 2 ** 256:
        raise argparse.ArgumentTypeError("retained constant must be a decimal or hexadecimal uint256")
    return value


def retain_constants_error(values: Any) -> Optional[str]:
    """Reject malformed registry policy before any output can be replaced."""
    if (not isinstance(values, list)
            or any(type(v) is not int or not 0 <= v < 2 ** 256 for v in values)):
        return "retain_constants registry option must be a list of uint256 integers"
    return None


# Report-only generation safeguards (register S2, blanc-jaune-consolidation-v1): a row whose
# generated Check is split into many shards that each hold at most one kernel decision, and a
# `const_mem` row whose `entry_cap` (the multiplicity of full-constant entries per pc, the
# root of certificate and walk multiplicity) carries no `entry_cap_reason`.  Each prints one
# NOTE line and never changes the verdict.
THIN_SHARD_DECISIONS = 1


def generation_notes(ident: str, opts: Dict[str, Any], pairs: List[Tuple[Path, Path]]) -> List[str]:
    notes: List[str] = []
    parts = [produced for produced, _ in pairs
             if re.fullmatch(r"CheckPart\d+\.lean", produced.name)]
    if len(parts) >= 2:
        decisions = [len(re.findall(r"^(?:private )?theorem (?:range|entry|jumps_batch)_\d+ ",
                                    q.read_text(), re.M)) for q in parts]
        thin = sum(1 for d in decisions if d <= THIN_SHARD_DECISIONS)
        if thin * 2 >= len(parts):
            notes.append(f"NOTE shards {ident}: {thin} of {len(parts)} generated Check shards hold at most "
                         f"{THIN_SHARD_DECISIONS} kernel decision(s) (decisions per shard {decisions}); "
                         "fewer parts would hold the same checks in fewer modules")
    if opts.get("const_mem") is True and not isinstance(opts.get("entry_cap_reason"), str):
        notes.append(f"NOTE entry_cap {ident}: entry_cap {opts.get('entry_cap', 2)} has no stated "
                     "entry_cap_reason in its registry options")
    return notes


def run_registry(args: argparse.Namespace) -> int:
    """Regenerate every registered certificate and compare with (or write) the committed files."""
    root = args.blanc_root
    registry_path = args.registry
    registry = json.loads(registry_path.read_text())
    rows = registry["certificates"]
    if args.only:
        rows = [r for r in rows if r["id"] in args.only]
        if len(rows) != len(set(args.only)):
            print(f"lift: unknown --only id among {args.only}", file=sys.stderr)
            return 2
    failures = 0
    notes: List[str] = []
    with tempfile.TemporaryDirectory(prefix="lift-registry-") as tmp:
        for row in rows:
            ident = row["id"]
            opts = row.get("options", {})
            not_bool = [o for o in ("fold_div_or", "zero_tests", "split_control") if not isinstance(opts.get(o, False), bool)]
            if not_bool:
                print(f"FAIL {ident}: {not_bool[0]} registry option must be a boolean")
                failures += 1
                continue
            if opts.get("fold_div_or") is True and not (opts.get("fold") is True or opts.get("zero_tests") is True):
                print(f"FAIL {ident}: fold_div_or needs options.fold=true or options.zero_tests=true")
                failures += 1
                continue
            retained = opts.get("retain_constants", [])
            error = retain_constants_error(retained)
            if error is None and retained and opts.get("memret", "off") != "off":
                error = "retain_constants is supported only in regular mode (memret off)"
            if error is not None:
                print(f"FAIL {ident}: {error}")
                failures += 1
                continue
            supplied = [option for option in ("code_import", "code_ref") if option in opts]
            error = ("code_import/code_ref registry options must be strings"
                     if any(not isinstance(opts[option], str) for option in supplied)
                     else code_reference_error(opts.get("code_import"), opts.get("code_ref")))
            if error is None:
                trio = ("code_out" in opts, "code_header" in opts, opts.get("omit_code_def") is True)
                if any(trio) and not (all(trio) and "code_import" in opts and "code_ref" in opts):
                    error = "code_out/code_header/omit_code_def must be supplied together with code_import/code_ref"
                elif any(not isinstance(opts[option], str)
                         for option in ("code_out", "code_header") if option in opts):
                    error = "code_out/code_header registry options must be strings"
            if error is not None:
                print(f"FAIL {ident}: {error}")
                failures += 1
                continue
            hex_file = root / row["input"]["hex"]
            file_sha = hashlib.sha256(hex_file.read_bytes()).hexdigest()
            if file_sha != row["input"]["file_sha256"]:
                print(f"FAIL {ident}: input {row['input']['hex']} file sha256 {file_sha} != registered {row['input']['file_sha256']}")
                failures += 1
                continue
            out = Path(tmp) / ident
            out.mkdir()
            argv = [sys.executable, "-B", str(SCRIPT), "--blanc-root", str(root),
                    "--hex", str(hex_file), "--sha256", row["input"]["runtime_sha256"],
                    "--namespace", row["namespace"], "--cert-out", str(out / "Cert.lean")]
            for option in ("code_import", "code_ref"):
                if opts.get(option) is not None:
                    argv += ["--" + option.replace("_", "-"), opts[option]]
            if opts.get("code_out") is not None:
                argv += ["--code-out", str(out / "Code.lean"), "--code-header", opts["code_header"]]
            if opts.get("omit_code_def") is True:
                argv.append("--omit-code-def")
            if opts.get("join_entries") is False:
                argv.append("--no-join-entries")
            if "wrapper_order" in opts:
                argv += ["--wrapper-order", opts["wrapper_order"]]
            if opts.get("fold") is True:
                argv.append("--fold")
            if opts.get("fold_div_or") is True:
                argv.append("--fold-div-or")
            for value in retained:
                argv += ["--retain-constant", str(value)]
            if "max_run" in opts:
                argv += ["--max-run", str(opts["max_run"])]
            if opts.get("pc") is True:
                argv.append("--pc")
            if opts.get("decide_jumpi") is True:
                argv.append("--decide-jumpi")
            if opts.get("zero_tests") is True:
                argv.append("--zero-tests")
            if opts.get("split_control") is True:
                argv.append("--split-control")
            if opts.get("qualified_refs") is True:
                argv.append("--qualified-refs")
            if "memret" in opts:
                # memory-tracking certificate (`Cert.checkM`): the vyper-memret-probe-v1 mode,
                # ported with the Lean checker's exact memory transfer
                argv += ["--memret", opts["memret"]]
                if opts.get("const_mem") is True:
                    argv += ["--const-mem", "--entry-cap", str(opts.get("entry_cap", 2)),
                             "--widen", opts.get("widen", "agree")]
                if opts.get("frame_loops") is True:
                    argv.append("--frame-loops")
                if opts.get("mem_calls") is True:
                    argv.append("--mem-calls")
            if "header" in row:
                argv += ["--header", row["header"]]
            check = row.get("check")
            if check:
                argv += ["--check-out", str(out / "Check.lean"), "--check-header", check["header"]]
                if "batch_nodes" in check:
                    batch_nodes = check["batch_nodes"]
                    if type(batch_nodes) is not int or batch_nodes < 0:
                        print(f"FAIL {ident}: check.batch_nodes must be a non-negative integer")
                        failures += 1
                        continue
                    argv += ["--check-batch-nodes", str(batch_nodes)]
                if "split_nodes" in check or "batch_nodes" not in check:
                    argv += ["--check-split-nodes", str(check.get("split_nodes", 0))]
                if "parts" in check:
                    argv += ["--check-parts", str(check["parts"])]
                if check.get("literal_tries") is True:
                    argv.append("--check-literal-tries")
                if check.get("trie_build") is True:
                    argv.append("--check-trie-build")
                if "ranges" in check:
                    argv += ["--check-ranges", str(check["ranges"])]
                if "entries" in check:
                    argv += ["--check-entries", ",".join(str(i) for i in check["entries"])]
                if check.get("fuse_jumps") is True:
                    argv.append("--check-fuse-jumps")
            tries = row.get("tries")
            if tries:
                if check and check.get("parts", 0) >= 2:
                    print(f"FAIL {ident}: standalone tries and split Check both own CheckTries.lean")
                    failures += 1
                    continue
                argv += ["--tries-out", str(out / "CheckTries.lean"),
                         "--tries-header", tries["header"]]
            jumps = row.get("jumps")
            if jumps:
                argv += ["--jumps-out", str(out / "Jumps.lean"), "--jumps-header", jumps["header"]]
            lock = row.get("lock")
            if lock:
                argv += ["--lock-spec", json.dumps(lock["spec"]), "--lock-spec-module", lock["spec_module"],
                         "--lock-ann-out", str(out / "LockAnn.lean"),
                         "--lock-check-out", str(out / "LockCheck.lean"), "--lock-header", lock["header"]]
            proc = subprocess.run(argv, capture_output=True, text=True, timeout=args.timeout)
            if proc.returncode != 0:
                print(f"FAIL {ident}: producer exit {proc.returncode}\n{proc.stdout}{proc.stderr}")
                failures += 1
                continue
            summary = next((l for l in proc.stdout.splitlines() if l.startswith("Counts:")), "")
            pairs = [(out / "Cert.lean", root / row["cert"])]
            if opts.get("code_out") is not None:
                pairs.append((out / "Code.lean", root / opts["code_out"]))
            if tries:
                pairs.append((out / "CheckTries.lean", root / tries["path"]))
            if check:
                pairs.append((out / "Check.lean", root / check["path"]))
                check_dir = (root / check["path"]).parent
                if "parts" in check:
                    # split memory-mode Check: CheckTries and CheckPart<i> beside Check.lean
                    produced_parts = sorted(out.glob("CheckTries.lean")) + sorted(
                        out.glob("CheckPart*.lean"), key=lambda q: int(q.stem[len("CheckPart"):]))
                    pairs += [(q, check_dir / q.name) for q in produced_parts]
                    names = {q.name for q in produced_parts}
                    for extra in sorted(check_dir.glob("CheckPart*.lean")):
                        if extra.name not in names:
                            print(f"FAIL {ident}: {extra.relative_to(root)} is not produced by the registered generator")
                            failures += 1
                elif (out / "CheckTrie.lean").exists():
                    # fast-checker Check: CheckTrie and CheckBatch<i> beside Check.lean
                    produced_batches = sorted(
                        out.glob("CheckBatch*.lean"), key=lambda q: int(q.stem[len("CheckBatch"):]))
                    fast_files = [out / "CheckTrie.lean"] + produced_batches
                    pairs += [(q, check_dir / q.name) for q in fast_files]
                    names = {q.name for q in produced_batches}
                    if check_dir.exists():
                        for extra in sorted(check_dir.glob("CheckBatch*.lean")):
                            if extra.name not in names:
                                print(f"FAIL {ident}: {extra.relative_to(root)} is not produced by the registered generator")
                                failures += 1
            if jumps:
                pairs.append((out / "Jumps.lean", root / jumps["path"]))
            if lock:
                pairs.append((out / "LockAnn.lean", root / lock["ann"]))
                pairs.append((out / "LockCheck.lean", root / lock["check"]))
            # annotation producers: the free-pointer annotations (`fp`,
            # `scripts/lift/fp_annot.py`, checked by `Blanc/Lift/FreePtr.lean`'s
            # `fpCert`) and the write-site annotations (`ws`,
            # `scripts/lift/ws_annot.py`, checked by `Blanc/Lift/WriteSite.lean`'s
            # `wsCert`), and the store-key annotations (`sk`, `scripts/lift/storekeys/`,
            # checked by `Blanc/Lift/StoreKeys.lean`'s `entriesK`/`checkK`), each with its
            # kernel-decide modules when `check_dir` is set
            ann_failed = False
            for key, what in (("fp", "free-pointer"), ("ws", "write-site"), ("sk", "store-key")):
                spec = row.get(key)
                if not spec:
                    continue
                ann_out = out / key
                ann_argv = [sys.executable, "-B", str(root / spec["producer"]),
                            "--registry", str(registry_path), "--row", ident,
                            "--namespace", spec["namespace"],
                            "--ann-out", str(ann_out / "Ann.lean")]
                if "check_dir" in spec:
                    ann_argv += ["--check-dir", str(ann_out), "--check-parts", str(spec["parts"])]
                ann_proc = subprocess.run(ann_argv, capture_output=True, text=True, timeout=args.timeout)
                if ann_proc.returncode != 0:
                    print(f"FAIL {ident}: {what} producer exit {ann_proc.returncode}\n"
                          f"{ann_proc.stdout}{ann_proc.stderr}")
                    failures += 1
                    ann_failed = True
                    break
                pairs.append((ann_out / "Ann.lean", root / spec["ann"]))
                if "check_dir" in spec:
                    check_dir = root / spec["check_dir"]
                    produced_ann = sorted(ann_out.glob("Check*.lean"))
                    pairs += [(q, check_dir / q.name) for q in produced_ann]
                    names = {q.name for q in produced_ann}
                    for extra in sorted(check_dir.glob("Check*.lean")):
                        if extra.name not in names:
                            print(f"FAIL {ident}: {extra.relative_to(root)} is not produced by the registered generator")
                            failures += 1
            if ann_failed:
                continue
            notes.extend(generation_notes(ident, opts, pairs))
            for produced, committed in pairs:
                rel = committed.relative_to(root)
                if args.write:
                    committed.parent.mkdir(parents=True, exist_ok=True)
                    committed.write_bytes(produced.read_bytes())
                    print(f"WROTE {ident}: {rel}")
                elif not committed.exists():
                    print(f"FAIL {ident}: {rel} is missing")
                    failures += 1
                elif produced.read_bytes() != committed.read_bytes():
                    a, b = produced.read_bytes(), committed.read_bytes()
                    first = next((i for i in range(min(len(a), len(b))) if a[i] != b[i]), min(len(a), len(b)))
                    line = a[:first].count(b"\n") + 1
                    print(f"FAIL {ident}: {rel} differs from its regeneration (first difference at byte {first}, line {line}; sizes {len(b)} committed vs {len(a)} regenerated)")
                    failures += 1
                else:
                    print(f"ok   {ident}: {rel} byte-identical ({committed.stat().st_size} bytes) {summary}")
    total = len(rows)
    for note in notes:
        print(note)
    if failures:
        print(f"check-lift-certificates: FAIL ({failures} failure(s) over {total} registered certificate(s))")
        return 1
    verb = "written" if args.write else "regenerated byte-identically"
    print(f"check-lift-certificates: PASS ({total} registered certificate(s) {verb})")
    return 0


parser = argparse.ArgumentParser(description="Canonical lift-certificate producer (untrusted)")
parser.add_argument("--blanc-root", type=Path, default=DEFAULT_ROOT, help="Blanc checkout whose Lean transfer set is read")
parser.add_argument("--registry", type=Path, default=None, help="certificate registry (registry mode)")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--verify", action="store_true", help="registry mode: byte-compare regenerations with committed files")
mode.add_argument("--write", action="store_true", help="registry mode: rewrite committed files from their regeneration")
parser.add_argument("--only", action="append", default=None, help="registry mode: restrict to this id (repeatable)")
parser.add_argument("--timeout", type=int, default=600, help="registry mode: per-certificate producer timeout (s)")
parser.add_argument("--hex", type=Path, default=None, help="runtime bytecode as hex text")
parser.add_argument("--sha256", type=str, default=None, help="expected SHA-256 of the runtime bytes")
parser.add_argument("--namespace", type=str, default=None, help="Lean namespace of the certificate")
parser.add_argument("--code-import", type=str, default=None,
                    help="import the module owning an existing ByteArray (paired with --code-ref)")
parser.add_argument("--code-ref", type=str, default=None,
                    help="qualified canonical ByteArray reference instead of a byte literal (paired with --code-import)")
parser.add_argument("--code-out", type=Path, default=None,
                    help="also emit the canonical code-data module here (registry option code_out)")
parser.add_argument("--code-header", type=str, default=None,
                    help="header comment for the code-data module (registry option code_header)")
parser.add_argument("--omit-code-def", action="store_true",
                    help="emit no code definition in Cert.lean: the bytes live in --code-import (registry option omit_code_def)")
parser.add_argument("--cert-out", type=Path, default=None, help="Cert.lean to write")
parser.add_argument("--check-out", type=Path, default=None, help="per-entry Check.lean to write (optional)")
parser.add_argument("--header", type=str, default=DEFAULT_HEADER, help="Cert.lean generator comment")
parser.add_argument("--check-header", type=str, default=DEFAULT_HEADER, help="Check.lean generator comment")
parser.add_argument("--tries-out", type=Path, default=None,
                    help="standalone literal code tries in the namespace's TrieData subnamespace (registry tries.path); leaves handwritten Check/Jumps unchanged")
parser.add_argument("--tries-header", type=str, default=DEFAULT_HEADER, help="standalone tries generator comment")
parser.add_argument("--jumps-out", type=Path, default=None,
                    help="optional regular Cert.jumpsOk per-entry proof module (requires --check-out)")
parser.add_argument("--jumps-header", type=str, default=DEFAULT_HEADER, help="Jumps.lean generator comment")
parser.add_argument("--check-batch-nodes", type=int, default=0,
                    help="fast-checker Check: group the per-entry decisions in order into CheckBatch<i>.lean modules of at most this many summed checked nodes, join references expanded (0: all in Check.lean)")
parser.add_argument("--check-split-nodes", type=int, default=0,
                    help="Check.lean: decide an entry above this many nodes block by block (0: never)")
parser.add_argument("--check-parts", type=int, default=0,
                    help="split the generated Check into CheckTries, CheckPart0..N-1 and the assembling Check (N >= 2; registry check.parts)")
parser.add_argument("--check-ranges", type=int, default=0,
                    help="decide the entries in contiguous ranges of at most this many summed tree nodes (an entry above it alone), one Cert.rangeOk kernel decision per range with the node and jump checks fused, assembled by one Cert.rangeOk_drop_take chain (Blanc.Lift.CheckRange) instead of per-entry theorems and a per-entry chain (registry check.ranges; 0: off); opt-in per certificate so other certificates regenerate byte-identically")
parser.add_argument("--check-entries", type=str, default="",
                    help="with --check-ranges and --memret: also export entry_i (the per-entry checkNodeM fact, from its range by Cert.checkNodeM_of_rangeOk) for these comma-separated entries, for consumers that name one entry (registry check.entries)")
parser.add_argument("--check-fuse-jumps", action="store_true",
                    help="with --check-ranges and no generated Jumps module: run the jump checks inside the range decisions anyway, so a hand-written Jumps module derives jumps_ok from cert_rangeOk (Cert.jumpsOk_of_rangeOk) (registry check.fuse_jumps)")
parser.add_argument("--check-literal-tries", action="store_true",
                    help="emit the code tries as data checked once against LTrie.ofList (registry check.literal_tries)")
parser.add_argument("--check-trie-build", action="store_true",
                    help="with --check-literal-tries: check each literal trie by one linear LTrie.build pass (Blanc.Lift.CodeTriesBuild), which also yields the length bound, instead of LTrie.ofList parts and two length decisions (registry check.trie_build); opt-in per certificate so other certificates regenerate byte-identically")
parser.add_argument("--no-join-entries", action="store_true",
                    help="do not promote multi-predecessor JUMPDESTs to join entries (solc-w3 exploration)")
parser.add_argument("--wrapper-order", choices=("taken-first", "fall-first"), default="taken-first",
                    help="build order of a dispatcher selector branch (fall-first: solc-w3 exploration)")
parser.add_argument("--decide-jumpi", action="store_true",
                    help="a constant JUMPI condition decides the branch; the dead side is .undefined")
parser.add_argument("--zero-tests", action="store_true",
                    help="the taken side of DUP1; ISZERO; PUSH t; JUMPI knows the copied word is zero "
                         "(legacy solc try/catch; implies --fold and --decide-jumpi)")
parser.add_argument("--split-control", action="store_true",
                    help="regular mode: keep control states with different jump destinations apart, at joins and "
                         "in the loop test (solc internal function pointers; registry option split_control)")
parser.add_argument("--pc", action="store_true", default=True,
                    help="accepted for older commands: PC is always lifted, as SFunc.pcAt")
parser.add_argument("--fold", action="store_true",
                    help="fold ADD/MUL/SUB/LT/GT/EQ/AND/ISZERO over constant operands (mirror of foldConst)")
parser.add_argument("--fold-div-or", action="store_true",
                    help="also fold unsigned DIV and bitwise OR over constants (requires --fold)")
parser.add_argument("--retain-constant", type=uint256_argument, action="append", default=[],
                    help="regular mode: retain this uint256 at entry generalization and unanimous joins alongside control constants (repeatable; registry options.retain_constants)")
parser.add_argument("--max-run", type=int, default=None,
                    help="name the rest of a straight-line .next run after this many nodes (a long "
                         "run of unoptimized code exceeds the elaborator's recursion depth); off by default")
parser.add_argument("--lock-spec", type=str, default=None,
                    help="reentrancy-lock spec as JSON {slot, locked, bodies, mutBodies, setPcs, releasePcs}")
parser.add_argument("--lock-spec-module", type=str, default=None, help="Lean module defining `lockSpec` (hand-written)")
parser.add_argument("--lock-ann-out", type=Path, default=None, help="LockAnn.lean to write")
parser.add_argument("--lock-check-out", type=Path, default=None, help="per-entry LockCheck.lean to write")
parser.add_argument("--lock-header", type=str, default=DEFAULT_HEADER, help="lock files' generator comment")
parser.add_argument("--report-dir", type=Path, default=None, help="also write cert.json/cfg.json diagnostics here")
parser.add_argument("--memret", choices=("off", "callnext", "inline"), default="off",
                    help="PROBE: off = canonical; callnext = memory map may hold `ret` (memory-carried return tags become callNext/ret); inline = memory map holds only constant jump destinations (callees duplicated per caller)")
parser.add_argument("--no-fold-add", action="store_true", help="PROBE: do not fold ADD of two constants")
parser.add_argument("--probe-json", type=Path, default=None, help="PROBE: write site diagnostics here")
parser.add_argument("--const-mem", action="store_true", help="PROBE: keep every constant word in the memory map, fold arithmetic/comparison ops on constants, decide JUMPIs with a constant condition (live side only), and key loop/goto entries by the full constant state up to --entry-cap entries per pc")
parser.add_argument("--entry-cap", type=int, default=4, help="PROBE (--const-mem): full-constant entries per pc before entries generalize back to control values")
parser.add_argument("--widen", choices=("agree", "control"), default="agree", help="PROBE (--const-mem): at the per-pc cap keep values all entries at that pc agree on (agree) or only control values (control)")
parser.add_argument("--frame-loops", action="store_true", help="(--const-mem) unroll a loop whose revisit changes the stack height (Vyper 0.2.x frame save/restore loops) instead of closing it as a loop entry; a back edge is a revisit of the same pc at the same stack height (registry option `\"frame_loops\": true`)")
parser.add_argument("--mem-calls", action="store_true", help="(--memret) GAS keeps the memory map and STATICCALL with a constant output window forgets only that window, exactly as `absMem` (registry option `\"mem_calls\": true`)")
parser.add_argument("--qualified-refs", action="store_true", help="write the certificate's own code/cert/mems/codeTries fully qualified in the generated Check, CheckPart, CheckTries and Jumps modules (registry option `\"qualified_refs\": true`)")
parser.add_argument("--no-callee-join-exempt", action="store_true", help="PROBE (inline): do not exempt joins whose disagreeing positions hold jump destinations")

args = parser.parse_args()
if args.zero_tests:
    if args.memret != "off":
        parser.error("--zero-tests is supported only in regular mode (--memret off)")
    args.fold = True
    args.decide_jumpi = True
if args.split_control and args.memret != "off":
    parser.error("--split-control is supported only in regular mode (--memret off)")
if args.fold_div_or and not args.fold:
    parser.error("--fold-div-or needs --fold")
error = code_reference_error(args.code_import, args.code_ref)
if error is not None:
    parser.error(error)
if args.omit_code_def and args.code_import is None:
    parser.error("--omit-code-def needs --code-import and --code-ref")
if args.code_out is not None and (args.code_header is None or not args.omit_code_def):
    parser.error("--code-out needs --code-header and --omit-code-def")
if args.registry is not None and args.retain_constant:
    parser.error("registry mode uses options.retain_constants, not --retain-constant")
MEMRET = args.memret != "off"
if args.retain_constant and MEMRET:
    parser.error("--retain-constant is supported only in regular mode (--memret off)")
RETAIN_CONSTANTS = frozenset(args.retain_constant) | ({0} if args.zero_tests else set())  # a known zero survives joins
FOLD_ADD = MEMRET and not args.no_fold_add
CONST_MEM = MEMRET and args.const_mem
if CONST_MEM:
    args.fold = True   # exactly foldConst's eight ops (Blanc/Lift/Check.lean)
ENTRY_CAP = args.entry_cap
SPLIT_CONTROL = args.split_control
JOIN_EXEMPT = SPLIT_CONTROL or (args.memret == "inline" and not args.no_callee_join_exempt)
FRAME_LOOPS = CONST_MEM and args.frame_loops
# --mem-calls: mirror absMem's GAS and constant-window STATICCALL arms (off: the producer forgets
# memory there, a coarser map the checker still accepts).
MEM_CALLS = MEMRET and args.mem_calls
if args.mem_calls and not MEMRET:
    parser.error("--mem-calls needs --memret callnext")
# --frame-loops: at most this many visits of one pc on a path before every revisit is a back
# edge (a frame save/restore loop moves one word per iteration; the Curve 3pool frames hold at most 23 words).
FRAME_UNROLL_MAX = 64
# --frame-loops: callee exploration (return arity only) follows a same-height loop this many
# times, enough for a decided `range(255)` loop to reach its exit.
CALLEE_LOOP_CAP = 260
if args.frame_loops and not CONST_MEM:
    parser.error("--frame-loops needs --memret callnext --const-mem")

check_lean_transfers(args.blanc_root)

if args.registry is not None:
    if not (args.verify or args.write):
        parser.error("registry mode needs --verify or --write")
    sys.exit(run_registry(args))

if args.hex is None or args.sha256 is None or args.namespace is None or args.cert_out is None:
    parser.error("lift mode needs --hex, --sha256, --namespace and --cert-out")

if args.jumps_out is not None and (args.check_out is None or MEMRET or not args.check_ranges):
    parser.error("regular jumps mode needs --check-out, --check-ranges and --memret off")

if MEMRET and args.check_out is not None and not args.check_ranges:
    parser.error("a memory-tracking Check (--memret) needs --check-ranges")
if args.tries_out is not None and args.check_parts >= 2:
    parser.error("standalone tries and split Check both own CheckTries.lean")
if args.check_ranges and args.check_out is None:
    parser.error("--check-ranges needs --check-out")
if args.check_fuse_jumps and not args.check_ranges:
    parser.error("--check-fuse-jumps needs --check-ranges")
if args.check_entries and not (args.check_ranges and MEMRET):
    parser.error("--check-entries needs --check-ranges and --memret")
if args.check_trie_build and not args.check_literal_tries:
    parser.error("--check-trie-build needs --check-literal-tries")

# 1. Load bytecode
code_hex = args.hex.read_text().strip()
if code_hex.startswith("0x"):
    code_hex = code_hex[2:]
code = bytes.fromhex(code_hex)
actual_sha256 = hashlib.sha256(code).hexdigest()
if actual_sha256 != args.sha256.lower():
    print(f"Error: runtime SHA-256 mismatch: {actual_sha256} != {args.sha256}", file=sys.stderr)
    sys.exit(1)

out_dir = args.report_dir
if out_dir is not None:
    out_dir.mkdir(parents=True, exist_ok=True)

# 2. Instruction decoding
inst_map: Dict[int, Tuple[int, int, bytes]] = {}
pc = 0
while pc < len(code):
    cur_pc = pc
    op = code[pc]
    if 0x5f <= op <= 0x7f:
        size = op - 0x5f
        # Jaune's decoder zero-fills an immediate that runs past the end of code.
        data = code[pc + 1 : pc + 1 + size].ljust(size, b"\x00")
        pc += 1 + size
        inst_map[cur_pc] = (op, 1 + size, data)
    else:
        pc += 1
        inst_map[cur_pc] = (op, 1, b"")

jumpdests = {p for p in inst_map if inst_map[p][0] == 0x5b}

trailer_len = 0
trailer_start = len(code)
if len(code) >= 2:
    potential_cbor_len = int.from_bytes(code[-2:], "big")
    if potential_cbor_len < len(code) - 2:
        trailer_len = potential_cbor_len + 2
        trailer_start = len(code) - trailer_len

BASE_SUPPORTED_OPS = BASE_SUPPORTED_OPS | {0x58}  # PC: its own node, `SFunc.pcAt`
# PROBE site diagnostics
probe_pc_sites: Dict[int, Set[int]] = {}      # pc of PC -> constants produced
probe_mload_hits: Dict[int, Set[Any]] = {}     # pc of MLOAD -> abstract values read back
probe_jump_sites: Dict[int, Set[str]] = {}     # pc of JUMP/JUMPI -> how the tree resolved it
probe_kills: Dict[int, int] = {}               # pc of memory writer -> number of times it cleared the whole map
probe_kill_events: List[Tuple[int, str]] = []
probe_entry_nodes: Dict[int, int] = {}          # entry -> nodes built

# Track encountered unsupported opcodes
encountered_unsupported: Dict[int, List[int]] = {} # op -> list of pcs

# Track loops (back-edges) and external calls
back_edges: List[Dict[str, Any]] = []
external_calls: List[Dict[str, Any]] = []

# 3. Abstract state transfer (mirror of absNinst)
W256 = 1 << 256
# foldConst's binary ops; x = top of stack, y = second (Jaune's applyBinary order)
FOLD2 = {
    0x01: lambda x, y: x + y,               # ADD
    0x02: lambda x, y: x * y,               # MUL
    0x03: lambda x, y: x - y,               # SUB
    0x10: lambda x, y: 1 if x < y else 0,   # LT
    0x11: lambda x, y: 1 if x > y else 0,   # GT
    0x14: lambda x, y: 1 if x == y else 0,  # EQ
    0x16: lambda x, y: x & y,               # AND
}
if args.fold_div_or:
    FOLD2.update({
        0x04: lambda x, y: 0 if y == 0 else x // y,  # DIV: top / second
        0x17: lambda x, y: x | y,                   # OR
    })
def step_inst(op: int, data: bytes, stack: List[Tuple[Any, ...]], cur_pc: Optional[int] = None) -> Optional[List[Tuple[Any, ...]]]:
    if op == 0x58:  # PC: the node's own pc (SFunc.pcAt)
        if cur_pc is None:
            return None
        st = list(stack)
        st.insert(0, ('const', cur_pc))
        return st
    # Check if opcode is supported in the checker model
    if op not in BASE_SUPPORTED_OPS:
        if cur_pc is not None:
            encountered_unsupported.setdefault(op, []).append(cur_pc)
        return None

    st = list(stack)
    if 0x5f <= op <= 0x7f:
        val = int.from_bytes(data, 'big')
        st.insert(0, ('const', val))
        return st
    elif 0x80 <= op <= 0x8f: # DUPn
        idx = op - 0x80
        if idx >= len(st): return None
        st.insert(0, st[idx])
        return st
    elif 0x90 <= op <= 0x9f: # SWAPn
        idx = op - 0x8f
        if idx >= len(st): return None
        st[0], st[idx] = st[idx], st[0]
        return st
    elif op == 0x50: # POP
        if not st: return None
        st.pop(0)
        return st
    elif op in (0x01, 0x02, 0x03, 0x04, 0x0a, 0x10, 0x11, 0x14, 0x16, 0x17, 0x1c, 0x20): # 2 -> 1
        if len(st) < 2: return None
        x, y = st.pop(0), st.pop(0)
        if args.fold and op in FOLD2 and x[0] == 'const' and y[0] == 'const':
            st.insert(0, ('const', FOLD2[op](x[1], y[1]) % W256))
        else:
            st.insert(0, ('unk',))
        return st
    elif op in (0x15, 0x19, 0x31, 0x35, 0x51, 0x54): # 1 -> 1
        if len(st) < 1: return None
        x = st.pop(0)
        if args.fold and op == 0x15 and x[0] == 'const':
            st.insert(0, ('const', 1 if x[1] == 0 else 0))
        elif args.fold and op == 0x15 and x[0] == 'nonzero':
            st.insert(0, ('const', 0))
        else:
            st.insert(0, ('unk',))
        return st
    elif op in (0x30, 0x32, 0x33, 0x34, 0x36, 0x42, 0x5a): # 0 -> 1
        st.insert(0, ('unk',))
        return st
    elif op in (0x52, 0x55): # 2 -> 0
        if len(st) < 2: return None
        st.pop(0); st.pop(0)
        return st
    elif op in (0xa0, 0xa1, 0xa2, 0xa3, 0xa4): # LOGn: n + 2 -> 0
        n = op - 0xa0
        if len(st) < n + 2: return None
        for _ in range(n + 2): st.pop(0)
        return st
    elif op == 0xf1: # CALL: 7 -> 1
        if len(st) < 7: return None
        for _ in range(7): st.pop(0)
        st.insert(0, ('unk',))
        return st
    elif op in BASE_SUPPORTED_OPS:  # natural effect for every other supported op
        name, pops, pushes = OPCODE_EFFECTS[op]
        if len(st) < pops: return None
        for _ in range(pops): st.pop(0)
        for _ in range(pushes): st.insert(0, ('unk',))
        return st
    else:
        return None

def jumpi_frames(pc: int, rem: List[Tuple[Any, ...]]) -> Tuple[List[Tuple[Any, ...]], List[Tuple[Any, ...]]]:
    """--zero-tests: the frames on the fallthrough and on the taken side of the JUMPI at `pc`, whose
    operands are already popped. After `DUP1; ISZERO; PUSH t; JUMPI` the top word is the copied one:
    nonzero on the fallthrough, zero on the taken side."""
    if args.zero_tests and rem and rem[0] == ('unk',):
        for width in range(33):           # PUSHn is n + 1 bytes
            start = pc - width - 3
            if start in inst_map and [inst_map.get(q, (None,))[0] for q in (start, start + 1, start + 2)] \
                    == [0x80, 0x15, 0x5f + width]:
                return [('nonzero',)] + list(rem[1:]), [('const', 0)] + list(rem[1:])
    return rem, rem

def jumps(cond: Tuple[Any, ...]) -> Optional[bool]:
    """Mirror of `AVal.jumps?`: what a JUMPI condition decides, if anything."""
    if cond[0] == 'const':
        return cond[1] != 0
    return True if cond[0] == 'nonzero' else None

def goto_compat(caller_frame: List[Tuple[Any, ...]], entry_frame: Tuple[Tuple[Any, ...], ...]) -> bool:
    if len(caller_frame) != len(entry_frame):
        return False
    for a, e in zip(caller_frame, entry_frame):
        if e[0] == 'unk':
            continue
        elif e[0] == 'const':
            if a[0] != 'const' or a[1] != e[1]:
                return False
        elif e[0] == 'ret':
            if a[0] != 'ret':
                return False
        else:
            return False
    return True

def call_compat(t: int, caller_frame: List[Tuple[Any, ...]], callee_frame: Tuple[Tuple[Any, ...], ...]) -> bool:
    if len(caller_frame) < len(callee_frame):
        return False
    for a, e in zip(caller_frame, callee_frame):
        if e[0] == 'unk':
            continue
        elif e[0] == 'const':
            if a[0] != 'const' or a[1] != e[1]:
                return False
        elif e[0] == 'ret':
            if a[0] != 'const' or a[1] != t:
                return False
        else:
            return False
    return True

# PROBE: abstract memory.  A map is a sorted tuple of (offset, AVal) pairs: the
# 32-byte word at `offset` is described by AVal.  Absent offsets are unknown.
# Only values that can matter for control are kept: constant jump destinations,
# and (mode callnext) the current function's return tag `('ret',)`.
EMPTY_MEM: Tuple[Tuple[int, Tuple[Any, ...]], ...] = ()
W256 = 1 << 256

def mem_get(mem, off):
    for o, v in mem:
        if o == off:
            return v
    return None

def mem_kill(mem, lo, hi):
    """Drop every word [o, o+32) overlapping [lo, hi)."""
    return tuple((o, v) for (o, v) in mem if o + 32 <= lo or hi <= o)

def mem_keepable(v):
    if v[0] == 'const' and (CONST_MEM or v[1] in jumpdests):
        return True
    return args.memret == "callnext" and v[0] == 'ret'

def _kill_all(mem, cur_pc, why):
    if mem and cur_pc is not None:
        probe_kills[cur_pc] = probe_kills.get(cur_pc, 0) + 1
        probe_kill_events.append((cur_pc, why))
    return EMPTY_MEM

def _range_write(mem, off, size, cur_pc, why):
    if size[0] == 'const' and size[1] == 0:
        return mem
    if off[0] == 'const' and size[0] == 'const':
        return mem_kill(mem, off[1], off[1] + size[1])
    return _kill_all(mem, cur_pc, why)

# Memory transfer, exactly `absMem` (Blanc/Lift/CheckMem.lean): MSTORE at a constant
# offset records its value, CALLDATACOPY over a constant window forgets what it overlaps,
# the instructions of `rinstMemKeeps` (and every PUSH, and PC as `pcAt`) keep the map, and
# every other instruction forgets it.  GAS (in `rinstMemKeeps`) and STATICCALL with a constant
# output window (which forgets only that window) are mirrored only under --mem-calls; without it
# the producer forgets the map there, a coarser map that the checker also accepts.
LEAN_MEM_KEEP: Set[int] = (
    {0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x0b, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15,
     0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x20, 0x30, 0x32, 0x33, 0x34, 0x35,
     0x36, 0x38, 0x3a, 0x3d, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x48, 0x4a, 0x50, 0x51,
     0x54, 0x55, 0x58, 0x59, 0x5c, 0x5d}
    | set(range(0x5f, 0xa0)) | set(range(0xa0, 0xa5)))

def step_full(op, data, stack, mem, cur_pc):
    """Stack transfer (step_inst: PC, folds) plus the memory map (`absMem`/`memTop`)."""
    nxt = step_inst(op, data, stack, cur_pc)
    if nxt is None or not MEMRET:
        return (nxt, mem) if nxt is not None else None
    pre = stack
    if op == 0x51:  # MLOAD (memTop)
        if pre[0][0] == 'const':
            v = mem_get(mem, pre[0][1])
            if v is not None:
                nxt[0] = v
                probe_mload_hits.setdefault(cur_pc, set()).add(v)
    if op == 0x52:  # MSTORE off val
        off, val = pre[0], pre[1]
        if off[0] == 'const':
            mem = mem_kill(mem, off[1], off[1] + 32)
            if mem_keepable(val):
                mem = tuple(sorted(mem + ((off[1], val),)))
        else:
            mem = _kill_all(mem, cur_pc, "MSTORE at non-constant offset")
    elif op == 0x37:  # CALLDATACOPY dest src size
        if pre[0][0] == 'const' and pre[2][0] == 'const':
            mem = mem_kill(mem, pre[0][1], pre[0][1] + pre[2][1])
        else:
            mem = _kill_all(mem, cur_pc, "CALLDATACOPY with non-constant window")
    elif MEM_CALLS and op == 0x5a:  # GAS keeps the map (`rinstMemKeeps`)
        pass
    elif MEM_CALLS and op == 0xfa and pre[4][0] == 'const' and pre[5][0] == 'const':
        # STATICCALL with a constant output window forgets only that window (`absMem`)
        mem = mem_kill(mem, pre[4][1], pre[4][1] + pre[5][1])
    elif op not in LEAN_MEM_KEEP:
        mem = _kill_all(mem, cur_pc, OPCODE_EFFECTS.get(op, ("?", 0, 0))[0] + " forgets memory")
    return nxt, mem

def mem_compat(caller_mem, entry_mem) -> bool:
    """Every word the entry declares, the caller knows with the same value."""
    for o, e in entry_mem:
        a = mem_get(caller_mem, o)
        if a is None:
            return False
        if e[0] == 'const' and (a[0] != 'const' or a[1] != e[1]):
            return False
        if e[0] == 'ret' and a[0] != 'ret':
            return False
    return True

def control_mem(mem):
    """Control values only (jump destinations; `ret` in callnext mode), whatever --const-mem keeps."""
    return tuple((o, v) for (o, v) in mem
                 if (v[0] == 'const' and v[1] in jumpdests) or (args.memret == "callnext" and v[0] == 'ret'))

def generalize_mem(mem):
    return tuple((o, v) for (o, v) in mem if mem_keepable(v))

def pointwise_mem(mems):
    first = mems[0]
    return tuple((o, v) for (o, v) in first if all(mem_get(m, o) == v for m in mems[1:]))

PROBE_CALLEES: Set[int] = set()
callee_failures: Dict[str, Set[str]] = {}
for _p, (_op, _sz, _d) in inst_map.items():
    # PROBE: Vyper 0.2.x internal call idiom `PUSH1 k; PC; ADD; PUSH2 f; JUMP` -> f
    if _op == 0x58 and (_p + 2) in inst_map and inst_map[_p + 2][0] == 0x61 and (_p + 5) in inst_map and inst_map[_p + 5][0] == 0x56:
        PROBE_CALLEES.add(int.from_bytes(inst_map[_p + 2][2], "big"))

# 4. Callee analysis (solc convention)
callee_memo: Dict[Tuple[int, Tuple[Tuple[Any, ...], ...]], Tuple[bool, Optional[int]]] = {}

explore_budget = [400000]

def same_control(pc, st, path):
    """--split-control: `pc` is on `path` under the same stack height, jump destinations and return tag as `st`."""
    control = generalize_frame(st)
    return any(p == pc and generalize_frame(q) == control for (p, q, *_r) in path)


def on_path(pc, path, st):
    """Canonical: a back edge is any revisit of a pc on the path.  PROBE (--const-mem): a pc may
    recur with distinct constant states up to --entry-cap times (bounded unrolling).
    --frame-loops: only revisits at the same stack height `height` count toward the cap; a
    stack-height-changing revisit unrolls, up to FRAME_UNROLL_MAX visits of the pc.
    --split-control: a revisit under other jump destinations is not a back edge."""
    height = len(st)
    if SPLIT_CONTROL:
        return same_control(pc, st, path)
    if FRAME_LOOPS:
        # callee exploration only: constant loop counters run to their decided exit
        same = sum(1 for (p, st, *_r) in path if p == pc and len(st) == height)
        return same >= CALLEE_LOOP_CAP or sum(1 for (p, *_r) in path if p == pc) >= CALLEE_LOOP_CAP + FRAME_UNROLL_MAX
    n = sum(1 for (p, *_r) in path if p == pc)
    return n >= (ENTRY_CAP if CONST_MEM else 1)


def is_back_tree(tgt, st, path):
    """build_tree: the jump to `tgt` closes a loop (canonical: `tgt` is on the path).
    --frame-loops: `tgt` is on the path at the same stack height, or visited FRAME_UNROLL_MAX times.
    --split-control: `tgt` is on the path under the same jump destinations."""
    height = len(st)
    if SPLIT_CONTROL:
        return same_control(tgt, st, path)
    if FRAME_LOOPS:
        return (any(p == tgt and len(st) == height for (p, st, *_r) in path)
                or sum(1 for (p, *_r) in path if p == tgt) >= FRAME_UNROLL_MAX)
    return any(p == tgt for (p, *_r) in path)


def in_pre_path(tgt, st, path):
    """Pre-pass: the jump to `tgt` closes a loop.  The path holds pcs (canonical),
    (pc, stack height) pairs (--frame-loops) or (pc, control frame) pairs (--split-control)."""
    height = len(st)
    if SPLIT_CONTROL:
        return (tgt, generalize_frame(st)) in path
    if FRAME_LOOPS:
        return (tgt, height) in path or sum(1 for (p, _h) in path if p == tgt) >= FRAME_UNROLL_MAX
    return tgt in path

def check_callee(t: int, callee_frame: Tuple[Tuple[Any, ...], ...]) -> Tuple[bool, Optional[int]]:
    key = (t, callee_frame)
    if key in callee_memo:
        return callee_memo[key]
    
    returns = set()
    failed = False
    why = []
    
    def explore(cur_pc: int, cur_st: List[Tuple[Any, ...]], path: Set[Tuple[int, Tuple[Tuple[Any, ...], ...]]], cur_mem=EMPTY_MEM):
        nonlocal failed
        if failed: return
        state_key = (cur_pc, tuple(cur_st), cur_mem)
        if state_key in seen:
            return
        seen.add(state_key)
        explore_budget[0] -= 1
        if explore_budget[0] < 0:
            raise RuntimeError("callee exploration budget exhausted")
        new_path = path | {state_key}
        
        while True:
            if cur_pc >= len(code):  # past the end Jaune decodes STOP
                return
            if cur_pc not in inst_map:
                failed = True
                return
            op, sz, d = inst_map[cur_pc]
            if op == 0x5b: # JUMPDEST
                cur_pc += 1
            elif op == 0x57: # JUMPI
                if len(cur_st) < 2:
                    failed = True
                    return
                tgt = cur_st[0]
                rem = cur_st[2:]
                cond = cur_st[1]
                decided = jumps(cond) if CONST_MEM or args.zero_tests else None
                if decided is not None:
                    if decided is False:
                        explore(cur_pc + 1, rem, new_path, cur_mem)
                    elif tgt[0] == 'const':
                        if not on_path(tgt[1], new_path, rem):
                            explore(tgt[1], rem, new_path, cur_mem)
                    else:
                        failed = True
                    return
                fall_rem, taken_rem = jumpi_frames(cur_pc, rem)
                explore(cur_pc + 1, fall_rem, new_path, cur_mem)
                if tgt[0] == 'const':
                    if not on_path(tgt[1], new_path, rem):
                        explore(tgt[1], taken_rem, new_path, cur_mem)
                else:
                    failed = True
                return
            elif op == 0x56: # JUMP
                if len(cur_st) < 1:
                    failed = True
                    return
                tgt = cur_st[0]
                rem = cur_st[1:]
                if tgt[0] == 'ret':
                    returns.add(len(rem))
                    return
                elif tgt[0] == 'const':
                    if on_path(tgt[1], new_path, rem):
                        return # Loop back-edge encountered in callee, cycle terminates
                    sub_call = None
                    for i, v in enumerate(rem):
                        if v[0] == 'const' and v[1] in jumpdests:
                            is_c, sub_cf, sub_rets = try_callee(tgt[1], i, rem)
                            if is_c:
                                sub_call = (i, sub_rets, sub_cf)
                            break
                    if sub_call is not None:
                        i, sub_rets, sub_cf = sub_call
                        ret_pc = rem[i][1]
                        cont_st = [('unk',)] * sub_rets + list(rem[len(sub_cf):])
                        explore(ret_pc, cont_st, new_path, EMPTY_MEM)
                        return
                    else:
                        explore(tgt[1], rem, new_path, cur_mem)
                        return
                else:
                    why.append(f"JUMP to {tgt} at 0x{cur_pc:04x}")
                    failed = True
                    return
            elif op in (0x00, 0xf3, 0xfd, 0xfe, 0xff):
                return
            else:
                nxt = step_full(op, d, cur_st, cur_mem, cur_pc)
                if nxt is None:
                    why.append(f"step fails at 0x{cur_pc:04x} op 0x{op:02x} depth {len(cur_st)}")
                    failed = True
                    return
                cur_st, cur_mem = nxt
                cur_pc += sz

    seen: Set[Tuple[int, Tuple[Tuple[Any, ...], ...]]] = set()
    try:
        explore(t, list(callee_frame), set())
    except (RecursionError, RuntimeError) as ex:
        why.append(f"exception {type(ex).__name__}: {ex}")
        failed = True
    if not failed and len(returns) == 1:
        res = (True, list(returns)[0])
    else:
        res = (False, None)
        if MEMRET and t in PROBE_CALLEES:
            callee_failures.setdefault(hex(t), set()).add(f"frame {callee_frame}: " + ("; ".join(why[:3]) if failed else f"return arities {sorted(returns)}"))
    callee_memo[key] = res
    return res

def try_callee(t, i, rem):
    """Callee frame `unk^i ++ [ret]` (solc: tag below the arguments); PROBE (memret): also
    `unk^i ++ [ret] ++ unk^j`, the Vyper 0.2.x shape (tag on top, j stack arguments below it)."""
    extra = range(0, len(rem) - i) if MEMRET else range(0, 1)
    for j in extra:
        cf = (('unk',),) * i + (('ret',),) + (('unk',),) * j
        is_c, r = check_callee(t, cf)
        if is_c:
            return True, cf, r
    return False, None, None

# 4. Selector wrappers detection: `DUP1; PUSH4 sel; EQ; PUSH2 tgt; JUMPI` in the dispatcher.
WRAPPERS: Set[int] = set()
SELECTOR_MAP: Dict[int, int] = {} # selector_int -> wrapper_pc
_pcs = sorted(inst_map)
for _i in range(len(_pcs) - 4):
    _a, _b, _c, _d, _e = (_pcs[_i + j] for j in range(5))
    if (inst_map[_a][0] == 0x80 and inst_map[_b][0] == 0x63 and inst_map[_c][0] == 0x14
            and (0x60 <= inst_map[_d][0] <= 0x62) and inst_map[_e][0] == 0x57):
        sel = int.from_bytes(inst_map[_b][2], "big")
        tgt_pc = int.from_bytes(inst_map[_d][2], "big")
        WRAPPERS.add(tgt_pc)
        SELECTOR_MAP[sel] = tgt_pc

deferred_wrappers: List[Tuple[int, Tuple[Tuple[Any, ...], ...], int, Any]] = []

def generalize_frame(frame: List[Tuple[Any, ...]]) -> Tuple[Tuple[Any, ...], ...]:
    gen = []
    for v in frame:
        if v[0] == 'const' and (v[1] in jumpdests or v[1] in RETAIN_CONSTANTS):
            gen.append(v)
        elif v[0] == 'ret':
            gen.append(v)
        else:
            gen.append(('unk',))
    return tuple(gen)

# Pointwise generalization for join entries
def pointwise_generalization(frames: List[List[Tuple[Any, ...]]]) -> Tuple[Optional[Tuple[Tuple[Any, ...], ...]], Optional[str]]:
    if not frames:
        return None, "No incoming frames"
    lengths = [len(f) for f in frames]
    if len(set(lengths)) > 1:
        return None, f"Frame lengths disagree: {lengths}"
    flen = lengths[0]
    gen = []
    for i in range(flen):
        vals = [f[i] for f in frames]
        ret_count = sum(1 for v in vals if v[0] == 'ret')
        if ret_count > 0:
            if ret_count != len(vals):
                return None, f"Return positions disagree at index {i}"
            gen.append(('ret',))
        elif all(v == vals[0] for v in vals):
            if vals[0][0] == 'nonzero' or (vals[0][0] == 'const' and vals[0][1] not in jumpdests
                    and vals[0][1] not in RETAIN_CONSTANTS and not CONST_MEM):
                gen.append(('unk',))
            else:
                gen.append(vals[0])
        else:
            if JOIN_EXEMPT and any(v[0] == 'const' and v[1] in jumpdests for v in vals):
                return None, f"PROBE exempt: jump destinations disagree at index {i}"
            gen.append(('unk',))
    return tuple(gen), None

# 5. Tree construction state & entries
entries: List[Tuple[int, Tuple[Tuple[Any, ...], ...], int]] = []
entry_map: Dict[Tuple[int, Tuple[Tuple[Any, ...], ...], int], int] = {}
entry_roles: Dict[int, str] = {}
call_sites: List[Tuple[int, int, int]] = []
return_sites: List[Tuple[int, int, int]] = []
rejections: List[str] = []

entries_at_pc: Dict[int, int] = {}
entries_by_ctx: Dict[Any, List[int]] = {}
capped_by_ctx: Dict[Any, List[int]] = {}
probe_capped: Dict[int, int] = {}

def gf(frame):
    """PROBE: frame of a loop/goto/wrapper entry before the per-pc cap (const-mem keeps every constant)."""
    return tuple(frame) if CONST_MEM else generalize_frame(frame)

def gm(mem):
    return tuple(mem) if CONST_MEM else generalize_mem(mem)

def get_or_create_entry(epc: int, eframe: Tuple[Tuple[Any, ...], ...], erets: int, role: str = "goto", emem=EMPTY_MEM) -> int:
    key = (epc, tuple(eframe), erets, emem)
    if key in entry_map:
        return entry_map[key]
    ctx = (epc, generalize_frame(eframe), erets, control_mem(emem))
    if CONST_MEM and role in ("goto", "loop", "wrapper") and len(entries_by_ctx.get(ctx, [])) >= ENTRY_CAP:
        # PROBE: cap reached for this control context (pc, control-value frame shape, rets, control
        # memory).  Reuse a compatible capped entry, else widen: keep control values and exactly the
        # constants on which every entry of this context (and the new state) agree
        # (--widen control: keep only control values, the canonical generalization).
        for j in capped_by_ctx.get(ctx, []):
            jpc, jf, jr, jm = entries[j]
            if goto_compat(list(eframe), jf) and mem_compat(emem, jm):
                return j
        if args.widen == "control":
            key = ctx
        else:
            peers = [entries[j] for j in entries_by_ctx[ctx]]
            wf = []
            for i, v in enumerate(eframe):
                if v[0] == 'ret' or (v[0] == 'const' and v[1] in jumpdests):
                    wf.append(v)
                elif v[0] == 'const' and all(pf[1][i] == v for pf in peers):
                    wf.append(v)
                else:
                    wf.append(('unk',))
            wm = tuple((o, v) for (o, v) in emem
                       if v[0] == 'ret' or (v[0] == 'const' and v[1] in jumpdests)
                       or all(mem_get(pf[3], o) == v for pf in peers))
            key = (epc, tuple(wf), erets, wm)
        if key in entry_map:
            return entry_map[key]
        probe_capped[epc] = probe_capped.get(epc, 0) + 1
        capped_by_ctx.setdefault(ctx, []).append(len(entries))
    entries_at_pc[epc] = entries_at_pc.get(epc, 0) + 1
    entries_by_ctx.setdefault(ctx, []).append(len(entries))
    idx = len(entries)
    if idx >= MAX_ENTRIES:
        raise RuntimeError(f"Entry cap {MAX_ENTRIES} exceeded")
    entries.append(key)
    entry_map[key] = idx
    entry_roles[idx] = role
    return idx

get_or_create_entry(0, (), 0, role="top")

# CFG Pre-Pass to detect loops and join points across functions
pre_incoming_edges: Dict[int, List[Tuple[int, str, List[Tuple[Any, ...]]]]] = {} # jd -> list of (src_pc, kind, stack)
pre_back_edges: Set[Tuple[int, int]] = set() # (src_pc, target_jd)
pre_func_rets: Dict[int, int] = {} # jd -> rets of enclosing function

func_queue: List[Tuple[int, int, Tuple[Tuple[Any, ...], ...]]] = [
    (0, 0, ())
]
# (PROBE) every function starts with an empty memory map
for wpc in sorted(WRAPPERS):
    func_queue.append((wpc, 0, (('unk',),)))

discovered_funcs: Set[int] = {0} | WRAPPERS
explored_func_entries: Set[Tuple[int, Tuple[Tuple[Any, ...], ...]]] = set()

while func_queue:
    f_pc, f_rets, f_frame = func_queue.pop(0)
    f_key = (f_pc, tuple(f_frame))
    if f_key in explored_func_entries:
        continue
    explored_func_entries.add(f_key)
    
    visited_states: Set[Tuple[int, Tuple[Tuple[Any, ...], ...]]] = set()
    
    def explore_func(pc: int, st: List[Tuple[Any, ...]], path: Set[int], mem=EMPTY_MEM):
        state_key = (pc, tuple(st), mem)
        if state_key in visited_states:
            return
        visited_states.add(state_key)
        
        while True:
            if pc not in inst_map:
                return
            if SPLIT_CONTROL:
                if pc in jumpdests:
                    path = path | {(pc, generalize_frame(st))}
            else:
                path = path | {(pc, len(st)) if FRAME_LOOPS else pc}
            op, sz, d = inst_map[pc]
            if op in (0x00, 0xf3, 0xfd, 0xff):
                return
            elif op == 0xfe:
                return
            elif op == 0x5b: # JUMPDEST
                pre_func_rets[pc] = f_rets
                pc += 1
            elif op == 0x56: # JUMP
                if not st: return
                tgt = st[0]
                rem = st[1:]
                if tgt[0] == 'ret':
                    return
                elif tgt[0] == 'const':
                    # Check callee
                    call_info = None
                    for i, v in enumerate(rem):
                        if v[0] == 'const' and v[1] in jumpdests:
                            is_c, sub_cf, sub_rets = try_callee(tgt[1], i, rem)
                            if is_c:
                                call_info = (i, sub_cf, sub_rets)
                                break
                    if call_info is not None:
                        i, sub_cf, sub_rets = call_info
                        if tgt[1] not in discovered_funcs:
                            discovered_funcs.add(tgt[1])
                            func_queue.append((tgt[1], sub_rets, sub_cf))
                        cont_pc = rem[i][1]
                        cont_st = [('unk',)] * sub_rets + list(rem[len(sub_cf):])
                        explore_func(cont_pc, cont_st, path, EMPTY_MEM)
                        return
                    else:
                        target_pc = tgt[1]
                        if target_pc in jumpdests:
                            pre_incoming_edges.setdefault(target_pc, []).append((pc, 'jump', (list(rem), mem)))
                            if in_pre_path(target_pc, rem, path):
                                pre_back_edges.add((pc, target_pc))
                            else:
                                explore_func(target_pc, rem, path, mem)
                        return
                else:
                    return
            elif op == 0x57: # JUMPI
                if len(st) < 2: return
                tgt = st[0]
                rem = st[2:]
                fall_pc = pc + 1
                cond = st[1]
                # --frame-loops: a constant condition decides the JUMPI here as build_tree does,
                # so a frame loop's exit is explored once, at its real stack height; a decided
                # jump that closes a loop still explores the fall-through (the loop's exit)
                closes = tgt[0] == 'const' and in_pre_path(tgt[1], rem, path)
                decided = jumps(cond) if FRAME_LOOPS or args.zero_tests else None
                live_fall = decided is not True or closes
                live_taken = decided is not False
                fall_rem, taken_rem = jumpi_frames(pc, rem)
                if live_fall:
                    if fall_pc in jumpdests:
                        pre_incoming_edges.setdefault(fall_pc, []).append((pc, 'fallthrough', (list(fall_rem), mem)))
                    explore_func(fall_pc, fall_rem, path, mem)
                if tgt[0] == 'const' and live_taken:
                    target_pc = tgt[1]
                    if target_pc in jumpdests:
                        pre_incoming_edges.setdefault(target_pc, []).append((pc, 'jumpi_taken', (list(taken_rem), mem)))
                        if in_pre_path(target_pc, rem, path):
                            pre_back_edges.add((pc, target_pc))
                        else:
                            explore_func(target_pc, taken_rem, path, mem)
                return
            else:
                nxt = step_full(op, d, st, mem, pc)
                if nxt is None: return
                st, mem = nxt
                nxt_pc = pc + sz
                if nxt_pc in jumpdests:
                    pre_incoming_edges.setdefault(nxt_pc, []).append((pc, 'fallthrough', (list(st), mem)))
                pc = nxt_pc

    explore_func(f_pc, list(f_frame), set())

loop_head_pcs = {tgt for src, tgt in pre_back_edges}
join_entries: Dict[int, int] = {} # jd_pc -> entry_idx
unmerged_joins: List[Dict[str, Any]] = []

for jd in sorted(pre_incoming_edges.keys()):
    if jd in loop_head_pcs:
        continue
    edges_list = pre_incoming_edges[jd]
    distinct_edges = {}
    for src_pc, kind, stk in edges_list:
        if (src_pc, jd) in pre_back_edges:
            continue
        edge_key = (src_pc, kind)
        if edge_key not in distinct_edges:
            distinct_edges[edge_key] = stk
    
    if len(distinct_edges) >= 2:
        frames = [f for (f, _m) in distinct_edges.values()]
        _mems = [_m for (_f, _m) in distinct_edges.values()]
        join_mem = pointwise_mem(_mems)
        gen_frame, err = pointwise_generalization(frames)
        if gen_frame is not None and JOIN_EXEMPT:
            for _o in {o for m in _mems for (o, v) in m if v[0] == 'const' and v[1] in jumpdests}:
                if mem_get(join_mem, _o) is None:
                    gen_frame, err = None, f"PROBE exempt: memory jump destinations disagree at 0x{_o:x}"
                    break
        if gen_frame is not None and not CONST_MEM:
            join_mem = generalize_mem(join_mem)
        if gen_frame is None:
            unmerged_joins.append({
                "pc": jd,
                "reason": err,
                "edges": sorted(list(distinct_edges.keys())),
                "frame_lengths": [len(f) for f in frames]
            })
        elif not args.no_join_entries:
            f_rets = pre_func_rets.get(jd, 0)
            k = get_or_create_entry(jd, gen_frame, f_rets, role="join", emem=join_mem)
            join_entries[jd] = k

node_count = 0

def jsite(pc, how):
    probe_jump_sites.setdefault(pc, set()).add(how)

def build_tree(cur_pc: int, cur_st: List[Tuple[Any, ...]], cur_rets: int, path: Set[Tuple[int, Tuple[Tuple[Any, ...], ...]]], entry_idx: int, cur_mem=EMPTY_MEM) -> Any:
    global node_count
    node_count += 1
    if node_count > MAX_NODES:
        raise RuntimeError(f"Node count cap {MAX_NODES} exceeded")
    
    # If this PC is a registered join entry and we are entering from another entry (fallthrough), transition to it
    if (cur_pc in join_entries and entry_idx != join_entries[cur_pc]
        and cur_rets == entries[join_entries[cur_pc]][2]
        and goto_compat(cur_st, entries[join_entries[cur_pc]][1])
        and mem_compat(cur_mem, entries[join_entries[cur_pc]][3])):
        k = join_entries[cur_pc]
        return ('join_ref', k, cur_pc)

    state_key = (cur_pc, tuple(cur_st), cur_mem)
    if state_key in path:
        msg = f"LOOP REVISIT at 0x{cur_pc:04x} with stack {cur_st}"
        raise RuntimeError(msg)
    new_path = path | {state_key}
    
    if cur_pc >= len(code):  # past the end Jaune decodes STOP
        return ('last', 0x00, cur_pc)
    if cur_pc not in inst_map:
        return ('undefined', cur_pc)
    
    op, sz, d = inst_map[cur_pc]
    if op in (0x00, 0xf3, 0xfd, 0xff):
        return ('last', op, cur_pc)
    elif op == 0xfe:
        return ('undefined', cur_pc)
    elif op == 0x5b: # JUMPDEST
        sub = build_tree(cur_pc + 1, cur_st, cur_rets, new_path, entry_idx, cur_mem)
        return ('dest', sub, cur_pc)
    elif op == 0x57: # JUMPI
        if len(cur_st) < 2:
            raise RuntimeError(f"Stack underflow at 0x{cur_pc:04x} on JUMPI (stack depth {len(cur_st)})")
        tgt = cur_st[0]
        rem = cur_st[2:]
        M = cur_mem
        cond = cur_st[1]
        if CONST_MEM and cond[0] == 'const':
            # PROBE: decided JUMPI, only the live side is built
            if cond[1] == 0:
                jsite(cur_pc, "decided fall")
                fall = build_tree(cur_pc + 1, rem, cur_rets, new_path, entry_idx, M)
                return ('jumpiF', fall, cur_pc)
            if tgt[0] != 'const':
                raise RuntimeError(f"Non-const decided JUMPI target {tgt} at 0x{cur_pc:04x}")
            if is_back_tree(tgt[1], rem, new_path) or ((cur_pc, tgt[1]) in pre_back_edges):
                k = get_or_create_entry(tgt[1], gf(rem), cur_rets, role="loop", emem=gm(M))
                back_edges.append({"kind": "jumpiTo", "pc": cur_pc, "target_entry": k, "target_pc": tgt[1],
                                   "target_frame": entries[k][1], "caller_entry": entry_idx})
                jsite(cur_pc, f"decided taken, loop entry {k} (0x{tgt[1]:04x})")
                return ('jumpiTo', k, cur_pc)
            if tgt[1] in join_entries and cur_rets == entries[join_entries[tgt[1]]][2] and goto_compat(rem, entries[join_entries[tgt[1]]][1]) and mem_compat(M, entries[join_entries[tgt[1]]][3]):
                k = join_entries[tgt[1]]
                jsite(cur_pc, f"decided taken, join entry {k} (0x{tgt[1]:04x})")
                return ('jumpiTo', k, cur_pc)
            jsite(cur_pc, f"decided taken inline (0x{tgt[1]:04x})")
            taken = build_tree(tgt[1], rem, cur_rets, new_path, entry_idx, M)
            return ('jumpiT', taken, cur_pc)
        # --decide-jumpi (without --const-mem, which decides above): the dead side is
        # emitted as `.undefined`, which checkNode (AVal.jumps?) never checks.
        decided = jumps(cond) if args.decide_jumpi and tgt[0] == 'const' else None
        decided_false, decided_true = decided is False, decided is True
        fall_rem, taken_rem = jumpi_frames(cur_pc, rem)
        def fall_tree():
            if decided_true:
                return ('undefined', cur_pc + 1)
            return build_tree(cur_pc + 1, fall_rem, cur_rets, new_path, entry_idx, M)
        if tgt[0] == 'const' and not decided_false:
            if is_back_tree(tgt[1], rem, new_path) or ((cur_pc, tgt[1]) in pre_back_edges):
                k = get_or_create_entry(tgt[1], gf(taken_rem), cur_rets, role="loop", emem=gm(M))
                back_edges.append({
                    "kind": "branchTo",
                    "pc": cur_pc,
                    "target_entry": k,
                    "target_pc": tgt[1],
                    "target_frame": entries[k][1],
                    "caller_entry": entry_idx
                })
                jsite(cur_pc, f"branchTo loop entry {k} (0x{tgt[1]:04x})")
                fall = fall_tree()
                return ('branchTo', fall, k, cur_pc)
            elif (tgt[1] in join_entries and cur_rets == entries[join_entries[tgt[1]]][2]
                  and goto_compat(taken_rem, entries[join_entries[tgt[1]]][1]) and mem_compat(M, entries[join_entries[tgt[1]]][3])):
                k = join_entries[tgt[1]]
                jsite(cur_pc, f"branchTo join entry {k} (0x{tgt[1]:04x})")
                fall = fall_tree()
                return ('branchTo', fall, k, cur_pc)
            elif entry_idx == 0 and tgt[1] in WRAPPERS and not decided_true:
                # Build order only decides entry numbering (solc-w3 built the fallthrough first).
                jsite(cur_pc, f"branchTo wrapper (0x{tgt[1]:04x})")
                if args.wrapper_order == "fall-first":
                    fall = build_tree(cur_pc + 1, fall_rem, cur_rets, new_path, entry_idx, M)
                taken = build_tree(tgt[1], taken_rem, cur_rets, new_path, entry_idx, M)
                wrap_idx = len(deferred_wrappers)
                deferred_wrappers.append((tgt[1], gf(taken_rem), cur_rets, taken, gm(M)))
                if args.wrapper_order == "taken-first":
                    fall = build_tree(cur_pc + 1, fall_rem, cur_rets, new_path, entry_idx, M)
                return ('branchTo', fall, ('wrapper', wrap_idx), cur_pc)
        if tgt[0] != 'const':
            raise RuntimeError(f"Non-const JUMPI target {tgt} at 0x{cur_pc:04x}")
        jsite(cur_pc, f"branch inline (0x{tgt[1]:04x})")
        fall = fall_tree()
        if decided_false:
            taken = ('undefined', tgt[1])
        else:
            taken = build_tree(tgt[1], taken_rem, cur_rets, new_path, entry_idx, M)
        return ('branch', fall, taken, cur_pc)
    elif op == 0x56: # JUMP
        if not cur_st:
            raise RuntimeError(f"Stack underflow at 0x{cur_pc:04x} on JUMP (stack depth 0)")
        tgt = cur_st[0]
        rem = cur_st[1:]
        M = cur_mem
        if tgt[0] == 'ret':
            if len(rem) != cur_rets:
                raise RuntimeError(f"Return frame len {len(rem)} != rets {cur_rets} at 0x{cur_pc:04x}")
            return_sites.append((cur_pc, entry_idx, len(rem)))
            jsite(cur_pc, "ret")
            return ('ret', cur_pc)
        elif tgt[0] == 'const':
            is_back = is_back_tree(tgt[1], rem, new_path) or ((cur_pc, tgt[1]) in pre_back_edges)
            call_info = None
            if not is_back:
                for i, v in enumerate(rem):
                    if v[0] == 'const' and v[1] in jumpdests:
                        is_c, sub_cf, sub_rets = try_callee(tgt[1], i, rem)
                        if is_c:
                            call_info = (i, sub_cf, sub_rets)
                            break
            if call_info is not None:
                i, sub_cf, sub_rets = call_info
                k = get_or_create_entry(tgt[1], sub_cf, sub_rets, role="callee")
                ret_pc = rem[i][1]
                call_sites.append((cur_pc, k, ret_pc))
                jsite(cur_pc, f"callNext entry {k} (0x{tgt[1]:04x}) cont 0x{ret_pc:04x}")
                cont_st = [('unk',)] * sub_rets + list(rem[len(sub_cf):])
                cont_tree = build_tree(ret_pc, cont_st, cur_rets, new_path, entry_idx, EMPTY_MEM)
                return ('callNext', k, cont_tree, cur_pc)
            elif is_back:
                k = get_or_create_entry(tgt[1], gf(rem), cur_rets, role="loop", emem=gm(M))
                g_frame = entries[k][1]
                back_edges.append({
                    "kind": "jump",
                    "pc": cur_pc,
                    "target_entry": k,
                    "target_pc": tgt[1],
                    "target_frame": g_frame,
                    "caller_entry": entry_idx
                })
                jsite(cur_pc, f"jump loop entry {k} (0x{tgt[1]:04x})")
                return ('jump', k, cur_pc)
            elif (tgt[1] in join_entries and cur_rets == entries[join_entries[tgt[1]]][2]
                  and goto_compat(rem, entries[join_entries[tgt[1]]][1]) and mem_compat(M, entries[join_entries[tgt[1]]][3])):
                k = join_entries[tgt[1]]
                jsite(cur_pc, f"jump join entry {k} (0x{tgt[1]:04x})")
                return ('jump', k, cur_pc)
            else:
                k = get_or_create_entry(tgt[1], gf(rem), cur_rets, role="goto", emem=gm(M))
                jsite(cur_pc, f"jump goto entry {k} (0x{tgt[1]:04x})")
                return ('jump', k, cur_pc)
        else:
            jsite(cur_pc, f"UNRESOLVED target {tgt}")
            raise RuntimeError(f"Non-const/ret JUMP target {tgt} at 0x{cur_pc:04x}")
    else:
        # Record external calls (CALL, STATICCALL, DELEGATECALL, CALLCODE)
        if op in (0xf1, 0xf2, 0xf4, 0xfa):
            call_name = OPCODE_EFFECTS[op][0]
            target_desc = "unknown"
            if len(cur_st) >= 2 and cur_st[1][0] == 'const':
                addr = cur_st[1][1]
                if addr == 2:
                    target_desc = "0x02 (SHA-256 precompile)"
                else:
                    target_desc = f"0x{addr:x}"
            external_calls.append({
                "pc": cur_pc,
                "type": call_name,
                "target": target_desc,
                "entry_idx": entry_idx
            })

        nxt_full = step_full(op, d, cur_st, cur_mem, cur_pc)
        nxt_st, nxt_mem = nxt_full if nxt_full is not None else (None, None)
        if nxt_st is None:
            op_name = OPCODE_EFFECTS.get(op, ("UNKNOWN", 0, 0))[0]
            if op not in BASE_SUPPORTED_OPS:
                raise RuntimeError(f"Unsupported opcode {op_name} (0x{op:02x}) at 0x{cur_pc:04x}")
            else:
                raise RuntimeError(f"Stack underflow at 0x{cur_pc:04x} on {op_name} (stack depth {len(cur_st)})")
        sub = build_tree(cur_pc + sz, nxt_st, cur_rets, new_path, entry_idx, nxt_mem)
        return ('next', (op, d), sub, cur_pc)

# Pre-scan reachable instructions to report all unsupported opcodes if any exist
def scan_unsupported() -> Dict[int, List[int]]:
    unsupported_found: Dict[int, List[int]] = {}
    visited = set()
    queue = [0]
    for wpc in WRAPPERS:
        queue.append(wpc)
    for jd in jumpdests:
        queue.append(jd)

    while queue:
        p = queue.pop(0)
        if p in visited or p not in inst_map:
            continue
        visited.add(p)
        op, sz, d = inst_map[p]
        if op not in BASE_SUPPORTED_OPS:
            unsupported_found.setdefault(op, []).append(p)
        if op in (0x00, 0xf3, 0xfd, 0xfe, 0xff):
            continue
        elif op == 0x56:
            continue
        elif op == 0x57:
            queue.append(p + 1)
        else:
            queue.append(p + sz)
    return unsupported_found

unsupported_in_scan = scan_unsupported()

# Unsupported opcodes anywhere in the linear code reachable from an entry or JUMPDEST
# are reported and fail the run: an opcode is supported only through a Lean transfer.
if unsupported_in_scan:
    print("=== Unsupported opcodes: no lifted Lean transfer (Blanc/Lift/Transfer.lean) ===", file=sys.stderr)
    for op in sorted(unsupported_in_scan.keys()):
        name, pops, pushes = OPCODE_EFFECTS.get(op, ("UNKNOWN", 0, 0))
        occurrences = len(unsupported_in_scan[op])
        pcs_str = ", ".join(f"0x{pc:04x}" for pc in unsupported_in_scan[op][:5])
        if occurrences > 5:
            pcs_str += f", ... ({occurrences} total)"
        print(f"  - {name} (0x{op:02x}): pops {pops}, pushes {pushes} [occurrences: {occurrences} at {pcs_str}]", file=sys.stderr)
    sys.exit(1)

# 6. Build entry trees
trees: Dict[int, Any] = {}
rejected_entries: List[Tuple[int, int, str]] = []

# Build Entry 0
try:
    trees[0] = build_tree(0, [], 0, set(), 0)
    probe_entry_nodes[0] = node_count
except Exception as e:
    msg = str(e)
    rejected_entries.append((0, 0, msg))
    rejections.append(f"Entry 0 (pc 0x0000): {msg}")

# Build all callee/goto entries discovered
idx = 1
while idx < len(entries):
    epc, ef, er, emem = entries[idx]
    _n0 = node_count
    try:
        t = build_tree(epc, list(ef), er, set(), idx, emem)
        trees[idx] = t
        probe_entry_nodes[idx] = node_count - _n0
    except Exception as e:
        msg = str(e)
        rejected_entries.append((idx, epc, msg))
        rejections.append(f"Entry {idx} (pc 0x{epc:04x}): {msg}")
    idx += 1

# Append the wrapper entries and patch their branchTo placeholders.
wrapper_index: Dict[int, int] = {}
for wi, (wpc, wframe, wrets, wtree, wmem) in enumerate(deferred_wrappers):
    k = get_or_create_entry(wpc, wframe, wrets, role="wrapper", emem=wmem)
    trees[k] = wtree
    wrapper_index[wi] = k

def _patch(t: Any) -> Any:
    kind = t[0]
    if kind == 'join_ref':
        return t
    if kind == 'branchTo' and isinstance(t[2], tuple):
        return ('branchTo', _patch(t[1]), wrapper_index[t[2][1]], t[3])
    if kind in ('next',):
        return (kind, t[1], _patch(t[2]), t[3])
    if kind == 'dest':
        return ('dest', _patch(t[1]), t[2])
    if kind == 'branch':
        return ('branch', _patch(t[1]), _patch(t[2]), t[3])
    if kind == 'branchTo':
        return ('branchTo', _patch(t[1]), t[2], t[3])
    if kind == 'callNext':
        return ('callNext', t[1], _patch(t[2]), t[3])
    if kind in ('jumpiF', 'jumpiT'):
        return (kind, _patch(t[1]), t[2])
    return t

# Every tree may hold a placeholder: a wrapper can sit inside a callee's or another
# wrapper's tree, not only entry 0's.
for _k in list(trees):
    if trees[_k] is not None:
        trees[_k] = _patch(trees[_k])

probe_extra: Dict[str, Any] = {}

def write_probe(status):
    if args.probe_json is None:
        return
    ent = []
    for i, (epc, ef, er, em) in enumerate(entries):
        ent.append({"index": i, "pc": hex(epc), "rets": er, "role": entry_roles.get(i), "built_nodes": probe_entry_nodes.get(i),
                    "frame": [v[0] if v[0] != 'const' else f"const(0x{v[1]:x})" for v in ef],
                    "mem": [[hex(o), v[0] if v[0] != 'const' else f"const(0x{v[1]:x})"] for o, v in em]})
    data = {
        "status": status, "memret": args.memret, "fold_add": FOLD_ADD,
        "pc_sites": {hex(k): sorted(hex(x) for x in v) for k, v in sorted(probe_pc_sites.items())},
        "mload_hits": {hex(k): sorted(str(x) for x in v) for k, v in sorted(probe_mload_hits.items())},
        "jump_sites": {hex(k): sorted(v) for k, v in sorted(probe_jump_sites.items())},
        "whole_map_kills": {hex(k): v for k, v in sorted(probe_kills.items())},
        "kill_reasons": sorted({f"{hex(pc)}: {why}" for pc, why in probe_kill_events}),
        "rejections": rejections,
        "callee_failures": {k: sorted(v) for k, v in sorted(callee_failures.items())},
        "entries": ent,
        "call_sites": [[hex(a), b, hex(c)] for a, b, c in call_sites],
        "return_sites": sorted({hex(r[0]) for r in return_sites}),
        "const_mem": CONST_MEM, "entry_cap": ENTRY_CAP if CONST_MEM else None, "join_exempt": JOIN_EXEMPT,
        "folds": {},
        "capped_entries_by_pc": {hex(k): v for k, v in sorted(probe_capped.items())},
        "entries_by_pc": {hex(k): v for k, v in sorted(entries_at_pc.items())},
        "unmerged_joins": [{"pc": hex(u["pc"]), "reason": u["reason"]} for u in unmerged_joins],
    }
    if RETAIN_CONSTANTS:
        data["retain_constants"] = sorted(RETAIN_CONSTANTS)
    data.update(probe_extra)
    args.probe_json.write_text(json.dumps(data, indent=1))

# A rejected entry has no tree; the certificate would not check, so the run fails.
if rejected_entries:
    write_probe("rejected")
    for msg in rejections:
        print(f"Rejected: {msg}", file=sys.stderr)
    sys.exit(1)

# 7. Independent Python Mirror Checker
debug_entry = False

# The self-check mirrors Lean's `checkNode` (`Blanc/Lift/Check.lean`) exactly in regular mode:
# it decodes every pc with Jaune's `ByteArray.getOp` (`jaune_decode`: zero fill past the end of
# code, `STOP` past it) and steps the abstract frame by `absNext`, folding exactly `foldConst`'s
# ten operations whatever the producer's own `--fold` choice (`lean_abs_next`).
JAUNE_PLAIN: Set[int] = (
    {0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x10, 0x11, 0x12, 0x13,
     0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x20}
    | set(range(0x30, 0x4c)) | {0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x58, 0x59, 0x5a, 0x5c,
                                 0x5d, 0x5e} | set(range(0x80, 0xa5)))
JAUNE_MESSAGE: Set[int] = {0xf0, 0xf1, 0xf2, 0xf4, 0xf5, 0xfa}
JAUNE_JUMP: Set[int] = {0x56, 0x57, 0x5b}
JAUNE_HALT: Set[int] = {0x00, 0xf3, 0xfd, 0xff}


def jaune_decode(code_bytes: bytes, pc: int) -> Optional[Tuple[str, int, bytes]]:
    """Mirror of Jaune's `ByteArray.getOp`: (kind, opcode, immediate) or None."""
    if pc >= len(code_bytes):
        return ('halt', 0x00, b"")
    b = code_bytes[pc]
    if 0x5f <= b <= 0x7f:
        n = b - 0x5f
        return ('next', b, (code_bytes[pc + 1 : pc + 1 + n]).ljust(n, b"\x00"))
    if b in (0xe6, 0xe7, 0xe8):
        return ('next', b, (code_bytes[pc + 1 : pc + 2]).ljust(1, b"\x00"))
    if b in JAUNE_HALT:
        return ('halt', b, b"")
    if b in JAUNE_JUMP:
        return ('jump', b, b"")
    if b in JAUNE_PLAIN or b in JAUNE_MESSAGE:
        return ('next', b, b"")
    return None


LEAN_FOLD2 = {
    0x01: lambda x, y: x + y, 0x02: lambda x, y: x * y, 0x03: lambda x, y: x - y,
    0x04: lambda x, y: 0 if y == 0 else x // y,
    0x10: lambda x, y: 1 if x < y else 0, 0x11: lambda x, y: 1 if x > y else 0,
    0x14: lambda x, y: 1 if x == y else 0, 0x16: lambda x, y: x & y, 0x17: lambda x, y: x | y,
}


def lean_abs_next(op: int, data: bytes, a: List[Tuple[Any, ...]]) -> Optional[List[Tuple[Any, ...]]]:
    """Mirror of `absNext` (`Blanc/Lift/Check.lean`) for the operations the producer emits."""
    if 0x5f <= op <= 0x7f:
        return [('const', int.from_bytes(data, 'big'))] + list(a)
    if 0x80 <= op <= 0x8f:
        i = op - 0x80
        return [a[i]] + list(a) if i < len(a) else None
    if 0x90 <= op <= 0x9f:
        i = op - 0x8f
        if i >= len(a):
            return None
        st = list(a)
        st[0], st[i] = st[i], st[0]
        return st
    if op not in LEAN_REG:
        return None
    _, pops, pushes = OPCODE_EFFECTS[op]
    if pops > len(a):
        return None
    st = ([('unk',)] if pushes else []) + list(a[pops:])
    if op in LEAN_FOLD2 and len(a) >= 2 and a[0][0] == 'const' and a[1][0] == 'const':
        st[0] = ('const', LEAN_FOLD2[op](a[0][1], a[1][1]) % W256)
    elif op == 0x15 and a and a[0][0] == 'const':
        st[0] = ('const', 1 if a[0][1] == 0 else 0)
    elif op == 0x15 and a and a[0][0] == 'nonzero':
        st[0] = ('const', 0)
    return st


def next_frames(op: int, tree: Any, a: List[Tuple[Any, ...]]) -> List[List[Tuple[Any, ...]]]:
    """Mirror of `nextFrames` (`Blanc/Lift/Check.lean`): the frames the tree after `op` is
    checked with. A zero test of an unknown word is checked for zero and for a nonzero word."""
    def see(t):
        while t[0] == 'join_ref':     # names the entry's tree, which the checker unfolds
            t = trees[t[1]]
        return t
    if op != 0x80 or a[:2] != [('unk',), ('unk',)]:
        return [a]
    iszero = see(tree)
    if iszero[0] != 'next' or iszero[1][0] != 0x15:
        return [a]
    push = see(iszero[2])
    if push[0] != 'next' or not 0x5f <= push[1][0] <= 0x7f or see(push[2])[0] not in ('branch', 'branchTo'):
        return [a]
    return [[v, v] + a[2:] for v in (('const', 0), ('nonzero',))]


def check_node(code_bytes: bytes, es, m: int, pc: int, a: List[Tuple[Any, ...]], tree: Any, mem=EMPTY_MEM) -> bool:
    kind = tree[0]
    def fail(reason: str) -> bool:
        if debug_entry:
            print(f"CHECK FAIL at pc 0x{pc:04x}, kind {kind}: {reason}", file=sys.stderr)
        return False

    if kind == 'join_ref':
        k = tree[1]
        if k >= len(es): return fail(f"join_ref k >= len(es): {k} >= {len(es)}")
        e_pc, e_frame, e_rets, e_mem = es[k]
        if pc >= len(code_bytes) or pc != e_pc: return fail(f"join_ref pc mismatch: pc 0x{pc:04x} != e_pc 0x{e_pc:04x}")
        if e_rets != m: return fail(f"join_ref rets mismatch: {e_rets} != {m} at 0x{pc:04x}")
        if not goto_compat(a, e_frame): return fail(f"join_ref goto_compat: a={a} != e_frame={e_frame} at 0x{pc:04x}")
        if not mem_compat(mem, e_mem): return fail("join_ref memcompat")
        res = check_node(code_bytes, es, m, pc, a, trees[k], mem)
        if not res:
            return fail(f"join_ref check_node(trees[{k}]) failed at 0x{pc:04x}")
        return True
    elif kind == 'next':
        op, d = tree[1]
        sz = 1 + len(d)
        if MEMRET:
            if pc >= len(code_bytes) or code_bytes[pc] != op: return fail(f"next opcode mismatch: code[{pc}] != {hex(op)}")
            if d and code_bytes[pc+1 : pc+sz] != d: return fail("next data mismatch")
            nxt = step_full(op, d, a, mem, pc)
            if nxt is None: return fail(f"next step_inst returned None for {hex(op)}")
            return check_node(code_bytes, es, m, pc + sz, nxt[0], tree[2], nxt[1])
        if jaune_decode(code_bytes, pc) != ('next', op, d): return fail(f"next: Jaune decodes {jaune_decode(code_bytes, pc)} at {pc}, not {hex(op)}")
        if op == 0x58:  # emitted as `.pcAt pc`, whose arm pushes the node's own pc
            if tree[3] != pc: return fail(f"pcAt {tree[3]} at {pc}")
            return check_node(code_bytes, es, m, pc + 1, [('const', pc)] + list(a), tree[2], mem)
        nxt_a = lean_abs_next(op, d, a)
        if nxt_a is None: return fail(f"next: absNext refuses {hex(op)} on {a}")
        return all(check_node(code_bytes, es, m, pc + sz, b, tree[2], mem)
                   for b in next_frames(op, tree[2], nxt_a))
    elif kind == 'last':
        if jaune_decode(code_bytes, pc) != ('halt', tree[1], b""):
            return fail(f"last: Jaune decodes {jaune_decode(code_bytes, pc)} at {pc}, not {hex(tree[1])}")
        return True
    elif kind == 'dest':
        if jaune_decode(code_bytes, pc) != ('jump', 0x5b, b""): return fail("dest not 0x5b")
        return check_node(code_bytes, es, m, pc + 1, a, tree[1], mem)
    elif kind == 'branch':
        fall, taken = tree[1], tree[2]
        if len(a) < 2: return fail("branch stack < 2")
        tgt, rem = a[0], a[2:]
        if tgt[0] != 'const': return fail("branch target not const")
        if jaune_decode(code_bytes, pc) != ('jump', 0x57, b""): return fail("branch not 0x57")
        decided = jumps(a[1])  # a decided condition skips the dead side
        return ((decided is True or check_node(code_bytes, es, m, pc + 1, rem, fall, mem)) and
                (decided is False or check_node(code_bytes, es, m, tgt[1], rem, taken, mem)))
    elif kind == 'branchTo':
        fall, k = tree[1], tree[2]
        if len(a) < 2: return fail(f"branchTo stack < 2: {a}")
        tgt, rem = a[0], a[2:]
        if tgt[0] != 'const': return fail("branchTo target not const")
        if k >= len(es): return fail("branchTo k >= len(es)")
        e_pc, e_frame, e_rets, e_mem = es[k]
        if jaune_decode(code_bytes, pc) != ('jump', 0x57, b""): return fail("branchTo not 0x57")
        decided = jumps(a[1])  # a decided condition skips the dead side
        if decided is not False:
            if e_pc != tgt[1] or e_rets != m: return fail(f"branchTo epc {hex(e_pc)} != tgt {hex(tgt[1])} or erets {e_rets} != m {m}")
            if not goto_compat(rem, e_frame): return fail(f"branchTo goto_compat failed: rem={rem} != e_frame={e_frame}")
            if not mem_compat(mem, e_mem): return fail("branchTo memcompat")
        if decided is True:
            return True
        return check_node(code_bytes, es, m, pc + 1, rem, fall, mem)
    elif kind == 'jump':
        k = tree[1]
        if len(a) < 1: return fail("jump stack < 1")
        tgt, rem = a[0], a[1:]
        if tgt[0] != 'const': return fail("jump target not const")
        if k >= len(es): return fail("jump k >= len(es)")
        e_pc, e_frame, e_rets, e_mem = es[k]
        if jaune_decode(code_bytes, pc) != ('jump', 0x56, b""): return fail("jump not 0x56")
        if e_pc != tgt[1]: return fail(f"jump epc {hex(e_pc)} != tgt {hex(tgt[1])}")
        if e_rets != m: return fail(f"jump erets {e_rets} != m {m}")
        if not goto_compat(rem, e_frame): return fail(f"jump goto_compat failed: rem={rem} != e_frame={e_frame}")
        if not mem_compat(mem, e_mem): return fail("jump memcompat")
        return True
    elif kind == 'callNext':
        k, f = tree[1], tree[2]
        if len(a) < 1: return fail("callNext stack < 1")
        tgt, rem = a[0], a[1:]
        if tgt[0] != 'const': return fail("callNext target not const")
        shape, seen_shape = f, set()
        while shape[0] == "join_ref":
            if shape[1] in seen_shape: return fail("cyclic continuation shape")
            seen_shape.add(shape[1])
            shape = trees[shape[1]]
        if shape[0] != "dest": return fail("callNext cont not dest")
        if k >= len(es): return fail("callNext k >= len(es)")
        e_pc, e_frame, e_rets, e_mem = es[k]
        if jaune_decode(code_bytes, pc) != ('jump', 0x56, b""): return fail("callNext not 0x56")
        if e_pc != tgt[1]: return fail("callNext epc != tgt")
        if len(rem) < len(e_frame): return fail("callNext len(rem) < len(e_frame)")
        ret_idx = None
        for i, v in enumerate(e_frame):
            if v[0] == 'ret':
                ret_idx = i
                break
        if ret_idx is not None:
            if ret_idx >= len(rem) or rem[ret_idx][0] != 'const':
                return fail("callNext ret_idx not const in rem")
            r = rem[ret_idx][1]
            if not call_compat(r, rem, e_frame):
                return fail("callNext call_compat failed")
            nxt_a = [('unk',)] * e_rets + rem[len(e_frame):]
            if e_mem: return fail("callee entry declares memory")
            return check_node(code_bytes, es, m, r, nxt_a, f, EMPTY_MEM)
        else:
            return call_compat(0, rem, e_frame)
    elif kind in ('jumpiF', 'jumpiT', 'jumpiTo'):
        # PROBE: decided JUMPI.  Sound only if the abstract condition is a constant that the
        # frame invariant guarantees; the dead side is then unreachable.
        if len(a) < 2: return fail("decided jumpi stack < 2")
        tgt, cond, rem = a[0], a[1], a[2:]
        if pc >= len(code_bytes) or code_bytes[pc] != 0x57: return fail("decided jumpi not 0x57")
        if cond[0] != 'const': return fail("decided jumpi condition not const")
        if kind == 'jumpiF':
            if cond[1] != 0: return fail("jumpiF with nonzero condition")
            return check_node(code_bytes, es, m, pc + 1, rem, tree[1], mem)
        if cond[1] == 0: return fail("jumpiT/To with zero condition")
        if tgt[0] != 'const': return fail("decided jumpi target not const")
        if kind == 'jumpiT':
            return check_node(code_bytes, es, m, tgt[1], rem, tree[1], mem)
        k = tree[1]
        if k >= len(es): return fail("jumpiTo k >= len(es)")
        e_pc, e_frame, e_rets, e_mem = es[k]
        if e_pc != tgt[1] or e_rets != m: return fail("jumpiTo entry mismatch")
        if not goto_compat(rem, e_frame): return fail("jumpiTo goto_compat")
        if not mem_compat(mem, e_mem): return fail("jumpiTo memcompat")
        return True
    elif kind == 'ret':
        if len(a) < 1: return fail("ret stack < 1")
        if a[0][0] != 'ret': return fail("ret top not ret")
        rem = a[1:]
        if jaune_decode(code_bytes, pc) != ('jump', 0x56, b""): return fail("ret not 0x56")
        return len(rem) == m
    elif kind == 'undefined':
        return jaune_decode(code_bytes, pc) is None
    else:
        return False

# Run self-check on all successfully built entries
self_check_passed = True
checked_entries_count = 0
for e_idx in sorted(trees.keys()):
    epc, ef, er, emem = entries[e_idx]
    debug_entry = False
    v = check_node(code, entries, er, epc, list(ef), trees[e_idx], emem)
    if not v:
        self_check_passed = False
        print(f"Self-check FAILED on entry {e_idx} (pc 0x{epc:04x})", file=sys.stderr)
    else:
        checked_entries_count += 1

if not self_check_passed:
    write_probe("selfcheck-fail")
    print("Self-check mirror rejected! Exiting non-zero.", file=sys.stderr)
    sys.exit(1)

# 8. Lean Code Generation (Basic Block Decomposition)
def op_to_lean_reg(op: int) -> str:
    if op in LEAN_REG:
        return LEAN_REG[op]
    elif 0x80 <= op <= 0x8f:
        return f".plain (.dup {op - 0x80})"
    elif 0x90 <= op <= 0x9f:
        return f".plain (.swap {op - 0x90})"
    elif op == 0x58 and MEMRET:
        return ".plain .pc"
    else:
        raise ValueError(f"Unknown regular opcode 0x{op:02x}")

# Decompose trees into definitions per basic block (ends at dest, branch, jump, callNext, ret, last)
lean_defs: List[Tuple[str, str]] = [] # (name, body)
def_memo: Dict[Tuple[int, int], str] = {} # (pc, entry_idx) -> def_name
def_variants: Dict[Tuple[int, int], List[Tuple[Any, str]]] = {}
probe_def_variants = [0]

def render_sfunc(t: Any, entry_idx: int, run: int = 0) -> str:
    """One SFunc node as Lean syntax: inlines a straight-line `.next`/`.dest` run and refers to
    any `.dest`/join-reference or `.branch`-child boundary by its `emit_block`-memoized name
    (never inlining a named boundary's own body), so the result only ever references names
    already written to `Cert.lean` -- safe to use standalone, without minting a new top-level
    `def` (`split_entry_plan` uses this for a piece boundary that falls inside a run rather than
    exactly at one of those boundaries).  With `--max-run N` (registry option `"max_run": N`) a
    run that reaches N inlined nodes names its remaining `.next` tail as its own block, so no
    term nests deeper than N; the named definition unfolds to the same tree."""
    k = t[0]
    if k == 'join_ref':
        target_k = t[1]
        return f"t_{entries[target_k][0]:04x}_c{target_k}"
    elif k == 'next' and t[1][0] == 0x58:  # PC at the node's pc
        sub = t[2]
        if sub[0] in ('dest', 'join_ref') or run_ends(sub, run):
            return f"(.pcAt 0x{t[3]:x} {emit_block(sub, entry_idx)})"
        return f"(.pcAt 0x{t[3]:x} {render_sfunc(sub, entry_idx, run + 1)})"
    elif k == 'next':
        op, d = t[1]
        sub = t[2]
        if 0x5f <= op <= 0x7f:
            hex_list = ", ".join(f"0x{b:02x}" for b in d)
            op_str = f".push [{hex_list}] (by decide)"
        else:
            op_str = op_to_lean_reg(op)

        # If next instruction is JUMPDEST or join_ref, branch to new block def
        if sub[0] in ('dest', 'join_ref') or run_ends(sub, run):
            child_name = emit_block(sub, entry_idx)
            return f"(.next ({op_str}) {child_name})"
        else:
            return f"(.next ({op_str}) {render_sfunc(sub, entry_idx, run + 1)})"
    elif k == 'dest':
        sub = t[1]
        if sub[0] in ('dest', 'join_ref'):
            child_name = emit_block(sub, entry_idx)
            return f"(.dest {child_name})"
        else:
            return f"(.dest {render_sfunc(sub, entry_idx)})"
    elif k == 'branch':
        fall, taken = t[1], t[2]
        fall_name = emit_block(fall, entry_idx)
        taken_name = emit_block(taken, entry_idx)
        return f"(.branch {fall_name} {taken_name})"
    elif k == 'branchTo':
        fall_name = emit_block(t[1], entry_idx)
        return f"(.branchTo {fall_name} {t[2]})"
    elif k == 'last':
        op = t[1]
        last_map = {0x00: ".last .stop", 0xf3: ".last .return_", 0xfd: ".last .revert", 0xff: ".last .selfdestruct"}
        return f"({last_map[op]})"
    elif k == 'jump':
        target_k = t[1]
        return f"(.jump {target_k})"
    elif k == 'callNext':
        target_k = t[1]
        cont = t[2]
        cont_name = emit_block(cont, entry_idx)
        return f"(.callNext {target_k} {cont_name})"
    elif k == 'ret':
        return ".ret"
    elif k == 'undefined':
        return ".undefined"
    elif k == 'jumpiF':  # decided JUMPI, condition 0: the taken side is dead
        return f"(.branch {emit_block(t[1], entry_idx)} .undefined)"
    elif k == 'jumpiT':  # decided JUMPI, nonzero condition: the fall-through is dead
        return f"(.branch .undefined {emit_block(t[1], entry_idx)})"
    elif k == 'jumpiTo':
        return f"(.branchTo .undefined {t[1]})"
    else:
        raise ValueError(f"Unknown kind {k}")


def run_ends(sub: Any, run: int) -> bool:
    """`--max-run`: the inlined run has reached its bound and continues with another `.next`."""
    return args.max_run is not None and run + 1 >= args.max_run and sub[0] == 'next'


def emit_block(tree: Any, entry_idx: int) -> str:
    kind = tree[0]
    if kind == 'join_ref':
        target_k = tree[1]
        return f"t_{entries[target_k][0]:04x}_c{target_k}"

    cur_pc = tree[-1]
    key = (cur_pc, entry_idx)
    if key in def_memo:
        # PROBE: the canonical memo assumes one tree per (pc, entry); with unrolling a pc can carry
        # several distinct trees in one entry, which get suffixed names.
        for (t0, nm) in def_variants[key]:
            if t0 is tree or t0 == tree:
                return nm
        def_name = f"t_{cur_pc:04x}_c{entry_idx}_{len(def_variants[key])}"
        def_variants[key].append((tree, def_name))
        probe_def_variants[0] += 1
    else:
        def_name = f"t_{cur_pc:04x}_c{entry_idx}"
        def_memo[key] = def_name
        def_variants[key] = [(tree, def_name)]

    body = render_sfunc(tree, entry_idx)
    lean_defs.append((def_name, body))
    return def_name

# Emit definitions for all built entries
entry_def_names: Dict[int, str] = {}
for e_idx in sorted(trees.keys()):
    entry_def_names[e_idx] = emit_block(trees[e_idx], e_idx)

# Generate Cert.lean
lean_lines = []
lean_lines.append("import Blanc.Lift.CheckMem" if MEMRET else "import Blanc.Lift.Check")
if args.code_import is not None:
    lean_lines.append(f"import {args.code_import}")
lean_lines.append("")
lean_lines.append(f"/-! {args.header} -/")
lean_lines.append("")
lean_lines.append(f"namespace {args.namespace}")
lean_lines.append("")
lean_lines.append("open Jaune Blanc.Lift")
lean_lines.append("")
lean_lines.append(f"-- Code: {len(code)} bytes, SHA-256: {actual_sha256}")


def byte_lines(data: bytes) -> List[str]:
    """Code bytes, 16 per line."""
    out = []
    for i in range(0, len(data), 16):
        chunk = data[i : i + 16]
        hex_chunk = ", ".join(f"0x{b:02x}" for b in chunk)
        comma = "," if i + 16 < len(data) else ""
        out.append(f"  {hex_chunk}{comma}")
    return out


def code_data_lines(*, force_literal: bool = False) -> List[str]:
    """The canonical runtime-byte definitions (`codeChunk*` chunks, then `code`).

    With a canonical reference this is the single alias line, unless the caller
    asks for the literal bytes: the shared data module owns them, and the
    certificate only imports it.
    """
    lines = []
    if args.code_ref is not None and not force_literal:
        lines.append(f"def code : ByteArray := {args.code_ref}")
    elif len(code) <= CODE_LITERAL_MAX:
        lines.append("def code : ByteArray := ⟨#[")
        lines.extend(byte_lines(code))
        lines.append("]⟩")
    else:
        # One literal of this length exceeds Lean's elaboration recursion depth, so the
        # bytes are list chunks joined by `++` (definitionally `code.data.toList`).
        names = []
        for c, i in enumerate(range(0, len(code), CODE_CHUNK)):
            name = f"codeChunk{c}"
            names.append(name)
            lines.append(f"def {name} : List UInt8 := [")
            lines.extend(byte_lines(code[i : i + CODE_CHUNK]))
            lines.append("]")
            lines.append("")
        lines.append(f"def code : ByteArray := ⟨({' ++ '.join(names)}).toArray⟩")
    return lines


if not args.omit_code_def:
    lean_lines.extend(code_data_lines())
lean_lines.append("")

# Emit definitions in topological dependency order (defs appear before use)
def_dict = {name: body for name, body in lean_defs}
dep_graph: Dict[str, Set[str]] = {name: set() for name in def_dict}
for name, body in lean_defs:
    refs = re.findall(r"t_[0-9a-f]{4}_c\d+(?:_\d+)?", body)
    for ref in refs:
        if ref in def_dict and ref != name:
            dep_graph[name].add(ref)

sorted_defs: List[Tuple[str, str]] = []
visited_defs: Set[str] = set()
visiting_defs: Set[str] = set()

def visit_def(dname: str):
    if dname in visited_defs:
        return
    if dname in visiting_defs:
        raise RuntimeError(f"Cyclic dependency in Lean definitions: {dname}")
    visiting_defs.add(dname)
    for dep in sorted(dep_graph[dname]):
        visit_def(dep)
    visiting_defs.remove(dname)
    visited_defs.add(dname)
    sorted_defs.append((dname, def_dict[dname]))

for name, _ in lean_defs:
    visit_def(name)

for name, body in sorted_defs:
    lean_lines.append(f"def {name} : SFunc := {body}")
lean_lines.append("")

# Generate def cert : Cert
cert_entries_lines = []
for i, (epc, eframe, erets, emem) in enumerate(entries):
    frame_vals = []
    for v in eframe:
        if v[0] == 'unk':
            frame_vals.append(".unk")
        elif v[0] == 'ret':
            frame_vals.append(".ret")
        elif v[0] == 'const':
            frame_vals.append(f"(.const (Nat.toU256 0x{v[1]:x}))")
    frame_str = "[" + ", ".join(frame_vals) + "]"
    t_name = entry_def_names[i]
    cert_entries_lines.append(f"  (⟨0x{epc:x}, {frame_str}, {erets}⟩, {t_name})")


def list_def(name: str, ty: str, items: List[str]) -> List[str]:
    """`def name : ty := [items]`.  Above CERT_LIST_MAX items one list literal exceeds the
    elaborator's recursion depth, so the list is CERT_LIST_CHUNK-item chunks joined by `++`
    (every registered certificate up to 211 entries keeps the single literal)."""
    if len(items) <= CERT_LIST_MAX:
        return [f"def {name} : {ty} := [", ",\n".join(items), "]", ""]
    out, names = [], []
    for c, i in enumerate(range(0, len(items), CERT_LIST_CHUNK)):
        names.append(f"{name}Chunk{c}")
        out += [f"def {names[-1]} : {ty} := [", ",\n".join(items[i:i + CERT_LIST_CHUNK]), "]", ""]
    out += [f"def {name} : {ty} :=", "  " + " ++\n  ".join(names), ""]
    return out


lean_lines += list_def("cert", "Cert", cert_entries_lines)
if MEMRET:
    # The declared memory map of each entry, parallel to `cert` (`Cert.checkM`).
    def _mem_lean(emem):
        return "[" + ", ".join(f"(0x{o:x}, " + (".ret" if v[0] == 'ret' else f"(.const (Nat.toU256 0x{v[1]:x}))") + ")" for o, v in emem) + "]"
    lean_lines += list_def("mems", "List MemMap", [f"  {_mem_lean(e[3])}" for e in entries])
lean_lines.append(f"end {args.namespace}")
lean_lines.append("")

lean_file = args.cert_out
lean_file.parent.mkdir(parents=True, exist_ok=True)
lean_file.write_text("\n".join(lean_lines))

if args.code_out is not None:
    data_lines = []
    data_lines.append(f"/-! {args.code_header} -/")
    data_lines.append("")
    data_lines.append(f"namespace {args.namespace}")
    data_lines.append("")
    data_lines.append(f"-- Code: {len(code)} bytes, SHA-256: {actual_sha256}")
    data_lines.extend(code_data_lines(force_literal=True))
    data_lines.append("")
    data_lines.append(f"end {args.namespace}")
    data_lines.append("")
    args.code_out.parent.mkdir(parents=True, exist_ok=True)
    args.code_out.write_text("\n".join(data_lines))

# 9. Generate cert.json and cfg.json
def tree_to_json(t: Any) -> Dict[str, Any]:
    kind = t[0]
    if kind == 'join_ref':
        return {"kind": "join", "pc": t[2], "target_entry": t[1]}
    elif kind == 'next':
        op, d = t[1]
        return {"kind": "next", "pc": t[3], "op": hex(op), "data": d.hex(), "sub": tree_to_json(t[2])}
    elif kind == 'last':
        return {"kind": "last", "pc": t[2], "op": hex(t[1])}
    elif kind == 'dest':
        return {"kind": "dest", "pc": t[2], "sub": tree_to_json(t[1])}
    elif kind == 'branch':
        return {"kind": "branch", "pc": t[3], "fall": tree_to_json(t[1]), "taken": tree_to_json(t[2])}
    elif kind == 'branchTo':
        return {"kind": "branchTo", "pc": t[3], "fall": tree_to_json(t[1]), "target_entry": t[2]}
    elif kind == 'jump':
        return {"kind": "jump", "pc": t[2], "target_entry": t[1]}
    elif kind == 'callNext':
        return {"kind": "callNext", "pc": t[3], "target_entry": t[1], "continuation": tree_to_json(t[2])}
    elif kind == 'ret':
        return {"kind": "ret", "pc": t[1]}
    elif kind == 'undefined':
        return {"kind": "undefined", "pc": t[1]}
    elif kind in ('jumpiF', 'jumpiT'):
        return {"kind": kind, "pc": t[2], "sub": tree_to_json(t[1])}
    elif kind == 'jumpiTo':
        return {"kind": kind, "pc": t[2], "target_entry": t[1]}
    else:
        return {"kind": "unknown"}

def count_tree_nodes(t: Any) -> int:
    kind = t[0]
    if kind == 'join_ref':
        return 1
    elif kind == 'next':
        return 1 + count_tree_nodes(t[2])
    elif kind == 'dest':
        return 1 + count_tree_nodes(t[1])
    elif kind == 'branch':
        return 1 + count_tree_nodes(t[1]) + count_tree_nodes(t[2])
    elif kind == 'branchTo':
        return 1 + count_tree_nodes(t[1])
    elif kind == 'jump':
        return 1
    elif kind == 'callNext':
        return 1 + count_tree_nodes(t[2])
    elif kind in ('jumpiF', 'jumpiT'):
        return 1 + count_tree_nodes(t[1])
    elif kind in ('last', 'ret', 'undefined'):
        return 1
    return 1

entry_node_counts = {i: count_tree_nodes(trees[i]) for i in sorted(trees.keys())}
total_nodes = sum(entry_node_counts.values())

json_entries = []
for i, (epc, eframe, erets, emem) in enumerate(entries):
    json_entries.append({
        "index": i,
        "pc": hex(epc),
        "frame": [v[0] if v[0] != 'const' else f"const(0x{v[1]:x})" for v in eframe],
        "rets": erets,
        "mem": [[hex(o), v[0] if v[0] != 'const' else f"const(0x{v[1]:x})"] for o, v in emem],
        "role": entry_roles.get(i, "goto"),
        "node_count": entry_node_counts.get(i, 0),
        "status": "verified" if i in trees else "rejected"
    })

json_trees = {str(i): tree_to_json(trees[i]) for i in sorted(trees.keys())}

# Deduplicate loops and external calls for clean static counts
distinct_back_edges: Dict[int, Dict[str, Any]] = {}
for b in back_edges:
    if b["pc"] not in distinct_back_edges:
        distinct_back_edges[b["pc"]] = b

distinct_calls: Dict[int, Dict[str, Any]] = {}
for c in external_calls:
    if c["pc"] not in distinct_calls:
        distinct_calls[c["pc"]] = c

json_data = {
    "code_length": len(code),
    "code_sha256": actual_sha256,
    "total_entries": len(entries),
    "total_nodes": total_nodes,
    "entries": json_entries,
    "trees": json_trees,
    "call_sites": [{"pc": hex(c[0]), "callee_entry": c[1], "continuation_pc": hex(c[2])} for c in call_sites],
    "return_sites": [{"pc": hex(r[0]), "entry": r[1], "rets": r[2]} for r in return_sites],
    "back_edges": [{"pc": hex(b["pc"]), "kind": b["kind"], "target_entry": b["target_entry"], "target_pc": hex(b["target_pc"])} for b in distinct_back_edges.values()],
    "external_calls": [{"pc": hex(c["pc"]), "type": c["type"], "target": c["target"], "entry": c["entry_idx"]} for c in distinct_calls.values()],
    "rejections": rejections
}

if RETAIN_CONSTANTS and out_dir is not None:
    json_data["producer_options"] = {"retain_constants": sorted(RETAIN_CONSTANTS)}
    # Diagnostic provenance only: preserve every abstract incoming stack from
    # the existing pre-pass, including unknown/conflicting incoming cells.
    json_data["pre_incoming_frames"] = {
        hex(pc): [{"source_pc": hex(src), "kind": kind,
                   "frame": [v[0] if v[0] != 'const' else f"const(0x{v[1]:x})" for v in frame]}
                  for src, kind, (frame, _mem) in edges]
        for pc, edges in sorted(pre_incoming_edges.items())
    }

if out_dir is not None:
    # Compact JSON keeps the diagnostic within git/tool limits.
    (out_dir / "cert.json").write_text(json.dumps(json_data))

# Emit out/cfg.json: reachability per entry and containing entry per instruction PC
cfg_reaches: Dict[int, Set[int]] = {i: set() for i in range(len(entries))}
cfg_staticcall: Dict[str, int] = {}
cfg_jump: Dict[str, int] = {}
cfg_jumpi: Dict[str, int] = {}
cfg_pc_to_entry: Dict[str, int] = {}

for e_idx in sorted(trees.keys()):
    def walk_cfg(t: Any):
        kind = t[0]
        if kind == 'join_ref':
            target_k = t[1]
            cfg_reaches[e_idx].add(target_k)
            return
        elif kind == 'next':
            op, d = t[1]
            pc = t[3]
            if op == 0xfa: # STATICCALL
                hex_str = f"0x{pc:04x}"
                cfg_staticcall[hex_str] = e_idx
                cfg_pc_to_entry[hex_str] = e_idx
                if hex(pc) != hex_str:
                    cfg_staticcall[hex(pc)] = e_idx
                    cfg_pc_to_entry[hex(pc)] = e_idx
            walk_cfg(t[2])
        elif kind == 'dest':
            walk_cfg(t[1])
        elif kind == 'branch':
            pc = t[3] # JUMPI
            hex_str = f"0x{pc:04x}"
            cfg_jumpi[hex_str] = e_idx
            cfg_pc_to_entry[hex_str] = e_idx
            if hex(pc) != hex_str:
                cfg_jumpi[hex(pc)] = e_idx
                cfg_pc_to_entry[hex(pc)] = e_idx
            walk_cfg(t[1])
            walk_cfg(t[2])
        elif kind == 'branchTo':
            pc = t[3] # JUMPI
            hex_str = f"0x{pc:04x}"
            cfg_jumpi[hex_str] = e_idx
            cfg_pc_to_entry[hex_str] = e_idx
            if hex(pc) != hex_str:
                cfg_jumpi[hex(pc)] = e_idx
                cfg_pc_to_entry[hex(pc)] = e_idx
            target_k = t[2]
            cfg_reaches[e_idx].add(target_k)
            walk_cfg(t[1])
        elif kind == 'jump':
            pc = t[2] # JUMP
            hex_str = f"0x{pc:04x}"
            cfg_jump[hex_str] = e_idx
            cfg_pc_to_entry[hex_str] = e_idx
            if hex(pc) != hex_str:
                cfg_jump[hex(pc)] = e_idx
                cfg_pc_to_entry[hex(pc)] = e_idx
            target_k = t[1]
            cfg_reaches[e_idx].add(target_k)
        elif kind == 'callNext':
            pc = t[3] # JUMP
            hex_str = f"0x{pc:04x}"
            cfg_jump[hex_str] = e_idx
            cfg_pc_to_entry[hex_str] = e_idx
            if hex(pc) != hex_str:
                cfg_jump[hex(pc)] = e_idx
                cfg_pc_to_entry[hex(pc)] = e_idx
            target_k = t[1]
            cfg_reaches[e_idx].add(target_k)
            walk_cfg(t[2])
        elif kind == 'ret':
            pc = t[1] # JUMP
            hex_str = f"0x{pc:04x}"
            cfg_jump[hex_str] = e_idx
            cfg_pc_to_entry[hex_str] = e_idx
            if hex(pc) != hex_str:
                cfg_jump[hex(pc)] = e_idx
                cfg_pc_to_entry[hex(pc)] = e_idx
        elif kind in ('jumpiF', 'jumpiT'):
            walk_cfg(t[1])
        elif kind == 'jumpiTo':
            cfg_reaches[e_idx].add(t[1])
        elif kind in ('last', 'undefined'):
            pass

    walk_cfg(trees[e_idx])

cfg_data = {
    "entry_reaches": {str(i): sorted(list(cfg_reaches[i])) for i in sorted(trees.keys())},
    "entries": {
        str(i): {
            "index": i,
            "pc": f"0x{entries[i][0]:04x}",
            "role": entry_roles.get(i, "goto"),
            "reaches": sorted(list(cfg_reaches[i]))
        }
        for i in sorted(trees.keys())
    },
    "staticcall_pcs": cfg_staticcall,
    "jump_pcs": cfg_jump,
    "jumpi_pcs": cfg_jumpi,
    "pc_to_entry": cfg_pc_to_entry
}
if out_dir is not None:
    (out_dir / "cfg.json").write_text(json.dumps(cfg_data, indent=2))


# 10. Per-entry Check.lean: each entry is one kernel decision over trie-backed code
# reads (`Blanc/Lift/CheckFast.lean`), assembled into `cert_check`.
def inst_starts(bs: bytes) -> List[bool]:
    """`instStarts` (Jaune `Jaune/Machine.lean`): true at an instruction start, false on
    PUSH immediate bytes."""
    out, skip = [], 0
    for b in bs:
        if skip:
            out.append(False); skip -= 1
        else:
            out.append(True); skip = b - 0x5f if 0x60 <= b <= 0x7f else 0
    return out


def literal_tries_lines(depth: int) -> List[str]:
    """The code tries as data: depth-8 subtrees as definitions, the top levels over them, and
    kernel checks (`kernel_rfl`) that the data is `LTrie.ofList` of the code.  Each
    per-entry decision then unfolds data instead of rebuilding the tries (about 1 s each)."""
    sub = min(8, depth)
    width = 1 << sub
    top = depth - sub

    def leaf_tree(vals, d, fmt):
        if d == 0:
            v = vals[0] if vals else None
            return "(.leaf none)" if v is None else f"(.leaf (some {fmt(v)}))"
        h = 1 << (d - 1)
        return f"(.node {leaf_tree(vals[:h], d - 1, fmt)} {leaf_tree(vals[h:], d - 1, fmt)})"

    out: List[str] = []
    for name, ty, vals, fmt, src in (
            ("bytesTrie", "UInt8", list(code), str, "code.data.toList"),
            ("startsTrie", "Bool", inst_starts(code), lambda b: "true" if b else "false", "instStarts code")):
        chunks = [vals[i * width:(i + 1) * width] for i in range(1 << top)]
        for i, ch in enumerate(chunks):
            if ch:
                out.append(f"def {name}_{i} : LTrie {ty} :=\n  {leaf_tree(ch, sub, fmt)}")
            else:
                out.append(f"def {name}_{i} : LTrie {ty} := LTrie.ofList {sub} []")
            out.append("")

        def top_tree(lo, d):
            if d == 0:
                return f"{name}_{lo}"
            h = 1 << (d - 1)
            return f"(.node {top_tree(lo, d - 1)} {top_tree(lo + h, d - 1)})"
        out += [f"def {name} : LTrie {ty} := {top_tree(0, top)}", ""]
        if args.check_trie_build:
            # One left-to-right pass checks the data and the length bound together
            # (`LTrie.build_eq`); the public equality is unchanged.
            out += [
                f"private theorem {name}_build : LTrie.build {depth} ({src}) = ({name}, []) := by",
                "  kernel_rfl", "",
                f"theorem {name}_eq : {name} = LTrie.ofList {depth} ({src}) :=",
                f"  LTrie.eq_ofList_of_build {name}_build", "",
            ]
            continue
        if depth < 15:
            proof = "  kernel_rfl"
        else:
            # Cut large tries into subtrees with at most 8192 populated leaves.
            # Keep a short final region whole, avoiding a separate empty-tail
            # proof, then assemble the unchanged equality by congruence.
            def subtree_proof(lo: int, d: int, source: str) -> str:
                if min(1 << (d + sub), max(0, len(vals) - lo * width)) <= 8192:
                    lemma = f"{name}_eq_part_{lo}"
                    out.extend([
                        f"private theorem {lemma} : {top_tree(lo, d)} =",
                        f"    LTrie.ofList {d + sub} ({source}) := by",
                        "  kernel_rfl", "",
                    ])
                    return lemma
                half = 1 << (d - 1)
                left = subtree_proof(lo, d - 1, f"({source}).take (2 ^ {d + sub - 1})")
                right = subtree_proof(lo + half, d - 1, f"({source}).drop (2 ^ {d + sub - 1})")
                return f"(congrArg₂ LTrie.node {left} {right})"
            proof = f"  exact {subtree_proof(0, top, src)}"
        out += [f"theorem {name}_eq : {name} = LTrie.ofList {depth} ({src}) := by", proof, ""]
    out += [
        f"def codeTries : CodeTries code {depth} :=",
        f"  CodeTries.ofData code {depth} bytesTrie startsTrie bytesTrie_eq startsTrie_eq",
        ("    (LTrie.length_le_of_build bytesTrie_build) (LTrie.length_le_of_build startsTrie_build)"
         if args.check_trie_build else "    (by decide +kernel) (by decide +kernel)"),
        "",
    ]
    return out


def standalone_tries_source() -> str:
    """Checked literal payloads for a handwritten checker, without regenerating its proofs."""
    depth = max(1, (len(code) - 1).bit_length())
    ns = args.namespace
    lines = [
        f"import {ns}.Cert",
        "import Blanc.Lift.CodeTriesData",
        "import Blanc.ConcreteRun",
        "",
        f"/-! {args.tries_header}",
        "Literal byte and instruction-start tries, checked against the pinned code. -/",
        "",
        f"namespace {ns}.TrieData",
        "",
        "open Jaune",
        "",
    ] + literal_tries_lines(depth)
    return "\n".join(lines + [f"end {ns}.TrieData", ""])


# Kernel-decision node budget for `--check-split-nodes`/registry `check.split_nodes`: a
# `decide +kernel` over roughly this many SFunc tree nodes peaks under the ~4 GiB host
# admission norm (the frame-4 precedent measured ~900 steps per decision at that peak,
# 2026-09-27).  An entry above this many nodes is split at unknown-condition branches
# (`checkNodeT`'s own `.branch` equation, `Blanc/Lift/CheckFast.lean`: the byte check and
# both sub-tree checks) into pieces at or below this size, each its own kernel decision,
# instead of one whole-tree decision.
CHECK_SPLIT_NODE_BUDGET = 1000


def aval_lean(v: Tuple[Any, ...]) -> str:
    """One abstract stack value (`step_inst`/`step_full`'s tuple form) as Lean `AVal` syntax."""
    if v[0] == 'unk':
        return ".unk"
    elif v[0] == 'ret':
        return ".ret"
    elif v[0] == 'const':
        return f"(.const (Nat.toU256 0x{v[1]:x}))"
    raise ValueError(f"unknown AVal {v}")


def stack_lean(st: List[Tuple[Any, ...]]) -> str:
    return "[" + ", ".join(aval_lean(v) for v in st) + "]"


def ninst_lean(op: int, d: bytes) -> str:
    """One instruction as a Lean `Ninst` literal (matches `render_sfunc`'s own `.next` rendering
    of the same instruction, so a fact about it applies to the connector's real def body)."""
    if 0x5f <= op <= 0x7f:
        hex_list = ", ".join(f"0x{b:02x}" for b in d)
        return f".push [{hex_list}] (by decide)"
    return op_to_lean_reg(op)


class SplitNode:
    """One node of a `split_entry_plan` result.  `kind == 'piece'`: `sfunc` is the SFunc
    expression text (a name, if `named`, or `render_sfunc` literal text otherwise) to be decided
    on its own; `pc`/`st` are its goal's pc/stack.  `kind == 'step'`: `sfunc` is a pre-existing
    named `def` (from `Cert.lean`) that must be unfolded to reach its `children` (1, from a
    `.dest`/join-ref crossing reached partway through a run, or 2, from a `.branch`); `pc`/`st`
    are the pc/stack *at that named def's own start* (not at its children); and `hints` are
    `absNinst instr frame = some frame'` facts (`decide`-proved, one per `.next` step of that
    run) that let `simp` collapse each step's `match absNinst ... with` without unfolding
    `ninstTransfer`/`regularTransfer` itself across the whole entry (unfolding `absNinst` bare,
    with no fact to short-circuit its `match`, left `simp` making no progress and hitting
    `maxRecDepth`; a fully-reduced `show` target hit the same limit reducing `LTrie.get?`/
    `codeTries.bytes` through the elaborator's own `isDefEq`, which `decide +kernel`'s kernel-level
    evaluation does not: hence `simp`, primed by one concrete fact per step, plus the structural
    unfolding lemmas for `Ninst.size`/`Ninst.pcFree`/`Ninst.toBytes`/`bytesAtT`/`LTrie.get?`)."""
    __slots__ = ("kind", "sfunc", "pc", "st", "children", "hints")

    def __init__(self, kind: str, sfunc: str, pc: int, st: List[Tuple[Any, ...]],
                 children: Tuple["SplitNode", ...] = (),
                 hints: Optional[List[str]] = None) -> None:
        self.kind = kind
        self.sfunc = sfunc
        self.pc = pc
        self.st = st
        self.children = children
        self.hints = hints if hints is not None else []


def split_entry_plan(entry_idx: int, threshold: int) -> SplitNode:
    """Recursively split entry `entry_idx`'s tree at unknown-condition `.branch` nodes -- the
    only splitting axiom, `checkNodeT`'s own `.branch` equation -- into pieces of at
    most `threshold` tree nodes each, returned as a `SplitNode` tree (root first).

    A piece's SFunc argument is either an *existing* named sub-`def` the generator's own
    `emit_block`/`render_sfunc` pass already wrote into `Cert.lean` (a branch's fall/taken side,
    or a `.dest`/join-reference boundary) -- reused via `emit_block`'s `(pc, entry)` memo, never
    minting a new top-level definition there -- or, when a piece boundary falls strictly inside
    a straight-line `.next`/`.dest` run that was never separately named (i.e. between two such
    boundaries), the literal SFunc expression text from `render_sfunc`, which itself only ever
    refers to *existing* names for any further boundary it contains.  Either way nothing
    references a name absent from the already-written `Cert.lean`.

    Every `'step'` node gets its own small theorem (`check_source` below): one `simp only` call
    scoped to that one connector's own name, its per-instruction `absNinst` facts (`hints`), the
    structural unfolding lemmas, and its 1-2 already-proven children, followed by `decide` on
    whatever small byte/trie boolean algebra remains (never a child's own, larger, subtree, since
    each child was already rewritten to `true`).  This keeps every individual tactic call bounded
    to one connector's own (basic-block-length) run, regardless of how many steps the whole entry
    needs in total -- so nothing keyed on the entry's overall size (`simp`'s internal recursion,
    or a `decide +kernel` spanning the whole tree) ever recurs: a single `simp only [<every
    connector and piece>]` call over the *whole* entry hit Lean's `maxRecDepth`, which this
    contract may not raise.

    Raises if a subtree above the threshold cannot be reduced further -- a decided-condition
    branch, or a terminal node with no branch beneath it -- which no currently registered
    contract hits (`--fold`/`--decide-jumpi` are off for every split-enabled certificate, so
    every genuine `.branch` node's condition is `.unk`)."""
    depth = max(1, (len(code) - 1).bit_length())
    epc, eframe, _erets, _emem = entries[entry_idx]

    def too_big_to_split(tree: Any, st: List[Tuple[Any, ...]]) -> bool:
        kind = tree[0]
        return kind != 'next' and kind != 'dest' and not (kind == 'branch' and st[1][0] != 'const')

    def open_named(tree: Any, pc: int, st: List[Tuple[Any, ...]]) -> SplitNode:
        """`tree` occurs here as an *existing* named boundary (entry root, a `.dest`/join-ref
        crossing, or a branch child): decide whether it is small enough to be a piece as-is, or
        must be opened and walked further."""
        size = count_tree_nodes(tree)
        if size <= threshold:
            return SplitNode('piece', emit_block(tree, entry_idx), pc, list(st))
        if too_big_to_split(tree, st):
            raise RuntimeError(
                f"entry {entry_idx}: node at pc 0x{pc:x} ({tree[0]}) has {size} nodes > "
                f"{threshold} and cannot be split further (no unknown-condition branch)")
        name = emit_block(tree, entry_idx)
        return descend(tree, pc, st, name, pc, list(st), [])

    def descend(tree: Any, pc: int, st: List[Tuple[Any, ...]], name: str,
                start_pc: int, start_st: List[Tuple[Any, ...]], hints: List[str]) -> SplitNode:
        """Walk purely through `.next`/`.dest` steps of `tree` (no new naming -- each connector's
        own step theorem lets `simp` walk these via `checkNodeT`'s equations, primed with one
        `absNinst` hint per `.next` step in `hints`) until a piece boundary (size <= threshold)
        or a genuine named boundary is reached.  `name`/`start_pc`/`start_st` are the enclosing
        connector's own def name and starting pc/stack, carried through unchanged: a `'step'`
        node's goal is stated at its *own* start, not mid-walk."""
        size = count_tree_nodes(tree)
        kind = tree[0]
        if size <= threshold:
            return SplitNode('piece', render_sfunc(tree, entry_idx), pc, list(st))
        if too_big_to_split(tree, st):
            raise RuntimeError(
                f"entry {entry_idx}: node at pc 0x{pc:x} ({kind}) has {size} nodes > "
                f"{threshold} and cannot be split further (no unknown-condition branch)")
        if kind == 'next':
            op, d = tree[1]
            sub = tree[2]
            npc = pc + inst_map[pc][1]
            nxt_st, _ = step_full(op, d, list(st), EMPTY_MEM, pc)
            hint = (f"show absNinst ({ninst_lean(op, d)}) {stack_lean(st)} = "
                    f"some {stack_lean(nxt_st)} from by decide")
            next_hints = hints + [hint]
            if sub[0] in ('dest', 'join_ref'):
                child = open_named(sub, npc, nxt_st)
                return SplitNode('step', name, start_pc, start_st, (child,), next_hints)
            return descend(sub, npc, nxt_st, name, start_pc, start_st, next_hints)
        elif kind == 'dest':
            sub = tree[1]
            if sub[0] in ('dest', 'join_ref'):
                child = open_named(sub, pc + 1, st)
                return SplitNode('step', name, start_pc, start_st, (child,), hints)
            return descend(sub, pc + 1, st, name, start_pc, start_st, hints)
        else:  # kind == 'branch', unknown condition (too_big_to_split already ruled out 'const')
            tgt = st[0]
            rem = st[2:]
            toNat_hint = (f"show (Nat.toU256 0x{tgt[1]:x}).toNat = 0x{tgt[1]:x} "
                          f"from by decide")
            fall_child = open_named(tree[1], pc + 1, rem)
            taken_child = open_named(tree[2], tgt[1], rem)
            return SplitNode('step', name, start_pc, start_st, (fall_child, taken_child),
                              hints + [toNat_hint])

    return open_named(trees[entry_idx], epc, list(eframe))


QUALIFIED_NAMES = ("codeTries", "code", "cert", "mems")


def qualify_refs(text: str) -> str:
    """--qualified-refs: every reference to the certificate's own `code`, `cert`, `mems` and
    `codeTries` in a generated proof module is written fully qualified (`NS.code`, ...), so the
    statements of two certificates' obligations differ in text as they do in meaning.  Declared
    names (`def codeTries`) and comments are left as they are."""
    ns = args.namespace
    word = re.compile(r"(?<![\w.'])(" + "|".join(QUALIFIED_NAMES) + r")(?![\w'])")
    out, in_comment = [], False
    for line in text.split("\n"):
        if in_comment or line.lstrip().startswith("/-"):
            in_comment = "-/" not in line
            out.append(line)
            continue
        m = re.match(r"^(\s*(?:private\s+)?(?:def|theorem|abbrev)\s+\S+)(.*)$", line)
        head, body = (m.group(1), m.group(2)) if m else ("", line)
        out.append(head + word.sub(lambda w: f"{ns}.{w.group(1)}", body))
    return "\n".join(out)


def check_source() -> Any:
    depth = max(1, (len(code) - 1).bit_length())
    ns = args.namespace
    lines = [
        f"import {ns}.Cert",
        "import Blanc.Lift.CheckFast",
        "",
        f"/-! {args.check_header}",
        "Each entry is decided against trie-backed reads of the exact runtime.",
        "The generic equality rewrites each result to the unchanged Cert.check. -/",
        "",
        f"namespace {ns}",
        "",
        "open Jaune",
        "",
        f"/-- Depth {depth} covers all {len(code)} runtime byte positions. -/",
    ] + (literal_tries_lines(depth) if args.check_literal_tries else [
        f"def codeTries : CodeTries code {depth} :=",
        f"  CodeTries.ofCode code {depth} (by decide +kernel) (by decide +kernel)",
        "",
    ])
    if args.check_literal_tries and args.check_parts < 2:
        lines[2:2] = ["import Blanc.Lift.CodeTriesData", "import Blanc.ConcreteRun"] + (
            ["import Blanc.Lift.CodeTriesBuild"] if args.check_trie_build else [])
    if args.check_ranges:
        return check_source_ranges(lines)
    blocks = []
    for i, line in enumerate(cert_entries_lines):
        m = re.match(r"^  \(⟨(0x[0-9a-f]+), (\[[^\]]*\]), (\d+)⟩, (t_\w+)\)$", line)
        if m is None:
            raise RuntimeError(f"cannot read certificate entry {i}: {line}")
        pc, frame, rets, tree = m.groups()
        if args.check_split_nodes and entry_node_counts.get(i, 0) > args.check_split_nodes:
            root = split_entry_plan(i, args.check_split_nodes)
            block: List[str] = []
            counter = [0]

            def emit_node(node: SplitNode) -> str:
                """Emit `node`'s theorem (children first) and return its name.  A `'piece'` is
                one `decide +kernel`; a `'step'` is one *bounded* `simp only` -- its own
                connector name plus `checkNodeT`'s equations and its 1-2 already-proven
                children -- never the whole entry's connectors and pieces at once."""
                if node.kind == 'piece':
                    thm = f"entry_{i}_piece_{counter[0]}"
                    counter[0] += 1
                    block.extend([
                        f"theorem {thm} :",
                        f"    checkNodeT code {depth} codeTries.bytes (Cert.entries cert) {rets} "
                        f"0x{node.pc:x} {stack_lean(node.st)} {node.sfunc} = true := by",
                        "  decide +kernel",
                        "",
                    ])
                    return thm
                child_names = [emit_node(c) for c in node.children]
                thm = f"entry_{i}_step_{counter[0]}"
                counter[0] += 1
                # The branch-only lemmas (core `Option.none_beq_some` for the two
                # `AVal.jumps?` shortcut facts, and the `Bool` and/or-with-a-known-side
                # cleanup) only apply to a 2-child (`.branch`) step; a 1-child (`.dest`/
                # join-ref crossing) step never produces a `none == some _` or `||`/`&&`
                # term, so including them there is only linter noise.  Lean 4.35's
                # unused-simp-argument linter reported `B256.toNat_toB256_of_lt` and the
                # other six `Bool` identities unused in every step of the registered row.
                branch_only = ([
                    "Bool.and_true", "Bool.or_true", "Option.none_beq_some",
                ] if len(node.children) == 2 else [])
                # The default-simp-set facts these steps used, captured with `simp?` from
                # every split node of the registered row: the step is an explicit
                # `simp only`, so removing a global simp registration cannot change it.
                normal_forms = ["Nat.reduceAdd", "zero_add", "Fin.isValue",
                                "Fin.coe_ofNat_eq_mod", "Nat.one_mod", "Nat.toUInt8_eq",
                                "UInt8.ofNat_one", "UInt8.reduceAdd",
                                "Bool.and_eq_true", "beq_iff_eq"]
                simp_names = ([node.sfunc, "checkNodeT", "AVal.jumps?", "Ninst.size",
                               "Ninst.pcFree", "Ninst.toBytes", "Rinst.toUInt8",
                               "pushToB8L", "bytesAtT",
                               "List.length_cons", "List.length_nil"] + normal_forms +
                              branch_only + node.hints + child_names)
                block.extend([
                    f"theorem {thm} :",
                    f"    checkNodeT code {depth} codeTries.bytes (Cert.entries cert) {rets} "
                    f"0x{node.pc:x} {stack_lean(node.st)} {node.sfunc} = true := by",
                    "  simp only [" + ", ".join(simp_names) + "] <;> decide",
                    "",
                ])
                return thm

            root_ref = emit_node(root)
            block += [
                f"/-- Entry {i} has {entry_node_counts[i]} tree nodes, above the "
                f"`--check-split-nodes {args.check_split_nodes}` budget (`CHECK_SPLIT_NODE_BUDGET`,"
                " scripts/lift/lift.py): split at unknown-condition branches into pieces at or"
                " below the budget, each its own kernel decision, and composed by rewriting with"
                f" the branch lemmas (one small step per connector, `entry_{i}_step_*`) instead of"
                " one whole-tree decision. -/",
                f"theorem entry_{i} :",
                f"    checkNode code (Cert.entries cert) {rets} {pc} {frame} {tree} = true := by",
                "  rw [← checkNodeT_eq codeTries]",
                f"  exact {root_ref}",
                "",
            ]
            blocks.append(block)
            continue
        blocks.append([
            f"theorem entry_{i} :",
            f"    checkNode code (Cert.entries cert) {rets} {pc} {frame} {tree} = true := by",
            "  rw [← checkNodeT_eq codeTries]",
            "  decide +kernel",
            "",
        ])
    n = len(cert_entries_lines)
    # Only a certificate with a split entry (above `--check-split-nodes`) still takes this
    # per-entry layout; every other registered row uses `--check-ranges`.
    assembly = [
        "theorem cert_check : Cert.check code cert = true := by",
        "  unfold Cert.check",
        "  rw [Bool.and_eq_true]",
        "  refine ⟨by decide +kernel, ?_⟩",
        "  rw [List.all_eq_true]",
        "  intro p hp",
        "  simp only [cert, List.mem_cons, List.not_mem_nil, or_false] at hp",
        "  rcases hp with " + " | ".join(["rfl"] * n),
    ]
    assembly.extend(f"  · exact entry_{i}" for i in range(n))
    files = split_check(lines, blocks, assembly)
    return files if args.check_parts >= 2 else files["Check"]


def split_check(head: List[str], blocks: List[List[str]], assembly: List[str]) -> Dict[str, str]:
    """The generated Check as files by name.  With `--check-parts N >= 2` (registry
    `check.parts`): `CheckTries` (the code tries), `CheckPart0`..`CheckPart{N-1}` (contiguous
    ranges of the per-entry decisions, which build in parallel) and `Check` (imports the parts
    and holds the assembly); otherwise one `Check`."""
    ns = args.namespace
    lines = list(head)
    files: Dict[str, str] = {}
    n = len(blocks)
    if args.check_parts >= 2:
        # `head` is: imports (2), blank, doc (3 lines), blank, namespace, blank, open, blank,
        # then the codeTries definition.
        split = next(k for k, l in enumerate(lines) if l.startswith("/-- Depth "))
        preamble = lines[2:split]  # from the blank line after the imports
        tries = ([f"import {ns}.Cert", "import Blanc.Lift.CheckFast"] +
                 (["import Blanc.Lift.CodeTriesData", "import Blanc.ConcreteRun"] if args.check_literal_tries else []) +
                 (["import Blanc.Lift.CodeTriesBuild"] if args.check_trie_build else []) +
                 preamble + lines[split:])
        tries += [f"end {ns}", ""]
        files["CheckTries"] = "\n".join(tries)
        bounds = check_part_bounds(n, args.check_parts)
        for p in range(len(bounds) - 1):
            lo, hi = bounds[p], bounds[p + 1]
            body = [f"import {ns}.CheckTries"] + [
                l.replace("Each entry is decided against trie-backed reads of the exact runtime.",
                          f"Entries {lo}..{hi - 1}, each decided against trie-backed reads of the exact runtime.")
                for l in preamble]
            for i in range(lo, hi):
                body += blocks[i]
            body += [f"end {ns}", ""]
            files[f"CheckPart{p}"] = "\n".join(body)
        lines = ([f"import {ns}.CheckPart{p}" for p in range(len(bounds) - 1)] +
                 [l.replace("Each entry is decided against trie-backed reads of the exact runtime.",
                            "Assembles the per-entry decisions of the CheckPart modules.")
                  for l in preamble])
    else:
        for b in blocks:
            lines += b
    lines += assembly
    lines.extend(["", f"end {ns}", ""])
    files["Check"] = "\n".join(lines)
    return files


def check_part_bounds(n: int, parts: int) -> List[int]:
    """Contiguous entry ranges of about equal estimated kernel cost, as `parts + 1` boundaries
    from 0 to n.  An entry's two decisions cost about a fixed 2.8 s plus 0.012 s per tree node
    (fitted to the 0x6326 parts, 2026-09-27), so an entry weighs its node count plus 233."""
    weights = [entry_node_counts.get(i, 0) + 233 for i in range(n)]
    total = sum(weights)
    bounds, acc = [0], 0
    for i, w in enumerate(weights):
        acc += w
        if len(bounds) < parts and acc * parts >= total * len(bounds) and i + 1 < n:
            bounds.append(i + 1)
    bounds.append(n)
    return bounds


def range_groups(lo: int, hi: int, budget: int) -> List[Tuple[int, int]]:
    """Contiguous entry ranges `[k, e)` covering `[lo, hi)`, each of at most `budget` summed tree
    nodes; an entry above the budget is a range of its own."""
    groups: List[Tuple[int, int]] = []
    start = lo
    while start < hi:
        end, nodes = start + 1, entry_node_counts.get(start, 0)
        while end < hi and nodes + entry_node_counts.get(end, 0) <= budget:
            nodes += entry_node_counts.get(end, 0)
            end += 1
        groups.append((start, end))
        start = end
    return groups


def check_source_ranges(head: List[str]) -> Any:
    """`--check-ranges B`: one kernel decision of `Cert.rangeOk` per range of at most `B` summed
    tree nodes, the node and (for a memory certificate, or with a Jumps module) jump checks fused,
    each rewritten from the trie-reading `Cert.rangeOkT` by `Cert.rangeOkT_eq`
    (`Blanc/Lift/CheckRange.lean`).  `cert_rangeOk` chains the ranges with
    `Cert.rangeOk_drop_take`; `cert_check`/`cert_checkM`/`cert_jumpsOkM` are assembled from it.
    No statement indexes into the certificate, so there is no per-entry index proof or chain step.
    With `--check-parts N` the tries, the ranges of each part and the assembly are separate
    modules as in the per-entry layout; `CheckTries` is the per-entry layout's byte for byte."""
    ns = args.namespace
    n = len(cert_entries_lines)
    for i, line in enumerate(cert_entries_lines):
        if re.match(r"^  \(⟨(0x[0-9a-f]+), (\[[^\]]*\]), (\d+)⟩, (t_\w+)\)$", line) is None:
            raise RuntimeError(f"cannot read certificate entry {i}: {line}")
    if args.check_split_nodes and any(entry_node_counts.get(i, 0) > args.check_split_nodes
                                      for i in range(n)):
        raise RuntimeError("--check-ranges does not split an entry; an entry exceeds --check-split-nodes")
    if MEMRET:
        head = [l.replace("The generic equality rewrites each result to the unchanged Cert.check.",
                          "The generic equalities rewrite each result to Cert.checkM / Cert.jumpsOkM.")
                for l in head]
    ms, b = ("mems", "true") if MEMRET else ("[]", "false")
    j = "true" if MEMRET or args.jumps_out is not None or args.check_fuse_jumps else "false"
    exports = sorted({int(x) for x in args.check_entries.split(",") if x.strip()})
    if any(i >= n for i in exports):
        raise RuntimeError(f"--check-entries names an entry past the certificate's {n} entries")
    parts = args.check_parts
    bounds = check_part_bounds(n, parts) if parts >= 2 else [0, n]
    groups_by_part = [range_groups(lo, hi, args.check_ranges) for lo, hi in zip(bounds, bounds[1:])]

    def part_body(groups: List[Tuple[int, int]]) -> List[str]:
        body: List[str] = []
        for k, e in groups:
            body += [
                f"theorem range_{k} : Cert.rangeOk code (Cert.entries cert) {ms} {b} {j} {k} "
                f"((cert.drop {k}).take {e - k}) = true := by",
                "  rw [← Cert.rangeOkT_eq codeTries]",
                "  decide +kernel",
                "",
            ]
            for i in (x for x in exports if k <= x < e):
                el = f"(cert[{i}]'(by decide +kernel))"
                body += [
                    f"theorem entry_{i} :",
                    f"    checkNodeM code (Cert.entries cert) mems true",
                    f"      {el}.1.rets {el}.1.pc",
                    f"      {el}.1.frame (mems.getD {i} []) {el}.2 = true :=",
                    f"  Cert.checkNodeM_of_rangeOk cert {k} {e - k} {i} range_{k} (by decide +kernel) "
                    "(by decide) (by decide)",
                    "",
                ]
        return body

    groups = [g for gs in groups_by_part for g in gs]
    assembly = [
        f"theorem cert_rangeOk : Cert.rangeOk code (Cert.entries cert) {ms} {b} {j} 0 (cert.drop 0) = true :="
    ] + [f"  Cert.rangeOk_drop_take cert {k} {e - k} range_{k} <|" for k, e in groups] + [
        f"  Cert.rangeOk_drop_of_le cert {n} (by decide +kernel)",
        "",
    ]
    if MEMRET:
        assembly += [
            "theorem cert_checkM : Cert.checkM code cert mems true = true :=",
            "  Cert.checkM_of_rangeOk (by decide +kernel) (by decide +kernel) cert_rangeOk",
            "",
            "theorem cert_jumpsOkM : Cert.jumpsOkM code cert mems true = true :=",
            "  Cert.jumpsOkM_of_rangeOk cert_rangeOk",
        ]
    else:
        assembly += [
            "theorem cert_check : Cert.check code cert = true :=",
            "  Cert.check_of_rangeOk (by decide +kernel) cert_rangeOk",
        ]
    each = "Each entry is decided against trie-backed reads of the exact runtime."
    generic = ("The generic equalities rewrite each result to Cert.checkM / Cert.jumpsOkM." if MEMRET
               else "The generic equality rewrites each result to the unchanged Cert.check.")
    fused = "node and jump checks" if j == "true" else "node checks"
    rewrite = ("Cert.rangeOkT_eq rewrites each range decision to Cert.rangeOk "
               "(Blanc/Lift/CheckRange.lean).")

    def doc(lines: List[str], what: str) -> List[str]:
        return [what if l == each else l.replace(generic, rewrite) for l in lines]

    split = next(k for k, l in enumerate(head) if l.startswith("/-- Depth "))
    last_import = max(k for k, l in enumerate(head) if l.startswith("import "))
    if parts < 2:
        lines = (head[:last_import + 1] + ["import Blanc.Lift.CheckRange"] +
                 doc(head[last_import + 1:split],
                     f"The {fused} are decided in ranges against trie-backed reads of the exact runtime.") +
                 head[split:] + part_body(groups) + assembly + ["", f"end {ns}", ""])
        return "\n".join(lines)
    preamble = head[2:split]
    files: Dict[str, str] = {}
    files["CheckTries"] = "\n".join(
        [f"import {ns}.Cert", "import Blanc.Lift.CheckFast"] +
        (["import Blanc.Lift.CodeTriesData", "import Blanc.ConcreteRun"] if args.check_literal_tries else []) +
        (["import Blanc.Lift.CodeTriesBuild"] if args.check_trie_build else []) +
        preamble + head[split:] + [f"end {ns}", ""])
    for p, ((lo, hi), gs) in enumerate(zip(zip(bounds, bounds[1:]), groups_by_part)):
        body = ([f"import {ns}.CheckTries", "import Blanc.Lift.CheckRange"] +
                doc(preamble, f"Entries {lo}..{hi - 1}: the {fused}, decided in ranges against "
                              "trie-backed reads of the exact runtime.") +
                part_body(gs) + [f"end {ns}", ""])
        files[f"CheckPart{p}"] = "\n".join(body)
    files["Check"] = "\n".join(
        [f"import {ns}.CheckPart{p}" for p in range(len(bounds) - 1)] +
        doc(preamble, "Assembles the range decisions of the CheckPart modules.") +
        assembly + ["", f"end {ns}", ""])
    return files


def fast_check_files() -> Dict[Path, str]:
    """Regular mode on the rebased kernel: the generated Check over the fast checker
    (`Blanc/Lift/CheckFast.lean`).  `CheckTrie.lean` states the code's byte trie as literal
    data, checked once against the code by one `LTrie.build` evaluation (`CodeTrie.ofBuild`).
    Each entry is one kernel decision of `checkNodeD (getOpT ...)`, rewritten to `checkNode`
    by `checkNode_of_fast`; with `--check-batch-nodes N` the entries are grouped in order into
    `CheckBatch<i>.lean` modules of at most N summed tree nodes (a larger entry alone), so the
    kernel holds one batch at a time.  `Check.lean` assembles `cert_check : Cert.check code cert
    = true` with `Cert.check_of_entriesOk` over a chain of `List.drop` tails."""
    ns = args.namespace
    out_dir = args.check_out.parent
    depth = max(1, (len(code) - 1).bit_length())
    chunk = min(8, depth)
    hdr = args.check_header

    def leaf(i: int) -> str:
        return f"(.leaf (some {code[i]}))" if i < len(code) else "(.leaf none)"

    def sub(lo: int, d: int) -> str:
        return leaf(lo) if d == 0 else f"(.node {sub(lo, d - 1)} {sub(lo + (1 << (d - 1)), d - 1)})"

    def top(lo: int, d: int) -> str:
        return f"bytesTrie_{lo}" if d == 0 else f"(.node {top(lo, d - 1)} {top(lo + (1 << (d - 1)), d - 1)})"

    trie = [f"import {ns}.Cert", "import Blanc.Lift.CheckFast", "",
            f"/-! {hdr}",
            f"The runtime's bytes as a depth-{depth} trie ({1 << depth} positions >= {len(code)} bytes), "
            "checked once against the code. -/", "",
            f"namespace {ns}", "", "open Jaune Blanc.Lift", ""]
    for c in range(1 << (depth - chunk)):
        trie.append(f"def bytesTrie_{c} : LTrie UInt8 :=\n  {sub(c << chunk, chunk)}")
        trie.append("")
    if (args.code_ref is None or args.code_out is not None) and len(code) > CODE_LITERAL_MAX and depth >= 12:
        chunk12_count = 1 << (depth - 12)
        m = (len(code) + CODE_CHUNK - 1) // CODE_CHUNK

        def top12(lo: int, d: int) -> str:
            return f"bytesTrie12_{lo}" if d == 0 else f"(.node {top12(lo, d - 1)} {top12(lo + (1 << (d - 1)), d - 1)})"

        for j in range(chunk12_count):
            trie.append(f"def bytesTrie12_{j} : LTrie UInt8 :=\n  {top(j << (12 - chunk), 12 - chunk)}")
            trie.append("")
        trie += [f"def bytesTrie : LTrie UInt8 :=\n  {top12(0, depth - 12)}", ""]

        def tail_expr(j: int) -> str:
            if j >= m:
                return "([] : List UInt8)"
            if j == m - 1:
                return f"codeChunk{j}"
            return f"codeChunk{j} ++ ({tail_expr(j + 1)})"

        for j in range(m):
            trie += [f"private theorem bytesTrie12_build_{j} : LTrie.build 12 codeChunk{j} = (bytesTrie12_{j}, []) := by",
                     "  decide +kernel", ""]
            if j < m - 1:
                trie += [f"private theorem codeChunk{j}_len : codeChunk{j}.length = 2 ^ 12 := by",
                         "  decide +kernel", ""]
        for j in range(m, chunk12_count):
            trie += [f"private theorem bytesTrie12_build_{j} : LTrie.build 12 ([] : List UInt8) = (bytesTrie12_{j}, []) := by",
                     "  decide +kernel", ""]
        def build_term(lo: int, lvl: int) -> str:
            if lvl == 12:
                if lo < m - 1:
                    return f"(LTrie.build_append_exact codeChunk{lo}_len bytesTrie12_build_{lo})"
                return f"bytesTrie12_build_{lo}"
            half = 1 << (lvl - 13)
            return f"(LTrie.build_succ_of {build_term(lo, lvl - 1)} {build_term(lo + half, lvl - 1)})"

        trie += [f"private theorem code_list_eq : code.data.toList = {tail_expr(0)} := by",
                 "  simp only [code, List.toList_toArray, List.append_assoc]", "",
                 f"theorem bytesTrie_build : LTrie.build {depth} code.data.toList = (bytesTrie, []) := by",
                 "  rw [code_list_eq]",
                 f"  exact {build_term(0, depth)}", "",
                 f"def codeTrie : CodeTrie code {depth} := CodeTrie.ofBuild code {depth} bytesTrie bytesTrie_build",
                 "", f"end {ns}", ""]
    else:
        trie += [f"def bytesTrie : LTrie UInt8 :=\n  {top(0, depth - chunk)}", "",
                 f"theorem bytesTrie_build : LTrie.build {depth} code.data.toList = (bytesTrie, []) := by",
                 "  decide +kernel", "",
                 f"def codeTrie : CodeTrie code {depth} := CodeTrie.ofBuild code {depth} bytesTrie bytesTrie_build",
                 "", f"end {ns}", ""]
    files: Dict[Path, str] = {out_dir / "CheckTrie.lean": "\n".join(trie)}

    decisions = []
    for i, line in enumerate(cert_entries_lines):
        m = re.match(r"^  \(⟨(0x[0-9a-f]+), (\[[^\]]*\]), (\d+)⟩, (t_\w+)\)$", line)
        if m is None:
            raise RuntimeError(f"cannot read certificate entry {i}: {line}")
        decisions.append([
            f"theorem entry_{i} :",
            f"    checkNode code (Cert.entries cert) {m.group(3)} {m.group(1)} {m.group(2)} {m.group(4)} = true :=",
            f"  checkNode_of_fast codeTrie (by decide +kernel)", ""])
    # A join reference is checked as the joined entry's whole tree at the current frame (it is
    # rendered as that tree's name), so an entry's kernel cost is its tree with every join
    # reference expanded; batches are priced on that count.
    eff_memo: Dict[int, int] = {}

    def eff_nodes(t: Any) -> int:
        k = t[0]
        if k == 'join_ref':
            j = t[1]
            if j not in eff_memo:
                eff_memo[j] = eff_nodes(trees[j])
            return eff_memo[j]
        if k in ('next', 'callNext'):
            return 1 + eff_nodes(t[2])
        if k == 'branch':
            return 1 + eff_nodes(t[1]) + eff_nodes(t[2])
        if k in ('dest', 'branchTo', 'jumpiF', 'jumpiT'):
            return 1 + eff_nodes(t[1])
        return 1

    check_nodes = {i: eff_nodes(trees[i]) for i in trees}
    groups: List[List[int]] = []
    budget = args.check_batch_nodes
    cur: List[int] = []
    cur_nodes = 0
    for i in range(len(decisions)):
        n = check_nodes.get(i, 0)
        if budget and cur and cur_nodes + n > budget:
            groups.append(cur); cur, cur_nodes = [], 0
        cur.append(i); cur_nodes += n
    if cur:
        groups.append(cur)

    def module(imports: List[str], doc: str, body: List[str]) -> str:
        return "\n".join(imports + ["", f"/-! {hdr}", doc + " -/", "", f"namespace {ns}", "",
                                    "open Jaune Blanc.Lift", ""] + body + [f"end {ns}", ""])

    assembly_imports = [f"import {ns}.CheckTrie"]
    entry_body: List[str] = []
    if budget:
        for b, g in enumerate(groups):
            body = [l for i in g for l in decisions[i]]
            nodes = sum(check_nodes.get(i, 0) for i in g)
            files[out_dir / f"CheckBatch{b}.lean"] = module(
                [f"import {ns}.CheckTrie"],
                f"Entries {g[0]}..{g[-1]} ({nodes} checked nodes, join references expanded), "
                "one kernel decision each.", body)
            assembly_imports.append(f"import {ns}.CheckBatch{b}")
    else:
        entry_body = [l for d in decisions for l in d]
    n_entries = len(decisions)
    tails = [f"theorem tail_{n_entries} : Cert.EntriesOk code (Cert.entries cert) (cert.drop {n_entries}) :=",
             "  Cert.EntriesOk.nil", ""]
    for i in reversed(range(n_entries)):
        tails += [f"theorem tail_{i} : Cert.EntriesOk code (Cert.entries cert) (cert.drop {i}) :=",
                  f"  Cert.EntriesOk.cons entry_{i} tail_{i + 1}", ""]
    assembly = entry_body + tails + [
        "/-- The certificate checks against the runtime bytes. -/",
        "theorem cert_check : Cert.check code cert = true :=",
        "  Cert.check_of_entriesOk (by decide +kernel) tail_0", ""]
    files[args.check_out] = module(
        assembly_imports,
        f"Each of the {len(decisions)} entries is one kernel decision on the trie-reading twin "
        "`checkNodeD`, rewritten to `checkNode` (`checkNode_of_fast`), assembled into `Cert.check`.",
        assembly)
    return files


if MEMRET and args.check_out is not None:
    sys.exit("lift: the memory-tracking checker (Cert.checkM) is not rebased onto the landed Jaune; "
             "no --memret Check can be emitted")
FAST_CHECK = args.check_out is not None and not MEMRET
if FAST_CHECK and (args.check_ranges or args.check_parts or args.check_split_nodes
                   or args.check_literal_tries or args.check_trie_build or args.check_fuse_jumps
                   or args.check_entries or args.jumps_out is not None or args.tries_out is not None):
    sys.exit("lift: the rebased kernel's Check is the fast-checker form (--check-out with optional "
             "--check-batch-nodes); --check-ranges/--check-parts/--check-split-nodes/"
             "--check-literal-tries/--check-trie-build/--check-fuse-jumps/--check-entries/"
             "--jumps-out/--tries-out target the pre-rebase kernel")
if FAST_CHECK:
    for _path, _text in fast_check_files().items():
        _path.parent.mkdir(parents=True, exist_ok=True)
        _path.write_text(_text)

if args.tries_out is not None:
    args.tries_out.parent.mkdir(parents=True, exist_ok=True)
    args.tries_out.write_text(standalone_tries_source())

if args.check_out is not None and not FAST_CHECK:
    args.check_out.parent.mkdir(parents=True, exist_ok=True)
    _check = check_source()
    if args.qualified_refs:
        _check = ({k: qualify_refs(v) for k, v in _check.items()} if isinstance(_check, dict)
                  else qualify_refs(_check))
    if isinstance(_check, dict):
        for _name, _text in _check.items():
            (args.check_out if _name == "Check" else args.check_out.with_name(_name + ".lean")).write_text(_text)
    else:
        args.check_out.write_text(_check)

def jumps_source() -> str:
    """Regular jump acceptance: with `--check-ranges` the jump checks run inside the Check
    module's range decisions (`cert_rangeOk`, jumps on), and Jumps.lean only derives `jumps_ok`."""
    ns = args.namespace
    if args.check_ranges:
        return "\n".join([
            f"import {ns}.Check",
            "",
            f"/-! {args.jumps_header}",
            "Jump destinations are checked against the exact runtime together with the node checks, "
            "range by range (cert_rangeOk, with jumps on). -/",
            "",
            f"namespace {ns}",
            "",
            "open Jaune",
            "",
            "theorem jumps_ok : Cert.jumpsOk code cert = true :=",
            "  Cert.jumpsOk_of_rangeOk cert_rangeOk",
            "",
            f"end {ns}",
            "",
        ])
    raise RuntimeError("a Jumps module needs --check-ranges (the jump checks run inside the range decisions)")


if args.jumps_out is not None:
    args.jumps_out.parent.mkdir(parents=True, exist_ok=True)
    args.jumps_out.write_text(qualify_refs(jumps_source()) if args.qualified_refs else jumps_source())

def lock_dispatch_proofs(checker, entry_idx: int) -> Tuple[List[str], Optional[str]]:
    """Cut a large entry's selector spine without changing its lock checker.

    Each join is an equality over two *free* subtrees. Instantiating that
    equality avoids elaborator conversion over the concrete suffix. Restrict
    cuts to short selector prefixes with empty fact sets at both boundaries:
    the Python checker stores facts as sets, whereas Lean preserves list order.
    Every emitted prefix equality and terminal check is checked by Lean.
    """
    import lockann

    if MEMRET or args.fold or count_tree_nodes(trees[entry_idx]) <= CHECK_SPLIT_NODE_BUDGET:
        return [], None
    allowed = {0x10, 0x11, 0x18, 0x1c, 0x34, 0x35, 0x36}
    lines: List[str] = []
    memo = {}
    joins = 0

    def claim(pc, frame, state, tree_name):
        return (f"lockNode lockSpec (Cert.entries cert) lockAnn {pc} "
                f"{stack_lean(frame)} {lockann.lean_state(state)} {tree_name}")

    def cut(tree, frame, state):
        if state.facts or len(frame) > 1:
            return None
        cursor, current_frame, current_state = tree, list(frame), state
        ops = []
        for _ in range(32):
            kind, pc = cursor[0], cursor[-1]
            current_state = checker.visit(pc, current_state)
            if kind == 'dest':
                cursor = cursor[1]
            elif kind == 'next':
                op, data = cursor[1]
                if op not in allowed and not 0x5f <= op <= 0x8f:
                    return None
                ops.append(op)
                next_frame = step_inst(op, data, current_frame, pc)
                if next_frame is None:
                    return None
                current_frame = next_frame
                current_state = checker.lstep(pc, op, data, current_state)
                cursor = cursor[2]
            elif kind == 'branch':
                selector = (0x18 in ops or (0x36 in ops and 0x11 in ops) or
                            (0x34 in ops and '.plain .xor' in render_sfunc(cursor[1], entry_idx)))
                if not selector:
                    return None
                if len(current_frame) < 2 or len(current_state.kv) < 2:
                    return None
                child_frame = current_frame[2:]
                fall_state = checker.refine(current_state, current_state.kv[1], current_state.kv[2:], True)
                taken_state = checker.refine(current_state, current_state.kv[1], current_state.kv[2:], False)
                if fall_state.facts or taken_state.facts or len(child_frame) > 1:
                    return None
                return cursor[1], cursor[2], child_frame, fall_state, taken_state
            else:
                return None
        return None

    def emit(tree, frame, state):
        nonlocal joins
        tree_name = emit_block(tree, entry_idx)
        key = (tree_name, stack_lean(frame), lockann.lean_state(state))
        if key in memo:
            return memo[key]
        name = f"lock_dispatch_{entry_idx}_{len(memo)}"
        memo[key] = name
        split = cut(tree, frame, state)
        body = dict(lean_defs)[tree_name]
        if split is not None:
            fall, taken, child_frame, fall_state, taken_state = split
            fall_name, taken_name = emit_block(fall, entry_idx), emit_block(taken, entry_idx)
            # A named JUMPDEST inside the prefix is a separate producer block.
            # Leave that case whole rather than unfolding an unbounded suffix.
            if f"(.branch {fall_name} {taken_name})" not in body:
                split = None
        if split is None:
            lines.extend([f"private theorem {name} : {claim(tree[-1], frame, state, tree_name)} = true := by",
                          "  decide +kernel", ""])
            return name
        fall_proof = emit(fall, child_frame, fall_state)
        taken_proof = emit(taken, child_frame, taken_state)
        prefix_body = body.replace(f"(.branch {fall_name} {taken_name})", "(.branch f g)")
        left = claim(fall[-1], child_frame, fall_state, 'f')
        right = claim(taken[-1], child_frame, taken_state, 'g')
        lines.extend([
            f"private theorem {name}_prefix (f g : SFunc) :",
            f"    {claim(tree[-1], frame, state, '(' + prefix_body + ')')} =",
            f"    ({left} && {right}) := by rfl", "",
            f"private theorem {name} : {claim(tree[-1], frame, state, tree_name)} = true :=",
            f"  ({name}_prefix {fall_name} {taken_name}).trans",
            f"    (Bool.and_eq_true_iff.mpr ⟨{fall_proof}, {taken_proof}⟩)", "",
        ])
        joins += 1
        return name

    proof = emit(trees[entry_idx], list(entries[entry_idx][1]), checker.ann[entry_idx])
    return (lines, proof) if joins else ([], None)


# 11. Reentrancy-lock annotations (`scripts/lift/lockann.py`) and their per-entry decisions.
lock_opts = (args.lock_spec, args.lock_spec_module, args.lock_ann_out, args.lock_check_out)
if any(o is not None for o in lock_opts):
    if any(o is None for o in lock_opts):
        parser.error("lock mode needs --lock-spec, --lock-spec-module, --lock-ann-out and --lock-check-out")
    sys.path.insert(0, str(SCRIPT.parent))
    import lockann

    def _frame(e):
        return [('const', int(v[6:-1], 16)) if v.startswith('const') else v for v in e["frame"]]
    lock_entries = [(int(e["pc"], 16), _frame(e), e["rets"]) for e in json_entries]
    lock_trees = {int(k): v for k, v in json_trees.items()}
    checker = lockann.Checker(json.loads(args.lock_spec), lock_entries, lock_trees, OPCODE_EFFECTS)
    checker.infer()
    lock_errors = checker.check()
    for msg in lock_errors:
        print(f"Lock rejected: {msg}", file=sys.stderr)
    if lock_errors:
        sys.exit(1)
    ns = args.namespace
    ann_lines = [
        "import Blanc.Lift.LockCheck",
        "",
        f"/-! {args.lock_header}",
        "One reentrancy-lock annotation per certificate entry (`Blanc/Lift/LockCheck.lean`). -/",
        "",
        f"namespace {ns}",
        "",
        "open Blanc.Lift.LockCheck",
        "",
    ]
    for k in range(len(lock_entries)):
        ann_lines.append(f"def lockAnn_{k} : LSt := {lockann.lean_state(checker.ann[k])}")
    ann_lines += ["", "def lockAnn : List LSt := ["]
    ann_lines.append(",\n".join(f"  lockAnn_{k}" for k in range(len(lock_entries))))
    ann_lines += ["]", "", f"end {ns}", ""]
    args.lock_ann_out.parent.mkdir(parents=True, exist_ok=True)
    args.lock_ann_out.write_text("\n".join(ann_lines))
    chk = [
        f"import {ns}.Cert",
        f"import {ns}.LockAnn",
        f"import {args.lock_spec_module}",
        "",
        f"/-! {args.lock_header}",
        "Each entry is kernel-checked, with selector-prefix certificates for large dispatchers;",
        "`lock_cert` assembles the entry proofs. -/",
        "",
        f"namespace {ns}",
        "",
        "open Jaune Blanc.Lift.LockCheck",
        "",
    ]
    for i, line in enumerate(cert_entries_lines):
        m = re.match(r"^  \(⟨(0x[0-9a-f]+), (\[[^\]]*\]), (\d+)⟩, (t_\w+)\)$", line)
        if m is None:
            raise RuntimeError(f"cannot read certificate entry {i}: {line}")
        pc, frame, _, tree = m.groups()
        dispatch, dispatch_proof = lock_dispatch_proofs(checker, i) if i == 0 else ([], None)
        chk += dispatch
        chk += [
            f"theorem lock_entry_{i} :",
            f"    lockNode lockSpec (Cert.entries cert) lockAnn {pc} {frame} lockAnn_{i} {tree} = true := by",
            f"  exact {dispatch_proof}" if dispatch_proof else "  decide +kernel",
            "",
        ]
    n = len(cert_entries_lines)
    chk += [
        "theorem lock_cert : lockCert lockSpec cert lockAnn = true := by",
        "  unfold lockCert",
        "  rw [Bool.and_eq_true, Bool.and_eq_true]",
        "  refine ⟨⟨by decide +kernel, by decide +kernel⟩, ?_⟩",
        "  rw [List.all_eq_true]",
        "  intro p hp",
        "  simp only [cert, lockAnn, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,",
        "    List.not_mem_nil, or_false] at hp",
        "  rcases hp with " + " | ".join(["rfl"] * n),
    ]
    chk += [f"  · exact lock_entry_{i}" for i in range(n)]
    chk += ["", f"end {ns}", ""]
    args.lock_check_out.parent.mkdir(parents=True, exist_ok=True)
    args.lock_check_out.write_text("\n".join(chk))
    print(f"Lock: accepted ({len(lock_entries)} annotations, "
          f"{sum(len(a.facts) for a in checker.ann.values())} facts)")

# PROBE: witness-selector restriction and certificate sizes
if MEMRET:
    def _sel_body(sel):
        for _p in _pcs:
            op_, sz_, d_ = inst_map[_p]
            if op_ == 0x63 and int.from_bytes(d_, "big") == sel:
                q = _p + sz_
                seq = []
                while len(seq) < 5 and q in inst_map:
                    seq.append((q, inst_map[q][0])); q += inst_map[q][1]
                ops_ = [o for _, o in seq]
                if ops_[:3] == [0x81, 0x14, 0x15] and 0x60 <= ops_[3] <= 0x62 and ops_[4] == 0x57:
                    return seq[4][0] + 1
        return None
    def _find(t, want):
        stack_ = [t]
        while stack_:
            u = stack_.pop()
            if u[-1] == want and u[0] != 'join_ref':
                return u
            if u[0] in ('next',): stack_.append(u[2])
            elif u[0] in ('dest', 'jumpiF', 'jumpiT'): stack_.append(u[1])
            elif u[0] == 'branch': stack_ += [u[1], u[2]]
            elif u[0] == 'branchTo': stack_.append(u[1])
            elif u[0] == 'callNext': stack_.append(u[2])
        return None
    def _refs(t):
        out, stack_ = set(), [t]
        while stack_:
            u = stack_.pop()
            k_ = u[0]
            if k_ == 'join_ref': out.add(u[1])
            elif k_ == 'next': stack_.append(u[2])
            elif k_ in ('dest', 'jumpiF', 'jumpiT'): stack_.append(u[1])
            elif k_ == 'branch': stack_ += [u[1], u[2]]
            elif k_ == 'branchTo': out.add(u[2]); stack_.append(u[1])
            elif k_ in ('jump', 'jumpiTo'): out.add(u[1])
            elif k_ == 'callNext': out.add(u[1]); stack_.append(u[2])
        return out
    def _count_kind(t, want):
        n_, stack_ = 0, [t]
        while stack_:
            u = stack_.pop()
            if u[0] == want: n_ += 1
            k_ = u[0]
            if k_ == 'next': stack_.append(u[2])
            elif k_ in ('dest', 'jumpiF', 'jumpiT'): stack_.append(u[1])
            elif k_ == 'branch': stack_ += [u[1], u[2]]
            elif k_ == 'branchTo': stack_.append(u[1])
            elif k_ == 'callNext': stack_.append(u[2])
        return n_
    def_bytes_by_entry: Dict[int, int] = {}
    for name, body in sorted_defs:
        e_ = int(re.match(r"t_[0-9a-f]{4}_c(\d+)", name).group(1))
        def_bytes_by_entry[e_] = def_bytes_by_entry.get(e_, 0) + len(f"def {name} : SFunc := {body}\n".encode())
    cert_bytes = len("\n".join(lean_lines).encode())
    code_bytes_len = sum(len((l + "\n").encode()) for l in lean_lines if l.startswith("  0x") or l.startswith("def code") or l.startswith("def codeChunk") or l == "]")
    witness = {}
    all_reach: Set[int] = set()
    for sel in (0x3eb1719f, 0x0c3e4b54):
        body_pc = _sel_body(sel)
        info: Dict[str, Any] = {"body_pc": hex(body_pc) if body_pc is not None else None}
        host = None
        for e_ in sorted(trees):
            sub_ = _find(trees[e_], body_pc) if body_pc is not None else None
            if sub_ is not None:
                host = (e_, sub_); break
        if host is not None:
            reach, todo = set(), list(_refs(host[1]))
            while todo:
                k_ = todo.pop()
                if k_ in reach: continue
                reach.add(k_); todo += list(_refs(trees[k_]))
            all_reach |= reach
            info.update({"host_entry": host[0], "subtree_nodes": count_tree_nodes(host[1]),
                         "reachable_entries": len(reach), "reachable_nodes": sum(entry_node_counts[k_] for k_ in reach),
                         "reachable_callee_entries": sum(1 for k_ in reach if entry_roles.get(k_) == "callee"),
                         "reachable_loop_back_edges": len({b["pc"] for b in back_edges if b["caller_entry"] in reach}),
                         "reachable_callnext_nodes": sum(_count_kind(trees[k_], 'callNext') for k_ in reach) + _count_kind(host[1], 'callNext'),
                         "reachable_decided_jumpis": sum(_count_kind(trees[k_], 'jumpiF') + _count_kind(trees[k_], 'jumpiT') + _count_kind(trees[k_], 'jumpiTo') for k_ in reach)})
        witness[hex(sel)] = info
    probe_extra.update({
        "witness": witness,
        "witness_union": {"entries": len(all_reach), "nodes": sum(entry_node_counts[k_] for k_ in all_reach),
                           "def_bytes": sum(def_bytes_by_entry.get(k_, 0) for k_ in all_reach),
                           "entry_indices": sorted(all_reach)},
        "cert_bytes": cert_bytes, "code_literal_bytes": code_bytes_len,
        "def_variants": probe_def_variants[0],
        "totals": {"entries": len(entries), "nodes": total_nodes, "loops": len(distinct_back_edges),
                   "call_sites": len(call_sites), "callee_entries": sum(1 for r in entry_roles.values() if r == "callee"),
                   "rets": len(return_sites)},
    })
    print(f"PROBE: cert_bytes={cert_bytes} def_variants={probe_def_variants[0]} witness_union_entries={len(all_reach)} witness_union_nodes={probe_extra['witness_union']['nodes']}")

# 12. Final summary print
largest = max(entry_node_counts.items(), key=lambda kv: kv[1]) if entry_node_counts else (0, 0)
print(f"Counts: entries={len(entries)}, calls={len(call_sites)}, rets={len(return_sites)}, nodes={total_nodes}, loops={len(distinct_back_edges)}, ext_calls={len(distinct_calls)}, largest_entry={largest[0]}:{largest[1]}")
print(f"Self-check verdict: {'PASS' if self_check_passed else 'FAIL'}")
write_probe("pass" if self_check_passed else "selfcheck-fail")
print(f"Generated: {lean_file}" + (f", {args.check_out}" if args.check_out is not None else ""))
