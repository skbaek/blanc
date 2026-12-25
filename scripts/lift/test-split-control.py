#!/usr/bin/env python3
"""Controls for `--split-control` / registry option `split_control`; no Lean invocation.

`POINTER` jumps through a pointer to one of two internal functions, chosen by a branch whose sides
meet before the call and masked with 0xffffffff, as solc's legacy code generator writes it.
`SHARED` is a function that enters one block twice under different continuations; the block reads
below its continuation, so it is not a function of its own.  The option is what makes the first
liftable and the function of the second a callee.  The certificates are accepted only by Lean:
the registered rows that use the option have their `Check` modules.
"""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
PRODUCER = ROOT / "scripts/lift/lift.py"
# 00 CALLVALUE PUSH1 09 JUMPI; 04 PUSH1 19 PUSH1 0c JUMP; 09 JUMPDEST PUSH1 1b;
# 0c JUMPDEST PUSH1 17 SWAP1 PUSH4 ffffffff AND JUMP; 17 JUMPDEST STOP;
# 19 JUMPDEST JUMP; 1b JUMPDEST CALLVALUE POP JUMP
POINTER = "346009576019600c565b601b5b60179063ffffffff16565b005b565b345056"
# 00 PUSH1 05 PUSH1 07 JUMP; 05 JUMPDEST STOP; 07 JUMPDEST PUSH1 0d PUSH1 13 JUMP;
# 0d JUMPDEST PUSH1 17 PUSH1 13 JUMP; 13 JUMPDEST DUP2 POP JUMP; 17 JUMPDEST JUMP
SHARED = "60056007565b005b600d6013565b60176013565b8150565b56"
COUNT = 0


def invoke(args):
    return subprocess.run([sys.executable, "-B", str(PRODUCER), *args],
                          cwd=ROOT, capture_output=True, text=True, timeout=30)


def require(condition, label, result):
    global COUNT
    if not condition:
        raise AssertionError(f"{label}\nexit={result.returncode}\n{result.stdout}{result.stderr}")
    COUNT += 1


with tempfile.TemporaryDirectory(prefix="lift-split-control-") as directory:
    root = Path(directory)

    def common(name, program):
        source = root / f"{name}.hex"
        source.write_text(program + "\n")
        return ["--hex", str(source), "--sha256", hashlib.sha256(bytes.fromhex(program)).hexdigest(),
                "--namespace", "Blanc.Lift.SplitControl", "--blanc-root", str(ROOT),
                "--report-dir", str(root / name), "--cert-out", str(root / f"{name}.lean")]

    def report(name):
        return json.loads((root / name / "cert.json").read_text())

    pointer = common("pointer", POINTER)
    for options in ([], ["--fold"], ["--split-control"]):
        result = invoke([*pointer, *options])
        require(result.returncode != 0 and not (root / "pointer.lean").exists()
                and "Non-const/ret JUMP target" in result.stderr,
                f"with {options} alone the pointer call is refused", result)
    result = invoke([*pointer, "--fold", "--split-control"])
    require(result.returncode == 0 and "Self-check verdict: PASS" in result.stdout,
            "--fold --split-control lifts the pointer call", result)
    require(sorted(e["pc"] for e in report("pointer")["entries"] if e["role"] == "callee") == ["0x19", "0x1b"],
            "both functions behind the pointer are callees", result)

    shared = common("shared", SHARED)

    def callees():
        return [e["pc"] for e in report("shared")["entries"] if e["role"] == "callee"]

    result = invoke([*shared, "--fold"])
    require(result.returncode == 0 and "0x7" not in callees(),
            "without the option the second entry to the shared block looks like a loop, so its function is no callee",
            result)
    result = invoke([*shared, "--fold", "--split-control"])
    require(result.returncode == 0 and "0x7" in callees(), "with it the function is a callee", result)

    result = invoke([*pointer, "--split-control", "--memret", "callnext"])
    require(result.returncode == 2 and "only in regular mode" in result.stderr,
            "--split-control is refused with the memory-tracking mode", result)

    registry_root = root / "registry-root"
    (registry_root / "Blanc/Lift").mkdir(parents=True)
    shutil.copyfile(ROOT / "Blanc/Lift/Transfer.lean", registry_root / "Blanc/Lift/Transfer.lean")
    shutil.copyfile(root / "pointer.hex", registry_root / "runtime.hex")
    registry = root / "registry.json"

    def write_registry(value):
        registry.write_text(json.dumps({"certificates": [{
            "id": "split-control", "namespace": "Blanc.Lift.SplitControl", "cert": "Cert.lean",
            "input": {"hex": "runtime.hex", "runtime_sha256": hashlib.sha256(bytes.fromhex(POINTER)).hexdigest(),
                      "file_sha256": hashlib.sha256((root / "pointer.hex").read_bytes()).hexdigest()},
            "options": {"fold": True, "split_control": value}}]}))
        return invoke(["--registry", str(registry), "--blanc-root", str(registry_root), "--write"])

    result = write_registry("yes")
    require(result.returncode != 0 and "must be a boolean" in result.stdout
            and not (registry_root / "Cert.lean").exists(), "a non-boolean registry option is refused", result)
    result = write_registry(True)
    require(result.returncode == 0
            and (registry_root / "Cert.lean").read_bytes() == (root / "pointer.lean").read_bytes(),
            "the registry option writes the command line's certificate", result)

print(f"OK — split-control option: {COUNT} controls; no Lean invoked")
