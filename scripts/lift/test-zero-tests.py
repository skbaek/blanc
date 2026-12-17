#!/usr/bin/env python3
"""Controls for `--zero-tests` / registry option `zero_tests`; no Lean invocation.

The program is the 22 bytes checked in Lean by `Blanc/Lift/LiftControls.lean`: two zero tests of
one word, the paths between them leaving stacks of different heights (solc's legacy try/catch).
That the checker's rule is sound is `nextFrames_sound`; these controls cover the producer only:
the option is what makes the program liftable, the registry forwards it, and the producer's
self-check, the mirror of `checkNode`, accepts the result.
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
CODE = "3480156009576063905b801560145790505000fe5b00"
# Programs that lift only if the producer uses everything the checker knows about a tested word.
LIFTS = {
    # The jump back enters a frame that keeps the zero: its check is skipped for the nonzero word.
    "a zero test may jump to an entry whose frame keeps the zero": "5f5b5034801560015700",
    # Zero takes the first jump and a nonzero word the second, so the POP is dead.
    "the fallthrough knows the word is nonzero": "348015600a57600a57505b00",
    # Both sides meet at 0x07 under a zero, which decides the JUMPI there.
    "a known zero survives a join": "5f3480156007575b9060075700",
    # Past the end of the code the EVM stops, here after PC.
    "code may end without a halting instruction": "58",
}
COUNT = 0


def invoke(args):
    return subprocess.run([sys.executable, "-B", str(PRODUCER), *args],
                          cwd=ROOT, capture_output=True, text=True, timeout=30)


def require(condition, label, result):
    global COUNT
    if not condition:
        raise AssertionError(f"{label}\nexit={result.returncode}\n{result.stdout}{result.stderr}")
    COUNT += 1


with tempfile.TemporaryDirectory(prefix="lift-zero-tests-") as directory:
    root = Path(directory)
    runtime = root / "runtime.hex"
    runtime.write_text(CODE + "\n")
    digest = hashlib.sha256(bytes.fromhex(CODE)).hexdigest()
    cert = root / "cli.lean"
    common = ["--hex", str(runtime), "--sha256", digest, "--namespace", "Blanc.Lift.ZeroTestControl",
              "--blanc-root", str(ROOT), "--cert-out", str(cert)]

    # The dead side of the second test underflows the stack unless the word is known to be zero.
    for options in ([], ["--fold", "--decide-jumpi"]):
        result = invoke([*common, *options])
        require(result.returncode != 0 and not cert.exists()
                and "Stack underflow at 0x000f" in result.stdout + result.stderr,
                f"without --zero-tests {options} the program is refused", result)
    result = invoke([*common, "--zero-tests"])
    require(result.returncode == 0 and "Self-check verdict: PASS" in result.stdout,
            "--zero-tests lifts the program and the self-check accepts it", result)
    refused = root / "refused.lean"
    result = invoke([*common[:-1], str(refused), "--zero-tests", "--memret", "callnext"])
    require(result.returncode == 2 and "only in regular mode" in result.stderr and not refused.exists(),
            "--zero-tests is refused with the memory-tracking mode", result)

    for label, program in LIFTS.items():
        source = root / "program.hex"
        source.write_text(program + "\n")
        result = invoke(["--hex", str(source), "--sha256", hashlib.sha256(bytes.fromhex(program)).hexdigest(),
                         "--namespace", "Blanc.Lift.ZeroTestProgram", "--blanc-root", str(ROOT),
                         "--cert-out", str(root / "program.lean"), "--zero-tests"])
        require(result.returncode == 0 and "Self-check verdict: PASS" in result.stdout, label, result)

    registry_root = root / "registry-root"
    (registry_root / "Blanc/Lift").mkdir(parents=True)
    shutil.copyfile(ROOT / "Blanc/Lift/Transfer.lean", registry_root / "Blanc/Lift/Transfer.lean")
    shutil.copyfile(runtime, registry_root / "runtime.hex")
    registry = root / "registry.json"
    registry.write_text(json.dumps({"certificates": [{
        "id": "zero-tests-control", "namespace": "Blanc.Lift.ZeroTestControl", "cert": "Cert.lean",
        "input": {"hex": "runtime.hex", "runtime_sha256": digest,
                  "file_sha256": hashlib.sha256(runtime.read_bytes()).hexdigest()},
        "options": {"zero_tests": True}}]}))
    result = invoke(["--registry", str(registry), "--blanc-root", str(registry_root), "--write"])
    require(result.returncode == 0 and (registry_root / "Cert.lean").read_bytes() == cert.read_bytes(),
            "the registry option writes the command line's certificate", result)
    rows = json.loads(registry.read_text())
    rows["certificates"][0]["options"]["fold_div_or"] = True
    registry.write_text(json.dumps(rows))
    result = invoke(["--registry", str(registry), "--blanc-root", str(registry_root), "--write"])
    require(result.returncode == 0, "in a registry row too, zero_tests is enough for fold_div_or", result)

print(f"OK — zero-tests option: {COUNT} controls; no Lean invoked")
