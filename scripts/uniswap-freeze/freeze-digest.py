#!/usr/bin/env python3
"""Closure digests of freeze pins, with the claim closure hash tool unmodified.

The claim closure hash gate (`scripts/check-claim-hash.sh`) digests the pins of
`scripts/ClaimCheck.lean` only, and binds their count to `scripts/check-claims.sh`.
A statement awaiting its proof is frozen by a digest of the same kind, computed
on a pin file of its own (`scripts/uniswap-freeze/Pins.lean`), so that freezing
it adds nothing to ClaimCheck and moves no committed manifest.  This runner:

1. loads `scripts/check-claim-hash.py` as a module, byte for byte as committed,
   and runs its in-memory self-test first (a comparison that has stopped biting
   cannot report digests);
2. checks what that gate checks before hashing that does not depend on
   ClaimCheck: every installed Lake package clean and at its
   `lake-manifest.json` rev, and the build certificate (reported; without a
   current certificate the run says UNCERTIFIED and exits 2 unless
   `--allow-uncertified` is given, in which case it says so in its verdict);
3. runs the unmodified driver `scripts/ClaimPinHash.lean` on the pin file
   (`lake env lean --run scripts/ClaimPinHash.lean PINS RECORDS FIXTURE`), which
   also serializes the 28-pair fixture and the 8 serializer checks;
4. applies the gate's own functions to the output: the running Lean is the
   `lean-toolchain` one, 8 serializer checks ran, the fixture separates every
   pair (`verify_fixture`), the Merkle table (`merkle`), the fully hashed
   package guards (`check_fully_hashed`), the real-record perturbation controls
   (`real_record_controls`), and the pin keys (`pin_keys`);
5. writes, into `--out DIR` (never `scripts/claim-pin-hash/`): `roots.tsv`
   (key, line, root digest), `closures.json` (per pin: root digest, closure size
   split by scope and by boundary package, Blanc modules touched, opaque
   constants and axioms reached), `closure-<n>.tsv` per pin (every constant in
   that pin's closure with its digest, for diffing two runs), and the gate's
   manifest files under `manifest/` (`write_manifest`, unmodified).

A digest covers what the gate's digests cover: a definition's type and body, a
theorem's statement only, an opaque constant's or axiom's name and type, an
inductive type's whole mutual block, Blanc and Jaune in full, every other
package and the toolchain by name and pinned revision.  Binder names, binder
annotations and metadata are ignored.

USE
  scripts/uniswap-freeze/freeze-digest.sh --out DIR [--pins FILE] [--allow-uncertified]
  scripts/uniswap-freeze/freeze-digest.sh --out DIR --control \
      --pins scripts/uniswap-freeze/NegativeControl.lean --allow-uncertified
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
HASHER = ROOT / "scripts" / "check-claim-hash.py"
DEFAULT_PINS = "scripts/uniswap-freeze/Pins.lean"
DRIVER_TIMEOUT_S = 900


def load_hasher():
    previous = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec = importlib.util.spec_from_file_location("blanc_check_claim_hash", HASHER)
        if spec is None or spec.loader is None:
            raise SystemExit(f"cannot load {HASHER}")
        module = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = module
        spec.loader.exec_module(module)
    finally:
        sys.dont_write_bytecode = previous
    return module


def run_driver(pins: str, records: Path, fixture: Path, log: Path, hasher) -> float:
    start = time.monotonic()
    with log.open("wb") as handle:
        try:
            status = subprocess.run(
                ["lake", "env", "lean", "--run", hasher.DRIVER, pins, str(records), str(fixture)],
                cwd=ROOT, stdout=handle, stderr=subprocess.STDOUT,
                timeout=DRIVER_TIMEOUT_S).returncode
        except subprocess.TimeoutExpired:
            raise hasher.GateError(f"closure driver exceeded {DRIVER_TIMEOUT_S} s")
    if status != 0:
        tail = log.read_text(errors="replace").splitlines()[-40:]
        raise hasher.GateError("closure driver failed (exit %d); log tail:\n%s" % (status, "\n".join(tail)))
    return time.monotonic() - start


def closure_of(records: dict, start: str) -> list[str]:
    seen, stack = {start}, [start]
    while stack:
        for ref in records[stack.pop()]["r"]:
            if ref not in seen:
                seen.add(ref)
                stack.append(ref)
    seen.discard(start)
    return sorted(seen)


def describe(records: dict, digest: dict, pin: dict, key: str, hasher) -> dict:
    names = closure_of(records, pin["n"])
    scope = Counter()
    boundary_pkgs = Counter()
    kinds = Counter()
    blanc_modules: set[str] = set()
    jaune_modules: set[str] = set()
    opaque = []
    for name in names:
        rec = records[name]
        sc = hasher.scope_of(rec)
        kinds[rec["k"]] += 1
        if rec["k"] == "block":
            scope["blocks"] += 1
            continue
        scope[sc] += 1
        if sc == "boundary":
            boundary_pkgs[rec["p"]] += 1
        elif sc == "blanc":
            blanc_modules.add(rec["m"])
        elif sc == "jaune":
            jaune_modules.add(rec["m"])
        if rec["k"] in ("opaque", "axiom") and sc != "boundary":
            opaque.append(f"{name} ({rec['k']}, {sc}, {rec['m']})")
    return {
        "key": key, "line": pin["line"], "root": digest[pin["n"]],
        "closure_records": len(names),
        "constants": {"blanc": scope["blanc"], "jaune": scope["jaune"], "local": scope["local"],
                      "other (boundary)": scope["boundary"], "inductive blocks": scope["blocks"]},
        "boundary_packages": dict(sorted(boundary_pkgs.items())),
        "kinds": dict(sorted(kinds.items())),
        "blanc_modules": sorted(blanc_modules),
        "jaune_module_count": len(jaune_modules),
        "hashed_opaque_or_axiom": opaque,
        "names": names,
    }


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--pins", default=DEFAULT_PINS)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--allow-uncertified", action="store_true")
    parser.add_argument("--control", action="store_true",
                        help="negative-control run: skip the fully hashed and real-record guards, which an "
                             "empty closure fails by design, and print CONTROL instead of a digest verdict")
    args = parser.parse_args(argv)
    hasher = load_hasher()
    out = args.out.resolve()
    if (ROOT / "scripts" / "claim-pin-hash").resolve() in (out, *out.parents):
        print("REFUSED — freeze digest: --out may not be the committed claim-hash manifest")
        return 2
    start = time.monotonic()
    if hasher.self_test(quiet=True) != 0:
        print("REGRESSION — freeze digest: the claim-hash in-memory controls did not bite")
        return 1
    try:
        deps = hasher.dependency_identities(ROOT)
        packages = hasher.check_installed_packages(ROOT)
        certified = True
        try:
            currency, certificate = hasher.artifact_currency(ROOT)
            hasher.check_fully_hashed_currency(certificate)
        except hasher.GateError as error:
            certified = False
            currency = f"UNCERTIFIED ({error})"
            if not args.allow_uncertified:
                print(f"UNCERTIFIED — freeze digest: {error}")
                return 2
        with tempfile.TemporaryDirectory(prefix="freeze-digest-") as tmp:
            work = Path(tmp)
            records_file, fixture_file = work / "records.jsonl", work / "fixture.jsonl"
            wall = run_driver(args.pins, records_file, fixture_file, work / "driver.log", hasher)
            records, pins, lean_stats = hasher.load_records(records_file)
            hasher.check_lean_version(ROOT, lean_stats.get("lean_version", "?"))
            if lean_stats.get("serializer_checks") != hasher.SERIALIZER_CHECKS:
                raise hasher.GateError(f"serializer checks: {lean_stats.get('serializer_checks')} ran")
            fixture_pairs = hasher.verify_fixture(fixture_file, deps)
            digest, _ = hasher.merkle(records, deps)
            if args.control:
                fully, controls = "skipped (--control)", "skipped (--control)"
            else:
                fully = hasher.check_fully_hashed(records, lean_stats)
                controls = hasher.real_record_controls(records, pins, digest, deps, work)
            keys = hasher.pin_keys(pins, digest)
            out.mkdir(parents=True, exist_ok=True)
            hasher.write_manifest(out / "manifest", records, pins, digest, deps)
            rows, report = [], []
            for i, pin in enumerate(sorted(pins, key=lambda p: p["ordinal"]), 1):
                d = describe(records, digest, pin, keys[pin["n"]], hasher)
                names = d.pop("names")
                (out / f"closure-{i}.tsv").write_text(
                    "".join(f"{n}\t{records[n]['k']}\t{hasher.scope_of(records[n])}\t{digest[n]}\n" for n in names))
                rows.append(f"{d['key']}\t{d['line']}\t{d['root']}")
                report.append(d)
            (out / "roots.tsv").write_text("\n".join(rows) + "\n")
            (out / "closures.json").write_text(json.dumps({
                "pins_file": args.pins, "certified": certified, "artifacts": currency,
                "dependencies": deps, "lean": lean_stats, "fixture_pairs": fixture_pairs,
                "fully_hashed": fully, "real_record_controls": controls,
                "driver_wall_s": round(wall, 1), "total_wall_s": round(time.monotonic() - start, 1),
                "pins": report}, indent=1) + "\n")
    except hasher.GateError as error:
        print(f"REGRESSION — freeze digest: {error}")
        return 1
    for d in report:
        c = d["constants"]
        print(f"{d['key']}\t{d['root']}\tclosure={d['closure_records']} blanc={c['blanc']} "
              f"jaune={c['jaune']} other={c['other (boundary)']} blocks={c['inductive blocks']}")
    verdict = "CONTROL" if args.control else "OK" if certified else "OK-UNCERTIFIED"
    print(f"{verdict} — freeze digest: {len(report)} pin(s) from {args.pins}; artifacts: {currency}; "
          f"{packages} Lake packages at their pinned revs; fixture pairs={fixture_pairs}; "
          f"real-record controls: {controls}; driver={wall:.1f}s total={time.monotonic() - start:.1f}s; "
          f"written to {out}")
    return 0 if certified and not args.control else 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
