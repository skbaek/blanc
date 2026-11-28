#!/usr/bin/env python3
"""Freeze records for statements awaiting their proofs: generate one, check against one.

A headline statement is frozen before its proof starts by the digest of what it
means: the statement and every definition beneath it.  The digest comes from
the claim closure hash tool (`scripts/ClaimPinHash.lean`, the Lean driver, and
`scripts/check-claim-hash.py`, the Merkle table), run on a pins file of the
goal's own (`scripts/statement-freeze/<goal>/Pins.lean`) instead of
`scripts/ClaimCheck.lean`, so a freeze adds nothing to ClaimCheck and moves no
committed manifest.

A pin is written `example : S → S := id` for a transparent `S : Prop`.  The
driver hashes a pin's TYPE and walks the closure of the constants the type
names, so this type reaches `S`'s whole definitional closure; the proof plays
no part.  `example : Prop := S` hashes `Prop` alone and is refused here.

Modes

  generate --pins FILE --record OUT [--closures OUT] [--report DIR] [--note TEXT]
      Computes the digests and writes a record to OUT (and, with --closures,
      the closure listing a later check uses to name what moved).  Prints
      GENERATED, never OK: writing a record is not checking one, and adopting a
      record as frozen is the user's decision.  Refuses if OUT (or the
      closures path) exists: a new record gets a new path.

  check --record FILE [--closures FILE]
      Recomputes on the certified tree and FAILS CLOSED unless every condition
      below holds; every failed condition is printed, not only the first.  A
      missing or unreadable record fails.  The verdict prints the record
      file's SHA-256 and quotes its commit and note as the record's own words:
      which record is the adopted one is known only from the adoption entry
      that quotes that hash, never from the record itself.

What a run requires, in both modes (any failure stops it or fails it):
  * the tool's in-memory self-test bites;
  * the build certificate matches the sources (`artifact_currency`) and lists
    Jaune as checked; every installed Lake package is clean and at its
    `lake-manifest.json` rev; the running Lean is the `lean-toolchain` one;
  * the worktree has no uncommitted or untracked change under `Blanc/`,
    `scripts/statement-freeze/`, the two tool files, `scripts/gate-cache.py`
    and what it loads or runs for the certificate (`gate_semaphore.py`,
    `gate_cache_lock.py`, `build-source-currency.lean`),
    `scripts/certify-checked-build.sh`, `lakefile.lean`, `lake-manifest.json`
    or `lean-toolchain`, so what runs is committed (the certificate does not
    cover `scripts/`);
  * the pins file is a tracked file under `scripts/statement-freeze/`;
  * the driver's 8 serializer checks and 28 fixture pairs pass, the fully
    hashed package guards hold, and the real-record perturbation controls bite.

What check compares, against the record:
  * the record's schema (a record of another schema fails by name); the
    SHA-256 of the pins file, of the two tool files, and of the checker
    (this file and scripts/gate-cache.py: a committed improvement to either
    fails every older record, saying the checker changed, until the record
    is regenerated and re-adopted); the dependency identities of every boundary package the closures
    reach (toolchain, Mathlib, Batteries: hashed by name and revision);
  * every recorded key is computed, with the recorded digest; no computed key
    is missing from the record;
  * every pin, recorded or not, is well formed: its key is `stmt:<S>` with `S`
    a Blanc definition the walk reached, its type is exactly `S → S` (one
    reference, `S`), and its closure is not empty.
  The Blanc commit in the record is for the reader: a check cannot compare a
  commit with itself.  On a moved digest, given the closure listing written by
  generate, the failure names the constants of that closure whose own digests
  differ, and among them those whose content moved (every reference unchanged).

A digest covers what the tool's digests cover: a definition's type and body, a
theorem's statement only, an opaque constant's or axiom's name and type, an
inductive type's whole mutual block with every name in it, Blanc and Jaune in
full, every other package and the toolchain by name and pinned revision.
Binder names, binder annotations and metadata are ignored.

The tool files are loaded from the working tree and required to be clean
against `HEAD` (above), so what runs is the committed tool.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
HASHER = ROOT / "scripts" / "check-claim-hash.py"
TOOL_FILES = ("scripts/ClaimPinHash.lean", "scripts/check-claim-hash.py")
# The checker: this file decides the verdict, gate-cache.py decides whether the
# build is certified.  Both are hashed in the record, so a committed change to
# either fails every check against an older record until it is re-adopted.
CHECKER_FILES = ("scripts/statement-freeze/statement-freeze.py", "scripts/gate-cache.py")
# Clean against HEAD: the source, the freeze folder, the tool and the checker,
# what gate-cache.py loads or runs for the certificate check (gate_semaphore.py,
# gate_cache_lock.py, build-source-currency.lean), the script that writes the
# certificate (certify-checked-build.sh), and the Lake configuration.
CLEAN_PATHS = ("Blanc", "scripts/statement-freeze", *TOOL_FILES, "scripts/gate-cache.py",
               "scripts/gate_semaphore.py", "scripts/gate_cache_lock.py", "scripts/build-source-currency.lean",
               "scripts/certify-checked-build.sh", "lakefile.lean", "lake-manifest.json", "lean-toolchain")
PINS_PREFIX = "scripts/statement-freeze/"
SCHEMA = "statement-freeze/v2"
CANONICAL_PIN = "pin u=0 type=1\nC0{}\nF0,0"
KEY = re.compile(r"^stmt:([^#~\s]+)$")


class FreezeError(Exception):
    pass


# ---------------------------------------------------------------- the tool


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
    """The tool's own `run_driver`, pointed at the pin file.  The tool's function
    reads its module-level `CLAIMCHECK` when called, so setting that attribute on
    this process's loaded copy of the module (never the file) runs the driver on
    `pins` instead of `scripts/ClaimCheck.lean`.  The tool's function has no
    timeout; `statement-freeze.sh` bounds the whole run."""
    hasher.CLAIMCHECK = pins
    return hasher.run_driver(ROOT, records, fixture, log)


# ---------------------------------------------------------------- the tree


def git(*args: str) -> str:
    out = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, timeout=120)
    if out.returncode != 0:
        raise FreezeError(f"git {' '.join(args)} failed: {out.stderr.strip()}")
    return out.stdout


def sha256_file(rel: str) -> str:
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def tree_state(pins: str) -> dict:
    """Commit, cleanliness and file hashes; raises if the pins file is not a
    tracked file under scripts/statement-freeze/."""
    if Path(pins).is_absolute() or ".." in Path(pins).parts or not pins.startswith(PINS_PREFIX):
        raise FreezeError(f"the pins file must be a repository path under {PINS_PREFIX}: {pins}")
    if not (ROOT / pins).is_file():
        raise FreezeError(f"pins file not found: {pins}")
    if not git("ls-files", "--", pins).strip():
        raise FreezeError(f"pins file is not tracked by git: {pins}")
    dirty = [line for line in git("status", "--porcelain", "--untracked-files=all", "--", *CLEAN_PATHS).splitlines() if line]
    return {
        "commit": git("rev-parse", "HEAD").strip(),
        "dirty": dirty,
        "pins_hash": sha256_file(pins),
        "tool_hashes": {rel: sha256_file(rel) for rel in TOOL_FILES},
        "checker_hashes": {rel: sha256_file(rel) for rel in CHECKER_FILES},
    }


# ---------------------------------------------------------------- one computation


def compute(pins: str, hasher, work: Path) -> dict:
    deps = hasher.dependency_identities(ROOT)
    packages = hasher.check_installed_packages(ROOT)
    try:
        currency, certificate = hasher.artifact_currency(ROOT)
        hasher.check_fully_hashed_currency(certificate)
    except hasher.GateError as error:
        raise FreezeError(f"UNCERTIFIED: {error}") from None
    records_file, fixture_file = work / "records.jsonl", work / "fixture.jsonl"
    wall = run_driver(pins, records_file, fixture_file, work / "driver.log", hasher)
    records, pin_recs, lean_stats = hasher.load_records(records_file)
    hasher.check_lean_version(ROOT, lean_stats.get("lean_version", "?"))
    if lean_stats.get("serializer_checks") != hasher.SERIALIZER_CHECKS:
        raise hasher.GateError(f"serializer checks: {lean_stats.get('serializer_checks')} ran")
    fixture_pairs = hasher.verify_fixture(fixture_file, deps)
    digest, _ = hasher.merkle(records, deps)
    hasher.check_fully_hashed(records, lean_stats)
    controls = hasher.real_record_controls(records, pin_recs, digest, deps, work)
    keys = hasher.pin_keys(pin_recs, digest)
    used = sorted({rec["p"] for rec in records.values() if rec["k"] == "boundary"})
    return {"records": records, "pins": sorted(pin_recs, key=lambda p: p["ordinal"]), "digest": digest,
            "keys": keys, "deps": {p: deps[p] for p in used}, "lean": lean_stats,
            "fixture_pairs": fixture_pairs, "controls": controls, "currency": currency,
            "packages": packages, "driver_wall_s": wall}


def closure_of(records: dict, start: str) -> list[str]:
    seen, stack = {start}, [start]
    while stack:
        for ref in records[stack.pop()]["r"]:
            if ref not in seen:
                seen.add(ref)
                stack.append(ref)
    seen.discard(start)
    return sorted(seen)


def malformed(run: dict) -> list[str]:
    """Pins that cover nothing or are not of the freeze form."""
    out = []
    records = run["records"]
    for pin in run["pins"]:
        key = run["keys"][pin["n"]]
        where = f"pin {key} (line {pin['line']})"
        match = KEY.match(key)
        if not match:
            out.append(f"{where}: key is not stmt:<S> (a repeated statement, or a pin whose type is "
                       f"not about one Blanc statement, such as `example : Prop := S`)")
        else:
            target = match.group(1)
            rec = records.get(target)
            if rec is None or rec["k"] != "def" or hasher_scope(rec) != "blanc":
                out.append(f"{where}: {target} is not a Blanc definition reached by the walk")
            elif pin["r"] != [target] or pin["s"] != CANONICAL_PIN:
                out.append(f"{where}: its type is not exactly `{target} → {target}` "
                           f"(references {pin['r']})")
        if not closure_of(records, pin["n"]):
            out.append(f"{where}: its closure is empty, so its digest covers nothing")
    return out


def hasher_scope(rec: dict) -> str:
    if rec["k"] == "boundary":
        return "boundary"
    return rec.get("sc") or "blanc"


# ---------------------------------------------------------------- record


def write_record(path: Path, state: dict, pins: str, run: dict, note: str) -> None:
    lines = [
        "# Statement-freeze record (scripts/statement-freeze/statement-freeze.py).",
        "# A record is frozen only when the user adopts it; this line does not say it is.",
        f"schema\t{SCHEMA}",
    ]
    if note:
        lines.append(f"note\t{note}")
    lines += [
        f"commit\t{state['commit']}",
        f"pins_file\t{pins}\t{state['pins_hash']}",
        *(f"tool\t{rel}\t{h}" for rel, h in state["tool_hashes"].items()),
        *(f"checker\t{rel}\t{h}" for rel, h in state["checker_hashes"].items()),
        *(f"dep\t{p}\t{ident}" for p, ident in sorted(run["deps"].items())),
    ]
    for pin in run["pins"]:
        n = pin["n"]
        lines.append(f"pin\t{run['keys'][n]}\t{run['digest'][n]}\t{len(closure_of(run['records'], n))}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n")


def read_record(path: Path) -> dict:
    if not path.is_file():
        raise FreezeError(f"no record at {path}")
    rec = {"schema": None, "note": None, "commit": None, "pins_file": None, "tools": {}, "checkers": {},
           "deps": {}, "pins": {}}
    for number, raw in enumerate(path.read_text().splitlines(), 1):
        if not raw.strip() or raw.startswith("#"):
            continue
        f = raw.split("\t")
        kind = f[0]
        try:
            if kind == "schema":
                rec["schema"] = f[1]
            elif kind == "note":
                rec["note"] = f[1]
            elif kind == "commit":
                rec["commit"] = f[1]
            elif kind == "pins_file":
                rec["pins_file"] = (f[1], f[2])
            elif kind == "tool":
                rec["tools"][f[1]] = f[2]
            elif kind == "checker":
                rec["checkers"][f[1]] = f[2]
            elif kind == "dep":
                rec["deps"][f[1]] = f[2]
            elif kind == "pin":
                if f[1] in rec["pins"]:
                    raise FreezeError(f"record line {number}: key {f[1]} twice")
                rec["pins"][f[1]] = f[2]
            elif rec["schema"] == SCHEMA:
                raise FreezeError(f"record line {number}: unknown field {kind!r}")
        except IndexError:
            raise FreezeError(f"record line {number}: too few fields") from None
    if rec["schema"] != SCHEMA:
        raise FreezeError(f"record schema is {rec['schema']!r}; this checker reads only {SCHEMA!r}, so the "
                          f"record must be regenerated and re-adopted")
    if (rec["pins_file"] is None or not rec["pins"] or set(rec["tools"]) != set(TOOL_FILES)
            or set(rec["checkers"]) != set(CHECKER_FILES)):
        raise FreezeError("record is incomplete (pins_file, both tool hashes, both checker hashes and at least "
                          "one pin are required)")
    return rec


def write_closures(path: Path, run: dict) -> None:
    rows = []
    for pin in run["pins"]:
        key = run["keys"][pin["n"]]
        rows += [f"{key}\t{n}\t{run['digest'][n]}" for n in closure_of(run["records"], pin["n"])]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(rows) + "\n")


def read_closures(path: Path) -> dict[str, dict[str, str]]:
    out: dict[str, dict[str, str]] = {}
    for line in path.read_text().splitlines():
        if line:
            key, name, value = line.split("\t")
            out.setdefault(key, {})[name] = value
    return out


def what_moved(run: dict, pin: dict, saved: dict[str, str], limit: int = 30) -> list[str]:
    records, digest = run["records"], run["digest"]
    now = {n: digest[n] for n in closure_of(records, pin["n"])}
    changed = sorted(n for n in now if n in saved and saved[n] != now[n])
    added = sorted(set(now) - set(saved))
    gone = sorted(set(saved) - set(now))
    moved = set(changed) | set(added)
    origins = sorted(n for n in moved if all(r not in moved for r in records[n]["r"]))
    if not moved and not gone:
        return ["    no constant of this pin's closure moved against the listing: the recorded digest is "
                "not what this closure gives (was the record edited?)"]
    out = [f"    content moved in {len(origins)} constant(s): " + ", ".join(
        f"{n} [{records[n]['m']}, {hasher_scope(records[n])}]" for n in origins[:limit])]
    further = sorted(moved - set(origins))
    out.append(f"    {len(further)} further constant(s) moved through them"
               + (": " + ", ".join(further[:limit]) + (" ..." if len(further) > limit else "") if further else ""))
    if gone:
        out.append(f"    {len(gone)} constant(s) left the closure: " + ", ".join(gone[:limit]))
    return out


# ---------------------------------------------------------------- report


def describe(run: dict, pin: dict) -> dict:
    records = run["records"]
    names = closure_of(records, pin["n"])
    scope, pkgs, kinds = Counter(), Counter(), Counter()
    blanc_modules = set()
    for name in names:
        rec = records[name]
        kinds[rec["k"]] += 1
        if rec["k"] == "block":
            scope["blocks"] += 1
            continue
        sc = hasher_scope(rec)
        scope[sc] += 1
        if sc == "boundary":
            pkgs[rec["p"]] += 1
        elif sc == "blanc":
            blanc_modules.add(rec["m"])
    return {"key": run["keys"][pin["n"]], "line": pin["line"], "root": run["digest"][pin["n"]],
            "closure_records": len(names),
            "constants": {"blanc": scope["blanc"], "jaune": scope["jaune"], "other (boundary)": scope["boundary"],
                          "inductive blocks": scope["blocks"]},
            "boundary_packages": dict(sorted(pkgs.items())), "kinds": dict(sorted(kinds.items())),
            "blanc_modules": sorted(blanc_modules)}


def write_report(out: Path, run: dict, state: dict, pins: str) -> None:
    out.mkdir(parents=True, exist_ok=True)
    report = []
    for i, pin in enumerate(run["pins"], 1):
        report.append(describe(run, pin))
        names = closure_of(run["records"], pin["n"])
        (out / f"closure-{i}.tsv").write_text("".join(
            f"{n}\t{run['records'][n]['k']}\t{hasher_scope(run['records'][n])}\t{run['digest'][n]}\n" for n in names))
    (out / "closures.json").write_text(json.dumps({
        "pins_file": pins, "commit": state["commit"], "pins_hash": state["pins_hash"],
        "tool_hashes": state["tool_hashes"], "artifacts": run["currency"], "dependencies": run["deps"],
        "lean": run["lean"], "fixture_pairs": run["fixture_pairs"], "real_record_controls": run["controls"],
        "driver_wall_s": round(run["driver_wall_s"], 1), "pins": report}, indent=1) + "\n")


# ---------------------------------------------------------------- modes


def generate(args, hasher) -> int:
    for out in (args.record, args.closures):
        if out is not None and out.exists():
            print(f"REFUSED — statement freeze: {out} exists; a new record gets a new path (nothing overwritten)")
            return 2
    state = tree_state(args.pins)
    if state["dirty"]:
        print("REGRESSION — statement freeze: refusing to generate on uncommitted changes: " + "; ".join(state["dirty"]))
        return 1
    with tempfile.TemporaryDirectory(prefix="statement-freeze-") as tmp:
        run = compute(args.pins, hasher, Path(tmp))
    bad = malformed(run)
    if bad:
        print("REGRESSION — statement freeze: refusing to record malformed pins:\n  " + "\n  ".join(bad))
        return 1
    write_record(args.record, state, args.pins, run, args.note or "")
    if args.closures:
        write_closures(args.closures, run)
    if args.report:
        write_report(args.report, run, state, args.pins)
    for pin in run["pins"]:
        print(f"{run['keys'][pin['n']]}\t{run['digest'][pin['n']]}\tclosure={len(closure_of(run['records'], pin['n']))}")
    print(f"GENERATED — statement freeze: {len(run['pins'])} pin(s) of {args.pins} (sha256 {state['pins_hash'][:16]}) "
          f"at commit {state['commit'][:12]}; record {args.record}; artifacts: {run['currency']}; "
          f"fixture pairs={run['fixture_pairs']}; tools " + ", ".join(f"{k} {v[:16]}" for k, v in state["tool_hashes"].items()))
    return 0


def check(args, hasher) -> int:
    rec = read_record(args.record)
    pins, pins_hash = rec["pins_file"]
    failures: list[str] = []
    details: dict[int, list[str]] = {}
    state = tree_state(pins)
    if state["dirty"]:
        failures.append("uncommitted or untracked changes: " + "; ".join(state["dirty"]))
    if state["pins_hash"] != pins_hash:
        failures.append(f"pins file {pins} hashes {state['pins_hash'][:16]}, recorded {pins_hash[:16]}")
    for rel in TOOL_FILES:
        if state["tool_hashes"][rel] != rec["tools"][rel]:
            failures.append(f"tool file {rel} hashes {state['tool_hashes'][rel][:16]}, recorded {rec['tools'][rel][:16]}")
    for rel in CHECKER_FILES:
        if state["checker_hashes"][rel] != rec["checkers"][rel]:
            failures.append(f"the checker changed since the record: {rel} hashes {state['checker_hashes'][rel][:16]}, "
                            f"recorded {rec['checkers'][rel][:16]}; read the change, then regenerate the record "
                            f"and have it re-adopted")
    with tempfile.TemporaryDirectory(prefix="statement-freeze-") as tmp:
        run = compute(pins, hasher, Path(tmp))
    if run["deps"] != rec["deps"]:
        failures.append(f"dependency identities moved (every digest moves with them): recorded {rec['deps']}, now {run['deps']}")
    failures += malformed(run)
    saved = read_closures(args.closures) if args.closures else None
    computed = {run["keys"][p["n"]]: p for p in run["pins"]}
    for key in sorted(set(rec["pins"]) - set(computed)):
        failures.append(f"recorded pin {key} is not computed (dropped, or its key changed)")
    for key in sorted(set(computed) - set(rec["pins"])):
        failures.append(f"computed pin {key} (line {computed[key]['line']}) is not in the record")
    for key in sorted(set(computed) & set(rec["pins"])):
        now = run["digest"][computed[key]["n"]]
        if now != rec["pins"][key]:
            failures.append(f"pin {key}: digest {now[:16]}, recorded {rec['pins'][key][:16]}")
            if saved is not None and key in saved:
                details[len(failures) - 1] = what_moved(run, computed[key], saved[key])
    record_sha = hashlib.sha256(args.record.read_bytes()).hexdigest()
    head = (f"record {args.record} sha256 {record_sha} (record says: commit {(rec['commit'] or '?')[:12]}"
            + (f", note \"{rec['note']}\"" if rec["note"] else "") + f"; now at {state['commit'][:12]})")
    if failures:
        for i, line in enumerate(failures):
            print(line)
            for detail in details.get(i, []):
                print(detail)
        print(f"REGRESSION — statement freeze: {len(failures)} finding(s) against {head}")
        return 1
    print(f"OK — statement freeze: {len(rec['pins'])} pin(s) unchanged against {head}; pins, tool and checker "
          f"files as recorded; artifacts: {run['currency']}; fixture pairs={run['fixture_pairs']}")
    return 0


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="mode", required=True)
    g = sub.add_parser("generate")
    g.add_argument("--pins", required=True)
    g.add_argument("--record", type=Path, required=True)
    g.add_argument("--closures", type=Path)
    g.add_argument("--report", type=Path)
    g.add_argument("--note", default="")
    c = sub.add_parser("check")
    c.add_argument("--record", type=Path, required=True)
    c.add_argument("--closures", type=Path)
    args = parser.parse_args(argv)
    manifest = (ROOT / "scripts" / "claim-pin-hash").resolve()
    for out in (getattr(args, "record", None), getattr(args, "closures", None), getattr(args, "report", None)):
        if args.mode == "generate" and out is not None and manifest in (out.resolve(), *out.resolve().parents):
            print("REFUSED — statement freeze: never write under scripts/claim-pin-hash/")
            return 2
    hasher = load_hasher()
    if hasher.self_test(quiet=True) != 0:
        print("REGRESSION — statement freeze: the claim-hash in-memory controls did not bite")
        return 1
    start = time.monotonic()
    try:
        code = generate(args, hasher) if args.mode == "generate" else check(args, hasher)
    except FreezeError as error:
        if str(error).startswith("UNCERTIFIED"):
            print(f"UNCERTIFIED — statement freeze: {str(error)[len('UNCERTIFIED: '):]}")
            return 2
        print(f"REGRESSION — statement freeze: {error}")
        return 1
    except hasher.GateError as error:
        print(f"REGRESSION — statement freeze: {error}")
        return 1
    print(f"wall {time.monotonic() - start:.1f}s")
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
