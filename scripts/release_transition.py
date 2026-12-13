"""Candidate-only, reversible transition from the six-family corpus.

Read the old working tree only after checking its identity. The new side is
untrusted Git data: never import or execute anything from the replacement.
No writer, checkout, tag or index change. The two commits are the blob stores.
"""

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

import release_transition_claims as claims
import release_transition_lifts as lifts

BASE = "e639011289b6edb1f57131d1da32f7d4f1f7b287"
KEYS = ("withdrawal-request", "builder-request", "consolidation-request",
        "beacon-deposit", "beacon-roots", "history-storage")
NEW = {"uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-v4-usdc", "alm-proxy"}
LAYERS = ("family", "shared", "infrastructure", "replacement")
DRIVERS = {"doc-counts", "claims", "claim-hash"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def tree(git, rev):
    entries = {}
    for line in git("ls-tree", "-rz", rev, binary=True).split(b"\0")[:-1]:
        meta, path = line.split(b"\t", 1)
        mode, kind, oid = meta.decode().split()
        require(kind == "blob" and mode in ("100644", "100755"), f"unsupported mode {mode}")
        entries[path.decode()] = [mode, oid]
    return entries


def verify_blobs(root, old, target):
    """Read each Git object once, independently verifying its type, length and bytes."""
    oids = sorted({oid for entries in (old, target) for _, oid in entries.values()})
    digests = {}
    with tempfile.TemporaryFile() as requests:
        requests.write("".join(oid + "\n" for oid in oids).encode())
        requests.seek(0)
        cmd = ["git", "-C", root, "--no-replace-objects", "cat-file", "--batch"]
        with subprocess.Popen(cmd, stdin=requests, stdout=subprocess.PIPE) as proc:
            for oid in oids:
                fields = proc.stdout.readline().split()
                require(len(fields) == 3 and fields[:2] == [oid.encode(), b"blob"],
                        f"missing blob: {oid}")
                size = int(fields[2])
                data = proc.stdout.read(size)
                require(len(data) == size and proc.stdout.read(1) == b"\n", "truncated blob")
                header = b"blob " + fields[2] + b"\0"
                require(hashlib.sha1(header + data).hexdigest() == oid, f"corrupt blob: {oid}")
                digests[oid] = hashlib.sha256(data).hexdigest()
            require(not proc.stdout.read(1) and proc.wait() == 0, "blob reader failed")
    return digests


def tree_id(entries):
    """Rebuild Git's complete binary tree, including directory sort order and executable bits."""
    root = {}
    for path, pair in entries.items():
        *dirs, leaf = path.encode().split(b"/")
        node = root
        for part in dirs:
            node = node.setdefault(part + b"/", {})
        node[leaf] = pair

    def digest(node):
        payload = bytearray()
        for name, data in sorted(node.items()):
            if name.endswith(b"/"):
                mode, oid = b"40000", digest(data)
            else:
                mode, oid = data[0].encode(), bytes.fromhex(data[1])
            payload.extend(mode + b" " + name.rstrip(b"/") + b"\0" + oid)
        return hashlib.sha1(b"tree " + str(len(payload)).encode() + b"\0" + payload).digest()

    return digest(root).hex()


def replay(state, delta, reverse):
    result = state.copy()
    for path, pair in delta.items():
        before, after = reversed(pair) if reverse else pair
        require(before != after and result.get(path) == before, f"preimage mismatch: {path}")
        if after is None:
            del result[path]
        else:
            result[path] = after
    return result


def check_inverse(target, records, old):
    state = target
    seen = set()
    require([r["layer"] for r in records] == list(LAYERS), "wrong layer order")
    for row in reversed(records):
        require(not seen.intersection(row["paths"]), "path appears twice")
        seen.update(row["paths"])
        require(tree_id(state) == row["after"], "wrong layer output")
        state = replay(state, row["paths"], True)
        require(tree_id(state) == row["before"], "wrong inverse tree")
    require(state == old, "inverse did not recover the entire predecessor")


def partition(old, target, owners):
    groups = {layer: {} for layer in LAYERS}
    for p in sorted(old.keys() | target.keys()):
        if old.get(p) == target.get(p):
            continue
        if p not in old:
            layer = "replacement"
        elif p in owners:
            layer = "shared" if owners[p] == "shared" else "family"
        else:
            layer = "infrastructure"
        groups[layer][p] = [old.get(p), target.get(p)]
    records = []
    state = old
    for layer, delta in groups.items():
        nxt = replay(state, delta, False)
        records.append(dict(layer=layer, before=tree_id(state), after=tree_id(nxt), paths=delta))
        state = nxt
    require(state == target, "forward delta incomplete")
    check_inverse(target, records, old)
    return records


def old_owners(api, root, read):
    live = tomllib.loads(read(api.LIVE_SET).decode())
    layering = api.load_layering(root)
    require(tuple(live["live"]) == KEYS and set(layering.CONTRACTS) == set(KEYS),
            "all six predecessor families required in order")
    modules, comp = api.departing(layering, KEYS)
    require(len(modules) == len(set(modules)) == 382 and len(comp) == 87 and
            not api.composition_problems(comp), "incomplete composition group")
    # Read the effective declarations, including setdefault/extend and update.
    # No intermediate empty table is written or passed to a generator.
    classes = layering.classify()
    coupled = {api.module_path(m): list(layering.COMPOSITION[m]) for m in comp}
    owners = {api.module_path(m): classes[m] for m in modules + list(layering.SHARED)}
    for p, keys in coupled.items():
        owners[p] = next(k for k in KEYS if k in keys)
    require(len(owners) == 981 and set(owners.values()) == set(KEYS) | {"shared"},
            "incomplete predecessor classification")
    for k in KEYS:
        owners[f"{api.CLAIM_MAP_DIR}/{k}.md"] = k
        owners[f"{api.CLAIM_MAP_CHECKS}/{k}.py"] = k
    return live, owners, coupled


def check_successor(api, read, new, old, target, live, certs):
    for path in [api.CLAIMCHECK, api.ROOTS_TSV, "scripts/gate-registry.json", api.CERTIFICATES]:
        require(path in target, f"missing shared infrastructure: {path}")
    gates = json.loads(new("scripts/gate-registry.json"))["gates"]
    for name in DRIVERS:
        require(sum(g["id"] == name for g in gates) == 1, f"missing or duplicate gate: {name}")
    after = tomllib.loads(new(api.LIVE_SET).decode())
    active = set(after["live"])
    require(active and "usdc" not in active, "empty live set or archived usdc reused")
    require(len({x["key"] for x in after["released"]}) == len(after["released"])
            and not active.intersection(x["key"] for x in after["released"])
            and all(x in after["released"] for x in live["released"]), "archive entry changed")
    for p in old:
        if p.startswith("scripts/releases/"):
            require(target.get(p) == old[p], f"changed prior archive: {p}")
    rows = json.loads(new(api.CERTIFICATES))["certificates"]
    ids = {r["id"] for r in rows}
    require(len(ids) == len(rows) and ids, "empty or duplicate successor registry")
    pending = []
    if active != NEW:
        pending.append("install the four replacement live keys together")
    if not new(api.ROOTS_TSV).strip() or not new(api.CLAIMCHECK).strip():
        raise ValueError("empty claim driver or roots")
    if any(x["id"] in ids for x in certs):
        pending.append("retire predecessor certificate rows in the replacement")
    if new(api.ROOTS_TSV) == read(api.ROOTS_TSV) or new(api.CLAIMCHECK) == read(api.CLAIMCHECK):
        pending.append("install and verify the new claim driver and roots")
    if any(p in target for x in certs for p in x["outputs"]):
        pending.append("review retained predecessor lift outputs")
    for x in certs:
        x["retained_paths"] = [p for p in [x["input"], *x["outputs"]] if p in target]
    return pending


def evidence(api, root, args, pins):
    """Use the existing release reader, never starting an implicit census."""
    log = Path(args.catalogue).read_bytes()
    info, problem = api.catalogue_evidence(log.decode(), BASE)
    require(not problem, problem)
    require(re.search(rb"^- worktree: clean\s*$", log, re.M), "catalogue must name clean tree")
    info["log_sha256"] = api.sha256_bytes(log)
    census = Path(args.census)
    require(census.is_file(), "existing edge census required")
    blob = census.read_bytes()
    sha = api.sha256_bytes(blob)
    data = json.loads(blob)
    require(data.get("term_users") and data.get("population_declarations"), "missing census edges")
    names = [r["name"] for r in data["population_declarations"]]
    require(len(names) == data["population"] and names == data["population_names"]
            and set(names) == set(data["term_users"]) and data.get("ranges")
            and all(isinstance(us, list) for us in data["term_users"].values()),
            "incomplete census population or edge coverage")
    try:
        dep = api.Departure(root, KEYS, None, data)
    except Exception as exc:
        if type(exc).__name__ != "LeafAuditError":
            raise
        raise ValueError(str(exc)) from exc
    require(sha == api.sha256_file(census), "census changed during analysis")
    dep.claimcheck()
    by_key = {k: dep.extra[k].get("claim_pins", {}).get("roots_tsv", []) for k in KEYS}
    selected = [line for group in by_key.values() for line in group]
    expected = [p["tsv"] for p in pins if p["disposition"] == "archive-selected"]
    require(sorted(selected) == sorted(expected), "claim selection disagrees with census")
    # Reuse the existing release's declaration counting and dependency fingerprints.
    # These are candidate summaries, never tag manifests.
    manifests = dep.manifests(BASE, info, census)
    require(sha == api.sha256_file(census), "census changed while summarizing")
    details = {key: {field: manifests[key][field] for field in ("counts", "shared_used")}
               for key in KEYS}
    return dict(catalogue=info, census_sha256=sha, roots_by_owner=by_key, summaries=details,
                exposure=dep.report["exclusive_shared_consumers"])


def pin(read):
    packages = json.loads(read("lake-manifest.json"))["packages"]
    rows = [p for p in packages if p["name"] == "jaune"]
    require(len(rows) == 1, "expected one Jaune dependency")
    dep = rows[0]
    rev = dep["rev"]
    require(dep["type"] == "git" and rev == dep["inputRev"] and re.fullmatch("[0-9a-f]{40}", rev)
            and ('@ "' + rev + '"').encode() in read("lakefile.lean"), "Jaune pin mismatch")
    return rev


def encode(record):
    return (json.dumps(record, ensure_ascii=False, sort_keys=True, indent=1) + "\n").encode()


def controls(api, read, owners, old, new, target, live, certs, layers):
    count = claims.self_test(read, owners) + lifts.self_test(read, owners)

    def rejects(reason, fn, *args):
        nonlocal count
        try:
            fn(*args)
        except ValueError as exc:
            require(reason in str(exc), f"expected {reason}, got {exc}")
            count += 1
        else:
            raise ValueError(f"control survived: {reason}")

    rejects("wrong layer order", check_inverse, target, layers[::-1], old)
    damaged = target.copy()
    del damaged[api.CLAIMCHECK]
    rejects("wrong layer output", check_inverse, damaged, layers, old)
    rejects("missing shared infrastructure", check_successor, api, read, new,
            old, damaged, live, certs)
    damaged = target.copy()
    archive = live["released"][0]["manifest"]
    del damaged[archive]
    rejects("changed prior archive", check_successor, api, read, new,
            old, damaged, live, certs)
    broken = [dict(layer, paths=layer["paths"].copy()) for layer in layers]
    path = next(iter(broken[0]["paths"]))
    del broken[0]["paths"][path]
    rejects("wrong inverse tree", check_inverse, target, broken, old)
    broken[0]["paths"][path] = [old[path], ["100644", "0" * 40]]
    rejects("preimage mismatch", check_inverse, target, broken, old)
    extra = dict(layers[0], paths=layers[0]["paths"].copy())
    extra["paths"].update(layers[-1]["paths"])
    rejects("path appears twice", check_inverse, target, [extra, *layers[1:]], old)
    reg = "scripts/gate-registry.json"
    gates = json.loads(new(reg))
    gates["gates"] = [g for g in gates["gates"] if g["id"] != "claims"]
    for p, data, msg in [(reg, encode(gates), "missing or duplicate gate"),
                         (api.ROOTS_TSV, b"", "empty claim driver"),
                         (api.CERTIFICATES, b'{"certificates":[]}', "empty or duplicate"),
                         (api.LIVE_SET, b'[live]\nusdc = "duplicate"\n', "archived usdc reused"),
                         (api.LIVE_SET, b"[live]\n", "empty live set")]:
        rejects(msg, check_successor, api, read, lambda f: data if f == p else new(f),
                old, target, live, certs)
    check_inverse(target, layers, old)
    return count


def run(api, argv):
    parser = argparse.ArgumentParser(prog="release.py transition", allow_abbrev=False)
    parser.add_argument("--root", required=True, help="clean predecessor checkout")
    parser.add_argument("--candidate", required=True, help="full committed successor SHA")
    parser.add_argument("--catalogue")
    parser.add_argument("--census")
    parser.add_argument("--inventory", action="store_true", help="no census or catalogue credit")
    parser.add_argument("--verify", type=Path, help="recompute and compare a previous record")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)
    root, rev = args.root, args.candidate
    try:
        if args.inventory:
            require(not args.catalogue and not args.census, "inventory takes no evidence")
        else:
            require(args.catalogue and args.census, "both --catalogue and --census required")
        require(api.head_commit(root) == BASE and not api.dirty_lines(root), "need clean predecessor")
        require(re.fullmatch("[0-9a-f]{40}", rev) and rev != BASE, "need a distinct full commit SHA")

        def git(*args, **kwargs):
            return api.git(root, "--no-replace-objects", *args, **kwargs)

        require(git("cat-file", "-t", rev).strip() == "commit", "candidate is not a commit")
        old, target = tree(git, BASE), tree(git, rev)
        for commit, entries in [(BASE, old), (rev, target)]:
            require(tree_id(entries) == git("rev-parse", commit + "^{tree}").strip(),
                    f"cannot reproduce tree at {commit}")

        def read(p):
            return git("cat-file", "blob", old[p][1], binary=True)

        def new(p):
            return git("cat-file", "blob", target[p][1], binary=True)

        require(Path(root, api.LAYERING).read_bytes() == read(api.LAYERING), "classifier changed")
        live, owners, coupled = old_owners(api, root, read)
        require(set(owners) <= old.keys(), "missing predecessor path")
        pins = claims.inventory(read, owners)
        certs = lifts.inventory(read, owners)
        for c in certs:
            require(c["input"] not in owners, "ambiguous input ownership")
            owners[c["input"]] = c["owner"]
        pending = check_successor(api, read, new, old, target, live, certs)
        layers = partition(old, target, owners)
        require(layers[0]["paths"] and layers[-1]["paths"], "no family replacement")
        digests = verify_blobs(root, old, target)
        if args.self_test:
            n = controls(api, read, owners, old, new, target, live, certs, layers)
            print(f"transition controls OK: {n}", file=sys.stderr)
        if args.inventory:
            pending.append("supply clean predecessor catalogue log and edge census")
        info = None if args.inventory else evidence(api, root, args, pins)
        tools = {name: api.sha256_file(Path(__file__).with_name(name)) for name in
                 ("release.py", "release_transition.py", "release_transition_claims.py",
                  "release_transition_lifts.py")}
        record = dict(tools=tools, blob_sha256=digests, schema="blanc-transition-candidate-v1",
                      source=BASE, candidate=rev, source_jaune=pin(read), candidate_jaune=pin(new),
                      ordered_keys=KEYS, owners=owners, compositions=coupled,
                      lifts=certs, claim_pins=pins, layers=layers, predecessor_evidence=info,
                      inverse_tree=tree_id(old), pending=pending,
                      scope="candidate only; successor gates, releases and landing are separate")
        require(api.head_commit(root) == BASE and not api.dirty_lines(root), "source changed")
        payload = encode(record)
        if args.verify:
            saved = args.verify.read_bytes()
            require(payload == saved, "record differs from independent reconstruction")
            check_inverse(target, json.loads(saved)["layers"], old)
            print(f"transition inverse OK: {BASE} tree {tree_id(old)}; candidate {rev}; "
                  f"{len(pending)} pending item(s)")
        else:
            sys.stdout.buffer.write(payload)
        return 0
    except (ValueError, KeyError, IndexError, TypeError, OSError, api.Refusal) as exc:
        print(f"REFUSED — transition: {exc}", file=sys.stderr)
        return 2
