"""Lossless inventory of the predecessor lift registry for a whole-library transition.

The caller supplies immutable blobs and the predecessor's path classification.
Only explicitly generated outputs belong to a row. A code import is a dependency,
even when it is shared by certificates from several different owners.
"""

from functools import cache
import hashlib
import json
import re

REGISTRY = "scripts/lift/certificates.json"

# Exact historical population, independent of the classifier being checked.
_GROUPS = {
    "beacon-deposit": {"beacon-deposit", "beacon-deposit-creation"},
    "withdrawal-request": {"eip7002-withdrawal", "eip7002-withdrawal-creation",
                           "eip7002-flood-looper", "eip7002-system-drainer"},
    "builder-request": {"eip8282-builder-deposit", "eip8282-builder-deposit-creation",
                        "eip8282-builder-exit", "eip8282-builder-exit-creation"},
    "shared": {"eip4788-beacon-roots", "eip2935-history-storage", "eip7251-consolidation",
               "vyper-token20", "vyper-token20-creation", "create2-factory"},
}


def _require(ok, message):
    if not ok:
        raise ValueError(f"lift transition: {message}")


def _sha(data):
    return hashlib.sha256(data).hexdigest()


def _unique(pairs):
    obj = dict(pairs)
    _require(len(obj) == len(pairs), "duplicate registry field")
    return obj


def _spans(source):
    """Decode complete JSON values without reprinting them, even compact nested arrays."""
    decoder = json.JSONDecoder(object_pairs_hook=_unique)
    registry = decoder.decode(source)
    _require(registry["schema"] == "blanc-lift-certificates-v1" and
             registry["producer"] == "scripts/lift/lift.py", "unknown registry")
    rows = registry["certificates"]
    _require(isinstance(rows, list) and len(rows) == 16, "expected 16 certificates")
    start = re.search(r'"certificates"\s*:\s*\[\s*', source)
    _require(start, "missing certificates array")
    pos, previous = start.end(), 0
    for index, row in enumerate(rows):
        if index:
            sep = re.compile(r"\s*,\s*").match(source, previous)
            _require(sep, "missing row separator")
            pos = sep.end()
        parsed, end = decoder.raw_decode(source, pos)
        _require(parsed == row, "wrong registry span")
        yield row, dict(registry_index=index, registry_before=source[previous:pos],
                        registry_row=source[pos:end],
                        registry_after=source[end:] if index == len(rows) - 1 else "")
        previous = end


def _restore(records):
    ordered = sorted(records, key=lambda r: r["registry_index"])
    return "".join(r["registry_before"] + r["registry_row"] + r["registry_after"]
                   for r in ordered).encode()


def _record(row, read, owners):
    ident, ns, inp = row["id"], row["namespace"], row["input"]
    _require(re.fullmatch(r"Blanc\.Lift(?:\.[A-Za-z0-9_]+)+", ns), "invalid namespace")
    directory = ns.replace(".", "/") + "/"
    owner = owners.get(row["cert"])
    _require(ident in _GROUPS.get(owner, ()), f"{ident}: wrong certificate owner")
    suffix = "" if ident.endswith("-creation") else "-runtime"
    path = inp["hex"]
    _require(path == f"scripts/lift/inputs/{ident}{suffix}.hex", f"{ident}: input path")
    raw = read(path)
    _require(_sha(raw) == inp["file_sha256"], f"{ident}: input file hash")
    runtime = bytes.fromhex(raw.decode().strip().removeprefix("0x"))
    # The producer pins hashes. Preserve historical length annotations separately:
    # an archive must neither rewrite them nor report them as measurements.
    _require(_sha(runtime) == inp["runtime_sha256"], f"{ident}: decoded input hash")

    # Mirrors lift.py's output pairs for this registry. Refuse other producer layouts.
    opts = row.get("options", {})
    _require(not ({"lock", "jumps"} & row.keys()) and "parts" not in row.get("check", {}),
             f"{ident}: unsupported output group")
    pairs = [(row["cert"], "Cert")]
    if "code_out" in opts:
        pairs.append((opts["code_out"], "Code"))
    if "tries" in row:
        pairs.append((row["tries"]["path"], "CheckTries"))
    if "check" in row:
        pairs.append((row["check"]["path"], "Check"))
    outputs = {}
    for target, stem in pairs:
        _require(target == directory + stem + ".lean" and owners.get(target) == owner,
                 f"{ident}: output path or owner")
        blob = read(target)
        _require(blob, f"{ident}: empty output")
        outputs[target] = _sha(blob)
        if stem == "Cert":
            cert = blob.decode().splitlines()
            _require("namespace " + ns in cert, f"{ident}: certificate namespace")
    imports = [line for line in cert if line.startswith("import ") and line != "import Blanc.Lift.Check"]
    link = None
    if imports or {"code_import", "code_ref", "code_out"} & opts.keys():
        module, ref = opts["code_import"], opts["code_ref"]
        _require(re.fullmatch(r"Blanc(?:\.[A-Za-z0-9_]+)+", module)
                 and imports == ["import " + module], f"{ident}: code import")
        source = module.replace(".", "/") + ".lean"
        linked = owners.get(source)
        _require(linked in (owner, "shared"), f"{ident}: code import owner")
        if "code_out" in opts:
            _require(source == opts["code_out"] and ref == ns + ".code"
                     and opts["omit_code_def"] is True, f"{ident}: generated code link")
        else:
            _require("def code : ByteArray := " + ref in cert, f"{ident}: code reference")
        code = read(source)
        _require(code, f"{ident}: empty code source")
        link = dict(path=source, owner=linked, code_import=module, code_ref=ref, sha256=_sha(code))
    if ident == "eip7002-withdrawal":
        _require(link and link["owner"] == "shared" and link["code_import"] == "Blanc.SystemContracts"
                 and link["code_ref"] == "Blanc.withdrawalRequestCode", "missing shared withdrawal link")
    return dict(id=ident, owner=owner, input=path, outputs=list(outputs), output_sha256=outputs,
                disposition="archive-shared" if owner == "shared" else "archive-family",
                file_sha256=_sha(raw), runtime_sha256=_sha(runtime), runtime_bytes=len(runtime),
                declared_runtime_bytes=inp["runtime_bytes"], code_link=link)


def inventory(read, owners):
    """Inventory all ten family and six shared lifts, or refuse the transition."""
    try:
        original = read(REGISTRY)
        rows = [dict(_record(row, read, owners), **span)
                for row, span in _spans(original.decode())]
    except (KeyError, TypeError, OSError, AttributeError) as exc:
        raise ValueError(f"lift transition: bad registry or missing blob: {exc}") from exc
    _require({r["id"] for r in rows} == set.union(*_GROUPS.values()), "wrong lift ID population")
    paths = [p for r in rows for p in r["outputs"]]
    _require(len(paths) == len(set(paths)) == 33, "wrong generated output population")
    family = [r for r in rows if r["disposition"] == "archive-family"]
    shared = [r for r in rows if r["disposition"] == "archive-shared"]
    _require(_restore(family + shared) == original, "registry inverse changed bytes")
    return rows


def self_test(read, owners):
    """Mutate private overlays only. Check the precise refusal and untouched baseline."""
    read = cache(read)
    rows = inventory(read, owners)
    original = read(REGISTRY)
    count = 0

    def refuse(tag, path=REGISTRY, replacement=original, changed_owners=None):
        nonlocal count
        try:
            inventory(lambda p: replacement if p == path else read(p),
                      owners if changed_owners is None else changed_owners)
        except ValueError as exc:
            _require(tag in str(exc), f"wrong refusal for {tag}: {exc}")
            count += 1
            return
        raise ValueError(f"lift transition: missed {tag}")

    mixed = next(r for r in rows if r["id"] == "eip7002-withdrawal")
    shared = next(r for r in rows if r["owner"] == "shared")
    refuse("input file hash", mixed["input"], read(mixed["input"]) + b"\n")
    refuse("decoded input hash", replacement=original.replace(mixed["runtime_sha256"].encode(), b"0" * 64))
    refuse("input path", replacement=original.replace(mixed["input"].encode(), b"../bad.hex"))
    refuse("wrong certificate owner", changed_owners={**owners, shared["outputs"][0]: mixed["owner"]})
    refuse("output path or owner", changed_owners={**owners, mixed["outputs"][1]: "shared"})
    refuse("code reference", replacement=original.replace(b'"Blanc.withdrawalRequestCode"', b'"Blanc.bad"'))
    refuse("expected 16", replacement=original.replace(
        (shared["registry_before"] + shared["registry_row"]).encode(), b""))
    _require(_restore(json.loads(json.dumps(rows))[::-1]) == original, "registry round trip")
    return count + 1
