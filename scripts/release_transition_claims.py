"""Index a six-family transition's immutable ClaimCheck sources without elaboration.

The three categories describe the old lexical selection and its two residual
groups. The caller authenticates the source tree and joins the actual census.
The committed root rows are preserved verbatim, never recomputed here.
"""

import re

_DRIVER = "scripts/ClaimCheck.lean"
_ROOTS = "scripts/claim-pin-hash/roots.tsv"
_FAMILIES = {"withdrawal-request", "builder-request", "consolidation-request",
             "beacon-deposit", "beacon-roots", "history-storage"}
_SHARED = frozenset({*range(1, 10), 18, *range(37, 43), 54, 55, 56})
_UNSCOPED = frozenset(range(156, 193))


def _locations(source, owners):
    imports, scopes, pins = set(), [], []
    for number, line in enumerate(source.splitlines(), 1):
        if line.startswith("import Blanc."):
            path = line.removeprefix("import ").replace(".", "/") + ".lean"
            if owners.get(path) not in _FAMILIES:
                raise ValueError(f"ClaimCheck import does not depart: {path}")
            if path in imports:
                raise ValueError(f"duplicate ClaimCheck import: {path}")
            imports.add(path)
        elif line.startswith("namespace "):
            scopes.append(line.removeprefix("namespace "))
        elif line.startswith("end "):
            if not scopes or scopes.pop() != line.removeprefix("end "):
                raise ValueError(f"ClaimCheck namespace mismatch at line {number}")
        elif re.match(r"^\s*(example|#check)(?:\s|$)", line):
            pins.append((number, ".".join(scopes) or "[anonymous]"))
    if scopes:
        raise ValueError("unclosed ClaimCheck namespace")
    if len(imports) != 57:
        raise ValueError("expected 57 Blanc imports in ClaimCheck")
    if len(pins) != 272:
        raise ValueError("expected 272 pins in ClaimCheck")
    return pins


def _disposition(ordinal, namespace, label):
    name = label.partition(":")[2]
    if namespace == "[anonymous]":
        if ordinal not in _UNSCOPED or not label.startswith(("thm:Blanc.Composition.", "thm:Blanc.Corpus.")):
            raise ValueError(f"unexpected unscoped ClaimCheck pin {ordinal}")
        return "archive-unscoped"
    if ordinal in _UNSCOPED:
        raise ValueError(f"ClaimCheck pin {ordinal} must be unscoped")
    shared = (label in {"anon", "iff:Blanc.SumNof", "uses:Blanc.CanonicalDeploymentBase"}
              or name.startswith(("Blanc.Exec.", "Blanc.ExecutionTrace.", "Blanc.Xinst.")))
    if shared != (ordinal in _SHARED) or (label == "anon") != (ordinal == 8):
        raise ValueError(f"shared ClaimCheck identity drift at pin {ordinal}")
    if shared:
        return "archive-shared"
    if not name.startswith(("Blanc.WithdrawalRequest.", "Blanc.Lift.WithdrawalRequest.",
                            "Blanc.Lift.BeaconDeposit.", "Blanc.Lift.BuilderRequest.",
                            "Blanc.Composition.", "Blanc.Corpus.")):
        raise ValueError(f"unclassified ClaimCheck pin {ordinal}")
    return "archive-selected"


def inventory(read, owners):
    """Return one row per original ordinal. 'tsv' excludes the terminating LF."""
    source = read(_DRIVER).decode("utf-8")
    pins = _locations(source, owners)
    roots = read(_ROOTS).decode("utf-8")
    if not roots.endswith("\n") or "\r" in roots:
        raise ValueError("expected LF-terminated ClaimCheck root rows")
    rows, labels = {}, set()
    for raw in roots[:-1].split("\n"):
        fields = raw.split("\t")
        if len(fields) != 5:
            raise ValueError("malformed ClaimCheck root row")
        label, index, line, namespace, digest = fields
        if not re.fullmatch(r"[1-9][0-9]{0,2}", index) or int(index) > len(pins):
            raise ValueError(f"invalid ClaimCheck ordinal: {index}")
        ordinal = int(index)
        if ordinal in rows or label in labels:
            raise ValueError(f"duplicate ClaimCheck ordinal or label: {ordinal}")
        number, scope = pins[ordinal - 1]
        if line != str(number) or namespace != scope:
            raise ValueError(f"ClaimCheck source location mismatch at pin {ordinal}")
        if not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"invalid ClaimCheck digest at pin {ordinal}")
        if not re.fullmatch(r"anon|(?:thm|iff|eq|uses):Blanc\.[\w.']+(?:#[0-9a-f]{16})?", label):
            raise ValueError(f"invalid ClaimCheck label at pin {ordinal}")
        if "#" in label and label.partition("#")[2] != digest[:16]:
            raise ValueError(f"ClaimCheck repeated label mismatch at pin {ordinal}")
        disposition = _disposition(ordinal, namespace, label)
        rows[ordinal] = dict(ordinal=ordinal, label=label, digest=digest, tsv=raw,
                             source=_DRIVER, line=number, namespace=namespace,
                             disposition=disposition)
        labels.add(label)
    if len(rows) != len(pins):
        raise ValueError("incomplete ClaimCheck root inventory")
    return [rows[i] for i in sorted(rows)]


def self_test(read, owners):
    """Change only isolated in-memory inputs and require each intended refusal."""
    data = {path: read(path) for path in (_DRIVER, _ROOTS)}
    baseline = inventory(data.__getitem__, owners)
    driver, roots = data[_DRIVER], data[_ROOTS]
    row = baseline[0]["tsv"]
    imported = driver.splitlines()[0].decode().removeprefix("import ").replace(".", "/") + ".lean"
    tests = [
        ("import does not depart", data, {**owners, imported: "shared"}),
        ("57 Blanc imports", {**data, _DRIVER: driver.split(b"\n", 1)[1]}, owners),
        ("272 pins", {**data, _DRIVER: driver.replace(b"example ", b"-- example ", 1)}, owners),
        ("incomplete", {**data, _ROOTS: roots.replace(row.encode() + b"\n", b"", 1)}, owners),
        ("duplicate", {**data, _ROOTS: roots + row.encode() + b"\n"}, owners),
    ]
    for reason, ordinal, column, value in [
        ("source location", 1, 2, "1"),
        ("invalid ClaimCheck digest", 1, 4, "bad"),
        ("repeated label", 37, 4, "0" * 64),
        ("shared ClaimCheck identity", 8, 0, "thm:Blanc.Corpus.Invalid"),
        ("unexpected unscoped", 156, 0, "thm:Blanc.Xinst.Invalid"),
        ("unclassified", 10, 0, "thm:Blanc.Unknown.Invalid"),
    ]:
        original = baseline[ordinal - 1]["tsv"]
        fields = original.split("\t")
        fields[column] = value
        changed = roots.replace(original.encode(), "\t".join(fields).encode(), 1)
        tests.append((reason, {**data, _ROOTS: changed}, owners))
    for reason, inputs, table in tests:
        try:
            inventory(inputs.__getitem__, table)
        except ValueError as exc:
            if reason in str(exc):
                continue
            raise ValueError(f"expected {reason}, got {exc}") from exc
        raise ValueError(f"ClaimCheck control did not bite: {reason}")
    if any(read(path) != content for path, content in data.items()):
        raise ValueError("ClaimCheck inputs changed during controls")
    return len(tests)
