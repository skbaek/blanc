"""Claim-map checks for PoolManager. Loaded only while this family is live."""

import hashlib
import re

KEY = "uniswap-v4-pool-manager"
SECTIONS = ["5.1 PoolManager"]
PARTS = [
    "Artifacts",
    "Summary matrix",
    "Disclosures and limits",
    "Named premises and definitions",
    "Uses of the shared API",
]

REQUIRED_HEADLINES = [
    "Blanc.V4.Headline.v4_solvent_ether_headline",
    "Blanc.V4.Headline.v4_solvent_ether_headline_native",
    "Blanc.V4.Headline.v4_solvent_given_honesty",
    "Blanc.V4.Headline.v4_solvent_given_honesty_native",
    "Blanc.V4.Headline.v4_solvent_by_rules_headline",
    "Blanc.V4.Headline.v4_solvent_by_rules_headline_native",
    "Blanc.V4.Headline.v4_fees_owed_headline",
    "Blanc.V4.Headline.v4_fees_owed_headline_native",
    "Blanc.V4.Headline.v4_fees_accrue_undisturbed",
    "Blanc.V4.Headline.v4_fees_accrue_undisturbed_native",
    "Blanc.V4.managerCode_eq_returned",
    "Blanc.V4.creation_roots_manager",
    "Blanc.V4.CreationRootsManager",
]

REQUIRED_PREMISES = [
    "Blanc.V4.managerForks",
    "Blanc.V4.Headline.FreshAtBlockEnd",
    "Blanc.V4.Headline.ObservedIn",
    "Blanc.V4.Locked",
    "Blanc.V4.obligations",
    "Blanc.V4.Headline.NoSlotCollision",
    "Blanc.V4.Headline.EtherFitsFrom",
    "Blanc.V4.Headline.TokenHonest",
    "Blanc.V4.Headline.ObeysRules",
    "Blanc.V4.Headline.ManagerHashesApart",
    "Blanc.V4.Headline.Undisturbed",
    "Blanc.V4.Headline.creditedFrom",
]
GLOSSARY_ROWS = len(REQUIRED_PREMISES)

NONCLAIM_PHRASES = [
    "a fresh block-end reading remains a separate premise",
    "there is no solvency claim at an arbitrary unlocked point",
    "balance coverage alone gives no withdrawal guarantee",
    "a generic token rule book requires evidence about the token",
    "the constructor theorem does not establish historical inclusion",
    "they assert no global collision resistance",
    "256-bit word arithmetic",
]

ARTIFACTS = {
    "0x000000000004444c5dc75cb358380d2e3de08a90": (
        "PoolManager", "uniswap-v4-pool-manager-runtime.hex",
        ["uniswap-v4-pool-manager", "uniswap-v4-pool-manager-creation"], None,
    ),
}
MIXED_CITATIONS = []
NON_LEAN_IDENTIFIERS = []


def check(checker, auth, body, errors):
    """Check the constructor input separately from the installed runtime."""
    history = checker.blank_comments(auth._text("Blanc/Uniswap/V4/History.lean"))
    forks = re.findall(r"^def managerForks : List Fork := \[([^\]]+)\]", history, re.M)
    if (forks != [".cancun, .prague, .osaka, .bpo1, .bpo2"]
            or "the manager history uses cancun, prague, osaka, bpo1 and bpo2." not in checker.norm(body)):
        errors.append("PoolManager: fork scope differs from managerForks")

    address, = ARTIFACTS
    _, runtime, ids, _ = ARTIFACTS[address]
    source = auth.certificates.get(ids[1], {}).get("input", {})
    filename = ids[1] + ".hex"
    code = auth._runtime(filename)
    artifacts = checker.norm(checker.section(body, "Artifacts"))
    if (source.get("hex") != "scripts/lift/inputs/" + filename
            or source.get("runtime_bytes") != len(code) or len(code) != 24226
            or hashlib.sha256(code).hexdigest() != source.get("runtime_sha256")
            or "24,226-byte creation input comprises a 185-byte constructor" not in artifacts):
        errors.append("PoolManager: creation bytes differ from the registered input")
    if (not re.search(r"\(block [\d,]+, index 175\)", auth.provenance([ids[1]]))
            or "has index 175." not in artifacts):
        errors.append("PoolManager: creation transaction index differs")
    template = code[185:-32]
    offset = 13606
    word = bytes.fromhex(address[2:]).rjust(32, b"\0")
    if (template[offset:offset + 32] != bytes(32)
            or template[:offset] + word + template[offset + 32:] != auth.runtime.get(runtime)
            or "at runtime offset 13,606 in the template's zeroed 32-byte window" not in artifacts):
        errors.append("PoolManager: immutable window does not reconstruct the runtime")


def falsifiers(checker):
    def change(old, new):
        return lambda a, b: (a, {**b, **checker.replace_in({KEY: b[KEY]}, old, new)})

    return [
        ("manager fork omitted", "PoolManager: fork scope", change("Cancun, Prague", "Prague")),
        ("creation size", "PoolManager: creation bytes", change("24,226-byte", "24,225-byte")),
        ("creation index", "PoolManager: creation transaction index", change("index 175", "index 176")),
        ("immutable offset", "PoolManager: immutable window", change("13,606", "13,607")),
    ]
