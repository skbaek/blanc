"""Claim-map checks for USDC. Loaded only while this family is live."""

import re

KEY = "uniswap-v4-usdc"
SECTIONS = ["5.3 USDC"]
PARTS = [
    "Artifacts",
    "Summary matrix",
    "Disclosures and limits",
    "Named premises and definitions",
    "Uses of the shared API",
]

REQUIRED_HEADLINES = [
    "Blanc.V4.Headline.usdc_behaves_proved",
    "Blanc.V4.Headline.usdc_behaves",
    "Blanc.V4.Headline.usdc_sends_keep_usable_proved",
    "Blanc.V4.Headline.usdc_sends_keep_usable",
    "Blanc.V4.Usdc.Books.CreationReadings.manager_books",
    "Blanc.V4.Usdc.UpgraderConduct.readings",
    "Blanc.V4.Usdc.Books.manager_cannot_sign",
    "Blanc.V4.Usdc.Books.CreationObservations.solvent",
]

REQUIRED_PREMISES = [
    "Blanc.V4.Headline.TriedOutside",
    "Blanc.V4.Headline.UsdcRead",
    "Blanc.V4.Headline.UsdcUsableAt",
    "Blanc.V4.Headline.UsdcAdminSilent",
    "Blanc.V4.Headline.UsdcRolesSilent",
    "Blanc.V4.Headline.UsdcSlotsApart",
    "Blanc.V4.Headline.UsdcPaymentChosen",
    "Blanc.V4.Headline.RecipientHoldsAtPayment",
    "Blanc.V4.Headline.TokenBehaves",
    "Blanc.V4.Headline.UsdcFromCreation",
    "Blanc.V4.Usdc.UsdcSeedAt",
    "Blanc.V4.Usdc.ProxyWindows.usdcWindows",
    "Blanc.V4.Usdc.Books.CreationObservations",
    "Blanc.V4.Usdc.Books.NoManagerRecovery",
    "Blanc.V4.Usdc.Books.CreationReadings",
    "Blanc.V4.Usdc.Books.CreationTraffic",
    "Blanc.V4.Usdc.Books.OnFrames",
    "Blanc.V4.Headline.usdcTransferGasFresh",
    "Blanc.V4.Headline.usdcTransferGasHeld",
]
GLOSSARY_ROWS = len(REQUIRED_PREMISES)

NONCLAIM_PHRASES = [
    "provided no usdc frame is in progress",
    "a failed outside call restores its starting balances",
    "at least one call level must be available",
    "observing code later in a window cannot supply the earlier reading",
    "the history must exclude usdc recovery of the manager address",
    "this covers failed paths too",
    "it assumes the stated conduct of privileged accounts",
    "it gives no guarantee against a future upgrade, pause or blacklist",
    "no conclusion about weth follows",
    "no alternative proof from a whole-storage snapshot at manager deployment is claimed",
    "account proofs alone cannot establish",
    "it proves no retention property for either system contract",
]

ARTIFACTS = {
    "0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48": (
        "FiatTokenProxy", "usdc-proxy-runtime.hex",
        ["usdc-proxy"], None,
    ),
    "0x43506849d7c04f9138d1a2050bbf3a0c054402dd": (
        "FiatToken V2.2", "usdc-impl-runtime.hex",
        ["usdc-impl"], None,
    ),
    "0x800c32eaa2a6c93cf4cb51794450ed77fbfbb172": (
        "SignatureChecker", "usdc-lib-runtime.hex",
        ["usdc-lib"], None,
    ),
    "0x0882477e7895bdc5cea7cb1552ed914ab157fe56": (
        "FiatToken V1", "usdc-impl-v1-runtime.hex",
        ["usdc-impl-v1"], None,
    ),
    "0xb7277a6e95992041568d9391d09d0122023778a2": (
        "FiatToken V2", "usdc-impl-v2-runtime.hex",
        ["usdc-impl-v2"], None,
    ),
    "0xa2327a938febf5fec13bacfb16ae10ecbc4cbdcf": (
        "FiatToken V2.1", "usdc-impl-v2_1-runtime.hex",
        ["usdc-impl-v2_1"], None,
    ),
    "0xed24bd79a3f2ba4325e9c553164e299c65e272fc": (
        "V2 upgrader", "usdc-upgrader-v2-runtime.hex",
        ["usdc-upgrader-v2"], None,
    ),
    "0xd13689e8da0ed95b55100e27b7dbc95c03b5259b": (
        "V2.1 upgrader", "usdc-upgrader-v2_1-runtime.hex",
        ["usdc-upgrader-v2_1"], None,
    ),
    "0x9999fa87f5a1d1c64e7c709838b92006ab0cc1ad": (
        "V2.2 upgrader", "usdc-upgrader-v2_2-runtime.hex",
        ["usdc-upgrader-v2_2"], None,
    ),
}
MIXED_CITATIONS = []
NON_LEAN_IDENTIFIERS = []


def check(checker, auth, body, errors):
    """The gas figures and upgrade boundaries come from the actual Lean definitions."""
    token = checker.blank_comments(auth._text("Blanc/Composition/Uniswap/V4/Headline/TokenTheorems.lean"))
    windows = checker.blank_comments(auth._text("Blanc/Composition/Uniswap/V4/Usdc/ProxyWindows.lean"))
    text = checker.section(body, SECTIONS[0])
    rows = checker.table_rows(text)
    gas = re.findall(r"^def usdcTransferGas(Fresh|Held) : Nat := (\d+)$", token, re.M)
    if ([name for name, _ in gas] != ["Fresh", "Held"] or rows[:3] != [
        ["Recipient condition", "Gas"],
        ["Any qualifying recipient", f"{int(gas[0][1]):,}"],
        ["Nonzero recipient word at every payment start", f"{int(gas[1][1]):,}"],
    ]):
        errors.append("USDC: transfer gas differs from the two payment cases")

    edges = re.findall(r"^def proxy(From|To) : Nat := (\d+)$", windows, re.M)
    if ([name for name, _ in edges] != ["From", "To"]
            or f"seed reading at block {int(edges[0][1]):,} through block {int(edges[1][1]):,}."
               not in checker.norm(text)):
        errors.append("USDC: seed or manager deployment block differs")

    # impl names and upgrader addresses must describe the same ordered windows as the table.
    found = re.search(r"^def usdcWindows : List UsdcWindow :=\s*\[(.*?)\]", windows, re.M | re.S)
    records = re.findall(r"⟨(\d+), (\d+), (0x[0-9a-fA-F]{40}), (\w+), (\w+)⟩",
                         found[1] if found else "")
    impls = ["usdcImplV1", "usdcImplV2", "usdcImplV21", "usdcImpl"]
    versions = ["V2", "V2.1", "V2.2"]
    expected = [["New implementation", "Code and upgrader state read at end of",
                 "Window opens", "Window closes"]]
    for i, (start, end, address, old, new) in enumerate(records[:3]):
        version = versions[i]
        if ([old, new] != impls[i:i+2] or address.lower() not in ARTIFACTS
                or ARTIFACTS[address.lower()][0] != version + " upgrader"):
            errors.append(f"USDC: {version} implementation or upgrader differs")
        expected.append([version, f"{int(start) - 1:,}", f"{int(start):,}", f"{int(end):,}"])
    if len(records) != 3 or rows[3:] != expected:
        errors.append("USDC: upgrade window readings differ from usdcWindows")


def falsifiers(checker):
    def change(old, new):
        return lambda a, b: (a, {**b, **checker.replace_in({KEY: b[KEY]}, old, new)})

    return [
        ("USDC fresh transfer budget", "USDC: transfer gas", change("41,604", "41,603")),
        ("USDC held transfer budget", "USDC: transfer gas", change("24,232", "24,231")),
        ("USDC seed block", "USDC: seed", change("6,307,509", "6,307,510")),
        ("USDC upgrader read after opening", "USDC: upgrade window",
         change("10,743,405", "10,743,413")),
        ("USDC history premise deleted", "load-bearing disclosure vanished",
         lambda a, b: (a, {**b, KEY: checker.remove_all(
             b[KEY], "the history must exclude usdc recovery of the manager address")})),
    ]
