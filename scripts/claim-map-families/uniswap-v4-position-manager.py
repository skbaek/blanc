"""Claim-map checks for PositionManager. Loaded only while this family is live."""

import re

KEY = "uniswap-v4-position-manager"
SECTIONS = ["5.2 PositionManager"]
PARTS = [
    "Artifacts",
    "Summary matrix",
    "Disclosures and limits",
    "Named premises and definitions",
    "Uses of the shared API",
]

REQUIRED_HEADLINES = [
    "Blanc.V4.Headline.v4_withdrawal_pays",
    "Blanc.V4.Headline.v4_withdrawal_pays_headline",
    "Blanc.V4.Lp.walkFigure",
    "Blanc.V4.Proof.subscriber_set_at_block_end",
    "Blanc.V4.Headline.v4_withdrawal_by_key",
    "Blanc.V4.Headline.v4_withdrawal_by_key_headline",
    "Blanc.V4.Headline.Lp.exists_signsFor",
    "Blanc.V4.Headline.v4_withdraws_in_call",
    "Blanc.V4.Headline.v4_withdraws_in_call_headline",
    "Blanc.V4.Proof.subscriber_set_at_call",
    "Blanc.V4.Headline.v4_conduct_gives_kept",
    "Blanc.V4.Headline.v4_conduct_gives_kept_proved",
    "Blanc.V4.Headline.v4_position_kept_headline",
    "Blanc.V4.Headline.v4_position_kept",
    "Blanc.V4.Headline.v4_conduct_gives_undisturbed",
    "Blanc.V4.Headline.v4_conduct_gives_undisturbed_proved",
    "Blanc.V4.Headline.v4_conduct_gives_kept_throughout",
    "Blanc.V4.Headline.v4_conduct_gives_kept_throughout_proved",
    "Blanc.V4.Headline.v4_position_kept_throughout",
    "Blanc.V4.Headline.v4_position_kept_throughout_proved",
    "Blanc.V4.Headline.v4_kept_gives_left_alone",
    "Blanc.V4.Headline.v4_kept_gives_left_alone_proved",
    "Blanc.V4.Headline.v4_conduct_gives_kept_inside",
    "Blanc.V4.Headline.v4_conduct_gives_kept_inside_proved",
    "Blanc.V4.Proof.operator_granted_since_deployment",
    "Blanc.V4.Proof.v4_adds_as_asked_owners_closed",
    "Blanc.V4.Headline.v4_adds_as_asked_headline",
    "Blanc.V4.Proof.v4_removes_as_asked_closed",
    "Blanc.V4.Headline.v4_removes_as_asked_headline",
    "Blanc.V4.Witness.Acceptance.payment_tx115_of_creation",
    "Blanc.V4.Witness.Acceptance.BothPayments",
]

REQUIRED_PREMISES = [
    "Blanc.V4.Headline.ContractsInPlaceBy",
    "Blanc.V4.Headline.FreshPosm",
    "Blanc.V4.Headline.ReadForPayment",
    "Blanc.V4.Headline.BlockInProgress",
    "Blanc.V4.Headline.Lp.SendsWith",
    "Blanc.V4.Headline.Lp.CanSendByKey",
    "Blanc.Chain.Secp256k1.IsEoa",
    "Blanc.V4.Headline.OwnersSideQuietThroughoutAt",
    "Blanc.V4.Headline.CurrenciesBehave",
    "Blanc.V4.Headline.MinimaMet",
    "Blanc.V4.Headline.SpanVirtuallyCertain",
    "Blanc.V4.Headline.Withdrawn",
    "Blanc.V4.Headline.PaidFromReading",
    "Blanc.V4.Headline.ReadForCall",
    "Blanc.V4.Headline.ReadyAt",
    "Blanc.V4.Headline.CertainInside",
    "Blanc.V4.Headline.KeptAsReadInside",
    "Blanc.V4.Headline.KeptAfter",
    "Blanc.V4.Headline.ManagerEmptyForPosmAt",
    "Blanc.V4.Headline.AdditionCertain",
    "Blanc.V4.Headline.Lp.SignsFor",
    "Blanc.V4.Headline.Lp.CanPay",
    "Blanc.V4.Headline.Lp.CoversGasFor",
    "Blanc.V4.Headline.PaidAsOwedAt",
]
GLOSSARY_ROWS = len(REQUIRED_PREMISES)

NONCLAIM_PHRASES = [
    "the minima must be met by principal",
    "the subscriber word follows from the history",
    "signature existence establishes neither key custody nor inclusion",
    "an enclosing caller can still revert",
    "this result ends at the credit",
    "some history premises quantify over execution frames",
    "a traced prestate alone cannot establish those premises",
    "no theorem here promises transaction inclusion",
    "do not establish permit2 behavior or final settlement",
    "this page makes no safe or weth claim",
    "the application does not certify the full mainnet history",
    "applies the **recorded signature**",
    "never use those nonces to sign a real transaction",
    "they leave burns and other request encodings outside their scope",
]

ARTIFACTS = {
    "0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e": (
        "PositionManager", "uniswap-v4-position-manager-runtime.hex",
        ["uniswap-v4-position-manager"], None,
    ),
}
MIXED_CITATIONS = []
NON_LEAN_IDENTIFIERS = []


def check(checker, auth, body, errors):
    """Hold the application to the recorded request and the exact two kept payments."""
    def source(name):
        return checker.blank_comments(auth._text(f"Blanc/Composition/Uniswap/V4/Exec/{name}.lean"))

    pre = source("AcceptancePrestate")
    block = re.search(r"^def blockNumber : Nat := (\d+)$", pre, re.M)
    index = re.search(r"^def txIndex : Nat := (\d+)$", pre, re.M)
    held = re.search(r"^def held : Holding where\s+t := \((\d+) : Nat\)\.toU256$",
                     source("WidenedRequestCheck"), re.M)
    application = checker.section(body, SECTIONS[0]).partition("### Conditional application")[2]
    if (not block or not index or not held
            or (f"position {held[1]} in transaction {index[1]} of block {int(block[1]):,}."
                not in checker.norm(application))):
        errors.append("PositionManager: application identity differs from the recorded request")

    amounts = re.search(
        r"^def BothPayments\b[^\n]*\n\s*∃ eth token, paymentsIn \(executionDid execution\)"
        r" = \[eth, token\] ∧\s+PaysEther eth WidenedRequest\.held\.owner (\d+) ∧"
        r"\s+PaysToken usdcBook token WidenedRequest\.held\.owner (\d+)$",
        source("AcceptanceAmounts"), re.M)
    if not amounts or checker.table_rows(application) != [
        ["Order", "Currency", "Amount in base units"],
        ["1", "Ether", f"{int(amounts[1]):,}"],
        ["2", "USDC", f"{int(amounts[2]):,}"],
    ]:
        errors.append("PositionManager: amounts or order differ from BothPayments")


def falsifiers(checker):
    def missing(name):
        return lambda a, b: (a, {**b, KEY: checker.drop_headline(b[KEY], "Blanc.V4.Headline." + name)})

    def change(old, new):
        return lambda a, b: (a, {**b, **checker.replace_in({KEY: b[KEY]}, old, new)})

    return [
        ("signed withdrawal omitted", "required headline", missing("v4_withdrawal_pays")),
        ("key corollary omitted", "required headline", missing("v4_withdrawal_by_key")),
        ("wrong recorded position", "PositionManager: application identity",
         change("484266", "484267")),
        ("wrong recorded payment", "PositionManager: amounts or order",
         change("36,466,184", "36,466,183")),
    ]
