"""Claim-map checks for ALMProxy. Loaded only while this family is live."""

import re

KEY = "alm-proxy"
SECTIONS = ["5.4 ALMProxy"]
PARTS = [
    "Artifacts",
    "Summary matrix",
    "Disclosures and limits",
    "Named premises and definitions",
    "Uses of the shared API",
]

REQUIRED_HEADLINES = [
    "Blanc.V4.Headline.v4_withdraws_through_alm_proxy_proved",
    "Blanc.V4.Headline.v4_withdraws_through_alm_proxy",
    "Blanc.V4.Lp.proxyWalkFigure",
    "Blanc.V4.Headline.almProxy_forward",
    "Blanc.V4.requestOf_length",
    "Blanc.V4.Lp.almProxyFigure_bound",
]

REQUIRED_PREMISES = [
    "Blanc.V4.Headline.almProxy",
    "Blanc.V4.Headline.almProxyCode",
    "Blanc.V4.Headline.AsksAlmProxy",
    "Blanc.V4.Headline.HasControllerRole",
    "Blanc.V4.Headline.ProxyReadyAt",
    "Blanc.V4.Headline.ForEachRequest",
    "Blanc.V4.Headline.WithdrawnThrough",
    "Blanc.V4.Lp.almProxyFigure",
]
GLOSSARY_ROWS = len(REQUIRED_PREMISES)

NONCLAIM_PHRASES = [
    "owned by almproxy",
    "the controller role is read at entry",
    "this forwarding step does not assume that the child succeeds",
    "the guarantee ends at proxy return",
    "a later revert in an enclosing frame can undo the payment",
    "there is no claim about delegated calls",
    "no result for safe holders follows",
]

ARTIFACTS = {
    "0x1601843c5e9bc251a3272907010afa41fa18347e": (
        "ALMProxy", "alm-proxy-runtime.hex",
        ["alm-proxy"], None,
    ),
}
MIXED_CITATIONS = []
NON_LEAN_IDENTIFIERS = []


def check(checker, auth, body, errors):
    """Bind the runtime in the statement and the forwarded lengths to the artifact and table."""
    via = checker.blank_comments(auth._text("Blanc/Composition/Uniswap/V4/Headline/WithdrawalVia.lean"))
    address, = ARTIFACTS
    quoted = re.search(r"^def almProxyRuntimeLines : List String := \[(.*?)\]", via, re.M | re.S)
    lines = [s.strip() for s in quoted[1].split(",")] if quoted else []
    if (not re.search(r"^def almProxy : Address := " + address + "$", via, re.M | re.I)
            or not lines or not all(re.fullmatch(r'"(?:[a-fA-F0-9]{2})+"', s) for s in lines)
            or bytes.fromhex("".join(s[1:-1] for s in lines)) != auth.runtime.get(ARTIFACTS[address][1])):
        errors.append("ALMProxy: statement address or runtime differs from the deployed artifact")

    request = checker.blank_comments(auth._text("Blanc/Composition/Uniswap/V4/Proof/AlmProxyRequest.lean"))
    lengths = re.search(r"^theorem requestOf_length\b[^\n]*\n\s*\(requestOf held ask\)\.length = "
                        r"if held\.subscribed then (\d+) else (\d+) :=", request, re.M)
    if not lengths or checker.table_rows(checker.section(body, SECTIONS[0])) != [
        ["Subscriber", "Request bytes"], ["Absent", lengths[2]], ["Present", lengths[1]],
    ]:
        errors.append("ALMProxy: forwarded request lengths differ from requestOf_length")


def falsifiers(checker):
    def wrong_runtime(a, b):
        import copy

        clone = copy.copy(a)
        address, = ARTIFACTS
        filename = ARTIFACTS[address][1]
        clone.runtime = {**a.runtime, filename: a.runtime[filename][1:]}
        return clone, b

    return [
        ("proxy runtime truncated", "ALMProxy: statement address or runtime", wrong_runtime),
        ("proxy bundle length", "ALMProxy: forwarded request lengths",
         lambda a, b: (a, checker.replace_in(b, "| Present | 964 |", "| Present | 676 |"))),
        ("proxy return qualification", "load-bearing disclosure vanished",
         lambda a, b: (a, {**b, KEY: checker.remove_all(b[KEY], "the guarantee ends at proxy return")})),
    ]
