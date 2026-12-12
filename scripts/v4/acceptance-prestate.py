#!/usr/bin/env python3
"""Write Blanc/Composition/Uniswap/V4/Exec/AcceptancePrestate.lean from the chain data of the acceptance example.

The acceptance example is mainnet transaction
0x877164026c3076153a0966ac5dca9396dc29c4a06adaf270470593e093360275 (block 26,505,970, index 115):
the owner of position 484266 removes all its liquidity through the position manager.

Inputs (one directory, `--inputs DIR`; every file is pinned by SHA-256 below and refused on drift):

* `484266-26505970-tx115/prestate-drpc.json`, `484266-26505970-tx115/prestate-eth.merkle.io.json`:
  `debug_traceTransaction` with the prestate tracer, from two providers; their results must be equal.
* `484266-26505970-tx115/prestate-diff-drpc.json`: the same tracer in diff mode (pre and post).
* `484266-26505970-tx115/header-*.json`: the block, from two providers; equal.
* `484266-26505970-tx115/receipt-*.json`: the receipt, from two providers; equal but for fields one
  provider omits.
* `484266-26505969/signed-transaction.json`: `eth_getTransactionByHash`.

The producer is untrusted: what matters is checked in Lean. `AcceptancePrestate.lean` `#guard`s
that every hex literal parses and that each runtime named by a Blanc constant has the SHA-256 of
the traced code; `AcceptanceReplay.lean` checks the transaction's hash and sender, runs it in
Jaune and compares every post value with the diff and the receipt.

The diff's post side omits storage slots set to zero (the tracer's convention): such a slot, in the
diff's pre side and absent from its post side, is written out as zero (`zeroed`).

Usage:
  python3 -I scripts/v4/acceptance-prestate.py --inputs DIR --write
  python3 -I scripts/v4/acceptance-prestate.py --inputs DIR --check
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "Blanc/Composition/Uniswap/V4/Exec/AcceptancePrestate.lean"
LIFT = ROOT / "scripts/lift/inputs"

TX = "484266-26505970-tx115"
PINS = {
    f"{TX}/prestate-drpc.json": "bfe2c000a25335a072336b1501b7f3db497265a00237b6aa996e1e9acfab35d6",
    f"{TX}/prestate-eth.merkle.io.json": "f9ac70630536001f7854257b513334cef3bfa0e9b89a5894e8d1898d2b8ea2ce",
    f"{TX}/prestate-diff-drpc.json": "2bbe02e1af27a949545ae49b179b2bc2ed832beabec6d1efaa91d2e1db402d38",
    f"{TX}/header-eth-mainnet.public.blastapi.io.json": "9c54e973cd902889a84422dddb2ccf4479825d2e33c67be898ca5d448c48d64d",
    f"{TX}/header-ethereum-rpc.publicnode.com.json": "7506c91d76d9d8fdcff5e976651a6519a7d6d85aa6defe0e40f82dec5aabb650",
    f"{TX}/receipt-eth.drpc.org.json": "10d70246de0873992c2fd17d188ff1ea2903e7a61b730d47da750b2ff0994a82",
    f"{TX}/receipt-gateway.tenderly.co.json": "82b209a901b77740917b89c725bd2382457f79c516c2ec79226c086c45e1a968",
    "484266-26505969/signed-transaction.json": "e3db7fae2cb17864b17653bc30a122785deac68824f73ac9546872267adab181",
}

# The runtimes Blanc already holds: (address, Lean constant, registered lift input).
KNOWN_CODE = {
    "0x000000000004444c5dc75cb358380d2e3de08a90": ("managerCode", "uniswap-v4-pool-manager-runtime.hex"),
    "0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e": ("Posm.code", "uniswap-v4-position-manager-runtime.hex"),
    "0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48": ("Blanc.Lift.Usdc.Proxy.code", "usdc-proxy-runtime.hex"),
    "0x43506849d7c04f9138d1a2050bbf3a0c054402dd": ("Blanc.Lift.Usdc.Impl.code", "usdc-impl-runtime.hex"),
}

# Lean names of the six accounts, in the order written.
NAMES = {
    "0x000000000004444c5dc75cb358380d2e3de08a90": "manager",
    "0x43506849d7c04f9138d1a2050bbf3a0c054402dd": "usdcImpl",
    "0x4838b106fce9647bdf1e7877bf73ce8b0bad5f97": "coinbase",
    "0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48": "usdcProxy",
    "0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e": "posm",
    "0xf156d173e3d6b29d145aa82518781b8ddad6ee90": "owner",
}


def fail(msg):
    sys.exit(f"acceptance-prestate: {msg}")


def load(inputs, rel):
    p = inputs / rel
    data = p.read_bytes()
    got = hashlib.sha256(data).hexdigest()
    if got != PINS[rel]:
        fail(f"{rel}: sha256 {got}, pinned {PINS[rel]}")
    return json.loads(data)["result"]


def n(h):
    return int(h, 16)


def num(x):
    return x if isinstance(x, int) else n(x)


def hexnat(h):
    return "0x" + format(n(h), "x")


def render(inputs):
    pre = load(inputs, f"{TX}/prestate-drpc.json")
    if load(inputs, f"{TX}/prestate-eth.merkle.io.json") != pre:
        fail("the two prestate traces differ")
    diff = load(inputs, f"{TX}/prestate-diff-drpc.json")
    hdr = load(inputs, f"{TX}/header-eth-mainnet.public.blastapi.io.json")
    if load(inputs, f"{TX}/header-ethereum-rpc.publicnode.com.json") != hdr:
        fail("the two headers differ")
    rc = load(inputs, f"{TX}/receipt-eth.drpc.org.json")
    rc2 = load(inputs, f"{TX}/receipt-gateway.tenderly.co.json")
    for k in set(rc) & set(rc2):
        if rc[k] != rc2[k]:
            fail(f"the two receipts differ at {k}")
    stx = load(inputs, "484266-26505969/signed-transaction.json")

    if set(pre) != set(NAMES):
        fail(f"unexpected accounts {sorted(pre)}")
    # The diff's pre side must agree with the prestate trace.
    for a, v in diff["pre"].items():
        for k, x in v.items():
            if k == "storage":
                for s, y in x.items():
                    if n(pre[a]["storage"][s]) != n(y):
                        fail(f"diff pre {a} slot {s} disagrees with the prestate")
            elif k == "code":
                if pre[a]["code"].lower() != x.lower():
                    fail(f"diff pre {a} code disagrees")
            elif num(pre[a].get(k, 0)) != num(x):
                fail(f"diff pre {a} {k} disagrees with the prestate")

    lift = {f.name: f.read_text().strip().lower().removeprefix("0x") for f in LIFT.glob("*.hex")}
    L = []
    w = L.append
    w("import Blanc.Composition.Uniswap.V4.Withdrawal")
    w("import Blanc.Uniswap.V4.Code")
    w("import Blanc.Lift.Usdc.Proxy.Cert")
    w("import Blanc.Lift.Usdc.Impl.Cert")
    w("import Blanc.Uniswap.V4.Exec.Harness")
    w("")
    w("/-! GENERATED by `scripts/v4/acceptance-prestate.py`; do not edit.")
    w("")
    w("The acceptance example's chain data: mainnet transaction")
    w(f"`{stx['hash']}` (block {n(hdr['number'])}, index {n(stx['transactionIndex'])}), the state")
    w("of the six accounts it touches just before it (the prestate tracer, two providers agreeing),")
    w("its block's context, the signed transaction, and what the chain records after it (the diff")
    w("tracer's post side and the receipt). Inputs, by SHA-256:")
    w("")
    for rel, h in PINS.items():
        w(f"* `{rel}`: `{h}`")
    w("")
    w("A runtime Blanc already holds is referred to by its constant, and its SHA-256 is checked")
    w("against the traced code's below. -/")
    w("")
    w("namespace Blanc.V4.Witness.Acceptance")
    w("")
    w("open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Exec")
    w("")
    w("/-! ### The accounts -/")
    w("")
    for a, nm in NAMES.items():
        w(f"def {nm}Addr : Address := {a}")
    w("")
    w("/-! ### The runtimes -/")
    w("")
    codes = {}
    for a in NAMES:
        c = pre[a].get("code", "0x").lower().removeprefix("0x")
        if not c:
            codes[a] = "ByteArray.empty"
            continue
        if a not in KNOWN_CODE:
            fail(f"{a} has code that names no Blanc constant")
        const, f = KNOWN_CODE[a]
        if lift.get(f) != c:
            fail(f"{a}: traced code differs from scripts/lift/inputs/{f}")
        b = bytes.fromhex(c)
        w(f"-- {NAMES[a]}: {len(b)} bytes, equal to the registered input `scripts/lift/inputs/{f}`.")
        w(f"#guard {const}.size = {len(b)}")
        w(f"#guard Bytes.sha256 {const}.toList =")
        w(f"  0x{hashlib.sha256(b).hexdigest()}")
        codes[a] = const
    w("")
    w("/-! ### The state before the transaction -/")
    w("")
    for a, nm in NAMES.items():
        st = pre[a].get("storage", {})
        w(f"def {nm}Storage : List (Nat × Nat) := [")
        items = sorted(st.items(), key=lambda kv: n(kv[0]))
        for i, (s, v) in enumerate(items):
            sep = "," if i + 1 < len(items) else ""
            w(f"  ({hexnat(s)}, {hexnat(v)}){sep}")
        w("]")
    w("")
    w("/-- The six accounts as the transaction finds them: `(address, nonce, balance, storage, code)`. -/")
    w("def preAccounts : List (Address × Nat × Nat × List (Nat × Nat) × ByteArray) := [")
    for i, (a, nm) in enumerate(NAMES.items()):
        sep = "," if i + 1 < len(NAMES) else ""
        w(f"  ({nm}Addr, {pre[a].get('nonce', 0)}, {n(pre[a]['balance'])}, {nm}Storage, {codes[a]}){sep}")
    w("]")
    w("")
    w("/-- The state before the transaction: the six accounts and nothing else. -/")
    w("def preState : State :=")
    w("  preAccounts.foldl (fun (s : State) (a, nonce, bal, st, code) =>")
    w("    s.insert a ⟨nonce.toUInt64, bal.toU256, storageOf st, code⟩) Std.TreeMap.empty")
    w("")
    w("/-! ### The block -/")
    w("")
    w(f"def blockNumber : Nat := {n(hdr['number'])}")
    w(f"def blockTimestamp : Nat := {n(hdr['timestamp'])}")
    w(f"def blockGasLimit : Nat := {n(hdr['gasLimit'])}")
    w(f"def blockBaseFee : Nat := {n(hdr['baseFeePerGas'])}")
    w(f"def blockPrevRandao : Nat := {hdr['mixHash']}")
    w(f"def blockExcessBlobGas : Nat := {n(hdr['excessBlobGas'])}")
    w(f"def blockBeaconRoot : Nat := {hdr['parentBeaconBlockRoot']}")
    w(f"def blockParentHash : Nat := {hdr['parentHash']}")
    w(f"def blockCoinbase : Address := {hdr['miner']}")
    w("")
    w("/-- The block's context. `BLOCKHASH` reads only the parent's hash here (the last entry). -/")
    w("def blockCtx : BlockContext where")
    w("  fork := .bpo2")
    w("  chainId := 1")
    w("  gasLimit := blockGasLimit")
    w("  blockHashes := [blockParentHash.toU256]")
    w("  coinbase := blockCoinbase")
    w("  number := blockNumber")
    w("  baseFeePerGas := blockBaseFee")
    w("  timestamp := blockTimestamp.toU256")
    w("  prevRandao := blockPrevRandao.toU256")
    w("  excessBlobGas := blockExcessBlobGas")
    w("  parentBeaconBlockRoot := blockBeaconRoot.toU256")
    w("")
    w("/-! ### The transaction -/")
    w("")
    if stx["type"] != "0x2" or stx["accessList"] != [] or n(stx["chainId"]) != 1:
        fail("not a type-2 chain-1 transaction with an empty access list")
    w(f"def txHash : Nat := {stx['hash']}")
    w(f"def txIndex : Nat := {n(stx['transactionIndex'])}")
    w(f"def txFrom : Address := {stx['from']}")
    w(f'def txInputHex : String := "{stx["input"].removeprefix("0x")}"')
    w("")
    w("#guard (Hex.toBytes txInputHex).isSome")
    w("")
    w("/-- The signed transaction, field for field. -/")
    w("def tx : Transaction :=")
    w(f"  ⟨{n(stx['nonce'])}, {n(stx['gas'])}, {n(stx['value'])}, (Hex.toBytes txInputHex).getD [], {n(stx['yParity'])},")
    w(f"    wordOf {stx['r']},")
    w(f"    wordOf {stx['s']},")
    w(f"    .eip1559 1 {n(stx['maxPriorityFeePerGas'])} {n(stx['maxFeePerGas'])} (some {stx['to']}) []⟩")
    w("")
    w("/-! ### What the chain records after it -/")
    w("")
    w(f"def receiptStatus : Bool := {'true' if rc['status'] == '0x1' else 'false'}")
    w(f"def receiptGasUsed : Nat := {n(rc['gasUsed'])}")
    w(f"def receiptCumulativeGasUsed : Nat := {n(rc['cumulativeGasUsed'])}")
    w(f"def receiptEffectiveGasPrice : Nat := {n(rc['effectiveGasPrice'])}")
    w(f'def receiptLogsBloomHex : String := "{rc["logsBloom"].removeprefix("0x")}"')
    w("")
    w("/-- The receipt's logs: `(address, topics, data)`. -/")
    w("def receiptLogs : List (Address × List Nat × String) := [")
    logs = rc["logs"]
    for i, lg in enumerate(logs):
        sep = "," if i + 1 < len(logs) else ""
        w(f"  ({lg['address']},")
        w("    [" + ",\n     ".join(lg["topics"]) + "],")
        w(f'    "{lg["data"].removeprefix("0x")}"){sep}')
    w("]")
    w("")
    w("#guard receiptLogs.all fun (_, _, d) => (Hex.toBytes d).isSome")
    w("#guard (Hex.toBytes receiptLogsBloomHex).isSome")
    w("")
    w("/-- The diff tracer's post side: per changed account, the new nonce and balance if they")
    w("changed, and the changed storage slots with their new values; slots it sets to zero, which")
    w("the tracer leaves out of the post side, are listed with value 0. -/")
    w("def diffPost : List (Address × Option Nat × Option Nat × List (Nat × Nat)) := [")
    entries = []
    for a in sorted(set(diff["pre"]) | set(diff["post"])):
        po = diff["post"].get(a, {})
        pr = diff["pre"].get(a, {})
        if "code" in po:
            fail(f"{a}: code changed")
        slots = {n(s): n(v) for s, v in po.get("storage", {}).items()}
        for s in pr.get("storage", {}):
            if n(s) not in slots:
                slots[n(s)] = 0  # zeroed
        nonce = f"some {po['nonce']}" if "nonce" in po else "none"
        bal = f"some {n(po['balance'])}" if "balance" in po else "none"
        entries.append((a, nonce, bal, sorted(slots.items())))
    for i, (a, nonce, bal, slots) in enumerate(entries):
        sep = "," if i + 1 < len(entries) else ""
        if a not in NAMES:
            fail(f"diff names an account {a} outside the prestate")
        body = ",\n     ".join(f"({hex(s)}, {hex(v)})" for s, v in slots)
        w(f"  ({NAMES[a]}Addr, {nonce}, {bal},")
        w(f"    [{body}]){sep}")
    w("]")
    w("")
    w("end Blanc.V4.Witness.Acceptance")
    w("")
    return "\n".join(L)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--inputs", required=True, type=Path)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--write", action="store_true")
    g.add_argument("--check", action="store_true")
    a = ap.parse_args()
    text = render(a.inputs)
    if a.write:
        OUT.write_text(text)
        print(f"wrote {OUT.relative_to(ROOT)}")
    else:
        if not OUT.exists() or OUT.read_text() != text:
            fail(f"{OUT.relative_to(ROOT)} is stale; rerun with --write")
        print(f"{OUT.relative_to(ROOT)} is current")


main()
