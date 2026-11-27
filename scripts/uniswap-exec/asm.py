#!/usr/bin/env python3
"""A tiny EVM assembler for the execution harness of blanc-uniswap-line-v1 (unit exec).

It assembles the two raw-bytecode contracts the harness places in its constructed state, and
prints their runtime hex. `Blanc/Uniswap/V4/Exec/Harness.lean` holds the same hex as literals;
`python3 scripts/uniswap-exec/asm.py --check` compares the two and exits 1 on any difference.

The router (the session's caller and the manager's callback target):

* called by anyone but the manager (entry mode): forwards its whole calldata to the manager
  (value 0) and returns or reverts with the manager's returndata;
* called by the manager (callback mode, `unlockCallback(bytes data)`): reads `data` (at calldata
  offset 0x44, length at 0x24) as a list of records `target ‖ value ‖ n ‖ calldata[n] padded to 32`
  (three 32-byte words then the padded bytes); for each record it calls `target` with `value` and
  the calldata, appends `len ‖ returndata padded` to an output buffer, and reverts with the
  returndata of the first call that fails. A record whose target is 0 ends the list by reverting
  with the buffer (a dry run that reads the returned amounts and undoes everything). At the end of
  the list it returns the buffer ABI-encoded as `bytes`. A call with empty calldata from the
  manager (a native `take`) returns an empty buffer, so the router accepts ether.

The token (currency 1): `balanceOf(address)` reads storage slot `address`; `transfer(address,
uint256)` moves the amount from the caller's slot to the recipient's, reverts on an insufficient
balance, and returns `true`. Nothing else (no events, no allowance).
"""
import re
import sys
from pathlib import Path

MANAGER = 0x000000000004444C5DC75CB358380D2E3DE08A90

OPS = {
    "STOP": 0x00, "ADD": 0x01, "SUB": 0x03, "LT": 0x10, "GT": 0x11, "EQ": 0x14, "ISZERO": 0x15, "OR": 0x17,
    "SHL": 0x1B, "SHR": 0x1C, "CALLER": 0x33, "CALLVALUE": 0x34, "CALLDATALOAD": 0x35,
    "CALLDATASIZE": 0x36, "CALLDATACOPY": 0x37, "RETURNDATASIZE": 0x3D, "RETURNDATACOPY": 0x3E,
    "POP": 0x50, "MLOAD": 0x51, "MSTORE": 0x52, "SLOAD": 0x54, "SSTORE": 0x55, "JUMP": 0x56,
    "JUMPI": 0x57, "GAS": 0x5A, "JUMPDEST": 0x5B, "PUSH0": 0x5F, "CALL": 0xF1, "RETURN": 0xF3,
    "REVERT": 0xFD,
}


def assemble(src: str) -> bytes:
    """Two passes. `name:` defines a label (emits JUMPDEST); `@name` pushes it as PUSH2;
    `PUSHn 0x..` pushes a literal; `DUPn`/`SWAPn`; every other token is an opcode name."""
    toks = []
    for line in src.splitlines():
        line = line.split(";")[0]
        toks += line.split()
    labels = {}
    for pass_ in (0, 1):
        out = bytearray()
        i = 0
        while i < len(toks):
            t = toks[i]
            if t.endswith(":"):
                labels[t[:-1]] = len(out)
                out.append(OPS["JUMPDEST"])
            elif t.startswith("@"):
                out.append(0x61)
                out += (labels.get(t[1:], 0) if pass_ else 0).to_bytes(2, "big")
            elif re.fullmatch(r"PUSH([1-9]|[12][0-9]|3[0-2])", t):
                n = int(t[4:])
                i += 1
                v = int(toks[i], 0)
                assert v < 256 ** n, (t, toks[i])
                out.append(0x5F + n)
                out += v.to_bytes(n, "big")
            elif re.fullmatch(r"DUP([1-9]|1[0-6])", t):
                out.append(0x7F + int(t[3:]))
            elif re.fullmatch(r"SWAP([1-9]|1[0-6])", t):
                out.append(0x8F + int(t[4:]))
            else:
                out.append(OPS[t])
            i += 1
    return bytes(out)


# Memory: P (record pointer), E (end of records), O (output write pointer); call input at 0x8000;
# the output buffer from 0x40 (0x00 and 0x20 take the ABI head on return).
ROUTER = f"""
  CALLER PUSH20 {MANAGER:#x} EQ @cb JUMPI
  ; entry mode: forward the calldata to the manager
  CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY
  PUSH0 PUSH0 CALLDATASIZE PUSH0 PUSH0 PUSH20 {MANAGER:#x} GAS CALL
  RETURNDATASIZE PUSH0 PUSH0 RETURNDATACOPY
  @entryok JUMPI
  RETURNDATASIZE PUSH0 REVERT
entryok:
  RETURNDATASIZE PUSH0 RETURN
cb:
  PUSH1 0x44 PUSH2 0x7f00 MSTORE
  PUSH1 0x24 CALLDATALOAD PUSH1 0x44 ADD PUSH2 0x7f20 MSTORE
  PUSH1 0x40 PUSH2 0x7f40 MSTORE
loop:
  PUSH2 0x7f20 MLOAD PUSH2 0x7f00 MLOAD LT ISZERO @done JUMPI
  PUSH2 0x7f00 MLOAD CALLDATALOAD
  DUP1 ISZERO @dump JUMPI
  PUSH2 0x7f00 MLOAD PUSH1 0x40 ADD CALLDATALOAD
  DUP1 PUSH2 0x7f00 MLOAD PUSH1 0x60 ADD PUSH2 0x8000 CALLDATACOPY
  PUSH0 PUSH0 DUP3 PUSH2 0x8000
  PUSH2 0x7f00 MLOAD PUSH1 0x20 ADD CALLDATALOAD
  DUP7 GAS CALL
  PUSH2 0x7f40 MLOAD
  RETURNDATASIZE DUP2 MSTORE
  RETURNDATASIZE PUSH0 DUP3 PUSH1 0x20 ADD RETURNDATACOPY
  RETURNDATASIZE PUSH1 31 ADD PUSH1 5 SHR PUSH1 5 SHL ADD PUSH1 0x20 ADD PUSH2 0x7f40 MSTORE
  @callok JUMPI
  RETURNDATASIZE PUSH0 PUSH0 RETURNDATACOPY RETURNDATASIZE PUSH0 REVERT
callok:
  PUSH1 31 ADD PUSH1 5 SHR PUSH1 5 SHL PUSH1 0x60 ADD PUSH2 0x7f00 MLOAD ADD PUSH2 0x7f00 MSTORE
  POP @loop JUMP
dump:
  PUSH1 0x40 PUSH2 0x7f40 MLOAD SUB PUSH1 0x40 REVERT
done:
  PUSH1 0x40 PUSH2 0x7f40 MLOAD SUB PUSH1 0x20 MSTORE
  PUSH1 0x20 PUSH0 MSTORE
  PUSH2 0x7f40 MLOAD PUSH0 RETURN
"""

TOKEN = """
  PUSH0 CALLDATALOAD PUSH1 0xe0 SHR
  DUP1 PUSH4 0x70a08231 EQ @bal JUMPI
  PUSH4 0xa9059cbb EQ @xfer JUMPI
  PUSH0 PUSH0 REVERT
bal:
  PUSH1 4 CALLDATALOAD SLOAD PUSH0 MSTORE PUSH1 0x20 PUSH0 RETURN
xfer:
  CALLER SLOAD
  PUSH1 0x24 CALLDATALOAD
  DUP1 DUP3 LT @fail JUMPI
  DUP1 DUP3 SUB CALLER SSTORE
  PUSH1 4 CALLDATALOAD SLOAD ADD PUSH1 4 CALLDATALOAD SSTORE
  POP PUSH1 1 PUSH0 MSTORE PUSH1 0x20 PUSH0 RETURN
fail:
  PUSH0 PUSH0 REVERT
"""


# The hook (unit exec, second run). Memory: P 0xff00, E 0xff20, O 0xff40, MD (mode) 0xff60,
# K (config key) 0xff80; the script region (calldata or the loaded config blob) from 0x10000; the
# output buffer from 0x40.
#
# * Called by the manager (a hook callback, or `unlockCallback` when the hook is the caller):
#   the selector `sel` and its invocation count `cnt` (storage slot `sel`, incremented) pick the
#   config at key `sel << 64 | cnt << 32`, or the default at `sel << 64 | 0xffffffff << 32` when
#   that is empty. Config word 0 at the key is the blob's length `N` in words; words 1..N are the
#   blob `mode ‖ retLen ‖ ret padded ‖ records`. The records are replayed as the router replays
#   them (calls made from memory, returndata collected, a failing call's revert bubbled); then
#   mode 0 returns `ret`, mode 1 returns the buffer ABI-encoded as `bytes`, mode 2 reverts with
#   the buffer.
# * Called by anyone else (remote mode): the calldata is a list of records, replayed; the raw
#   buffer is returned.
HOOK = f"""
  CALLER PUSH20 {MANAGER:#x} EQ @cb JUMPI
  CALLDATASIZE PUSH0 PUSH3 0x10000 CALLDATACOPY
  PUSH3 0x10000 PUSH2 0xff00 MSTORE
  CALLDATASIZE PUSH3 0x10000 ADD PUSH2 0xff20 MSTORE
  PUSH1 3 PUSH2 0xff60 MSTORE
  @run JUMP
cb:
  PUSH0 CALLDATALOAD PUSH1 0xe0 SHR
  DUP1 SLOAD
  DUP1 PUSH1 1 ADD DUP3 SSTORE
  PUSH1 32 SHL
  DUP2 PUSH1 64 SHL OR
  DUP1 SLOAD ISZERO @dflt JUMPI
  @gotkey JUMP
dflt:
  POP DUP1 PUSH1 64 SHL PUSH8 0xffffffff00000000 OR
gotkey:
  PUSH2 0xff80 MSTORE POP
  PUSH1 1
lload:
  DUP1 PUSH2 0xff80 MLOAD SLOAD LT @ldone JUMPI
  DUP1 PUSH2 0xff80 MLOAD ADD SLOAD
  DUP2 PUSH1 5 SHL PUSH3 0xffe0 ADD
  MSTORE
  PUSH1 1 ADD @lload JUMP
ldone:
  POP
  PUSH3 0x10000 MLOAD PUSH2 0xff60 MSTORE
  PUSH3 0x10020 MLOAD PUSH1 31 ADD PUSH1 5 SHR PUSH1 5 SHL PUSH3 0x10040 ADD PUSH2 0xff00 MSTORE
  PUSH2 0xff80 MLOAD SLOAD PUSH1 5 SHL PUSH3 0x10000 ADD PUSH2 0xff20 MSTORE
run:
  PUSH1 0x40 PUSH2 0xff40 MSTORE
loop:
  PUSH2 0xff20 MLOAD PUSH2 0xff00 MLOAD LT ISZERO @done JUMPI
  PUSH2 0xff00 MLOAD MLOAD
  PUSH2 0xff00 MLOAD PUSH1 0x40 ADD MLOAD
  PUSH0 PUSH0 DUP3
  PUSH2 0xff00 MLOAD PUSH1 0x60 ADD
  PUSH2 0xff00 MLOAD PUSH1 0x20 ADD MLOAD
  DUP7 GAS CALL
  PUSH2 0xff40 MLOAD
  RETURNDATASIZE DUP2 MSTORE
  RETURNDATASIZE PUSH0 DUP3 PUSH1 0x20 ADD RETURNDATACOPY
  RETURNDATASIZE PUSH1 31 ADD PUSH1 5 SHR PUSH1 5 SHL ADD PUSH1 0x20 ADD PUSH2 0xff40 MSTORE
  @callok JUMPI
  RETURNDATASIZE PUSH0 PUSH0 RETURNDATACOPY RETURNDATASIZE PUSH0 REVERT
callok:
  PUSH1 31 ADD PUSH1 5 SHR PUSH1 5 SHL PUSH1 0x60 ADD PUSH2 0xff00 MLOAD ADD PUSH2 0xff00 MSTORE
  POP @loop JUMP
done:
  PUSH2 0xff60 MLOAD DUP1 ISZERO @mfixed JUMPI
  DUP1 PUSH1 1 EQ @mabi JUMPI
  PUSH1 2 EQ @mrev JUMPI
  PUSH1 0x40 PUSH2 0xff40 MLOAD SUB PUSH1 0x40 RETURN
mfixed:
  POP PUSH3 0x10020 MLOAD PUSH3 0x10040 RETURN
mabi:
  POP PUSH1 0x40 PUSH2 0xff40 MLOAD SUB PUSH1 0x20 MSTORE
  PUSH1 0x20 PUSH0 MSTORE
  PUSH2 0xff40 MLOAD PUSH0 RETURN
mrev:
  PUSH1 0x40 PUSH2 0xff40 MLOAD SUB PUSH1 0x40 REVERT
"""

# The swallower: forwards its calldata and value to the manager and succeeds whatever the call
# did (a reverted subframe inside a successful run).
SWALLOW = f"""
  CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY
  PUSH0 PUSH0 CALLDATASIZE PUSH0 CALLVALUE PUSH20 {MANAGER:#x} GAS CALL
  POP STOP
"""

FAILFILE = Path(__file__).resolve().parents[2] / "Blanc/Uniswap/V4/Exec/HookFail.lean"
HOOKFILE = Path(__file__).resolve().parents[2] / "Blanc/Uniswap/V4/Exec/Hook.lean"
HARNESS = Path(__file__).resolve().parents[2] / "Blanc/Uniswap/V4/Exec/Harness.lean"


def main() -> int:
    router, token, hook = assemble(ROUTER).hex(), assemble(TOKEN).hex(), assemble(HOOK).hex()
    swallow = assemble(SWALLOW).hex()
    if "--check" in sys.argv:
        ok = True
        for name, hx, f in (("routerCodeHex", router, HARNESS), ("tokenCodeHex", token, HARNESS),
                            ("hookCodeHex", hook, HOOKFILE), ("swallowCodeHex", swallow, FAILFILE)):
            text = f.read_text() if f.exists() else ""
            m = re.search(name + r' : String :=\s*"([0-9a-f]*)"', text)
            same = bool(m) and m.group(1) == hx
            print(f"{name}: {'OK' if same else 'DIFFERS'} ({len(hx) // 2} bytes)")
            ok &= same
        return 0 if ok else 1
    print("router", len(router) // 2, router)
    print("token", len(token) // 2, token)
    print("hook", len(hook) // 2, hook)
    print("swallow", len(swallow) // 2, swallow)
    return 0


if __name__ == "__main__":
    sys.exit(main())
