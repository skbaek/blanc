#!/usr/bin/env python3
"""Compare the native Nitro runtime literal with its published image.

`Blanc/NativePilot/Nitro/Code.lean` holds the 6,215 bytes of the runtime as a Lean literal, and
`Blanc/NativePilot/Nitro/CodeCheck.lean` proves that the native program links to that literal. This
script says which bytes the literal is: their number, their SHA-256, and with --hex FILE their
equality with the hexadecimal text in FILE.

Usage:
  python3 scripts/nitro_native_code.py check [--hex FILE]
  python3 scripts/nitro_native_code.py render --hex FILE   (print the Lean array to put in Code.lean)
"""

import argparse
import hashlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODULE = ROOT / "Blanc/NativePilot/Nitro/Code.lean"
SIZE = 6215
SHA256 = "33daf9c2b41467909a6a62024d622e1793c6386bc8fc17e78e3be0403bd92ec7"


def literal(text: str) -> bytes:
    found = re.findall(r"^def code : ByteArray := ⟨#\[(.*?)\]⟩$", text, re.M | re.S)
    if len(found) != 1:
        raise ValueError(f"expected one code literal, found {len(found)}")
    items = [item.strip() for item in found[0].split(",")]
    if not all(re.fullmatch(r"0x[0-9a-f]{2}", item) for item in items):
        raise ValueError("the literal has an entry that is not a two-digit byte")
    return bytes(int(item, 16) for item in items)


def image(path: Path) -> bytes:
    return bytes.fromhex(path.read_text().strip().removeprefix("0x"))


def render(code: bytes) -> str:
    rows = (", ".join(f"0x{b:02x}" for b in code[i:i + 16]) for i in range(0, len(code), 16))
    return "def code : ByteArray := ⟨#[\n  " + ",\n  ".join(rows) + "]⟩"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("mode", choices=["check", "render"])
    parser.add_argument("--hex", type=Path)
    args = parser.parse_args()
    if args.mode == "render":
        if args.hex is None:
            parser.error("render needs --hex FILE")
        print(render(image(args.hex)))
        return 0
    try:
        code = literal(MODULE.read_text())
        other = image(args.hex) if args.hex else None
    except (OSError, ValueError) as error:
        print(f"REGRESSION — nitro native code: {error}")
        return 1
    digest = hashlib.sha256(code).hexdigest()
    if len(code) != SIZE or digest != SHA256:
        print(f"REGRESSION — nitro native code: literal has {len(code)} bytes, SHA-256 {digest}")
        return 1
    if other is not None and other != code:
        print(f"REGRESSION — nitro native code: literal differs from {args.hex}")
        return 1
    print(f"OK — nitro native code: {len(code)} bytes, SHA-256 {digest}"
          + (f", equal to {args.hex}" if args.hex else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
