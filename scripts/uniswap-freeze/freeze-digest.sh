#!/usr/bin/env bash
# Closure digests of the v4 freeze pins (scripts/uniswap-freeze/Pins.lean), computed by
# the claim closure hash tool unmodified; see freeze-digest.py.  Writes only to --out.
#
# USE
#   scripts/uniswap-freeze/freeze-digest.sh --out DIR [--pins FILE] [--allow-uncertified]

set -u

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(dirname "$(dirname "$SCRIPT_DIR")")"

. "$ROOT/scripts/gate-semaphore.sh"
trap gate_semaphore_release EXIT

gate_semaphore_acquire "the v4 freeze closure digests" || exit 2

(cd "$ROOT" && python3 scripts/uniswap-freeze/freeze-digest.py "$@")
