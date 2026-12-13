#!/usr/bin/env bash
# Check the v4 statement types and their concrete gas and code arguments.

set -u

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(dirname "$SCRIPT_DIR")"
. "$SCRIPT_DIR/gate-semaphore.sh"
trap gate_semaphore_release EXIT

gate_semaphore_acquire "the pinned claim statements" || exit 2

if ! (cd "$ROOT" && lake env lean scripts/ClaimCheck.lean); then
  echo "REGRESSION — claim statements: a pinned statement changed"
  exit 1
fi

# Pin both schedules, the Cancun boundary, the frame and history premises,
# and the Amsterdam exclusions outside the audited library.
if ! (cd "$ROOT" && lake env lean scripts/CoveredForkControls.lean); then
  echo "REGRESSION — claim statements: the fork-coverage controls changed"
  exit 1
fi

claim_count="$(grep -Ec '^[[:space:]]*example([[:space:]]|$)' \
  "$ROOT/scripts/ClaimCheck.lean")"
if [[ "$claim_count" -ne 20 ]]; then
  echo "REGRESSION — claim inventory: expected 20 pins, found $claim_count"
  exit 1
fi

echo "OK — claim statements: $claim_count definitions/statements and exact record constructors pinned by Lean"
