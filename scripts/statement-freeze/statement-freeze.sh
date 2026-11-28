#!/usr/bin/env bash
# Closure digests of a statement-freeze pin file, computed by the claim closure hash
# tool (scripts/ClaimPinHash.lean, scripts/check-claim-hash.py); see statement-freeze.py.
#
# USE
#   scripts/statement-freeze/statement-freeze.sh generate --pins FILE --record OUT [--closures OUT] [--report DIR] [--note TEXT]
#   scripts/statement-freeze/statement-freeze.sh check --record FILE [--closures FILE]

set -u

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(dirname "$(dirname "$SCRIPT_DIR")")"

. "$ROOT/scripts/gate-semaphore.sh"
trap gate_semaphore_release EXIT

gate_semaphore_acquire "the statement-freeze closure digests" || exit 2

# The tool's driver call has no timeout of its own: bound the whole run here.
bound=()
if command -v timeout >/dev/null 2>&1; then bound=(timeout 1800); fi
(cd "$ROOT" && ${bound[@]+"${bound[@]}"} python3 scripts/statement-freeze/statement-freeze.py "$@")
