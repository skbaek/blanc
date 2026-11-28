import Blanc.Uniswap.V4.Solvency
import Blanc.Uniswap.V4.FeeAccrual

/-!
# The frozen v4 statements

The three statements of goal `blanc-uniswap-line-v1` the user froze on 2026-11-28: solvency for a
token, solvency for ether, and fee accrual. Read by `scripts/statement-freeze/statement-freeze.sh`;
the adopted record is identified by its SHA-256 in the master's adoption entry, not by this file.
Each pin has the form `example : S → S := id`, so the digest covers `S` and everything beneath it
(see `Pins.lean` beside this file, which pins all five for rehearsal).
-/

example : Blanc.V4.v4_solvent → Blanc.V4.v4_solvent := id
example : Blanc.V4.v4_solvent_ether → Blanc.V4.v4_solvent_ether := id
example : Blanc.V4.v4_fees_accrue → Blanc.V4.v4_fees_accrue := id
