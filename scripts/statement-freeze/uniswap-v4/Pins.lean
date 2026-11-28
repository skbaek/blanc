import Blanc.Uniswap.V4.Solvency
import Blanc.Uniswap.V4.FeeAccrual

/-!
# The freeze pins of the five v4 statements (rehearsal input)

Read by `scripts/statement-freeze/statement-freeze.sh`, which runs the claim closure serializer
`scripts/ClaimPinHash.lean` (unmodified) on this file instead of `scripts/ClaimCheck.lean`.
Not a library module: nothing imports it and no count moves.

The serializer hashes a pin's TYPE and the closure of the constants that type names; it never
reads a pin's value. Each statement `S : Prop` is a transparent definition, so a pin whose type is
`S → S` names `S`, and the walk reaches `S`'s body and every definition beneath it (Blanc and
Jaune in full, every other package by name at its pinned revision). The proof `id` contributes
nothing. A pin written `example : Prop := S` would hash `Prop` alone, and the check refuses
it (its closure is empty and its key is not `stmt:<S>`).

Each pin line starts with `example` (the serializer's pin regex) and is keyed `stmt:<S>`.
-/

example : Blanc.V4.v4_solvent → Blanc.V4.v4_solvent := id
example : Blanc.V4.v4_solvent_ether → Blanc.V4.v4_solvent_ether := id
example : Blanc.V4.v4_ledger_token → Blanc.V4.v4_ledger_token := id
example : Blanc.V4.v4_ledger_ether → Blanc.V4.v4_ledger_ether := id
example : Blanc.V4.v4_fees_accrue → Blanc.V4.v4_fees_accrue := id
