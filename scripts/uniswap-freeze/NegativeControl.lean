import Blanc.Uniswap.V4.Solvency

/-!
# Negative control for the freeze form

The form a freeze must NOT use: the statement is the pin's value and its type is `Prop`. The
serializer hashes the type, so this pin's closure is the single record of the pin itself and its
digest does not depend on `v4_solvent` at all (its label still reads `thm:Blanc.V4.v4_solvent`,
taken from the value's head constant). Run with
`scripts/uniswap-freeze/freeze-digest.sh --pins scripts/uniswap-freeze/NegativeControl.lean`.
-/

example : Prop := Blanc.V4.v4_solvent
