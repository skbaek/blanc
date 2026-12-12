import Jaune.Execution

/-! # Persistent storage at a state, including a block boundary -/

namespace Blanc.Chain

open Jaune

/-- Account `a`'s word at slot `k` in the given state. As with SLOAD, the slot is
read modulo 2^256. A block's state suffices without any transaction context. -/
def storageWord (a : Address) (s : State) (k : Nat) : Nat :=
  ((s.getStorage a).get k.toU256).toNat

end Blanc.Chain
