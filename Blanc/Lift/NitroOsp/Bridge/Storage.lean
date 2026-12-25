import Blanc.Lift.MemFacts
import Blanc.Nitro.Wavm.Machine

/-!
# What the deployed Bridge keeps in storage

The proxy's own storage holds everything: the proxy's two slots, and the two arrays that the
implementation reads there. An array of `bytes32` in slot `n` keeps its length in slot `n` and
element `i` in slot `keccak256(n) + i`.
-/

namespace Blanc.Lift.NitroOsp.Bridge

open Jaune Blanc.Lift
open Blanc.Nitro (Inbox)

/-- The slot of the array of an inbox's records: `delayedInboxAccs` is in slot 6 and
`sequencerInboxAccs` in slot 7. -/
def arraySlot : Inbox → U256
  | .delayed => 6
  | .sequencer => 7

/-- The first four bytes of the call data of an inbox's getter, as the dispatcher reads them. -/
def getterSelector : Inbox → U256
  | .delayed => 0xd5719dc2
  | .sequencer => 0x16bf5579

/-- Where the elements of an inbox's array begin. -/
def arrayBase (inbox : Inbox) : U256 := keccakBytes (arraySlot inbox).toBytes

/-- The slot of the proxy's admin (EIP-1967). -/
def adminSlot : U256 := 0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103

/-- The slot of the proxy's implementation (EIP-1967). -/
def implementationSlot : U256 := 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc

/-- A storage word of an account. -/
abbrev word (world : World) (account : Address) (slot : U256) : U256 :=
  (Jaune.State.get world.state account).storage.get slot

/-- The proxy's admin. -/
def admin (world : World) (bridge : Address) : Address := (word world bridge adminSlot).toAddress

/-- The proxy's implementation. -/
def implementation (world : World) (bridge : Address) : Address :=
  (word world bridge implementationSlot).toAddress

/-- How many records an inbox's array has. -/
def recordCount (world : World) (bridge : Address) (inbox : Inbox) : U256 :=
  word world bridge (arraySlot inbox)

/-- The word in the place of an inbox's record `index`. -/
def recordAt (world : World) (bridge : Address) (inbox : Inbox) (index : U256) : U256 :=
  word world bridge (arrayBase inbox + index)

end Blanc.Lift.NitroOsp.Bridge
