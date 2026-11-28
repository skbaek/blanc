import Blanc.Lift.UniswapV4.PoolManagerCreation.Code
import Blanc.Uniswap.V4.Layout
import Jaune.Hash

/-!
# The PoolManager's creation code

`managerCreation` is the 24,226-byte creation code of the Uniswap v4 PoolManager: the `bytes`
argument of the factory's `deploy` in mainnet transaction
`0x747e0e02b7590eed32cface28e83260884e0b80675f5ae223c6888053aa68528` (block 21,688,329, index
175), which the factory runs with `CREATE2` (Plans `evidence/blanc-uniswap-line-v1/w1b/`,
`manager-creation.md`; byte copy `scripts/uniswap-exec/manager-creation.hex`). It is the lifter's
code literal (`Blanc.Lift.UniswapV4.PoolManagerCreation.code`), so that the certificate checks
the very bytes the lemma is about. It splits as

* the constructor, bytes `[0, 185)`;
* the runtime it copies out, bytes `[185, 24194)`, 24,009 bytes, with the immutable window
  `[13606, 13638)` (of the runtime) zero: the constructor writes the manager's own address there;
* one argument word, bytes `[24194, 24226)`: the owner `0x1a9c8182c09f50c8318d769245bea52c32be35bc`.

The guards below fix the bytes: length, SHA-256 (`4fcf1f16…`, the hash of the hex file's bytes),
Keccak-256 (`0x94d11429…`, the init-code hash the factory compares the input with), the zero
window, the owner word, and that the returned window (the copied runtime with the address written
into its window) is the deployed runtime `managerCode` byte for byte. The last is also proved
(`CreationCodeEq.lean`, `managerCode_eq_returned`).
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- The PoolManager's creation code (24,226 bytes). -/
def managerCreation : ByteArray := Blanc.Lift.UniswapV4.PoolManagerCreation.code

/-- The constructor's length: the runtime starts here (the constructor's `CODECOPY` offset
`0xb9`). -/
def ctorLength : Nat := 185

/-- The runtime's length (the constructor's `CODECOPY` and `RETURN` size `0x5dc9`). -/
def runtimeLength : Nat := 24009

/-- The immutable's offset in the runtime (the constructor's `MSTORE` at `0xc0 + 0x3526`). -/
def immutableOffset : Nat := 13606

/-- The runtime as embedded in the creation code (immutable window zero). -/
def embeddedRuntime : Bytes := (managerCreation.data.toList.drop ctorLength).take runtimeLength

/-- The bytes the constructor returns: the embedded runtime with the manager's address, as a
word, written into the immutable window. -/
def returnedRuntime : Bytes :=
  embeddedRuntime.take immutableOffset ++ addrWord manager ++ embeddedRuntime.drop (immutableOffset + 32)

/-- The owner the constructor's argument names. -/
def mainnetOwner : Address := 0x1a9c8182c09f50c8318d769245bea52c32be35bc

#guard managerCreation.size = 24226
#guard Bytes.sha256 managerCreation.toList =
  0x4fcf1f1654a0dc6102d126117540c3b79871ad641956927c9ef4c4fd205e4606
#guard Bytes.keccak managerCreation.toList =
  0x94d114296a5af85c1fd2dc039cdaa32f1ed4b0fe0868f02d888bfc91feb645d9
#guard Bytes.sha256 (managerCreation.toList.take ctorLength) =
  0x8e98e25ede65640b60a1825eafb4a575d0e95f9e40a125affd8cabfadaf5d9a0
#guard Bytes.sha256 embeddedRuntime =
  0xfe1b801727ebdb37d0a555a407ff8052bb217c56526f58d8eb56d2a445fa783b
#guard (embeddedRuntime.drop immutableOffset).take 32 = List.replicate 32 0
#guard managerCreation.toList.drop (ctorLength + runtimeLength) = addrWord mainnetOwner
#guard returnedRuntime = managerCode.toList

end Blanc.V4
