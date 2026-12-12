import Blanc.Lift.StorePrefix
import Blanc.Lift.WordBits
import Jaune.WordFacts

/-! # The Solidity 0.6 calldata string assignment

The tree shape follows the calldata arm of the former ReachSolcStringStore.
The current prefix walk distinguishes the header, newly copied words and
the interval cleared on the basis of the actual old header. -/

namespace Blanc.Lift.SolcStringStore

open Jaune Blanc.Chain

structure Tags where
  long : UInt8 × UInt8
  exit : UInt8 × UInt8
  back : UInt8 × UInt8
  ret : UInt8 × UInt8
  clr : UInt8 × UInt8
  clrBack : UInt8 × UInt8
  kExit : Nat
  kLoop : Nat
  kClr : Nat
  kClrLoop : Nat

def tag (t : UInt8 × UInt8) : NextOp := .push [t.1, t.2] (by simp only [List.length_cons, List.length_nil]; decide)
def byte (b : UInt8) : NextOp := .push [b] (by simp only [List.length_cons, List.length_nil]; decide)

variable (t : Tags)

def finish : SFunc := .dest (.next (.plain .pop) (.next (.plain (.swap 0)) .ret))

def clearBody : SFunc :=
  .next (byte 0) (.next (.plain (.dup 1)) (.next (.plain .sstore) (.next (byte 1)
    (.next (.plain .add) (.next (tag t.clrBack) (.jump t.kClrLoop))))))

def clearHead : SFunc :=
  .dest (.next (.plain (.dup 0)) (.next (.plain (.dup 2)) (.next (.plain .gt)
    (.next (.plain .iszero) (.next (tag t.ret) (.branch (clearBody t) finish))))))

def exitTree : SFunc :=
  .dest (.next (.plain .pop) (.next (tag t.ret) (.next (.plain (.swap 2))
    (.next (.plain (.swap 1)) (.next (.plain .pop) (.next (tag t.clr)
    (.callNext t.kClr finish)))))))

def copyBody : SFunc :=
  .next (.plain (.dup 2)) (.next (.plain .calldataload) (.next (.plain (.dup 2))
    (.next (.plain .sstore) (.next (.plain (.swap 1)) (.next (byte 32) (.next (.plain .add)
    (.next (.plain (.swap 1)) (.next (.plain (.swap 0)) (.next (byte 1) (.next (.plain .add)
    (.next (.plain (.swap 0)) (.next (tag t.back) (.jump t.kLoop)))))))))))))

def copyHead : SFunc :=
  .dest (.next (.plain (.dup 2)) (.next (.plain (.dup 1)) (.next (.plain .gt)
    (.next (.plain .iszero) (.next (tag t.exit) (.branchTo (copyBody t) t.kExit))))))

def shortArm : SFunc :=
  .next (.plain (.dup 2)) (.next (.plain (.dup 0)) (.next (.plain .add)
    (.next (.push (List.replicate 31 0xff ++ [0]) (by decide))
    (.next (.plain (.dup 2)) (.next (.plain .calldataload) (.next (.plain .and)
    (.next (.plain .or) (.next (.plain (.dup 5)) (.next (.plain .sstore)
    (.next (tag t.exit) (.jump t.kExit)))))))))))

def longArm : SFunc :=
  .dest (.next (.plain (.dup 2)) (.next (.plain (.dup 0)) (.next (.plain .add)
    (.next (byte 1) (.next (.plain .add) (.next (.plain (.dup 5)) (.next (.plain .sstore)
    (.next (.plain (.dup 2)) (.next (.plain .iszero) (.next (tag t.exit)
    (.branchTo (.next (.plain (.swap 1)) (.next (.plain (.dup 2)) (.next (.plain .add)
      (copyHead t)))) t.kExit)))))))))))

def helper : SFunc :=
  .dest (.next (.plain (.dup 2)) (.next (.plain (.dup 0)) (.next (.plain .sload)
    (.next (byte 1) (.next (.plain (.dup 1)) (.next (byte 1) (.next (.plain .and)
    (.next (.plain .iszero) (.next (.push [1, 0] (by decide)) (.next (.plain .mul)
    (.next (.plain .sub) (.next (.plain .and) (.next (byte 2) (.next (.plain (.swap 0))
    (.next (.plain .div) (.next (.plain (.swap 0)) (.next (byte 0) (.next (.plain .mstore)
    (.next (byte 32) (.next (byte 0) (.next (.plain .keccak256) (.next (.plain (.swap 0))
    (.next (byte 31) (.next (.plain .add) (.next (byte 32) (.next (.plain (.swap 0))
    (.next (.plain .div) (.next (.plain (.dup 1)) (.next (.plain .add) (.next (.plain (.swap 2))
    (.next (.plain (.dup 2)) (.next (byte 31) (.next (.plain .lt) (.next (tag t.long)
    (.branch (shortArm t) (longArm t))))))))))))))))))))))))))))))))))))

structure Entries (c : Cert) : Prop where
  exit : c.prog[t.kExit]? = some (exitTree t)
  loop : c.prog[t.kLoop]? = some (copyHead t)
  clr : c.prog[t.kClr]? = some (.dest (clearHead t))
  clrLoop : c.prog[t.kClrLoop]? = some (clearHead t)

/-- Number of words to the old endpoint. For a nonempty short string
the compiler can clear the first word at the hash as well. -/
def oldCount (old : U256) : U256 :=
  (31 + U256.and (256 * (U256.and 1 old).eqCheck 0 - 1) old / 2) / 32

def shortValue (data len : U256) : U256 :=
  U256.or (U256.and data (Nat.toU256 (2 ^ 256 - 256))) (len + len)

/-- A store during assignment. Clearing and copying keep separate bounds. -/
inductive Write (slot old len : U256) (x : Frame.Run.Node) : Prop where
  | short (small : len.toNat < 32) (key : SStoreKey x = slot)
      (data : U256) (value : SStoreVal x = shortValue data len)
  | long (large : 32 ≤ len.toNat) (key : SStoreKey x = slot)
      (value : SStoreVal x = 1 + (len + len))
  | copy (large : 32 ≤ len.toNat) (i : Nat) (bound : i < (len.toNat + 31) / 32)
      (key : (SStoreKey x).toNat = slot.toBytes.keccak.toNat + i)
  | clear (i : Nat) (bound : i < (oldCount old).toNat)
      (key : (SStoreKey x).toNat = slot.toBytes.keccak.toNat + i)
      (zero : SStoreVal x = 0)

end Blanc.Lift.SolcStringStore
