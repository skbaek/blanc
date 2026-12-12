import Jaune.Machine

/-! Shared push instructions in Solidity compiler output. -/

namespace Blanc.Lift.SolcPush

open Jaune

def tag (t : UInt8 × UInt8) : NextOp := .push [t.1, t.2] (by simp only [List.length_cons, List.length_nil]; decide)
def byte (b : UInt8) : NextOp := .push [b] (by simp only [List.length_cons, List.length_nil]; decide)

def addressMask : NextOp := .push (List.replicate 20 0xff) (by decide)

end Blanc.Lift.SolcPush
