import Blanc.Nitro.Check.Parse
import Blanc.Nitro.Osp.Terms

/-!
# The initial machine from two arbitrary commitments

The ABI of `getStartMachineHash` accepts two words. Neither has to come with an opening.
`startMachineHash_of_start` connects this formula to the independently defined initial machine
whenever the two words are the commitments of a global state and a list of modules.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain

/-- The complete ABI call with the two supplied words. -/
def startInput (state root : Hash32) : Bytes :=
  callData "getStartMachineHash(bytes32,bytes32)" (state.toBytes ++ root.toBytes)

/-- The initial stacks, PC zero and no recovery PC, with the two roots left as parameters. -/
def startMachineHash (state root : Hash32) : Bytes :=
  let hashes := threadsHash (valuesHash [.i32 0, .i32 0, .refNull]) [] ++
    valuesHash [] ++ threadsHash (stackHash "Stack frame stack:" []) []
  let rest := word state ++ number 12 (ProgramCounter.number ⟨0, 0, 0⟩) ++ absentHash ++ word root
  (Commitment.keccak ("Machine running:" ++ hashes ++ rest)).bytes

/-- A full opening supplies exactly the two ABI words. -/
theorem startInput_of_start (setting : Setting) (state : GlobalState) :
    startInput (Bytes.toU256 state.commitment.bytes)
      (Bytes.toU256 (modulesRoot setting.program).bytes) = getStartMachineHashInput setting state := by
  rw [startInput, getStartMachineHashInput,
    toBytes_toU256 (Check.length_modulesRoot _),
    toBytes_toU256 (show state.commitment.bytes.length = 32 from Commitment.length_keccak _)]

/-- At these roots the result is the hash of the WAVM start state. -/
theorem startMachineHash_of_start (setting : Setting) (state : GlobalState) :
    startMachineHash (Bytes.toU256 state.commitment.bytes)
      (Bytes.toU256 (modulesRoot setting.program).bytes) = (setting.start state).hash := by
  simp only [startMachineHash, Machine.hash, Setting.start, Machine.commitment, Running.stackHashes,
    Running.rest, recoveryWord, Thread.valuesHash, Thread.framesHash, List.map_nil, word,
    Commitment.bytes_keccak, Commitment.bytes_append, Commitment.bytes_raw,
    toBytes_toU256 (Check.length_modulesRoot _),
    toBytes_toU256 (show state.commitment.bytes.length = 32 from Commitment.length_keccak _)]

end Blanc.Nitro
