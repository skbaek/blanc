import Blanc.Chain.HistoryFrames
import Blanc.Chain.Slots

/-!
# A call, its result and what is done in it

The words in which the headlines about the one-step verifiers speak of the Ethereum side. Nothing
here is about Nitro.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/--
How a call ends, when it is carried out from its start.
-/
def outcome (call : Frame) : Except Fault Frame.Result :=
  match enter call with
  -- The call ends at once, as a call to a precompile does.
  | .done result => result
  -- The code of the callee runs, and the call is then settled.
  | .run start => Frame.run start >>= settle call

/--
A call succeeds and returns `output`, with at least `left` gas unused.
-/
def Returns (call : Frame) (output : Bytes) (left : Nat := 0) : Prop :=
  -- What else a call that succeeds leaves behind.
  ∃ gasLeft meter world substate trail,
    outcome call = .ok (.success output gasLeft meter world substate trail) ∧ left ≤ gasLeft

/--
Everything that is done in a call, also in the calls that it makes, whether or not they succeed:
the instructions and the calls, in order.
-/
noncomputable def activity (call : Frame) : List Item :=
  match enter call with
  -- No code runs.
  | .done _ => []
  | .run start => everywhere (tried (Frame.Run.canonical start))

/--
The bytes that a `KECCAK256` instruction is about to hash.
-/
def hashInput? : Item → Option Bytes
  | .step before =>
    match before.getOp, before.state.machine.stack with
    -- They are in memory. The two top words of the stack say where they start and how many they are.
    | some (.next (.plain .keccak256)), start :: size :: _ =>
      some (before.state.machine.memory.data.sliceD start.toNat size.toNat 0)
    -- It is another instruction.
    | _, _ => none
  | .call .. => none

/--
The input of a call to the account at `callee` that succeeds.
-/
def acceptedInput? (callee : Address) : Item → Option Bytes
  | .step _ => none
  | .call made _ _ =>
    if made.message.codeAddress = some callee ∧ succeeded made.result then
      some made.message.context.calldata
    else none

/--
The code of an account.
-/
def codeAt (world : World) (account : Address) : ByteArray := (world.state.get account).code

/--
An ordinary call without value asks the account at `callee` the question `input`.
-/
structure Asks (call : Frame) (callee : Address) (input : Bytes) : Prop where
  /-- It is a call, and not the creation of a contract. -/
  kind : call.message.kind = .call
  /-- It goes to this account, and runs as this account. -/
  callee : call.message.codeAddress = some callee ∧ call.message.context.recipient = callee
  /-- It runs the code of this account. -/
  code : call.message.context.code = codeAt call.checkpoint.world callee
  /-- It sends no value. -/
  value : call.message.context.value = 0
  /-- Its input. -/
  input : call.message.context.calldata = input

/--
The input of a call to a function with this signature: its selector and the encoded arguments.
-/
def callData (signature : String) (arguments : Bytes) : Bytes :=
  -- The selector is the first 4 of the 32 bytes of the hash of the signature.
  (Bytes.keccak (asciiBytes signature)).toBytes.take 4 ++ arguments

/--
A number as one word of an ABI encoding.
-/
def abiWord (value : Nat) : Bytes := value.toU256.toBytes

/--
A string of bytes in an ABI encoding: its length, and the bytes, with zeros up to a whole number of
words.
-/
def abiBytes (content : Bytes) : Bytes :=
  abiWord content.length ++ content ++ List.replicate ((32 - content.length % 32) % 32) 0

end Blanc.Nitro
