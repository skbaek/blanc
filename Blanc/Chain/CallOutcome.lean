import Blanc.Chain.History
import Blanc.Chain.HistoryFrames
import Blanc.Chain.Slots

/-!
# A call, its result and what is done in it

Contract-neutral words for a theorem about one call: what the call returns and with how much gas,
everything that is done in it, and how the input of a function is encoded.
-/

namespace Blanc.Chain

open Jaune Blanc.Chain.CallView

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
A call with this result succeeded, returned `output`, and used no more than `limit` of the gas that
its message gave it.
-/
def ReturnsWithin (limit : Nat) (message : Message) (result : Except Fault Frame.Result)
    (output : Bytes) : Prop :=
  -- The gas that is left, and what else such a call leaves behind.
  ∃ gasLeft meter world substate trail,
    result = .ok (.success output gasLeft meter world substate trail) ∧
      message.gas ≤ gasLeft + limit

/--
Everything that is done in a call, also in the calls that it makes, whether or not they succeed:
the instructions and the calls, in order.
-/
noncomputable def activity (call : Frame) : List Item :=
  match enter call with
  -- No code runs.
  | .done _ => []
  -- All that is tried from the start of the callee's code on.
  | .run start => everywhere (tried (Frame.Run.canonical start))

/--
The bytes that a `KECCAK256` instruction is about to hash.
-/
def hashInput? : Item → Option Bytes
  | .step before =>
    match before.getOp, before.state.machine.stack with
    -- They are in memory. The two top words of the stack say where they start and how many there
    -- are.
    | some (.next (.plain .keccak256)), start :: size :: _ =>
      some (before.state.machine.memory.data.sliceD start.toNat size.toNat 0)
    -- It is another instruction.
    | _, _ => none
  | .call .. => none

/--
Whether an item is a call to the account at `callee` that has this input and succeeds.
-/
def Accepts (callee : Address) (input : Bytes) : Item → Prop
  | .step _ => False
  | .call made _ _ =>
    made.message.codeAddress = some callee ∧ made.message.context.calldata = input ∧
      succeeded made.result

/--
The code of an account.
-/
def codeAt (world : World) (account : Address) : ByteArray := (world.state.get account).code

/--
An ordinary call, without value, that runs the code of the account that it goes to.
-/
structure IsPlain (call : Frame) : Prop where
  /-- It is a call, and not the creation of a contract. -/
  kind : call.message.kind = .call
  /-- The code is that of the account whose storage it uses. -/
  target : call.message.codeAddress = some call.message.context.recipient
  /-- The account is not a precompile. A call to one never runs the code of the account. -/
  ordinary : ¬ call.message.context.block.rules.isPrecompile call.message.context.recipient
  /-- This is the code that runs. -/
  code : call.message.context.code =
    codeAt call.checkpoint.world call.message.context.recipient
  /-- It sends no value. -/
  value : call.message.context.value = 0

/--
The input of a call to a function with this signature: its selector and the encoded arguments.
-/
def callData (signature : String) (arguments : Bytes) : Bytes :=
  -- The selector is the first 4 of the 32 bytes of the hash of the signature.
  (Bytes.keccak (asciiBytes signature)).toBytes.take 4 ++ arguments

/--
A string of bytes in an ABI encoding: its length, and the bytes, with zeros up to a whole number of
words.
-/
def abiBytes (content : Bytes) : Bytes :=
  wordOf content.length ++ content ++ List.replicate ((32 - content.length % 32) % 32) 0

end Blanc.Chain
