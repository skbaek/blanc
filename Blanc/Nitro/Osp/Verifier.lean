import Blanc.Chain.CallOutcome
import Blanc.Nitro.Wavm.WellFormed
import Blanc.Nitro.Wavm.Witness
import Blanc.Lift.NitroOsp.Entry.Cert
import Blanc.Lift.NitroOsp.Prover0.Cert
import Blanc.Lift.NitroOsp.Memory.Cert
import Blanc.Lift.NitroOsp.Math.Cert
import Blanc.Lift.NitroOsp.HostIo.Cert
import Blanc.NativePilot.Nitro.Code

/-!
# The two one-step verifiers and the questions that they answer
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/--
The two programs that the headlines are about.
-/
inductive Verifier where
  /-- The five contracts that Arbitrum One uses on Ethereum. -/
  | deployed
  /-- The single contract written in Blanc, with 6,215 bytes of code. It is not deployed. -/
  | native

/--
The address of `OneStepProofEntry`, the one of the five contracts that is called.
-/
def entryAddress : Address := 0x4397fE1E959Ba81B9D5f1A9679Ddd891955A42d6

/--
The address of `OneStepProverHostIo`, the one of the five contracts that reads messages.
-/
def hostIoAddress : Address := 0xa07cD154340CC74EcF156FFB9fb378Ee29Ca71Cf

/--
The other four contracts with their code, in the order in which the entry's storage has their
addresses.
-/
def provers : List (Address × ByteArray) :=
  [ -- OneStepProver0.
    (0x35FBC5F03d86E88973B06Fb9C5a913D54AbdF731, Lift.NitroOsp.Prover0.code),
    -- OneStepProverMemory.
    (0xe0ba77e0E24de5369e3B268Ea79fDe716e2EC48b, Lift.NitroOsp.Memory.code),
    -- OneStepProverMath.
    (0xaB9596a0aaF28bc798c453434EC2DC0F8F0bF921, Lift.NitroOsp.Math.code),
    -- OneStepProverHostIo.
    (hostIoAddress, Lift.NitroOsp.HostIo.code) ]

/--
The contract of a verifier that asks the Bridge about messages, if the one at `entry` is called.
-/
def Verifier.asker (entry : Address) : Verifier → Address
  | .deployed => hostIoAddress
  -- The native verifier is a single contract.
  | .native => entry

/--
The forks of Ethereum that the theorems cover.
-/
def Verifier.forks : Verifier → List Fork
  -- All from the deployment in December 2024 on. Amsterdam is not covered.
  | .deployed => [.cancun, .prague, .osaka, .bpo1, .bpo2]
  -- The native program uses the instruction `CLZ`, which Osaka added.
  | .native => [.osaka, .bpo1, .bpo2]

/--
The contract of the verifier that is called is in place at `address`.
-/
def Verifier.EntryInPlace (address : Address) (world : World) : Verifier → Prop
  -- The deployed one has one address.
  | .deployed => address = entryAddress ∧ codeAt world address = Lift.NitroOsp.Entry.code
  -- The native one may be anywhere.
  | .native => codeAt world address = NativePilot.Nitro.code

/--
The other contracts of the verifier are in place, if it has any.
-/
def Verifier.ProversInPlace (world : World) : Verifier → Prop
  | .deployed =>
    -- The place of a prover in the list is the number of a storage slot of the entry.
    ∀ slot, ∀ prover, provers[slot]? = some prover →
      -- The prover has its code, and the slot has its address.
      codeAt world prover.1 = prover.2 ∧ sload entryAddress world slot = prover.1.toNat
  -- The native verifier is a single contract.
  | .native => True

/--
A call to this account does not run the code of another account that it names (EIP-7702).
-/
def DoesNotDelegate (world : World) (account : Address) : Prop :=
  ¬ isValidDelegation (codeAt world account)

/--
The precompiles that a verifier can call while checking a step.
-/
def Verifier.precompiles : Verifier → List Address
  -- The deployed verifier uses SHA-256, modular exponentiation and point evaluation.
  | .deployed => [0x02, 0x05, 0x0A]
  -- The native verifier computes the power itself.
  | .native => [0x02, 0x0A]

/--
The number of nested calls needed to reach the Bridge implementation.
-/
def Verifier.stepDepth : Verifier → Nat
  -- The entry calls the host prover, which calls the proxy, which calls the implementation.
  | .deployed => 3
  -- The entry calls the proxy directly.
  | .native => 2

/--
The verifier is called with this input. Whoever sends the call chooses the input and that no value
is sent. The rest is read from the chain.
-/
structure Verifier.Asked (verifier : Verifier) (call : Jaune.Frame) (input : Bytes) : Prop where
  /-- The fork is covered. -/
  fork : call.message.context.block.fork ∈ verifier.forks
  /-- It is an ordinary call. -/
  plain : IsPlain call
  /-- The contract that is called is in place. -/
  entry : verifier.EntryInPlace call.message.context.recipient call.checkpoint.world
  /-- This is the input. -/
  input : call.message.context.calldata = input

/--
The verifier is called with this input and has all that it needs to take a step. This too is read
from the chain at the block of the call. Check the entry slots and the code at each address.
-/
structure Verifier.AskedForStep (verifier : Verifier) (call : Jaune.Frame) (input : Bytes) : Prop
    extends verifier.Asked call input where
  /-- The contracts that the entry calls are in place. -/
  provers : verifier.ProversInPlace call.checkpoint.world
  /-- The precompiles used by this verifier do not redirect its calls under EIP-7702. -/
  precompiles : ∀ account ∈ verifier.precompiles, DoesNotDelegate call.checkpoint.world account

end Blanc.Nitro
