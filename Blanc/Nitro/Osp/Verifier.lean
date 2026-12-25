import Blanc.Nitro.Osp.Call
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
The deployed contracts with their code: the entry, and the four provers in the order of the
entry's storage.
-/
def deployedContracts : List (Address × ByteArray) :=
  [ -- OneStepProofEntry.
    (0x4397fE1E959Ba81B9D5f1A9679Ddd891955A42d6, Lift.NitroOsp.Entry.code),
    -- OneStepProver0.
    (0x35FBC5F03d86E88973B06Fb9C5a913D54AbdF731, Lift.NitroOsp.Prover0.code),
    -- OneStepProverMemory.
    (0xe0ba77e0E24de5369e3B268Ea79fDe716e2EC48b, Lift.NitroOsp.Memory.code),
    -- OneStepProverMath.
    (0xaB9596a0aaF28bc798c453434EC2DC0F8F0bF921, Lift.NitroOsp.Math.code),
    -- OneStepProverHostIo.
    (0xa07cD154340CC74EcF156FFB9fb378Ee29Ca71Cf, Lift.NitroOsp.HostIo.code) ]

/--
The forks of Ethereum that the theorems cover.
-/
def Verifier.forks : Verifier → List Fork
  -- All from the deployment in December 2024 on. Amsterdam is not covered.
  | .deployed => [.cancun, .prague, .osaka, .bpo1, .bpo2]
  -- The native program uses the instruction `CLZ`, which Osaka added.
  | .native => [.osaka, .bpo1, .bpo2]

/--
The contracts of the verifier are in place, with its entry at `address`.
-/
def Verifier.InPlace (address : Address) (world : World) : Verifier → Prop
  | .deployed =>
    -- The address is that of the entry.
    deployedContracts.head?.map Prod.fst = some address ∧
    -- Each contract has its code.
    (∀ contract ∈ deployedContracts, codeAt world contract.1 = contract.2) ∧
    -- The entry has the addresses of the provers in its storage slots 0 to 3.
    ∀ slot < 4, some (sload address world slot) = deployedContracts[slot + 1]?.map (·.1.toNat)
  -- The native verifier may be anywhere.
  | .native => codeAt world address = NativePilot.Nitro.code

/--
The accounts of the precompiles that the verifiers call: SHA-256, modular exponentiation and the
evaluation of a blob at a point.
-/
def precompiles : List Address := [0x02, 0x05, 0x0A]

/--
The verifier is asked with this input.
-/
structure Verifier.Asked (verifier : Verifier) (call : Jaune.Frame) (input : Bytes) : Prop where
  /-- On a fork that is covered. -/
  fork : call.message.context.block.fork ∈ verifier.forks
  /-- By an ordinary call. -/
  plain : IsPlain call
  /-- Its contracts are in place. -/
  inPlace : verifier.InPlace call.message.context.recipient call.checkpoint.world
  /-- The accounts of the precompiles have no code, so nothing diverts a call to them. -/
  precompiles : ∀ account ∈ precompiles, codeAt call.checkpoint.world account = .empty
  /-- With this input. -/
  input : call.message.context.calldata = input

end Blanc.Nitro
