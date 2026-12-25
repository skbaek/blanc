import Blanc.Nitro.Osp.Bridge
import Blanc.Nitro.Osp.Reduction
import Blanc.Nitro.Wavm.ValidExample

/-!
# Concrete calls of the two verifiers

The headlines `proveOneStep_complete` and `proveOneStep_sound` have premises about a call, a world,
a machine and hashes. This file has a world, a call of each verifier and three steps, one for each
branch of `Machine.next`. `Blanc.Nitro.Osp.ExampleHolds` proves that the premises hold of them.

`CompletePremises` and `SoundPremises` repeat the premises word for word. The theorems
`CompletePremises.enough` and `SoundPremises.enough` make sure that none is left out: they get from
them to the conclusions of the headlines, with `complete_of_checked` and `sound_of_checked`, which
have the same premises as the headlines but no gap in their proofs.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/-! ## The premises -/

/--
All premises of `proveOneStep_complete`, in its words and in its order.
-/
structure CompletePremises (verifier : Verifier) (call : Jaune.Frame) (setting : Setting)
    (bridge : Address) (step : Nat) (machine : Machine) (supply : Supply) (after : Machine)
    (blobProof : Bytes) : Prop where
  /-- The verifier is asked to take this step, with the proof bytes of an honest party. -/
  asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine
    (machine.witness step supply blobProof).bytes)
  /-- The rule gives this next machine. -/
  rule : machine.next setting step supply = some after
  /-- The machine is within the limits. -/
  sizes : machine.WellFormed ∧ machine.IndicesFit
  /-- What the step reads can be proved. -/
  readable :
    BridgeAnswers verifier setting bridge supply call ∧
      machine.PreimageIsProvable step supply blobProof
  /-- Keccak-256 has no collision among the strings that are hashed for the two commitments. -/
  noCollision : NoKeccakCollision (machine.commitment.hashed ++ after.commitment.hashed)
  /-- The call has the resources for the step. -/
  resources :
    (verifier.stepGas (machine.witness step supply blobProof).bytes.length ≤ call.message.gas ∧
        call.message.gas < 2 ^ 64) ∧
      verifier.stepDepth ≤ call.message.context.depthLeft

/--
The premises of `proveOneStep_sound`, in its words and in its order, but for the last two:

* `cryptographyHolds` speaks of every string that is hashed while the verifier runs, and of what the
  precompiles accept then.
* `returned` says what the verifier returned.

Both are about what the program did in the call. They follow for such a call once it is proved what
the programs do.
-/
structure SoundPremises (verifier : Verifier) (call : Jaune.Frame) (setting : Setting)
    (bridge : Address) (step : Nat) (machine : Machine) (supply : Supply) (proof : Bytes) :
    Prop where
  /-- The verifier is asked to take this step. -/
  asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine proof)
  /-- With this supply the rule gives a next machine. -/
  defined : (machine.next setting step supply).isSome
  /-- The modules of the machine are within the limits of WebAssembly. -/
  wellFormed : machine.WellFormed
  /-- The Bridge tells the truth. -/
  bridgeIsTruthful : BridgeIsTruthful verifier setting bridge call

section Enough

variable {verifier : Verifier} {call : Jaune.Frame} {setting : Setting} {bridge : Address}
  {step : Nat} {machine after : Machine} {supply : Supply} {blobProof proof output : Bytes}

/--
No premise of `proveOneStep_complete` is missing: its conclusion follows from these, once the
program and the model are proved right.
-/
theorem CompletePremises.enough
    (premises : CompletePremises verifier call setting bridge step machine supply after blobProof)
    (program : verifier.ReturnsChecked) (model : Check.IsComplete) :
    ReturnsWithin (verifier.stepGas (machine.witness step supply blobProof).bytes.length)
      call.message (outcome call) after.hash :=
  complete_of_checked program model premises.asked premises.rule premises.sizes premises.readable
    premises.noCollision premises.resources

/--
No premise of `proveOneStep_sound` is missing but the two that are named.
-/
theorem SoundPremises.enough
    (premises : SoundPremises verifier call setting bridge step machine supply proof)
    (program : verifier.OnlyChecked) (model : Check.IsSound)
    (cryptographyHolds : CryptographyHolds setting machine supply call)
    (returned : replyBytes? (outcome call) = some output) :
    ∃ padding,
      (machine.next setting step (supply.withSenderPadding padding)).map Machine.hash =
        some output :=
  sound_of_checked program model premises.asked premises.defined premises.wellFormed
    premises.bridgeIsTruthful cryptographyHolds returned

end Enough

namespace Example

/-! ## The world -/

/--
The address at which the native verifier is in this world.
-/
def nativeAddress : Address := 0x1000000000000000000000000000000000000001

/--
An account with this code and these words in its storage, and without ether.
-/
def account (code : ByteArray) (words : List (U256 × U256)) : Account where
  nonce := 1
  balance := 0
  storage := .ofList words
  code

/--
The accounts of the world: both verifiers, and the Bridge of Arbitrum One.
-/
def accounts : List (Address × Account) :=
  [ -- The entry, with the addresses of the four provers in its slots 0 to 3.
    (entryAddress, account Lift.NitroOsp.Entry.code
      [(0, 0x35FBC5F03d86E88973B06Fb9C5a913D54AbdF731),
        (1, 0xe0ba77e0E24de5369e3B268Ea79fDe716e2EC48b),
        (2, 0xaB9596a0aaF28bc798c453434EC2DC0F8F0bF921),
        (3, 0xa07cD154340CC74EcF156FFB9fb378Ee29Ca71Cf)]),
    -- The provers.
    (0x35FBC5F03d86E88973B06Fb9C5a913D54AbdF731, account Lift.NitroOsp.Prover0.code []),
    (0xe0ba77e0E24de5369e3B268Ea79fDe716e2EC48b, account Lift.NitroOsp.Memory.code []),
    (0xaB9596a0aaF28bc798c453434EC2DC0F8F0bF921, account Lift.NitroOsp.Math.code []),
    (hostIoAddress, account Lift.NitroOsp.HostIo.code []),
    -- The native verifier.
    (nativeAddress, account NativePilot.Nitro.code []),
    -- The Bridge, with the addresses of its implementation and of its admin. It has no message yet.
    (Bridge.address, account Lift.NitroOsp.Bridge.Proxy.code
      [(Lift.NitroOsp.Bridge.implementationSlot, Bridge.implementationAddress.toU256),
        (Lift.NitroOsp.Bridge.adminSlot, 0x554723262467F125Ac9e1cDFa9Ce15cc53822dbD)]),
    -- The implementation of the Bridge.
    (Bridge.implementationAddress, account Lift.NitroOsp.Bridge.Impl.code []) ]

/--
The world in which the calls are made. It has no other account.
-/
def world : World where
  state := Std.TreeMap.ofList accounts compare
  transientStorage := .empty

/-! ## The calls -/

/--
The address of a verifier in this world.
-/
def recipient : Verifier → Address
  | .deployed => entryAddress
  | .native => nativeAddress

/--
A call to a verifier with this input, from an account without code, as a transaction makes it.
-/
def message (verifier : Verifier) (input : Bytes) : Message where
  context :=
    { caller := 0x2000000000000000000000000000000000000002
      recipient := recipient verifier
      value := 0
      calldata := input
      code := codeAt world (recipient verifier)
      depthLeft := 1024
      isStatic := false
      tx := { origin := 0x2000000000000000000000000000000000000002, gasPrice := 1,
              blobVersionedHashes := [], originalState := world.state }
      -- A block of the fork Osaka, which both verifiers cover.
      block := { (default : BlockContext) with fork := .osaka, chainId := 1 } }
  kind := .call
  codeAddress := some (recipient verifier)
  target := some (recipient verifier)
  gas := 10000000
  stateGasGrant := 0
  transfersValue := true
  disablePrecompiles := false

/--
The same call, on the world above.
-/
def call (verifier : Verifier) (input : Bytes) : Jaune.Frame where
  message := message verifier input
  checkpoint := (message verifier input).initialCheckpoint world .emptyWithCapacity
    .emptyWithCapacity .emptyWithCapacity .emptyWithCapacity

/-! ## The steps -/

/--
A program of one module without memory. Its one function pushes a number, takes it off again and
ends the program. The program is small, since the kernel works out every hash in its commitment.
-/
def program : List Module :=
  [{ globals := []
     memory := ⟨[], 0⟩
     tables := []
     functions := [[.init_frame [], .i32_const 3, .drop, .halt_and_set_finished]]
     extraHash := 0
     internalsOffset := 0 }]

/--
The program is valid, as those that Nitro makes are. The list has the types that each instruction
finds.
-/
theorem program_valid : Certificate.Valid
    { internals := []
      modules :=
        [{ globals := []
           functions := [⟨⟨[], []⟩, 0, [none, ValidExample.finds [] (some []),
             ValidExample.finds [.i32] (some []), ValidExample.finds [] (some [])]⟩]
           internalsOffset := 0
           internalCount := 0 }] } program := by decide

/--
What the dispute is about: this program, with one batch that may be read. The accumulators are those
of the Bridge in this world.
-/
def setting : Setting where
  program := program
  maxInboxMessagesRead := 1
  accumulator := bridgeAccumulator world Bridge.address
  blob := fun _ => []

/--
A global state in which no batch has been used up.
-/
def globalState : GlobalState := ⟨1, 2, 0, 0⟩

/--
A machine that has stopped, since its program came to its end.
-/
def stopped : Machine := .finished globalState

/--
The machine that starts the program. Its next instruction enters the first function, which has no
local variables.
-/
def started : Machine := setting.start globalState

/--
The machine after this instruction: the three values are gone from the stack, and there is a frame.
-/
def entered : Machine :=
  .running
    { globalState
      modules := program
      pc := ⟨0, 0, 1⟩
      internalStack := []
      main := ⟨[], [⟨.refNull, [], 0, 0⟩]⟩
      cothreads := []
      recovery := none }

/--
The machine after the same instruction at the last step of a dispute, where every program fails.
-/
def failed : Machine := .errored globalState

/--
The call of an honest party that proves a step which needs nothing from outside.
-/
def honestCall (verifier : Verifier) (step : Nat) (machine : Machine) : Jaune.Frame :=
  call verifier (proveOneStepInput setting Bridge.address step machine
    (machine.witness step .nothing []).bytes)

/-! ## The verifiers and the Bridge are in place -/

/-- An account of the list is found at its address. -/
theorem get_world {address : Address} {found : Account} (mem : (address, found) ∈ accounts) :
    world.state.get address = found :=
  Std.TreeMap.getD_ofList_of_mem (compare_eq_iff_eq.mpr rfl)
    (List.pairwise_map.mp
      (by decide +kernel : (accounts.map Prod.fst).Pairwise fun a b => ¬ compare a b = .eq)) mem

/-- There is no code at any other address. -/
theorem codeAt_other {address : Address} (other : address ∉ accounts.map Prod.fst) :
    codeAt world address = .empty := by
  have none : world.state.get address = .nil :=
    Std.TreeMap.getD_ofList_of_contains_eq_false (cmp := compare) (by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      exact other)
  unfold codeAt
  rw [none]
  rfl

/-- The code of an account of the list. -/
theorem codeAt_world {address : Address} {code : ByteArray} {words : List (U256 × U256)}
    (mem : (address, account code words) ∈ accounts) : codeAt world address = code :=
  congrArg Account.code (get_world mem)

theorem entryInPlace : ∀ verifier : Verifier, verifier.EntryInPlace (recipient verifier) world
  | .deployed => ⟨rfl, codeAt_world (.head _)⟩
  | .native => codeAt_world (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

theorem proversInPlace : ∀ verifier : Verifier, verifier.ProversInPlace world
  | .native => trivial
  | .deployed => by
    have slots : ∀ slot, sload entryAddress world slot =
        ((account Lift.NitroOsp.Entry.code _).storage.get slot.toU256).toNat := fun slot =>
      congrArg (fun found : Account => (found.storage.get slot.toU256).toNat)
        (get_world (.head _))
    intro slot prover listed
    rw [slots]
    match slot, listed with
    | 0, rfl => exact ⟨codeAt_world (.tail _ (.head _)), by decide +kernel⟩
    | 1, rfl => exact ⟨codeAt_world (.tail _ (.tail _ (.head _))), by decide +kernel⟩
    | 2, rfl => exact ⟨codeAt_world (.tail _ (.tail _ (.tail _ (.head _)))), by decide +kernel⟩
    | 3, rfl =>
      exact ⟨codeAt_world (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide +kernel⟩

/--
Each verifier is asked for a step by a call with any input.
-/
theorem asked (verifier : Verifier) (input : Bytes) :
    verifier.AskedForStep (call verifier input) input where
  fork := by
    change Fork.osaka ∈ verifier.forks
    cases verifier <;> decide
  plain :=
    { kind := rfl
      target := rfl
      ordinary := by
        change ¬ (Fork.ruleSet .osaka).isPrecompile (recipient verifier)
        cases verifier <;> decide +kernel
      code := rfl
      value := rfl }
  entry := entryInPlace verifier
  input := rfl
  provers := proversInPlace verifier
  precompiles := by
    intro address listed
    have other : address ∉ accounts.map Prod.fst := by
      revert address
      cases verifier <;> decide +kernel
    change ¬ isValidDelegation (codeAt world address)
    rw [codeAt_other other]
    decide

/--
The Bridge of Arbitrum One is in place.
-/
theorem bridgeInPlace : Bridge.InPlace world := by
  have proxy := get_world (address := Bridge.address)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  exact
    { proxy := congrArg Account.code proxy
      implementation := (congrArg (fun found : Account => (found.storage.get
        Lift.NitroOsp.Bridge.implementationSlot).toAddress) proxy).trans (by decide +kernel)
      code := codeAt_world
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) }

/--
The admin of the Bridge's proxy, as on Ethereum.
-/
theorem bridgeAdmin : Lift.NitroOsp.Bridge.admin world Bridge.address =
    0x554723262467F125Ac9e1cDFa9Ce15cc53822dbD :=
  (congrArg (fun found : Account => (found.storage.get
    Lift.NitroOsp.Bridge.adminSlot).toAddress) (get_world (address := Bridge.address)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))).trans
    (by decide +kernel)

end Example

end Blanc.Nitro
