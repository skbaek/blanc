import Blanc.Lift.NitroOsp.Entry.Lift
import Blanc.Lift.NitroOsp.HostIo.Lift
import Blanc.Lift.NitroOsp.Math.Lift
import Blanc.Lift.NitroOsp.Memory.Lift
import Blanc.Lift.NitroOsp.Prover0.Lift
import Blanc.Lift.ReadOnlyHistory
import Blanc.Nitro.Osp.Verifier

/-!
# The deployed contracts stay as they are

Internal: `Verifier.Asked` and `Verifier.AskedForStep` read the codes of the five contracts and the
four slots of the entry from the chain. Reading them once, at the end of one block, is enough. None
of the five codes has an instruction that writes a slot, that destroys its account, or that runs
the code of another contract in its own account, and none of them starts as a delegation of
EIP-7702 does.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Lift

/-- The five contracts with their code. -/
def deployedContracts : List (Address × ByteArray) :=
  (entryAddress, Lift.NitroOsp.Entry.code) :: provers

/-- The code that belongs at an address. -/
private def deployedCode (address : Address) : ByteArray :=
  (deployedContracts.lookup address).getD .empty

private theorem lookup_of_mem {address : Address} {code : ByteArray} :
    ∀ {contracts : List (Address × ByteArray)}, (contracts.map Prod.fst).Nodup →
      (address, code) ∈ contracts → (contracts.lookup address).getD .empty = code
  | [], _, mem => nomatch mem
  | (other, _) :: rest, distinct, mem => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with same | mem
    · cases same
      rw [List.lookup_cons_self]
      rfl
    · have ne : (address == other) = false :=
        beq_false_of_ne fun eq => distinct.1 (List.mem_map.mpr ⟨_, mem, eq⟩)
      rw [List.lookup_cons, ne]
      exact lookup_of_mem distinct.2 mem

private theorem deployedCode_eq {address : Address} {code : ByteArray}
    (mem : (address, code) ∈ deployedContracts) : deployedCode address = code :=
  lookup_of_mem (by decide +kernel) mem

/-- A property of the five codes holds of the code at each of the five addresses. -/
private theorem deployedCode_of {holds : ByteArray → Prop}
    (entry : holds Lift.NitroOsp.Entry.code) (prover0 : holds Lift.NitroOsp.Prover0.code)
    (memory : holds Lift.NitroOsp.Memory.code) (math : holds Lift.NitroOsp.Math.code)
    (hostIo : holds Lift.NitroOsp.HostIo.code) :
    ∀ address ∈ deployedContracts.map Prod.fst, holds (deployedCode address) := by
  intro address listed
  obtain ⟨⟨_, code⟩, mem, rfl⟩ := List.mem_map.mp listed
  rw [deployedCode_eq mem]
  clear listed
  simp only [deployedContracts, provers, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at mem
  rcases mem with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption

private theorem memberCodes : MemberCodes (deployedContracts.map Prod.fst) deployedCode where
  size_ne := deployedCode_of (holds := fun code => code.size ≠ 0)
    (by rw [Lift.NitroOsp.Entry.code_size]; decide)
    (by rw [Lift.NitroOsp.Prover0.code_size]; decide)
    (by rw [Lift.NitroOsp.Memory.code_size]; decide) (by rw [Lift.NitroOsp.Math.code_size]; decide)
    (by rw [Lift.NitroOsp.HostIo.code_size]; decide)
  not_designator := deployedCode_of (holds := fun code => ¬ isValidDelegation code)
    Lift.NitroOsp.Entry.not_delegation Lift.NitroOsp.Prover0.not_delegation
    Lift.NitroOsp.Memory.not_delegation Lift.NitroOsp.Math.not_delegation
    Lift.NitroOsp.HostIo.not_delegation

private theorem onlyRead : OnlyRead (deployedContracts.map Prod.fst) deployedCode := by
  rintro F entered - ⟨address, mem, runs⟩
  revert runs
  exact deployedCode_of
    (holds := fun code => F.start.context.code = code →
      SpineAll (fun n => staticReadOp n.start.getOp = true) F)
    (fun runs => Lift.NitroOsp.Entry.spine_staticReadOp runs entered.pc)
    (fun runs => Lift.NitroOsp.Prover0.spine_staticReadOp runs entered.pc)
    (fun runs => Lift.NitroOsp.Memory.spine_staticReadOp runs entered.pc)
    (fun runs => Lift.NitroOsp.Math.spine_staticReadOp runs entered.pc)
    (fun runs => Lift.NitroOsp.HostIo.spine_staticReadOp runs entered.pc) address mem

/-- The five contracts are in place. -/
def DeployedInPlace (world : World) : Prop :=
  Verifier.deployed.EntryInPlace entryAddress world ∧ Verifier.deployed.ProversInPlace world

private theorem inPlace_of_same {before after : World} (inPlace : DeployedInPlace before)
    (same : ∀ address ∈ deployedContracts.map Prod.fst,
      SameAccount address (deployedCode address) before.state after.state) :
    DeployedInPlace after := by
  have code : ∀ {address : Address} {code : ByteArray}, (address, code) ∈ deployedContracts →
      codeAt after address = code := by
    intro address code mem
    have held := (same address (List.mem_map.mpr ⟨_, mem, rfl⟩)).1
    rw [deployedCode_eq mem] at held
    exact held
  refine ⟨⟨rfl, code List.mem_cons_self⟩, fun slot prover found => ?_⟩
  refine ⟨code (List.mem_cons_of_mem _ (List.mem_of_getElem? found)), ?_⟩
  rw [← (inPlace.2 slot prover found).2]
  have entry : entryAddress ∈ deployedContracts.map Prod.fst :=
    List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩
  have words := (same entryAddress entry).2 slot.toU256
  unfold sload
  rw [words]

/--
Once the five contracts are in place at the end of a block, they are in place at the end of every
later block and wherever a call is made in one, by a transaction or by a contract.
-/
theorem deployed_stays_in_place (hist : History) (forks : hist.ForksSatisfy HistoryFork)
    {i : Nat} {block : Block.Run hist.cfg} (read : hist.runs[i]? = some block)
    (inPlace : DeployedInPlace (stateWorld block.post.state))
    {j : Nat} {later : Block.Run hist.cfg} (run : hist.runs[j]? = some later) (after : i < j) :
    DeployedInPlace (stateWorld later.post.state) ∧
      ∀ root ∈ later.body.executions, DeployedInPlace root.frame.checkpoint.world ∧
        ∀ call ∈ Frame.Run.calls root.run, DeployedInPlace call.child.checkpoint.world := by
  have held : CodesHeld (deployedContracts.map Prod.fst) deployedCode block.post.state := by
    intro address listed
    obtain ⟨⟨_, code⟩, mem, rfl⟩ := List.mem_map.mp listed
    rw [deployedCode_eq mem]
    rcases List.mem_cons.mp mem with same | mem
    · cases same
      exact inPlace.1.2
    · obtain ⟨slot, found⟩ := List.mem_iff_getElem?.mp mem
      exact (inPlace.2 slot _ found).1
  have stays := fun address mem =>
    history_only_read (a := address) hist forks memberCodes onlyRead read held mem run after
  exact ⟨inPlace_of_same inPlace fun address mem => (stays address mem).1, fun root called =>
    ⟨inPlace_of_same inPlace fun address mem => ((stays address mem).2 root called).1,
      fun call made =>
        inPlace_of_same inPlace fun address mem => ((stays address mem).2 root called).2 call made⟩⟩

end Blanc.Nitro
