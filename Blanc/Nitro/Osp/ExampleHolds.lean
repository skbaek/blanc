import Blanc.Nitro.Check.Sound
import Blanc.Nitro.Osp.Example

/-!
# The premises of the headlines hold together

`complete_premises_hold` and `sound_premises_hold` give calls, worlds and machines of which the
premises of the two headlines hold, for each verifier and each branch of `Machine.next`. For
`proveOneStep_complete` these are all premises. For `proveOneStep_sound` two are left out,
`cryptographyHolds` and `returned`, for the reason that `SoundPremises` states.

The premise about collisions speaks of every string that is hashed for two machines. The tree of a
memory alone has `2 ^ 27` leaves. For an empty memory they are equal, so every layer of the tree is
worked out once (`Recipe.pair`). All machines have the same modules, so these too are worked out
once (`Recipe.shared`). The kernel then compares all hashes.
-/

namespace Blanc.Nitro.Example

open Jaune Blanc.Chain Blanc.Chain.CallView

/-! ## Working out hashes -/

/--
A commitment in which a node with two equal children has them only once, and in which `shared`
stands for a commitment that is known already.
-/
inductive Recipe where
  /-- These bytes. -/
  | raw (content : Bytes)
  /-- One after the other. -/
  | append (first second : Recipe)
  /-- The hash of `content`. -/
  | keccak (content : Recipe)
  /-- The hash of `tag` and of `child` two times. -/
  | pair (tag : Bytes) (child : Recipe)
  /-- What is known already. -/
  | shared

namespace Recipe

/-- The commitment, if `known` is known already. -/
def expand (known : Commitment) : Recipe → Commitment
  | raw content => .raw content
  | append first second => first.expand known ++ second.expand known
  | keccak content => .keccak (content.expand known)
  | pair tag child => .keccak (.raw tag ++ child.expand known ++ child.expand known)
  | shared => known

/-- A commitment as it is. -/
def of : Commitment → Recipe
  | .raw content => raw content
  | .append first second => append (of first) (of second)
  | .keccak content => keccak (of content)

theorem expand_of (known : Commitment) : ∀ commitment, (of commitment).expand known = commitment
  | .raw _ => rfl
  | .append first second => congrArg₂ Commitment.append (expand_of known first)
    (expand_of known second)
  | .keccak content => congrArg Commitment.keccak (expand_of known content)

/-- The strings that were hashed so far, each with its hash as a number. -/
abbrev Record := List (Nat × Bytes)

/-- Go on with a number once it is worked out. -/
def force (value : Nat) (next : Nat → Bool) : Bool :=
  match value with
  | 0 => next 0
  | below + 1 => next (below + 1)

theorem force_eq (value : Nat) (next : Nat → Bool) : force value next = next value := by
  cases value <;> rfl

/-- Hash a string, and check that no other string in the record has the same hash. -/
def hash (string : Bytes) (record : Record) (next : Bytes → Record → Bool) : Bool :=
  force (Bytes.keccak string).toNat fun value =>
    match record.lookup value with
    | none => next value.toU256.toBytes ((value, string) :: record)
    | some other => decide (other = string) && next value.toU256.toBytes record

/-- Work out the bytes, with every hash worked out once, from the bytes of what is known. -/
def run (known : Bytes) : Recipe → Record → (Bytes → Record → Bool) → Bool
  | raw content, record, next => next content record
  | append first second, record, next =>
    first.run known record fun front record =>
      second.run known record fun back record => next (front ++ back) record
  | keccak content, record, next =>
    content.run known record fun string record => hash string record next
  | pair tag child, record, next =>
    child.run known record fun half record => hash (tag ++ half ++ half) record next
  | shared, record, next => next known record

/-- The record has right hashes, and only one string for each. -/
structure Right (record : Record) : Prop where
  hashes : ∀ entry ∈ record, entry.1 = (Bytes.keccak entry.2).toNat
  single : ∀ value first second, (value, first) ∈ record → (value, second) ∈ record →
    first = second

/-- The string is in the record. -/
def Holds (record : Record) (string : Bytes) : Prop :=
  ((Bytes.keccak string).toNat, string) ∈ record

theorem mem_of_lookup {value : Nat} {string : Bytes} : ∀ {record : Record},
    record.lookup value = some string → (value, string) ∈ record
  | (key, other) :: rest, found => by
    rw [List.lookup_cons] at found
    split at found
    · rename_i same
      cases found
      cases eq_of_beq same
      exact .head _
    · exact .tail _ (mem_of_lookup found)

theorem not_mem_of_lookup {value : Nat} {string : Bytes} : ∀ {record : Record},
    record.lookup value = none → (value, string) ∉ record
  | (key, other) :: rest, found, mem => by
    rw [List.lookup_cons] at found
    split at found
    · cases found
    · rcases List.mem_cons.mp mem with same | mem
      · cases same
        exact absurd (beq_self_eq_true value) (by rw [‹(value == value) = false›]; decide)
      · exact not_mem_of_lookup found mem

theorem hash_right {string : Bytes} {record : Record} {next : Bytes → Record → Bool}
    (right : Right record) (passed : hash string record next = true) :
    ∃ after, Right after ∧ record ⊆ after ∧ Holds after string ∧
      next (Bytes.keccak string).toBytes after = true := by
  unfold hash at passed
  rw [force_eq, toU256_toNat] at passed
  split at passed
  · rename_i absent
    refine ⟨_, ⟨?_, ?_⟩, List.subset_cons_self _ _, .head _, passed⟩
    · intro entry mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · exact right.hashes entry mem
    · intro value first second one two
      rcases List.mem_cons.mp one with same | one <;> rcases List.mem_cons.mp two with same' | two
      · cases same; cases same'; rfl
      · cases same; exact (not_mem_of_lookup absent two).elim
      · cases same'; exact (not_mem_of_lookup absent one).elim
      · exact right.single value first second one two
  · rename_i other present
    rw [Bool.and_eq_true, decide_eq_true_eq] at passed
    obtain ⟨rfl, passed⟩ := passed
    exact ⟨record, right, List.Subset.refl _, mem_of_lookup present, passed⟩

theorem run_right {known : Commitment} : ∀ (recipe : Recipe) {record : Record}
    {next : Bytes → Record → Bool}, Right record → (∀ string ∈ known.hashed, Holds record string) →
      recipe.run known.bytes record next = true →
        ∃ after, Right after ∧ record ⊆ after ∧
          (∀ string ∈ (recipe.expand known).hashed, Holds after string) ∧
            next (recipe.expand known).bytes after = true
  | shared, record, _, right, held, passed =>
    ⟨record, right, List.Subset.refl _, held, passed⟩
  | raw _, record, _, right, _, passed =>
    ⟨record, right, List.Subset.refl _, fun _ mem => (List.not_mem_nil mem).elim, passed⟩
  | append first second, _, _, right, held, passed => by
    obtain ⟨middle, right, sub, front, passed⟩ := run_right first right held passed
    obtain ⟨last, right, sub', back, passed⟩ :=
      run_right second right (fun string mem => sub (held string mem)) passed
    exact ⟨last, right, sub.trans sub', fun string mem => (List.mem_append.mp mem).elim
      (fun mem => sub' (front string mem)) (back string), passed⟩
  | keccak content, _, _, right, held, passed => by
    obtain ⟨middle, right, sub, inner, passed⟩ := run_right content right held passed
    obtain ⟨last, right, sub', self, passed⟩ := hash_right right passed
    exact ⟨last, right, sub.trans sub', fun string mem => (List.mem_cons.mp mem).elim
      (fun same => same ▸ self) (fun mem => sub' (inner string mem)), passed⟩
  | pair tag child, _, _, right, held, passed => by
    obtain ⟨middle, right, sub, inner, passed⟩ := run_right child right held passed
    obtain ⟨last, right, sub', self, passed⟩ := hash_right right passed
    refine ⟨last, right, sub.trans sub', fun string mem => ?_, passed⟩
    rcases List.mem_cons.mp mem with same | mem
    · exact same ▸ self
    · exact sub' (inner string ((List.mem_append.mp mem).elim id id))

/-- Work out all of these, and check that no hash is reserved. -/
def runAll (known : Bytes) : List Recipe → Record → Bool
  | [], record => record.all fun entry => decide (entry.1 ≠ 0) && decide (entry.1 ≠ 2 ^ 256 - 1)
  | first :: rest, record => first.run known record fun _ record => runAll known rest record

theorem runAll_right {known : Commitment} : ∀ {recipes : List Recipe} {record : Record},
    Right record → (∀ string ∈ known.hashed, Holds record string) →
      runAll known.bytes recipes record = true →
        ∃ after, Right after ∧ record ⊆ after ∧
          (∀ recipe ∈ recipes, ∀ string ∈ (recipe.expand known).hashed, Holds after string) ∧
            runAll known.bytes [] after = true
  | [], record, right, _, passed =>
    ⟨record, right, List.Subset.refl _, fun _ mem => (List.not_mem_nil mem).elim, passed⟩
  | first :: rest, _, right, held, passed => by
    obtain ⟨middle, right, sub, here, passed⟩ := run_right first right held passed
    obtain ⟨last, right, sub', there, passed⟩ :=
      runAll_right right (fun string mem => sub (held string mem)) passed
    refine ⟨last, right, sub.trans sub', fun recipe mem string within => ?_, passed⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact sub' (here string within)
    · exact there recipe mem string within

/-- The hashes of these machines have no collision, and none of them is reserved. The root of the
modules, which the machines share, is worked out first. -/
def check (modules : Recipe) (machines : List Recipe) : Bool :=
  modules.run [] [] fun modules record => runAll modules machines record

theorem noKeccakCollision {modules : Recipe} {machines : List Recipe} {strings : List Bytes}
    (passed : check modules machines = true)
    (among : ∀ string ∈ strings, ∃ machine ∈ machines,
      string ∈ (machine.expand (modules.expand (.raw []))).hashed) :
    NoKeccakCollision strings := by
  obtain ⟨one, right, -, held, passed⟩ := run_right (known := .raw []) modules
    ⟨fun _ mem => (List.not_mem_nil mem).elim, fun _ _ _ mem => (List.not_mem_nil mem).elim⟩
    (fun _ mem => (List.not_mem_nil mem).elim) passed
  obtain ⟨last, right, -, held, passed⟩ := runAll_right right held passed
  have all : ∀ string ∈ strings, Holds last string := fun string mem => by
    obtain ⟨machine, listed, within⟩ := among string mem
    exact held machine listed string within
  refine ⟨fun one mem two mem' same => ?_, fun string mem reserved => ?_⟩
  · have here := all one mem
    unfold Holds at here
    rw [same] at here
    exact right.single _ _ _ here (all two mem')
  · have clear := List.all_eq_true.mp passed _ (all string mem)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at clear
    rw [List.mem_cons, List.mem_singleton] at reserved
    rcases reserved with zero | ones
    · refine clear.1 ?_
      dsimp only
      rw [← U256.toU256_toBytes (Bytes.keccak string), zero]
      exact (by decide +kernel : (Bytes.toU256 (List.replicate 32 0)).toNat = 0)
    · refine clear.2 ?_
      dsimp only
      rw [← U256.toU256_toBytes (Bytes.keccak string), ones]
      exact (by decide +kernel : (Bytes.toU256 (List.replicate 32 0xff)).toNat = 2 ^ 256 - 1)

/-! ## The recipe of a machine with one module without memory -/

/-- The tree over equal leaves. -/
def tree (tag : String) (leaf : Recipe) : (height : Nat) → Recipe
  | 0 => leaf
  | height + 1 => pair (asciiBytes tag) (tree tag leaf height)

theorem expand_tree (known : Commitment) (tag : String) (leaf : Recipe) : ∀ height index,
    (tree tag leaf height).expand known =
      merkleNode tag (fun _ => leaf.expand known) height index
  | 0, _ => rfl
  | height + 1, index => by
    change Commitment.keccak (.raw _ ++ (tree tag leaf height).expand known ++
      (tree tag leaf height).expand known) = _
    rw [merkleNode, ← expand_tree known tag leaf height, ← expand_tree known tag leaf height]

/-- An empty memory that cannot grow. -/
def emptyMemory : Memory := ⟨[], 0⟩

/-- The recipe of its commitment. -/
def memory : Recipe :=
  .keccak (.append (.raw (asciiBytes "Memory:"))
    (.append (.of (number 8 0 ++ number 8 0))
      (tree "Memory merkle tree:"
        (.of (.keccak ("Memory leaf:" ++ .raw (List.replicate 32 0)))) memoryHeight)))

theorem expand_memory (known : Commitment) : memory.expand known = emptyMemory.commitment := by
  have leaves : emptyMemory.leafCommitment =
      fun _ => .keccak ("Memory leaf:" ++ .raw (List.replicate 32 0)) := by
    funext position
    unfold Memory.leafCommitment Memory.leaf emptyMemory
    congr 3
    unfold List.sliceD
    rw [List.drop_nil]
    rfl
  unfold Memory.commitment Memory.encoding
  rw [leaves]
  unfold memory
  simp only [expand, expand_of, expand_tree _ _ _ _ 0]
  rfl

/-- The recipe of a module with this memory. -/
def module (module : Module) : Recipe :=
  .keccak (.append (.raw (asciiBytes "Module:"))
    (.append (.append (.append (.append (.append (.of (variablesRoot module.globals)) memory)
      (.of (merkleRoot "Table merkle tree:" (module.tables.map Table.commitment))))
      (.of (merkleRoot "Function merkle tree:" (module.functions.map Function.commitment))))
      (.of (word module.extraHash)))
      (.of (number 4 module.internalsOffset.toNat))))

theorem expand_module (known : Commitment) {given : Module} (empty : given.memory = emptyMemory) :
    (module given).expand known = given.commitment := by
  unfold Module.commitment
  rw [empty, ← expand_memory known]
  unfold module
  simp only [expand, expand_of]
  rfl

/-- The recipe of a machine, where the root of the modules is known. -/
def machine : Machine → Recipe
  | .running state =>
    .keccak (.append (.append (.raw (asciiBytes "Machine running:")) (.of state.stackHashes))
      (.append (.of (state.globalState.commitment ++ number 12 state.pc.number ++
        recoveryWord state.recovery)) .shared))
  | stopped => .of stopped.commitment

theorem expand_running {given : Machine} {state : Running} (running : given = .running state)
    {modules : List Module} (same : state.modules = modules) :
    (machine given).expand (modulesRoot modules) = given.commitment := by
  subst running same
  unfold machine
  simp only [expand, expand_of]
  rfl

end Recipe

/-! ## The premises about the machines -/

/-- The root of the modules of the program, as the recipe gives it. A tree with one leaf is this
leaf. -/
theorem expand_program :
    (Recipe.module program[0]).expand (.raw []) = modulesRoot program := by
  rw [Recipe.expand_module _ rfl]
  unfold modulesRoot merkleRoot
  rw [show (program.map Module.commitment).length = 1 from rfl,
    show Nat.clog 2 1 = 0 by decide +kernel]
  rfl

theorem expand_started :
    (Recipe.machine started).expand (modulesRoot program) = started.commitment :=
  Recipe.expand_running rfl rfl

theorem expand_entered :
    (Recipe.machine entered).expand (modulesRoot program) = entered.commitment :=
  Recipe.expand_running rfl rfl

/-- The kernel works out all hashes for the machines of the example, and compares them. -/
theorem checked : Recipe.check (Recipe.module program[0])
    ([started, entered, failed, stopped].map Recipe.machine) = true := by decide +kernel

/-- There is no collision among the strings that are hashed for two machines of the example. -/
theorem noCollision {before after : Machine}
    (first : before ∈ [started, entered, failed, stopped])
    (second : after ∈ [started, entered, failed, stopped]) :
    NoKeccakCollision (before.commitment.hashed ++ after.commitment.hashed) := by
  have expanded : ∀ machine ∈ [started, entered, failed, stopped],
      (Recipe.machine machine).expand (modulesRoot program) = machine.commitment := by
    intro machine listed
    rcases List.mem_cons.mp listed with rfl | listed
    · exact expand_started
    rcases List.mem_cons.mp listed with rfl | listed
    · exact expand_entered
    rcases List.mem_cons.mp listed with rfl | listed
    · exact Recipe.expand_of _ _
    · cases List.mem_singleton.mp listed
      exact Recipe.expand_of _ _
  refine Recipe.noKeccakCollision checked fun string mem => ?_
  rw [expand_program]
  rcases List.mem_append.mp mem with here | here
  · exact ⟨_, List.mem_map_of_mem first, by rw [expanded _ first]; exact here⟩
  · exact ⟨_, List.mem_map_of_mem second, by rw [expanded _ second]; exact here⟩

/-- The types that an instruction names are short. -/
def short : Instruction → Bool
  | .call_indirect _ type => decide (type.inputs.length < 2 ^ 32 ∧ type.outputs.length < 2 ^ 32)
  | .init_frame types => decide (types.length < 2 ^ 32)
  | _ => true

/-- So are those of all instructions of the program. -/
theorem program_short : ∀ module ∈ program, ∀ code ∈ module.functions,
    ∀ instruction ∈ code, short instruction = true := by decide +kernel

theorem program_wellFormed : ∀ module ∈ program, module.WellFormed :=
  fun module mem =>
    { memory := (by decide +kernel : ∀ module ∈ program,
        pageSize ∣ module.memory.content.length ∧
          module.memory.pages ≤ module.memory.maxPages.toNat ∧
            module.memory.maxPages.toNat ≤ 65536) module mem
      tables := (by decide +kernel : ∀ module ∈ program, ∀ table ∈ module.tables,
        table.elements.length < 2 ^ 32 ∧ ∀ element ∈ table.elements,
          element.type.inputs.length < 2 ^ 32 ∧ element.type.outputs.length < 2 ^ 32) module mem
      types := fun code inside _ type named =>
        (of_decide_eq_true (program_short module mem code inside _ named) :
          type.inputs.length < 2 ^ 32 ∧ type.outputs.length < 2 ^ 32) }

theorem program_fits : ∀ module ∈ program, module.IndicesFit :=
  fun module mem =>
    have counts := (by decide +kernel : ∀ module ∈ program,
      module.globals.length < 2 ^ 32 ∧ module.tables.length < 2 ^ 32 ∧
        module.functions.length < 2 ^ 32 ∧ ∀ code ∈ module.functions, code.length < 2 ^ 32)
      module mem
    { globalCount := counts.1
      tableCount := counts.2.1
      functionCount := counts.2.2.1
      instructionCount := counts.2.2.2
      localCount := fun code inside _ named =>
        of_decide_eq_true (program_short module mem code inside _ named) }

theorem started_sizes : started.WellFormed ∧ started.IndicesFit :=
  ⟨program_wellFormed, ⟨by decide, program_fits⟩, by
    intro thread mem frame inside
    cases List.mem_singleton.mp mem
    exact (List.not_mem_nil inside).elim⟩

/-! ## The premises about the calls -/

/-- An honest proof for a machine within the limits is short, so that the gas of the call is enough
for either verifier. -/
theorem enough_gas (verifier : Verifier) {step : Nat} {machine : Machine}
    (sizes : machine.WellFormed ∧ machine.IndicesFit) :
    verifier.stepGas (machine.witness step .nothing []).bytes.length ≤ 10000000 := by
  have length := Machine.witness_length_le (step := step) (supply := .nothing) (blobProof := [])
    sizes.1 sizes.2 (Nat.zero_le _)
  change _ ≤ 9200 + 0 at length
  generalize (machine.witness step .nothing []).bytes.length = size at length
  have square : size ^ 2 / 200000 ≤ 9200 ^ 2 / 200000 :=
    Nat.div_le_div_right (Nat.pow_le_pow_left length 2)
  unfold Verifier.stepGas
  cases verifier <;> dsimp only <;> omega

/-- The setting has the accumulators of the Bridge in this world. -/
theorem bridgeHas : Bridge.Has setting world := fun _ _ _ => rfl

/-- All premises for a step that reads no preimage, from those about the machines. -/
theorem premises_hold (verifier : Verifier) {step : Nat} {machine after : Machine}
    (rule : machine.next setting step .nothing = some after)
    (sizes : machine.WellFormed ∧ machine.IndicesFit)
    (first : machine ∈ [started, entered, failed, stopped])
    (second : after ∈ [started, entered, failed, stopped]) :
    CompletePremises verifier (honestCall verifier step machine) setting Bridge.address step
      machine .nothing after [] where
  asked := asked verifier _
  rule := rule
  sizes := sizes
  readable := by
    refine ⟨Bridge.answers (asked verifier _).toAsked bridgeInPlace bridgeHas trivial ?_,
      fun _ _ _ _ _ supplied => nomatch supplied⟩
    change verifier.asker (recipient verifier) ≠ Lift.NitroOsp.Bridge.admin world Bridge.address
    rw [bridgeAdmin]
    cases verifier <;> decide +kernel
  honestHashes := by
    have safe := noCollision first second
    have clear := Check.noAbsent safe
    obtain ⟨present, waiting⟩ := clear.presence (machine := machine) fun _ h =>
      List.mem_append_left _ h
    refine ⟨fun a b ha hb => safe.distinct _ (List.mem_append_left _ ha.1) _
      (List.mem_append_left _ hb.1), present, waiting True step, ?_⟩
    exact (clear.presence (machine := after) fun _ h => List.mem_append_right _ h).1
  resources := ⟨⟨enough_gas verifier sizes, (by decide : 10000000 < 2 ^ 64)⟩,
    (by cases verifier <;> decide : verifier.stepDepth ≤ 1024)⟩

/-! ## The premises hold -/

/-- A program that has ended stays as it is, except at step zero. -/
theorem stays : stopped.next setting 1 .nothing = some stopped := by rfl

/-- The first instruction of the program enters its first function. -/
theorem enters : started.next setting 0 .nothing = some entered := by rfl

/-- At the last step the same machine fails. -/
theorem fails : started.next setting lastStep .nothing = some failed := by rfl

/--
All premises of `proveOneStep_complete` hold together, for each of the two verifiers and for a step
of each kind.
-/
theorem complete_premises_hold (verifier : Verifier) :
    -- A machine that has stopped stays as it is.
    CompletePremises verifier (honestCall verifier 1 stopped) setting Bridge.address 1 stopped
        .nothing stopped [] ∧
      -- A machine that is running carries out an instruction.
      CompletePremises verifier (honestCall verifier 0 started) setting Bridge.address 0 started
        .nothing entered [] ∧
      -- The same machine fails at the last step of a dispute.
      CompletePremises verifier (honestCall verifier lastStep started) setting Bridge.address
        lastStep started .nothing failed [] :=
  ⟨premises_hold verifier stays ⟨trivial, trivial⟩ (.tail _ (.tail _ (.tail _ (.head _))))
      (.tail _ (.tail _ (.tail _ (.head _)))),
    premises_hold verifier enters started_sizes (.head _) (.tail _ (.head _)),
    premises_hold verifier fails started_sizes (.head _) (.tail _ (.tail _ (.head _)))⟩

/--
The premises of `proveOneStep_sound` that `SoundPremises` has hold together, for the same steps and
with any proof bytes.
-/
theorem sound_premises_hold (verifier : Verifier) (proof : Bytes) :
    -- The call that asks for a step with these proof bytes.
    let asking := fun step machine =>
      call verifier (proveOneStepInput setting Bridge.address step machine proof)
    -- A machine that has stopped.
    SoundPremises verifier (asking 1 stopped) setting Bridge.address 1 stopped .nothing proof ∧
      -- A machine that is running, at its first step.
      SoundPremises verifier (asking 0 started) setting Bridge.address 0 started .nothing proof ∧
      -- The same machine at the last step of a dispute.
      SoundPremises verifier (asking lastStep started) setting Bridge.address lastStep started
        .nothing proof := by
  have truthful := fun input =>
    Bridge.isTruthful (asked verifier input).toAsked bridgeInPlace bridgeHas
  exact ⟨⟨asked verifier _, Option.isSome_of_eq_some stays, trivial, truthful _⟩,
    ⟨asked verifier _, Option.isSome_of_eq_some enters, started_sizes.1, truthful _⟩,
    ⟨asked verifier _, Option.isSome_of_eq_some fails, started_sizes.1, truthful _⟩⟩

end Blanc.Nitro.Example
