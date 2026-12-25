import Blanc.Nitro.Osp.Headline

/-!
# What the challenge manager gets from the headlines

Internal: a check that the headlines fit their consumer unchanged. `EdgeChallengeManager` asks the
verifier in two places. `confirmEdgeByOneStepProof` takes the hash that `proveOneStep` returns and
checks that the history of the edge has it at the next step. `createLayerZeroEdge` takes the hashes
that `getMachineHash` returns for the two ends of the claim.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/--
Two hashes next to each other in the tree of a history, the one on the path to leaf `index` and its
neighbour, in their order (`MerkleLib.calculateRoot`).
-/
def historyPair (index : Nat) (hash sibling : Bytes) : Bytes :=
  if index % 2 = 0 then hash ++ sibling else sibling ++ hash

/--
The strings that are hashed on the way from a hash up to the root of a history.
-/
def historyStrings : (index : Nat) → (hash : Bytes) → (siblings : List Bytes) → List Bytes
  | _, _, [] => []
  | index, hash, sibling :: rest =>
    let pair := historyPair index hash sibling
    pair :: historyStrings (index / 2) (Bytes.keccak pair).toBytes rest

/--
The root of a history with this hash at leaf `index`.
-/
def historyRoot : (index : Nat) → (hash : Bytes) → (siblings : List Bytes) → Bytes
  | _, hash, [] => hash
  | index, hash, sibling :: rest =>
    historyRoot (index / 2) (Bytes.keccak (historyPair index hash sibling)).toBytes rest

/--
The root that `MerkleTreeAccumulatorLib.verifyInclusionProof` compares with the one of the edge.
-/
def inclusionRoot (leaf : Bytes) (index : Nat) (siblings : List Bytes) : Bytes :=
  historyRoot index (Bytes.keccak leaf).toBytes siblings

/--
All that it hashes.
-/
def inclusionStrings (leaf : Bytes) (index : Nat) (siblings : List Bytes) : List Bytes :=
  leaf :: historyStrings index (Bytes.keccak leaf).toBytes siblings

private theorem toBytes_injective : Function.Injective U256.toBytes :=
  Function.LeftInverse.injective U256.toU256_toBytes

private theorem historyRoot_injective {strings : List Bytes}
    (distinct : ∀ a ∈ strings, ∀ b ∈ strings, Bytes.keccak a = Bytes.keccak b → a = b) :
    ∀ (first second : List Bytes) (index : Nat) (a b : Bytes), first.length = second.length →
      a.length = 32 → b.length = 32 → (∀ s ∈ first, s.length = 32) → (∀ s ∈ second, s.length = 32) →
      (∀ s ∈ historyStrings index a first, s ∈ strings) →
      (∀ s ∈ historyStrings index b second, s ∈ strings) →
      historyRoot index a first = historyRoot index b second → a = b
  | [], [], _, _, _, _, _, _, _, _, _, _, same => same
  | x :: first, y :: second, index, a, b, lengths, ha, hb, hx, hy, inA, inB, same => by
    have up := historyRoot_injective distinct first second (index / 2)
      (Bytes.keccak (historyPair index a x)).toBytes (Bytes.keccak (historyPair index b y)).toBytes
      (Nat.succ.inj lengths) (U256.length_toBytes _) (U256.length_toBytes _)
      (fun s hs => hx s (List.mem_cons_of_mem _ hs)) (fun s hs => hy s (List.mem_cons_of_mem _ hs))
      (fun s hs => inA s (List.mem_cons_of_mem _ hs))
      (fun s hs => inB s (List.mem_cons_of_mem _ hs)) same
    have pairs := distinct _ (inA _ List.mem_cons_self) _ (inB _ List.mem_cons_self)
      (toBytes_injective up)
    unfold historyPair at pairs
    split at pairs
    · exact (List.append_inj pairs (ha.trans hb.symm)).1
    · exact (List.append_inj pairs ((hx x List.mem_cons_self).trans
        (hy y List.mem_cons_self).symm)).2

/--
`confirmEdgeByOneStepProof` confirms no wrong edge: if an edge is confirmed with some proof bytes,
whatever anyone can show at the next step of its history is the commitment that the rule gives.

The first premises are those of `proveOneStep_sound`, unchanged. The others are what the challenge
manager checks (`included`), what the reader knows of the edge's history (`shown`), that no
collision was found on the two paths, and that they have the same length. The contract does not
check the last. A path of another length would show the hash of a pair as that of a machine, but to
show that this is a collision takes the whole history, and here is only one path in it.
-/
theorem confirmed_edge_is_right
    {verifier : Verifier} {call : Jaune.Frame} {setting : Setting} {bridge : Address} {step : Nat}
    {machine : Machine} {supply : Supply} {proof output : Bytes}
    (asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine proof))
    (defined : (machine.next setting step supply).isSome)
    (wellFormed : machine.WellFormed)
    (bridgeIsTruthful : BridgeIsTruthful verifier setting bridge call)
    (cryptographyHolds : CryptographyHolds setting machine supply call)
    (returned : replyBytes? (outcome call) = some output)
    {root leaf : Bytes} {siblings other : List Bytes}
    (included : inclusionRoot output (step + 1) siblings = root)
    (shown : inclusionRoot leaf (step + 1) other = root)
    (paths : siblings.length = other.length ∧ (∀ s ∈ siblings, s.length = 32) ∧
      ∀ s ∈ other, s.length = 32)
    (distinct : let strings := inclusionStrings output (step + 1) siblings ++
        inclusionStrings leaf (step + 1) other
      ∀ a ∈ strings, ∀ b ∈ strings, Bytes.keccak a = Bytes.keccak b → a = b) :
    ∃ padding, (machine.next setting step (supply.withSenderPadding padding)).map Machine.hash =
      some leaf := by
  obtain ⟨padding, right⟩ :=
    proveOneStep_sound asked defined wellFormed bridgeIsTruthful cryptographyHolds returned
  refine ⟨padding, right.trans (congrArg some ?_)⟩
  have hashes := historyRoot_injective distinct _ _ _ _ _ paths.1 (U256.length_toBytes _)
    (U256.length_toBytes _) paths.2.1 paths.2.2
    (fun s hs => List.mem_append_left _ (List.mem_cons_of_mem _ hs))
    (fun s hs => List.mem_append_right _ (List.mem_cons_of_mem _ hs)) (included.trans shown.symm)
  exact distinct _ (List.mem_append_left _ List.mem_cons_self) _
    (List.mem_append_right _ List.mem_cons_self) (toBytes_injective hashes)

/--
`confirmEdgeByOneStepProof` can confirm the right edge: `proveOneStep` returns, within the gas of
`Verifier.stepGas`, a hash with which the check of the edge's history succeeds.

The premises are those of `proveOneStep_complete`, unchanged, and `included`: that the honest party
has the path to the machine that the rule gives, in the history that it has committed to.
-/
theorem right_edge_is_confirmed
    {verifier : Verifier} {call : Jaune.Frame} {setting : Setting} {bridge : Address} {step : Nat}
    {machine : Machine} {supply : Supply} {after : Machine} {blobProof : Bytes}
    (asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine
      (machine.witness step supply blobProof).bytes))
    (rule : machine.next setting step supply = some after)
    (sizes : machine.WellFormed ∧ machine.IndicesFit)
    (readable : BridgeAnswers verifier setting bridge supply.AsksAbout call ∧
      machine.PreimageIsProvable step supply blobProof)
    (noCollision : NoKeccakCollision (machine.commitment.hashed ++ after.commitment.hashed))
    (gas : verifier.stepGas (machine.witness step supply blobProof).bytes.length ≤
      call.message.gas ∧ call.message.gas < 2 ^ 64)
    (depth : 3 ≤ call.message.context.depthLeft)
    {root : Bytes} {siblings : List Bytes}
    (included : inclusionRoot after.hash (step + 1) siblings = root) :
    ∃ output, ReturnsWithin (verifier.stepGas (machine.witness step supply blobProof).bytes.length)
        call.message (outcome call) output ∧
      inclusionRoot output (step + 1) siblings = root :=
  ⟨after.hash, proveOneStep_complete asked rule sizes readable noCollision gas depth, included⟩

/--
`createLayerZeroEdge` takes from `getMachineHash` the hash of the machine that a claim starts from,
and of the one that it ends with. The hash that it gets is that of this machine, so an honest
history has it at its first or last place, and with 10,000 gas it does get it.
-/
theorem layer_zero_end_is_right
    {verifier : Verifier} {call : Jaune.Frame} {globalState : GlobalState} {failed : Bool}
    (asked : verifier.Asked call (getMachineHashInput (if failed then 2 else 1) globalState))
    (gas : 10000 ≤ call.message.gas) :
    ∃ output, ReturnsWithin 10000 call.message (outcome call) output ∧
      ∀ other, replyBytes? (outcome call) = some other →
        other = output ∧
          output = (if failed then Machine.errored globalState else .finished globalState).hash :=
  let right := getMachineHash_correct asked
  ⟨_, right.2 gas, fun other returned => ⟨right.1 other returned, rfl⟩⟩

/-! ## One result -/

/--
Unless the supply is a delayed message, a verifier returns nothing but the hash of the next
machine.
-/
theorem proveOneStep_sound_exact
    {verifier : Verifier} {call : Jaune.Frame} {setting : Setting} {bridge : Address} {step : Nat}
    {machine after : Machine} {supply : Supply} {proof output : Bytes}
    (asked : verifier.AskedForStep call (proveOneStepInput setting bridge step machine proof))
    (rule : machine.next setting step supply = some after)
    (wellFormed : machine.WellFormed)
    (bridgeIsTruthful : BridgeIsTruthful verifier setting bridge call)
    (cryptographyHolds : CryptographyHolds setting machine supply call)
    (returned : replyBytes? (outcome call) = some output)
    (other : ∀ index content, supply ≠ .message .delayed index content) :
    output = after.hash := by
  obtain ⟨padding, right⟩ := proveOneStep_sound asked (by rw [rule]; rfl) wellFormed
    bridgeIsTruthful cryptographyHolds returned
  have same : supply.withSenderPadding padding = supply := by
    unfold Supply.withSenderPadding
    split
    · exact absurd rfl (other _ _)
    · rfl
  rw [same, rule] at right
  exact (Option.some.inj right).symm

end Blanc.Nitro
