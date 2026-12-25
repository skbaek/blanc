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
manager checks (`included`), what the reader knows of the edge's history (`shown`), and that no
collision was found on the two paths, which have the same length in a history of fixed height.
-/
theorem confirmed_edge_is_right
    {verifier : Verifier} {call : Jaune.Frame} {setting : Setting} {bridge : Address} {step : Nat}
    {machine : Machine} {supply : Supply} {proof output : Bytes}
    (asked : verifier.Asked call (proveOneStepInput setting bridge step machine proof))
    (defined : (machine.next setting step supply).isSome)
    (wellFormed : machine.WellFormed)
    (bridgeIsTruthful : BridgeIsTruthful setting bridge call)
    (noCoincidence : NoCoincidence setting machine supply call)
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
    proveOneStep_sound asked defined wellFormed bridgeIsTruthful noCoincidence returned
  refine ⟨padding, right.trans (congrArg some ?_)⟩
  have hashes := historyRoot_injective distinct _ _ _ _ _ paths.1 (U256.length_toBytes _)
    (U256.length_toBytes _) paths.2.1 paths.2.2
    (fun s hs => List.mem_append_left _ (List.mem_cons_of_mem _ hs))
    (fun s hs => List.mem_append_right _ (List.mem_cons_of_mem _ hs)) (included.trans shown.symm)
  exact distinct _ (List.mem_append_left _ List.mem_cons_self) _
    (List.mem_append_right _ List.mem_cons_self) (toBytes_injective hashes)

end Blanc.Nitro
