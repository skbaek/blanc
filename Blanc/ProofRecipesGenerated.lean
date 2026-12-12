-- ProofRecipesGenerated.lean : goal-shape recipe data for Blanc tactics.
--
-- GENERATED FILE — do not edit by hand. Regenerate with:
--
--     python3 scripts/generate-proof-recipes.py --write

namespace Blanc.ProofRecipes

/-- A generated proof-engineering suggestion. All matching is advisory. -/
structure Recipe where
  id : String
  status : String
  triggers : List String
  preferredPath : String
  symbols : List String
  boundary : String

/-- Recipes generated from `scripts/proof-recipes.toml`, in registry order. -/
def recipes : List Recipe := [
  {
    id := "message-stack-law"
    status := "active"
    triggers := ["goal-head:Lift.MessageStackLaw", "goal-head:Lift.ProgMessageLaw"]
    preferredPath := "For a single message operation use `messageStackLaw_all rules op`. For an entire checked program use `ProgMessageLaw.of_all` directly."
    symbols := ["declaration:Lift.messageStackLaw_all", "declaration:Lift.ProgMessageLaw.of_all", "module:Blanc/Lift/Transfer.lean"]
    boundary := "These lemmas establish stack behavior. Certificate validity and the call result remain separate obligations. Probe: scripts/ProofRecipeSuggestions.lean, message-stack-law. Measured cost: 2.466 s for the full 147-line suggestion harness on the Mac, including elaboration and gate startup. Simplest alternative tried: the two direct one-line applications in the probe. Date: 2026-12-13."
  },
  {
    id := "calldata-stack-match"
    status := "active"
    triggers := ["goal-head:Lift.CallDataTrack.StackMatches", "implication-premise:Lift.CallDataTrack.StackMatches"]
    preferredPath := "Use `StackMatches.empty` for an empty description. Extend with `StackMatches.cons` and transport a matching stack past pops with `h.drop n`."
    symbols := ["declaration:Lift.CallDataTrack.StackMatches.empty", "declaration:Lift.CallDataTrack.StackMatches.cons", "declaration:Lift.CallDataTrack.StackMatches.drop"]
    boundary := "The description constrains named words only. Establish sufficient stack length separately. Probe: scripts/ProofRecipeSuggestions.lean, calldata-stack-match. Measured cost: 2.466 s for the full 147-line suggestion harness on the Mac, including elaboration and gate startup. Simplest alternative tried: use the existing empty and drop lemmas directly, one line each. Date: 2026-12-13."
  },
  {
    id := "memory-window-transport"
    status := "active"
    triggers := ["goal-shape:memory-read", "goal-shape:memory-word", "context-shape:memory-agreement"]
    preferredPath := "Split a spanning read with `Memory.read_append`. See `Memory.read_positionKey_58` for overlapping writes. Use `Memory.wordAt_write_self` for a word just written, or apply an `AgreeOn` hypothesis to a byte inside its interval."
    symbols := ["declaration:_root_.Jaune.Memory.read_append", "declaration:_root_.Jaune.Memory.read_positionKey_58", "declaration:_root_.Jaune.Memory.wordAt_write_self", "declaration:_root_.Jaune.Memory.AgreeOn", "tactic:blanc_suggest"]
    boundary := "Check the interval endpoints and the write order. The 58-byte example fixes one packing layout. Use `blanc_suggest` on the next goal after splitting. Probe: scripts/ProofRecipeSuggestions.lean, memory-window-transport. Measured cost: 2.466 s for the full 147-line suggestion harness on the Mac, including elaboration and gate startup. Simplest alternative tried: direct applications of the split lemma, the write lemma and the interval hypothesis, one line each. Date: 2026-12-13."
  },
]

end Blanc.ProofRecipes
