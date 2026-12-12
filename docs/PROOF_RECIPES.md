<!-- GENERATED FILE — do not edit by hand. -->
<!-- Regenerate with: python3 scripts/generate-proof-recipes.py --write -->

# Blanc proof recipes

Generated from scripts/proof-recipes.toml; do not edit by hand.

Consult these recipes before beginning a manual multi-step walk or inversion.
A suggestion is guidance, not a proof that its recipe applies at a particular goal.

**Method-entry rule.** A recipe prescribes a method, so a new or changed recipe
(from 2026-11-01 on) states, in its `preferred_path` or `boundary` text in
`scripts/proof-recipes.toml`, the four lines of the method-entry template in
`docs/COMMON_API.md`: *Probe* (the smallest goal or module the method was tried
on, by path), *Measured cost* (elaboration seconds and lines on that probe, and
the host), *Simplest alternative tried* (the plainer route, such as one
`decide +kernel` or an existing lemma, with its measured cost or why it fails),
and *Date*. A recipe without them is unmeasured guidance; existing recipes gain
the lines when next changed or relied on, not by a wholesale rewrite.

## `message-stack-law`

- Status: `active`
- Triggers: `goal-head:Lift.MessageStackLaw`, `goal-head:Lift.ProgMessageLaw`
- Preferred path: For a single message operation use `messageStackLaw_all rules op`. For an entire checked program use `ProgMessageLaw.of_all` directly.
- Boundary: These lemmas establish stack behavior. Certificate validity and the call result remain separate obligations. Probe: scripts/ProofRecipeSuggestions.lean, message-stack-law. Measured cost: 2.466 s for the full 147-line suggestion harness on the Mac, including elaboration and gate startup. Simplest alternative tried: the two direct one-line applications in the probe. Date: 2026-12-13.
- Owner module: [Blanc/Lift/Check.lean](../Blanc/Lift/Check.lean)
- Canonical example: [Blanc/Lift/Check.lean](../Blanc/Lift/Check.lean) — `ProgMessageLaw.of_all`
- Registered symbols: `declaration:Lift.messageStackLaw_all`, `declaration:Lift.ProgMessageLaw.of_all`, `module:Blanc/Lift/Transfer.lean`
- Review: `proof-infrastructure` on `2026-12-13`

## `calldata-stack-match`

- Status: `active`
- Triggers: `goal-head:Lift.CallDataTrack.StackMatches`, `implication-premise:Lift.CallDataTrack.StackMatches`
- Preferred path: Use `StackMatches.empty` for an empty description. Extend with `StackMatches.cons` and transport a matching stack past pops with `h.drop n`.
- Boundary: The description constrains named words only. Establish sufficient stack length separately. Probe: scripts/ProofRecipeSuggestions.lean, calldata-stack-match. Measured cost: 2.466 s for the full 147-line suggestion harness on the Mac, including elaboration and gate startup. Simplest alternative tried: use the existing empty and drop lemmas directly, one line each. Date: 2026-12-13.
- Owner module: [Blanc/Lift/CallDataTrack.lean](../Blanc/Lift/CallDataTrack.lean)
- Canonical example: [Blanc/Lift/CallDataTrack.lean](../Blanc/Lift/CallDataTrack.lean) — `StackMatches.drop`
- Registered symbols: `declaration:Lift.CallDataTrack.StackMatches.empty`, `declaration:Lift.CallDataTrack.StackMatches.cons`, `declaration:Lift.CallDataTrack.StackMatches.drop`
- Review: `proof-infrastructure` on `2026-12-13`

## `memory-window-transport`

- Status: `active`
- Triggers: `goal-shape:memory-read`, `goal-shape:memory-word`, `context-shape:memory-agreement`
- Preferred path: Split a spanning read with `Memory.read_append`. See `Memory.read_positionKey_58` for overlapping writes. Use `Memory.wordAt_write_self` for a word just written, or apply an `AgreeOn` hypothesis to a byte inside its interval.
- Boundary: Check the interval endpoints and the write order. The 58-byte example fixes one packing layout. Use `blanc_suggest` on the next goal after splitting. Probe: scripts/ProofRecipeSuggestions.lean, memory-window-transport. Measured cost: 2.466 s for the full 147-line suggestion harness on the Mac, including elaboration and gate startup. Simplest alternative tried: direct applications of the split lemma, the write lemma and the interval hypothesis, one line each. Date: 2026-12-13.
- Owner module: [Blanc/Lift/MemFacts.lean](../Blanc/Lift/MemFacts.lean)
- Canonical example: [Blanc/Lift/MemFacts.lean](../Blanc/Lift/MemFacts.lean) — `Memory.read_positionKey_58`
- Registered symbols: `declaration:_root_.Jaune.Memory.read_append`, `declaration:_root_.Jaune.Memory.read_positionKey_58`, `declaration:_root_.Jaune.Memory.wordAt_write_self`, `declaration:_root_.Jaune.Memory.AgreeOn`, `tactic:blanc_suggest`
- Review: `proof-infrastructure` on `2026-12-13`
