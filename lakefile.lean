import Lake
open Lake DSL

package «blanc» where
  -- Mathlib is built for the module system and Blanc's files carry no `module` header.
  -- Without this, Lake warns on each such import and repeats the warning along every import path.
  allowNonModules := true
  enableArtifactCache := true
  restoreAllArtifacts := true
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩ -- pretty-prints `fun a ↦ b`
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

require jaune from git
  "https://github.com/skbaek/jaune.git" @ "fedfadb90b739ed411a5be1d15b8aed2b062983a"

/-- Blanc's library. `needs` builds the pinned Jaune's `Assurance` library first:
its `ExecutionAxioms` module pins the exact axiom sets of the canonical
execution layer Blanc imports (`#expect_axioms`, Jaune's from-scratch walker),
and its `AxiomAudit` module is the walker Blanc's own axiom gates import. Lake
builds no default target of a dependency, so without this Blanc's build would
never observe Jaune's audit. -/
@[default_target]
lean_lib «Blanc» where
  needs := #[`@jaune/Assurance]
lean_exe «blanc» where
  root := `Main

/-- One-file parser/InfoTree producer; execution requires host admission. -/
lean_exe «simpCollector» where
  root := `scripts.SimpCollector
  supportInterpreter := true
