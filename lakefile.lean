import Lake
open Lake DSL

-- Lean v4.37.0-rc2 stack. verso-run `main` and VersoBlueprint `v4.37.0` agree on VIR
-- and Rosetta; Verso and Cast resolve to verso-run's newer pins, which need the SubVerso
-- pinned here. Mathlib v4.37.0-rc2 agrees on Plausible and ProofWidgets.
require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint" @ "4310f313af3a10c9925c35a2174d62cbb2ff5f9a"
require verso_run from git "https://github.com/ejgallego/verso-run" @ "920b955a5607f75829c2c9a7646c49eb23696109"
require subverso from git "https://github.com/leanprover/subverso" @ "c0ab2360a335e07b4946d70f641e9c23fbbf3ab0"
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "0c200c9b54fe785fbaeea52be8f47c60245788bc"

package «verso-fourier» where
  leanOptions := #[⟨`weak.verso.blueprint.project, "VersoFourier"⟩,
    ⟨`weak.verso.blueprint.policies, "[{\"kind\":\"formalization\",\"sourceOrigin\":\"VersoFourier\",\"sourceFormat\":\"verso\",\"targetOrigin\":\"VersoFourier\",\"targetFormat\":\"lean\"}]"⟩]

/-- The formal layer: Mathlib definitions and proofs, tagged with `@[blueprint]`. -/
lean_lib FourierFormal where
  srcDir := "formal"
  roots := #[`FourierFormal]
  globs := #[.andSubmodules `FourierFormal]
  requiresModuleSystem := false

/-- The runnable chapter: plots computed by Lean in the reader's browser. -/
lean_lib FourierComputed where
  srcDir := "computed"
  roots := #[`FourierComputed]
  requiresModuleSystem := true

/-- The runtime and program bundle for the runnable chapter. -/
lean_lib FourierResources where
  srcDir := "resources"
  roots := #[`FourierResources]
  needs := #[`+FourierComputed:virResourcePack]

/-- The Blueprint: chapters, nodes, and their Lean and Rust realizations. -/
@[default_target]
lean_lib VersoFourier where
  srcDir := "blueprint"
  roots := #[`VersoFourier]
  globs := #[.andSubmodules `VersoFourier]
  requiresModuleSystem := false
