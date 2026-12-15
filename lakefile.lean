import Lake
open Lake DSL

-- Lean v4.37.0-rc2 stack. verso-run `main` and VersoBlueprint `v4.37.0` agree on
-- Verso, VIR, Cast and Rosetta; Mathlib v4.37.0-rc2 agrees on Plausible and ProofWidgets.
require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint" @ "6586cbbf9d5bf5d3e9d9515232ceaf4f516b86d5"
require verso_run from git "https://github.com/ejgallego/verso-run" @ "f9951cdf5ca65fa42b9dae05e2de4a17ebf7f59e"
require subverso from git "https://github.com/leanprover/subverso" @ "afe54f502fc65cbb8a970a5fc76b64d1ca5a4c7e"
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
