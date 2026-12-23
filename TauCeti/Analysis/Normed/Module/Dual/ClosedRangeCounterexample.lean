/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Lp.Finsupp
public import TauCeti.Analysis.Normed.Module.Dual.Submodule

set_option doc.verso true

/-!
# An incomplete-domain counterexample to the closed-range theorem

{name}`lp.finiteSupport` (with scalars 𝕜, index type ℕ, coordinates in 𝕜 and exponent $`2`) is the
submodule of finitely supported sequences in native {name}`lp` at exponent two. Its subtype norm is
the inherited ℓ² norm, rather than the usual ℓ¹ norm on {name}`Finsupp`. Its inclusion has dense
range ({name}`lp.dense_finiteSupport`), while the geometric sequence with coordinates $`2^{-n}` lies
outside that range. The submodule is consequently neither closed nor complete.

The adjoint of the inclusion is nevertheless surjective: this is the existing restriction
theorem {name}`Submodule.surjective_precomp_subtypeL`. Thus completeness of the domain is necessary
for the implication from closed adjoint range to closed operator range.

The dual restriction result uses the Hahn–Banach extension theorem.
-/

public section

open Function Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The geometric sequence $`2^{-n}`, considered as an element of $`\mathcal{l}^2`. -/
private noncomputable def geometricL2 : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ⟨fun n ↦ ((2 : 𝕜)⁻¹) ^ n, by
    apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
    apply memℓp_gen
    simpa [norm_pow, norm_inv] using summable_geometric_two⟩

/-- The geometric sequence has infinite support, so the finite-support submodule is proper. -/
private theorem geometricL2_not_mem_finiteSupport : geometricL2 𝕜 ∉ lp.finiteSupport 𝕜 ℕ 𝕜 2 := by
  rw [lp.mem_finiteSupport]
  simpa [HasFiniteSupport, support, geometricL2] using (Set.infinite_univ (α := ℕ))

/-- The finite-support submodule of $`\mathcal{l}^2` is not closed. -/
theorem not_isClosed_finiteSupport_two :
    ¬ IsClosed (lp.finiteSupport 𝕜 ℕ 𝕜 2 : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  intro h
  apply geometricL2_not_mem_finiteSupport 𝕜
  have hx := lp.dense_finiteSupport (𝕜 := 𝕜) (by norm_num) (geometricL2 𝕜)
  rwa [h.closure_eq] at hx

/-- The inherited ℓ² norm does not make the finite-support submodule complete. -/
theorem not_completeSpace_finiteSupport_two : ¬ CompleteSpace (lp.finiteSupport 𝕜 ℕ 𝕜 2) := by
  intro h
  apply not_isClosed_finiteSupport_two 𝕜
  exact (completeSpace_coe_iff_isComplete.mp h).isClosed

end TauCeti
