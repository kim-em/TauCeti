/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

set_option doc.verso true

/-!
# Continuity of the algebra norm

The norm of an algebra is continuous when the algebra carries the module topology over a
topological base ring. This applies to finite extensions of completed fields and supplies
the local continuity input for adelic norm maps.

The topology on the algebra is specified by {name}`IsModuleTopology` (for $`R` acting on $`S`); no
freeness, finiteness or nontriviality assumption is needed. Alternatively, the algebra may be a
finite-dimensional Hausdorff vector space over a complete normed field $`\mathbb{k}` acting through
the base, as for a finite extension of intermediate fields of a normed field over $`\mathbb{Q}_p`.
-/

public section

namespace TauCeti

/-- The norm of an algebra with the module topology is continuous.

No freeness or finiteness assumption is needed: without a finite basis, {name}`Algebra.norm` is
identically $`1`. -/
@[continuity, fun_prop]
theorem continuous_algebraNorm (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
    [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S] [IsModuleTopology R S] :
    Continuous (Algebra.norm R : S → R) := by
  classical
  by_cases h : ∃ s : Finset S, Nonempty (Module.Basis s R S)
  · obtain ⟨s, ⟨b⟩⟩ := h
    -- Left multiplication is linear in the algebra element and the determinant is continuous.
    exact (IsModuleTopology.continuous_of_linearMap
      (Algebra.leftMulMatrix b).toLinearMap).matrix_det.congr fun x ↦
        (Algebra.norm_eq_matrix_det b x).symm
  · exact continuous_const.congr fun x ↦ (Algebra.norm_eq_one_of_not_exists_basis R h x).symm

/-- The norm of an {lean}`R`-algebra {lean}`S` is continuous when {lean}`S` is a finite-dimensional
Hausdorff topological vector space over a complete nontrivially normed field {lean}`𝕜` acting
through {lean}`R`.

The base {lean}`R` need not be finite-dimensional over {lean}`𝕜`, and no topology on {lean}`S` over
{lean}`R` is required: this applies to a finite extension of fields both containing {lean}`𝕜`, each
with the topology induced from a common normed field. -/
theorem continuous_algebraNorm_of_isScalarTower (𝕜 R S : Type*)
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CommRing R] [Ring S] [Algebra R S]
    [Algebra 𝕜 R] [Algebra 𝕜 S] [IsScalarTower 𝕜 R S]
    [TopologicalSpace R] [IsTopologicalRing R] [ContinuousSMul 𝕜 R]
    [TopologicalSpace S] [IsTopologicalAddGroup S] [ContinuousSMul 𝕜 S] [T2Space S]
    [FiniteDimensional 𝕜 S] : Continuous (Algebra.norm R : S → R) := by
  classical
  by_cases h : ∃ s : Finset S, Nonempty (Module.Basis s R S)
  · obtain ⟨s, ⟨b⟩⟩ := h
    -- Left multiplication is `𝕜`-linear on the finite-dimensional space `S`.
    exact ((Algebra.leftMulMatrix b).toLinearMap.restrictScalars 𝕜).continuous_of_finiteDimensional
      |>.matrix_det.congr fun x ↦ (Algebra.norm_eq_matrix_det b x).symm
  · exact continuous_const.congr fun x ↦ (Algebra.norm_eq_one_of_not_exists_basis R h x).symm

/-- The norm of a finite-dimensional Hausdorff topological vector space carrying an algebra
structure over a complete nontrivially normed field is continuous. -/
@[continuity, fun_prop]
theorem continuous_algebraNorm_of_finiteDimensional (𝕜 E : Type*)
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Ring E] [Algebra 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    [FiniteDimensional 𝕜 E] : Continuous (Algebra.norm 𝕜 : E → 𝕜) :=
  continuous_algebraNorm_of_isScalarTower 𝕜 𝕜 E

end TauCeti
