/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison of C⋆-submodule orthogonal complementability with Hilbert spaces ($`A = \mathbb{C}`)

When the coefficient C⋆-algebra is $`A = \mathbb{C}`, a complex inner product space $`E` is a
Hilbert C⋆-module over $`\mathbb{C}`, and {name}`TauCeti.CStarSubmodule.orthogonal` and
{name}`TauCeti.CStarSubmodule.IsOrthogonallyComplemented` agree with Mathlib's
{name}`Submodule.orthogonal`, {name}`Submodule.HasOrthogonalProjection`, and
{name}`Submodule.starProjection`.

## Main declarations

* {forward}`TauCeti.CStarSubmodule.toSubmodule_orthogonal_complex`:
  $`\operatorname{toSubmodule}(\operatorname{orthogonal}(F)) = \operatorname{toSubmodule}(F)^{\perp}`.
* {forward}`TauCeti.CStarSubmodule.isOrthogonallyComplemented_complex_iff`:
  $`\operatorname{IsOrthogonallyComplemented}(F) \iff \operatorname{HasOrthogonalProjection}(\operatorname{toSubmodule}(F))`.
* {forward}`TauCeti.CStarSubmodule.isOrthogonallyComplemented_of_isClosed_complex`: every closed
  complex submodule of a complete inner product space is orthogonally complemented.
* {forward}`TauCeti.CStarSubmodule.starProjection_complex`: agreement of
  {name (full := TauCeti.CStarSubmodule.IsOrthogonallyComplemented.starProjection)}`IsOrthogonallyComplemented.starProjection`
  with {name}`Submodule.starProjection`.
* {forward}`Submodule.toSubmodule_orthogonal_toCStarSubmodule_complex` and
  {forward}`Submodule.isOrthogonallyComplemented_toCStarSubmodule_complex_iff`: the same comparisons
  for a $`\mathbb{C}`-submodule of $`E` viewed via {name}`Submodule.toCStarSubmodule`.

## References

* E. Christopher Lance, _Hilbert C⋆-Modules: A Toolkit for Operator Algebraists_, Chapter 1 and
  Chapter 3.
* Iain Raeburn and Dana P. Williams, _Morita Equivalence and Continuous-Trace C⋆-Algebras_,
  Chapter 2.
-/

public section

namespace TauCeti.CStarSubmodule

section ComplexComparison

open ComplexOrder
open scoped WithCStarModule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Over $`A = \mathbb{C}`, {name}`CStarSubmodule.orthogonal` agrees with Mathlib's
{name}`Submodule.orthogonal`. -/
theorem toSubmodule_orthogonal_complex (F : CStarSubmodule ℂ E) :
    F.orthogonal.toSubmodule = F.toSubmoduleᗮ := by
  ext y
  simp [Submodule.mem_orthogonal]

/-- Over $`A = \mathbb{C}`, orthogonal complementability of a C⋆-submodule agrees with Mathlib's
{name}`Submodule.HasOrthogonalProjection`. -/
theorem isOrthogonallyComplemented_complex_iff (F : CStarSubmodule ℂ E) :
    F.IsOrthogonallyComplemented ↔ F.toSubmodule.HasOrthogonalProjection := by
  rw [isOrthogonallyComplemented_iff_exists_add]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := h x
    refine ⟨y, hy, ?_⟩
    rw [add_sub_cancel_left, ← toSubmodule_orthogonal_complex]
    exact hz
  · intro h x
    obtain ⟨y, hy, hsub⟩ := h.exists_orthogonal x
    refine ⟨y, hy, x - y, ?_, add_sub_cancel _ _⟩
    rw [← mem_toSubmodule, toSubmodule_orthogonal_complex]
    exact hsub

/-- Over $`A = \mathbb{C}` in a complete inner product space, every closed submodule is orthogonally
complemented. -/
theorem isOrthogonallyComplemented_of_isClosed_complex [CompleteSpace E] (F : CStarSubmodule ℂ E)
    (hF : IsClosed (F : Set E)) : F.IsOrthogonallyComplemented := by
  have _ : CompleteSpace F.toSubmodule := hF.completeSpace_coe
  exact (isOrthogonallyComplemented_complex_iff F).mpr inferInstance

/-- Over $`A = \mathbb{C}`, {name}`IsOrthogonallyComplemented.starProjection` agrees with Mathlib's
{name}`Submodule.starProjection`. -/
theorem starProjection_complex (F : CStarSubmodule ℂ E) [F.toSubmodule.HasOrthogonalProjection] :
    ((isOrthogonallyComplemented_complex_iff F).mpr inferInstance).starProjection =
      F.toSubmodule.starProjection := by
  ext x
  refine ((isOrthogonallyComplemented_complex_iff F).mpr
    inferInstance).eq_starProjection_of_mem_orthogonal
    (F.toSubmodule.starProjection_apply_mem x) ?_
  rw [← mem_toSubmodule, toSubmodule_orthogonal_complex]
  exact F.toSubmodule.sub_starProjection_mem_orthogonal x

end ComplexComparison

end TauCeti.CStarSubmodule

namespace Submodule

open ComplexOrder TauCeti.CStarSubmodule
open scoped WithCStarModule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Over $`A = \mathbb{C}`, the orthogonal complement of a {lean}`Submodule ℂ E` viewed as a
$`\operatorname{CStarSubmodule}(\mathbb{C}, E)` agrees with Mathlib's {name}`Submodule.orthogonal`.
-/
theorem toSubmodule_orthogonal_toCStarSubmodule_complex (K : Submodule ℂ E) :
    K.toCStarSubmodule.orthogonal.toSubmodule = Kᗮ := by
  rw [toSubmodule_orthogonal_complex, Submodule.toSubmodule_toCStarSubmodule,
    Submodule.restrictScalars_self]

/-- Over $`A = \mathbb{C}`, a {lean}`Submodule ℂ E` is orthogonally complemented as a
$`\operatorname{CStarSubmodule}(\mathbb{C}, E)` if and only if it satisfies
{name}`Submodule.HasOrthogonalProjection`. -/
theorem isOrthogonallyComplemented_toCStarSubmodule_complex_iff (K : Submodule ℂ E) :
    K.toCStarSubmodule.IsOrthogonallyComplemented ↔ K.HasOrthogonalProjection := by
  rw [isOrthogonallyComplemented_complex_iff, Submodule.toSubmodule_toCStarSubmodule,
    Submodule.restrictScalars_self]

end Submodule
