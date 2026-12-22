/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Determinant
public import TauCeti.Algebra.Module.ZLattice.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# Intersecting a lattice with the orthogonal complement of a rational subspace

Let $`\Delta` be a discrete full lattice in a finite-dimensional real inner product space $`E` and
$`W` a real subspace that is rational for $`\Delta`, meaning that $`\Delta \cap W` spans $`W`. Write
$`\pi : E \to W^\perp` for the orthogonal projection. The dual of $`\pi(\Delta)` taken inside
$`W^\perp` is $`\Delta^\vee \cap W^\perp` ({name}`ZLattice.dual_map_orthogonalProjectionOnto`), and
$`\pi(\Delta)` is a full lattice in $`W^\perp` of covolume
$`\operatorname{covolume}(\Delta) / \operatorname{covolume}(\Delta \cap W)`
({name}`ZLattice.covolume_map_orthogonalProjectionOnto`). Taking duals, $`\Delta^\vee \cap W^\perp`
is a full lattice in $`W^\perp` ({forward}`ZLattice.isZLattice_comap_dual_orthogonal`) of covolume
$`\operatorname{covolume}(\Delta \cap W) / \operatorname{covolume}(\Delta)`
({forward}`ZLattice.covolume_comap_dual_orthogonal`), every covolume being taken for the volume of
the inner product of $`E`, $`W` or $`W^\perp`.

For a unimodular lattice, $`\Delta^\vee = \Delta` and $`\operatorname{covolume}(\Delta) = 1`. Then
$`W^\perp` is again rational for $`\Delta`
({forward}`ZLattice.IsUnimodular.span_comap_orthogonal_eq_top`), and the two primitive intersections
$`\Delta \cap W` and $`\Delta \cap W^\perp` have the same covolume
({forward}`ZLattice.IsUnimodular.covolume_comap_orthogonal`). In particular this holds for
$`\Delta = \mathbb{Z}^n`, the $`\mathbb{Z}`-span of an orthonormal basis
({name}`ZLattice.isUnimodular_span_orthonormalBasis`): for the line $`W = \mathbb{R} (1, 2)` in
$`\mathbb{R}^2` both $`\mathbb{Z} (1, 2)` and $`\mathbb{Z} (2, -1)` have covolume $`\sqrt{5}`.
Self-duality cannot be weakened to covolume one: for
$`\Delta = \mathbb{Z} (2, 0) \oplus \mathbb{Z} (0, 1/2)` and $`W = \mathbb{R} (1, 0)` the two
intersections have covolumes $`2` and $`1/2`.

## Main statements

* {forward}`ZLattice.isZLattice_comap_dual_orthogonal`: if $`\Delta \cap W` spans $`W`, then
  $`\Delta^\vee \cap W^\perp` is a full lattice in $`W^\perp`.
* {forward}`ZLattice.covolume_comap_dual_orthogonal`: if $`\Delta \cap W` spans $`W`, then
  $`\operatorname{covolume}(\Delta^\vee \cap W^\perp) = \operatorname{covolume}(\Delta \cap W) / \operatorname{covolume}(\Delta)`.
* {forward}`ZLattice.IsUnimodular.span_comap_orthogonal_eq_top`: for unimodular $`\Delta`, if
  $`\Delta \cap W` spans $`W`, then $`\Delta \cap W^\perp` spans $`W^\perp`.
* {forward}`ZLattice.IsUnimodular.covolume_comap_orthogonal`: for unimodular $`\Delta`, if
  $`\Delta \cap W` spans $`W`, then
  $`\operatorname{covolume}(\Delta \cap W^\perp) = \operatorname{covolume}(\Delta \cap W)`.

## References

* T. Horesh and Y. Karasik, _Equidistribution of primitive lattices in ℝⁿ_, Q. J. Math. 74
  (2023), 1253–1294, Corollary A.2, p. 1285, Proposition B.5 and Corollary B.6, p. 1291.
-/

public section

open MeasureTheory Module Submodule

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Δ : Submodule ℤ E} {W : Submodule ℝ E}

section Dual

variable [DiscreteTopology Δ] [IsZLattice ℝ Δ]

/-- If the intersection of a full lattice {lean}`Δ` with a real subspace {lean}`W` spans {lean}`W`,
the dual lattice {lean}`Δ^∨` meets {lean}`Wᗮ` in a full lattice of {lean}`Wᗮ`: the dual, taken
inside {lean}`Wᗮ`, of the projection of {lean}`Δ` to {lean}`Wᗮ`. -/
theorem isZLattice_comap_dual_orthogonal
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    IsZLattice ℝ (ZLattice.comap ℝ (dual Δ) Wᗮ.subtype) := by
  have := discreteTopology_map_orthogonalProjectionOnto hL
  have := isZLattice_map_orthogonalProjectionOnto hL
  refine ⟨?_⟩
  rw [← dual_map_orthogonalProjectionOnto]
  exact IsZLattice.span_top

variable [MeasurableSpace E] [BorelSpace E]

/-- *The covolume of the dual lattice in the orthogonal complement.* If the intersection of a full
lattice {lean}`Δ` with a real subspace {lean}`W` spans {lean}`W`, then $`\Delta^\vee \cap W^\perp`
has covolume $`\operatorname{covolume}(\Delta \cap W) / \operatorname{covolume}(\Delta)`, each
covolume being taken for the volume of the inner product of {lean}`E`, {lean}`W` or {lean}`Wᗮ`. -/
theorem covolume_comap_dual_orthogonal
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    covolume (ZLattice.comap ℝ (dual Δ) Wᗮ.subtype) =
      covolume (ZLattice.comap ℝ Δ W.subtype) / covolume Δ := by
  have := discreteTopology_map_orthogonalProjectionOnto hL
  have := isZLattice_map_orthogonalProjectionOnto hL
  rw [← dual_map_orthogonalProjectionOnto, covolume_dual, covolume_map_orthogonalProjectionOnto hL,
    inv_div]

end Dual

section Unimodular

/-- For a unimodular lattice {lean}`Δ`, if $`\Delta \cap W` spans the real subspace {lean}`W`, then
$`\Delta \cap W^\perp` spans {lean}`Wᗮ`: the primitive intersection $`\Delta \cap W^\perp` is a full
lattice in {lean}`Wᗮ`. -/
theorem IsUnimodular.span_comap_orthogonal_eq_top (h : IsUnimodular Δ)
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    span ℝ (ZLattice.comap ℝ Δ Wᗮ.subtype : Set Wᗮ) = ⊤ := by
  have := h.isIntegral.discreteTopology
  have : IsZLattice ℝ Δ := ⟨h.span_eq_top⟩
  have := isZLattice_comap_dual_orthogonal hL
  rw [← h.dual_eq]
  exact IsZLattice.span_top

variable [MeasurableSpace E] [BorelSpace E]

/-- *The primitive orthogonal intersections have equal covolumes.* For a unimodular lattice
{lean}`Δ` and a real subspace {lean}`W` such that $`\Delta \cap W` spans {lean}`W`, the
intersections $`\Delta \cap W^\perp` and $`\Delta \cap W` have the same covolume, each for the
volume of the inner product of {lean}`Wᗮ` or {lean}`W`. -/
theorem IsUnimodular.covolume_comap_orthogonal (h : IsUnimodular Δ)
    (hL : span ℝ (ZLattice.comap ℝ Δ W.subtype : Set W) = ⊤) :
    covolume (ZLattice.comap ℝ Δ Wᗮ.subtype) = covolume (ZLattice.comap ℝ Δ W.subtype) := by
  have := h.isIntegral.discreteTopology
  have : IsZLattice ℝ Δ := ⟨h.span_eq_top⟩
  conv_lhs => rw [← h.dual_eq]
  rw [covolume_comap_dual_orthogonal hL, h.covolume_eq_one, div_one]

end Unimodular

end ZLattice
