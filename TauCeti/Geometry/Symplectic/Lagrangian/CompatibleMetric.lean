/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lagrangian subspaces for an orthogonal complex structure

Let $`J` be an orthogonal almost complex structure on a real inner product space $`V`, with
symplectic form $`\omega = \langle J \cdot, \cdot \rangle`
({name}`TauCeti.AlmostComplexStructure.symplecticForm`). The symplectic complement of a subspace
$`W` is the orthogonal complement of its image $`J(W)`, so in finite dimension $`W` is Lagrangian
exactly when $`W^\perp = J(W)`.

## Main declarations

* {forward}`TauCeti.AlmostComplexStructure.orthogonal_symplecticForm`: $`W^\omega = (J(W))^\perp`.
* {forward}`TauCeti.AlmostComplexStructure.isLagrangian_symplecticForm_iff_orthogonal_eq`: $`W` is
  Lagrangian exactly when $`W^\perp = J(W)`.
* {forward}`TauCeti.SymplecticForm.IsIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner`: if
  the inner product is the metric $`\omega(\cdot, J \cdot)`, an isotropic subspace $`L` of $`\omega`
  satisfies $`\langle J(u), v \rangle = 0` for $`u v \in L`.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 2.3 (Lagrangian subspaces and compatible complex structures).
-/

public section

namespace TauCeti.AlmostComplexStructure

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ)
include hJ

/-- For an orthogonal complex structure {lean}`J`, the symplectic complement of a subspace {lean}`W`
for $`\omega = \langle J \cdot, \cdot \rangle` is the orthogonal complement of its image $`J(W)`. -/
theorem orthogonal_symplecticForm (W : Submodule ℝ V) :
    (J.symplecticForm hJ).orthogonal W = (W.map J.toLinearMap)ᗮ := by
  ext x
  simp [SymplecticForm.mem_orthogonal_iff, Submodule.mem_orthogonal]

/-- For an orthogonal complex structure {lean}`J` on a finite-dimensional space, a subspace
{lean}`W` is Lagrangian for $`\omega = \langle J \cdot, \cdot \rangle` exactly when its orthogonal
complement is its image $`J(W)`. -/
theorem isLagrangian_symplecticForm_iff_orthogonal_eq [FiniteDimensional ℝ V] {W : Submodule ℝ V} :
    (J.symplecticForm hJ).IsLagrangian W ↔ Wᗮ = W.map J.toLinearMap := by
  rw [SymplecticForm.isLagrangian_iff, SymplecticForm.isIsotropic_iff_le,
    SymplecticForm.isCoisotropic_iff_le, and_comm, ← le_antisymm_iff,
    orthogonal_symplecticForm hJ]
  constructor
  · intro h
    rw [← Submodule.orthogonal_orthogonal (W.map J.toLinearMap), h]
  · intro h
    rw [← h, Submodule.orthogonal_orthogonal]

end TauCeti.AlmostComplexStructure

namespace TauCeti.SymplecticForm

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ω : SymplecticForm V}
  {J : AlmostComplexStructure V} {L : Submodule ℝ V}

/-- If the inner product of {lean}`V` is the metric $`\omega(\cdot, J \cdot)`, a subspace isotropic
for {lean}`ω` is isotropic for $`\langle J \cdot, \cdot \rangle`:
$`\langle J(u), v \rangle = \omega(u, v) = 0` for $`u v \in L`. -/
theorem IsIsotropic.inner_apply_left_eq_zero_of_apply_apply_eq_inner
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL : ω.IsIsotropic L) : ∀ u ∈ L, ∀ v ∈ L, ⟪J u, v⟫ = 0 :=
  fun u hu v hv ↦ by
    rw [inner_apply_left_eq_of_apply_apply_eq_inner hg]
    exact mem_orthogonal_iff.1 (isIsotropic_iff_le.1 hL hv) u hu

end TauCeti.SymplecticForm
