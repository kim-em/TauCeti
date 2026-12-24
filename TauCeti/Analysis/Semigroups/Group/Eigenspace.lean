/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.PhaseShift.Basic
import Mathlib.LinearAlgebra.FixedSubmodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Common fixed subspace and eigenspaces of a complex-linear C₀-group

For a complex-linear strongly continuous group $`U` on a complex normed space $`X`, the common fixed
subspace $`\{x \mid \forall t : \mathbb{R}, U(t, x) = x\}`
({forward (full := TauCeti.Semigroups.StronglyContinuousGroup.fixedSubmodule)}`fixedSubmodule`) and
the common eigenspace
$`\{x \mid \forall t : \mathbb{R}, U(t, x) = \exp(\omega \cdot t \cdot I) \cdot x\}`
({forward (full := TauCeti.Semigroups.StronglyContinuousGroup.eigenspace)}`eigenspace`) at any
angular frequency $`\omega : \mathbb{R}` are closed complex submodules;
{forward (full := TauCeti.Semigroups.StronglyContinuousGroup.eigenspace)}`eigenspace` at $`\omega`
is the fixed subspace of the phase shift
{name}`TauCeti.Semigroups.StronglyContinuousGroup.phaseShift` of $`U` with hU at $`ω`.

On a complete complex Hilbert space, both submodules admit orthogonal projections.

## Main definitions and results

* {forward}`TauCeti.Semigroups.StronglyContinuousGroup.fixedSubmodule`: the closed complex submodule
  of vectors fixed by $`U(t)` for every $`t : \mathbb{R}`.
* {forward}`TauCeti.Semigroups.StronglyContinuousGroup.eigenspace`: the closed complex submodule of
  vectors satisfying $`U(t, x) = \exp(\omega \cdot t \cdot I) \cdot x` for every $`t : \mathbb{R}`.
* {forward}`TauCeti.Semigroups.StronglyContinuousGroup.eigenspace_eq_fixedSubmodule_phaseShift`:
  {forward (full := TauCeti.Semigroups.StronglyContinuousGroup.eigenspace)}`eigenspace` at $`\omega`
  equals the common fixed subspace of $`\operatorname{phaseShift}(U, hU, \omega)`.
* {forward}`TauCeti.Semigroups.StronglyContinuousGroup.isClosed_fixedSubmodule` and
  {forward}`TauCeti.Semigroups.StronglyContinuousGroup.isClosed_eigenspace`: both submodules are
  closed.
* {forward}`TauCeti.Semigroups.StronglyContinuousGroup.hasOrthogonalProjection_fixedSubmodule` and
  {forward}`TauCeti.Semigroups.StronglyContinuousGroup.hasOrthogonalProjection_eigenspace`:
  orthogonal projection instances on a complete complex Hilbert space.
-/

public section

noncomputable section

namespace TauCeti.Semigroups.StronglyContinuousGroup

section FixedAndEigenspace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The complex submodule of vectors fixed by every operator $`U(t)` of a complex-linear C₀-group.
-/
def fixedSubmodule (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear) :
    Submodule ℂ X :=
  ⨅ t : ℝ, LinearMap.fixedSubmodule (U.complexLinearOperator hU t : X →ₗ[ℂ] X)

/-- Membership in {name}`fixedSubmodule` means being fixed by $`U(t)` at every real time $`t`. -/
@[simp]
theorem mem_fixedSubmodule_iff (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (x : X) :
    x ∈ U.fixedSubmodule hU ↔ ∀ t : ℝ, U t x = x := by
  simp [fixedSubmodule, LinearMap.mem_fixedSubmodule_iff]

/-- The common fixed subspace of a complex-linear C₀-group is closed. -/
theorem isClosed_fixedSubmodule (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) :
    IsClosed (U.fixedSubmodule hU : Set X) := by
  have hcar : (U.fixedSubmodule hU : Set X) = ⋂ t : ℝ, {x : X | U t x = x} := by
    ext x
    simp
  rw [hcar]
  exact isClosed_iInter fun t ↦ isClosed_eq (U t).continuous continuous_id

/-- The common eigenspace at angular frequency $`\omega : \mathbb{R}` of a complex-linear C₀-group:
the complex submodule of vectors satisfying $`U(t, x) = \exp(\omega \cdot t \cdot I) \cdot x` for
every $`t : \mathbb{R}`. -/
def eigenspace (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear) (ω : ℝ) :
    Submodule ℂ X :=
  (U.phaseShift hU ω).fixedSubmodule (U.isComplexLinear_phaseShift hU ω)

/-- The common eigenspace at frequency {lean}`ω` is the common fixed subspace of the phase-shifted
group {lean}`U.phaseShift hU ω`. -/
theorem eigenspace_eq_fixedSubmodule_phaseShift (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω : ℝ) :
    U.eigenspace hU ω =
      (U.phaseShift hU ω).fixedSubmodule (U.isComplexLinear_phaseShift hU ω) := by
  rw [eigenspace]

/-- Membership in {name}`eigenspace` at frequency {lean}`ω` means
$`U(t, x) = \exp(\omega \cdot t \cdot I) \cdot x` for every $`t : \mathbb{R}`. -/
@[simp]
theorem mem_eigenspace_iff (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω : ℝ) (x : X) :
    x ∈ U.eigenspace hU ω ↔ ∀ t : ℝ, U t x = Complex.exp (ω * t * Complex.I) • x := by
  rw [eigenspace_eq_fixedSubmodule_phaseShift, mem_fixedSubmodule_iff]
  refine forall_congr' fun t ↦ ?_
  rw [phaseShift_apply_apply, neg_mul, Complex.exp_neg, inv_smul_eq_iff₀ (Complex.exp_ne_zero _)]

/-- The common eigenspace at frequency $`0` is the common fixed subspace. -/
@[simp]
theorem eigenspace_zero (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear) :
    U.eigenspace hU 0 = U.fixedSubmodule hU := by
  ext x
  simp

/-- The common eigenspace at any angular frequency {lean}`ω` is closed. -/
theorem isClosed_eigenspace (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω : ℝ) :
    IsClosed (U.eigenspace hU ω : Set X) :=
  isClosed_fixedSubmodule _ _

end FixedAndEigenspace

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The common fixed subspace of a complex-linear C₀-group on a complete complex Hilbert space
admits an orthogonal projection. -/
instance hasOrthogonalProjection_fixedSubmodule [CompleteSpace H] (U : StronglyContinuousGroup H)
    (hU : U.toSemigroup.IsComplexLinear) : (U.fixedSubmodule hU).HasOrthogonalProjection :=
  have := (U.isClosed_fixedSubmodule hU).completeSpace_coe
  inferInstance

/-- The common eigenspace at frequency {lean}`ω` of a complex-linear C₀-group on a complete complex
Hilbert space admits an orthogonal projection. -/
instance hasOrthogonalProjection_eigenspace [CompleteSpace H] (U : StronglyContinuousGroup H)
    (hU : U.toSemigroup.IsComplexLinear) (ω : ℝ) :
    (U.eigenspace hU ω).HasOrthogonalProjection :=
  hasOrthogonalProjection_fixedSubmodule (U.phaseShift hU ω) (U.isComplexLinear_phaseShift hU ω)

end Projection

end TauCeti.Semigroups.StronglyContinuousGroup

end
