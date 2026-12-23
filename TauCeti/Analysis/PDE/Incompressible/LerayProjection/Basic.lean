/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Distribution.TestFunction.Gradient
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.PDE.Incompressible.Solenoidal
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leray projection on $`L^2`

The *Leray projection* $`\mathbb{P}` is the orthogonal projection of $`L^2(\mu; E)` onto the closed
subspace $`L^2_{\sigma}` of solenoidal fields ({name}`TauCeti.solenoidalLp` applied to E, 2 and μ),
the fields annihilating every test gradient. It removes from a velocity field its gradient part, and
is the operator through which the pressure is eliminated from the incompressible Navier–Stokes and
Euler equations.

The orthogonal complement of $`L^2_{\sigma}` is the closure in $`L^2(\mu; E)` of the gradients of
smooth compactly supported functions, which is {name}`TauCeti.wassersteinTangentSpace` of μ
({name}`TauCeti.orthogonal_solenoidalLp_two`). So every $`u \in L^2(\mu; E)` splits uniquely as
$`u = \mathbb{P}u + (u - \mathbb{P}u)`, with $`\mathbb{P}u` solenoidal and $`u - \mathbb{P}u` a
limit of test gradients: this is the abstract form of the *Helmholtz–Weyl decomposition*. For an
additive Haar measure, the limits of test gradients are exactly the square integrable weak gradients
({name (scope := "TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl")}`TauCeti.mem_orthogonal_solenoidalLp_two_iff`
in {module -checked}`TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl`).

## Main declarations

* {forward}`TauCeti.lerayProjection`: the Leray projection, as a continuous linear endomorphism of
  $`L^2(\mu; E)`.
* {forward}`TauCeti.range_lerayProjection` and {forward}`TauCeti.ker_lerayProjection`: its range is
  $`L^2_{\sigma}` and its kernel is the closure of the test gradients;
  {forward}`TauCeti.lerayProjection_eq_self_iff` and {forward}`TauCeti.lerayProjection_eq_zero_iff`
  are the pointwise forms.
* {forward}`TauCeti.lerayProjection_eq_iff`: the Helmholtz–Weyl decomposition is unique.
* {forward}`TauCeti.isStarProjection_lerayProjection`,
  {forward}`TauCeti.inner_lerayProjection_left_eq_right` and
  {forward}`TauCeti.norm_lerayProjection_le`: $`\mathbb{P}` is a self-adjoint idempotent of operator
  norm at most $`1`.
* {forward}`TauCeti.lerayProjection_toLp_gradient` and
  {forward}`TauCeti.lerayProjection_ambientToLp_gradientCLM`: $`\mathbb{P}` annihilates test
  gradients.
* {forward}`TauCeti.norm_sq_eq_norm_lerayProjection_sq_add_norm_sub_sq`: the Pythagorean identity
  $`\|u\|^2 = \|\mathbb{P}u\|^2 + \|u - \mathbb{P}u\|^2`.
* {forward}`TauCeti.solenoidalProjection`: the Leray projection with values in the subspace
  $`L^2_{\sigma}` ({forward}`TauCeti.coe_solenoidalProjection`).

## References

* T. Tao, _254A, Notes 1: Local well-posedness of the Navier–Stokes equations_, 2018,
  Exercise 17.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a
  modern review of Sur le mouvement d'un liquide visqueux emplissant l'espace*,
  arXiv:1708.09787, §2.1.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Gradient Distributions InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

variable (μ) in
/-- The *Leray projection* $`\mathbb{P}`: the orthogonal projection of $`L^2(\mu; E)` onto the
closed subspace of solenoidal fields. -/
def lerayProjection : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (solenoidalLp E 2 μ).toSubmodule.starProjection

theorem lerayProjection_def :
    lerayProjection μ = (solenoidalLp E 2 μ).toSubmodule.starProjection :=
  (rfl)

/-- The Leray projection of a field is solenoidal. -/
theorem lerayProjection_apply_mem (u : Lp E 2 μ) : lerayProjection μ u ∈ solenoidalLp E 2 μ :=
  (ClosedSubmodule.mem_toSubmodule_iff _ _).1 (Submodule.starProjection_apply_mem _ u)

/-- The gradient part $`u - \mathbb{P}u` of a field is a limit of test gradients. -/
@[simp]
theorem sub_lerayProjection_mem_wassersteinTangentSpace (u : Lp E 2 μ) :
    u - lerayProjection μ u ∈ wassersteinTangentSpace μ := by
  rw [← orthogonal_solenoidalLp_two]
  exact Submodule.sub_starProjection_mem_orthogonal u

/-- The range of the Leray projection is the space of solenoidal fields. -/
@[simp]
theorem range_lerayProjection :
    (lerayProjection μ).range = (solenoidalLp E 2 μ).toSubmodule :=
  Submodule.range_starProjection _

/-- The kernel of the Leray projection is the closure of the test gradients. -/
@[simp]
theorem ker_lerayProjection :
    (lerayProjection μ).ker = wassersteinTangentSpace μ := by
  rw [lerayProjection_def, Submodule.ker_starProjection, orthogonal_solenoidalLp_two]

/-- The Leray projection fixes exactly the solenoidal fields. -/
@[simp]
theorem lerayProjection_eq_self_iff {u : Lp E 2 μ} :
    lerayProjection μ u = u ↔ u ∈ solenoidalLp E 2 μ :=
  Submodule.starProjection_eq_self_iff.trans (ClosedSubmodule.mem_toSubmodule_iff _ _)

/-- The Leray projection annihilates exactly the limits of test gradients. -/
@[simp]
theorem lerayProjection_eq_zero_iff {u : Lp E 2 μ} :
    lerayProjection μ u = 0 ↔ u ∈ wassersteinTangentSpace μ := by
  rw [← ker_lerayProjection]
  exact LinearMap.mem_ker.symm

/-- *Uniqueness of the Helmholtz–Weyl decomposition.* A solenoidal field {lean}`v` is the Leray
projection of {lean}`u` exactly when $`u - v` is a limit of test gradients. -/
theorem lerayProjection_eq_iff {u v : Lp E 2 μ} (hv : v ∈ solenoidalLp E 2 μ) :
    lerayProjection μ u = v ↔ u - v ∈ wassersteinTangentSpace μ := by
  refine ⟨fun h ↦ h ▸ sub_lerayProjection_mem_wassersteinTangentSpace u, fun h ↦ ?_⟩
  rw [← orthogonal_solenoidalLp_two] at h
  exact Submodule.eq_starProjection_of_mem_orthogonal'
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hv) h (add_sub_cancel v u).symm

/-- The Leray projection annihilates the gradient of a smooth compactly supported function. -/
@[simp]
theorem lerayProjection_toLp_gradient {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hm : MemLp (∇ φ) 2 μ) : lerayProjection μ (hm.toLp (∇ φ)) = 0 :=
  lerayProjection_eq_zero_iff.2 (toLp_gradient_mem_wassersteinTangentSpace hφ hφc hm)

/-- The Leray projection annihilates the class in $`L^2` of a bundled test gradient. -/
@[simp]
theorem lerayProjection_ambientToLp_gradientCLM [BorelSpace E] {Ω : TopologicalSpace.Opens E}
    (φ : 𝓓(Ω, ℝ)) :
    lerayProjection μ (TestFunction.ambientToLp ℝ 2 μ (TestFunction.gradientCLM φ)) = 0 :=
  lerayProjection_eq_zero_iff.2 <| mem_wassersteinTangentSpace_of_ae_eq_gradient φ.contDiff
    φ.hasCompactSupport <| by
      simpa only [TestFunction.gradientCLM_apply] using
        TestFunction.coeFn_ambientToLp (TestFunction.gradientCLM φ)

/-- The Leray projection is idempotent. -/
@[simp]
theorem lerayProjection_lerayProjection (u : Lp E 2 μ) :
    lerayProjection μ (lerayProjection μ u) = lerayProjection μ u :=
  lerayProjection_eq_self_iff.2 (lerayProjection_apply_mem u)

/-- The Leray projection is a self-adjoint idempotent, that is, an orthogonal projection. -/
@[simp]
theorem isStarProjection_lerayProjection : IsStarProjection (lerayProjection μ) :=
  isStarProjection_starProjection

/-- *The Leray projection is self-adjoint*:
$`\langle \mathbb{P}u, v \rangle = \langle u, \mathbb{P}v \rangle`. -/
theorem inner_lerayProjection_left_eq_right (u v : Lp E 2 μ) :
    ⟪lerayProjection μ u, v⟫_ℝ = ⟪u, lerayProjection μ v⟫_ℝ :=
  Submodule.inner_starProjection_left_eq_right _ u v

/-- The Leray projection does not increase the $`L^2` norm. -/
theorem norm_lerayProjection_apply_le (u : Lp E 2 μ) : ‖lerayProjection μ u‖ ≤ ‖u‖ :=
  Submodule.norm_starProjection_apply_le _ u

/-- The Leray projection has operator norm at most $`1`. -/
theorem norm_lerayProjection_le : ‖lerayProjection μ‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

/-- *The Pythagorean identity of the Helmholtz–Weyl decomposition*:
$`\|u\|^2 = \|\mathbb{P}u\|^2 + \|u - \mathbb{P}u\|^2`. -/
theorem norm_sq_eq_norm_lerayProjection_sq_add_norm_sub_sq (u : Lp E 2 μ) :
    ‖u‖ ^ 2 = ‖lerayProjection μ u‖ ^ 2 + ‖u - lerayProjection μ u‖ ^ 2 := by
  rw [lerayProjection_def, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection u _

variable (μ) in
/-- The Leray projection with values in the subspace $`L^2_{\sigma}` of solenoidal fields. -/
def solenoidalProjection : Lp E 2 μ →L[ℝ] (solenoidalLp E 2 μ).toSubmodule :=
  (solenoidalLp E 2 μ).toSubmodule.orthogonalProjectionOnto

theorem solenoidalProjection_def :
    solenoidalProjection μ = (solenoidalLp E 2 μ).toSubmodule.orthogonalProjectionOnto :=
  (rfl)

/-- {name}`solenoidalProjection` is the Leray projection, with values in $`L^2_{\sigma}`. -/
@[simp]
theorem coe_solenoidalProjection (u : Lp E 2 μ) :
    (solenoidalProjection μ u : Lp E 2 μ) = lerayProjection μ u := by
  rw [solenoidalProjection_def, lerayProjection_def, Submodule.starProjection_apply]

end TauCeti
