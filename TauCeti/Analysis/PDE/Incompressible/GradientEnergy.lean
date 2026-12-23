/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.SkewAdjoint
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
public import TauCeti.Analysis.PDE.Incompressible.Vorticity.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The gradient energy of a solenoidal field in dimensions two and three

Let $`u \in L^2(E; E)` be solenoidal on the whole space, with a weak derivative $`U \in L^2`. The
gradient energy of $`u` is half the squared $`L^2` norm of its vorticity tensor
$`\Omega = U - U^\dagger`
({name}`TauCeti.IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two`), with
pointwise Hilbert–Schmidt norms. In dimensions two and three the vorticity tensor is described by a
scalar or by a vector, and the identity takes its classical forms:

* In an oriented plane, $`\Omega = \omega J` for the scalar vorticity
  $`\omega = \partial_1 u_2 - \partial_2 u_1`, where $`J` is the quarter turn, and
  $`\|\nabla u\|_2 = \|\omega\|_2`
  ({forward}`TauCeti.IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_integral_sq`). Such an
  $`\omega` always exists: $`\Omega = -(\operatorname{trace}(J(U)))(J)`
  ({name}`Orientation.sub_adjoint_eq_neg_trace_smul_rightAngleRotation`).
* In $`\mathbb{R}^3`, $`\Omega h = \omega \times h` for the vorticity vector
  $`\omega = \operatorname{curl}(u)`, and $`\|\nabla u\|_2 = \|\operatorname{curl}(u)\|_2`
  ({forward}`TauCeti.IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_integral_norm_sq`). Such an
  $`\omega` always exists: its coordinates are the differences of opposite entries of $`U`
  ({name}`TauCeti.sub_adjoint_apply_eq_euclideanCrossProduct`).

These are the identities $`\|\nabla u\|_2 = \|\omega\|_2` and
$`\|\nabla u\|_2 = \|\operatorname{curl}(u)\|_2` on $`H^1_{\sigma}`, stated for
$`u \in \operatorname{SolenoidalW1p}(E, 2, \mu)` with these canonical vorticities in
{forward}`TauCeti.SolenoidalW1p.integral_sq_hilbertSchmidtNorm_weakFDeriv_eq_integral_sq` and
{forward}`TauCeti.SolenoidalW1p.integral_sq_hilbertSchmidtNorm_weakFDeriv_eq_integral_norm_sq`. Both
fail without $`\operatorname{div}(u) = 0`: a gradient field has no vorticity.

## References

* A. J. Majda, A. L. Bertozzi, _Vorticity and Incompressible Flow_, Cambridge University Press,
  2002, Section 1.3.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations*, American Mathematical Society, 2022, Section 1.3.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap Module

section Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → E}
  {U : E → E →L[ℝ] E}

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- *The gradient energy of a solenoidal field in the plane is its enstrophy.* Let {lean}`E` be an
oriented plane with quarter turn $`J`, and let $`u \in L^2(E; E)` be solenoidal with a weak
derivative $`U \in L^2` on the whole space. If $`U - U^\dagger = \omega J` almost everywhere, that
is, {lean}`ω` is the scalar vorticity of {lean}`u`, then
$`\int \|U\|_{HS}^2 \, d\mu = \int \omega^2 \, d\mu` for every additive Haar measure {lean}`μ`. -/
theorem IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_integral_sq
    {o : Orientation ℝ E (Fin 2)} {ω : E → ℝ}
    (hdiv : IsSolenoidalOn μ ⊤ u) (hu : HasWeakFDerivOn μ ⊤ u U) (hu₂ : MemLp u 2 μ)
    (hU₂ : MemLp U 2 μ)
    (hω : ∀ᵐ x ∂μ, U x - adjoint (U x) = ω x • (o.rightAngleRotation : E →L[ℝ] E)) :
    ∫ x, (U x).hilbertSchmidtNorm ^ 2 ∂μ = ∫ x, ω x ^ 2 ∂μ := by
  rw [hdiv.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two hu hu₂ hU₂,
    integral_congr_ae (hω.mono fun x hx ↦ by
      rw [hx, o.sq_hilbertSchmidtNorm_smul_rightAngleRotation]), integral_const_mul]
  ring

namespace SolenoidalW1p

/-- *The gradient energy on $`H^1_{\sigma}` of an oriented plane is the enstrophy.* For
$`u \in H^1_{\sigma}(E)`, $`\int \|\nabla u\|_{HS}^2 \, d\mu = \int \omega^2 \, d\mu` for the weak
scalar vorticity $`\omega = -\operatorname{trace}(J \nabla u)` of {lean}`u`
({name}`Orientation.weakScalarVorticity`), where $`J` is the quarter turn of the orientation
{lean}`o`. -/
theorem integral_sq_hilbertSchmidtNorm_weakFDeriv_eq_integral_sq (o : Orientation ℝ E (Fin 2))
    (u : SolenoidalW1p E 2 μ) :
    ∫ x, (WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E 2 μ u) x).hilbertSchmidtNorm ^ 2 ∂μ =
      ∫ x, o.weakScalarVorticity (WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E 2 μ u)) x ^ 2 ∂μ :=
  (mem_solenoidalW1pSubmodule_iff_isSolenoidalOn.1 u.subtypeₗᵢ_mem)
    |>.integral_sq_hilbertSchmidtNorm_eq_integral_sq
      (WeakDerivStep.hasWeakFDerivOn_base_prev _ (subtypeₗᵢ E 2 μ u))
      (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)
      (.of_forall fun _ ↦ by
        rw [o.weakScalarVorticity_def, o.sub_adjoint_eq_neg_trace_smul_rightAngleRotation])

end SolenoidalW1p

end Plane

/-- *The gradient energy of a solenoidal field in $`\mathbb{R}^3` is the squared $`L^2` norm of its
curl.* Let $`u \in L^2(\mathbb{R}^3; \mathbb{R}^3)` be solenoidal with a weak derivative
$`U \in L^2` on the whole space. If $`(U - U^\dagger) h = \omega \times h` for every $`h`, almost
everywhere, that is, {lean}`ω` is the curl of {lean}`u`, then
$`\int \|U\|_{HS}^2 \, d\mu = \int \|\omega\|^2 \, d\mu` for every additive Haar measure {lean}`μ`.
-/
theorem IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_integral_norm_sq
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [μ.IsAddHaarMeasure]
    {u ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hdiv : IsSolenoidalOn μ ⊤ u) (hu : HasWeakFDerivOn μ ⊤ u U) (hu₂ : MemLp u 2 μ)
    (hU₂ : MemLp U 2 μ)
    (hω : ∀ᵐ x ∂μ, ∀ h, (U x - adjoint (U x)) h = euclideanCrossProduct (ω x) h) :
    ∫ x, (U x).hilbertSchmidtNorm ^ 2 ∂μ = ∫ x, ‖ω x‖ ^ 2 ∂μ := by
  rw [hdiv.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two hu hu₂ hU₂,
    integral_congr_ae (hω.mono fun x hx ↦
      sq_hilbertSchmidtNorm_eq_of_apply_eq_euclideanCrossProduct hx), integral_const_mul]
  ring

/-- *The gradient energy on $`H^1_{\sigma}(\mathbb{R}^3)` is the squared $`L^2` norm of the curl.*
For $`u \in H^1_{\sigma}(\mathbb{R}^3)`,
$`\int \|\nabla u\|_{HS}^2 \, d\mu = \int \|\operatorname{curl}(u)\|^2 \, d\mu`, where
$`\operatorname{curl}(u) = (\partial_1 u_2 - \partial_2 u_1, \partial_2 u_0 - \partial_0 u_2, \partial_0 u_1 - \partial_1 u_0)`
is read off the entries of the weak derivative $`\nabla u`. -/
theorem SolenoidalW1p.integral_sq_hilbertSchmidtNorm_weakFDeriv_eq_integral_norm_sq
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [μ.IsAddHaarMeasure]
    (u : SolenoidalW1p (EuclideanSpace ℝ (Fin 3)) 2 μ) :
    ∫ x, (WeakDerivStep.weakFDeriv _ (subtypeₗᵢ _ 2 μ u) x).hilbertSchmidtNorm ^ 2 ∂μ =
      ∫ x, ‖WithLp.toLp 2
        ![WeakDerivStep.weakFDeriv _ (subtypeₗᵢ _ 2 μ u) x (EuclideanSpace.single 1 1) 2 -
            WeakDerivStep.weakFDeriv _ (subtypeₗᵢ _ 2 μ u) x (EuclideanSpace.single 2 1) 1,
          WeakDerivStep.weakFDeriv _ (subtypeₗᵢ _ 2 μ u) x (EuclideanSpace.single 2 1) 0 -
            WeakDerivStep.weakFDeriv _ (subtypeₗᵢ _ 2 μ u) x (EuclideanSpace.single 0 1) 2,
          WeakDerivStep.weakFDeriv _ (subtypeₗᵢ _ 2 μ u) x (EuclideanSpace.single 0 1) 1 -
            WeakDerivStep.weakFDeriv _ (subtypeₗᵢ _ 2 μ u) x (EuclideanSpace.single 1 1) 0]‖ ^ 2
        ∂μ :=
  (mem_solenoidalW1pSubmodule_iff_isSolenoidalOn.1 u.subtypeₗᵢ_mem)
    |>.integral_sq_hilbertSchmidtNorm_eq_integral_norm_sq
      (WeakDerivStep.hasWeakFDerivOn_base_prev _ (subtypeₗᵢ _ 2 μ u))
      (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)
      (.of_forall fun _ ↦ sub_adjoint_apply_eq_euclideanCrossProduct _)

end TauCeti
