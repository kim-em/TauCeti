/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Operator.Mixed
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import scripts.DocRoles

set_option doc.verso true

/-!
# The mixed Laplacian under a Poincaré–Friedrichs inequality

Let $`\Omega \subseteq \mathbb{R}^n` be open, let $`\Gamma` be a set disjoint from $`\Omega`,
typically a part of its boundary, and let $`-\Delta_{\Gamma}` be the mixed Laplacian, the
realization {name}`TauCeti.PDE.mixedOperator` applied to
{name (full := TauCeti.PDE.memLp_energyIntegrand_const_zero_zero)}`memLp_energyIntegrand_const_zero_zero`
at $`1` and to Γ on $`L^2(\Omega)` of $`-\Delta` with the Dirichlet condition on $`\Gamma` and the
Neumann condition on the rest of the boundary. This file studies $`-\Delta_{\Gamma}` when
$`H^1_{\Gamma}(\Omega)` satisfies a *Poincaré–Friedrichs inequality*

$`\|u\|_{L^2(\Omega)} \le P \|\nabla u\|_{L^2(\Omega)}` for every $`u \in H^1_{\Gamma}(\Omega)`.

Then the energy form $`\int_{\Omega} \nabla u \cdot \nabla v` is coercive on $`H^1_{\Gamma}(\Omega)`
with no shift ({forward}`TauCeti.PDE.isCoercive_mixedForm_laplacian_of_poincare`), and:

* every $`\kappa` with $`\kappa P^2 < 1`, in particular $`\kappa = 0`, is a resolvent point of
  $`-\Delta_{\Gamma}`
  ({forward}`TauCeti.PDE.mem_continuousResolventSet_mixedOperator_laplacian_of_poincare`), so
  $`-\Delta_{\Gamma}` is invertible; its inverse $`-R(0)` is the solution operator of the mixed
  problem $`-\Delta u = f`
  ({forward}`TauCeti.PDE.resolvent_mixedOperator_laplacian_zero_of_poincare`). This inverse is
  self-adjoint by
  {name (scope := "TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent")}`IsSelfAdjoint.isSelfAdjoint_resolvent`
  applied to {name}`TauCeti.PDE.isSelfAdjoint_mixedOperator_laplacian`, and it is compact when
  $`\Omega` has the Rellich property that the value map $`H^1(\Omega) \to L^2(\Omega)` is compact,
  by {name}`LinearPMap.HasCompactResolvent.isCompactOperator_resolvent` applied to
  {name}`TauCeti.PDE.hasCompactResolvent_mixedOperator_laplacian`;
* on a nonempty $`\Omega`, $`\lambda_1 = \|R(0)\|^{-1} = \|(-\Delta_{\Gamma})^{-1}\|^{-1}` is
  positive, it is the greatest $`C` with $`C \|u\|^2 \le \|\nabla u\|^2` on $`H^1_{\Gamma}(\Omega)`,
  and $`\sqrt{\|R(0)\|} = \lambda_1^{-1/2}` is the *optimal Poincaré–Friedrichs constant*, the least
  $`P` for which the inequality holds
  ({forward}`TauCeti.PDE.isLeast_sqrt_norm_resolvent_mixedOperator_laplacian_zero_of_poincare`);
* under the Rellich property $`\lambda_1` is the least point of the spectrum of $`-\Delta_{\Gamma}`
  ({forward}`TauCeti.PDE.isLeast_spectrum_mixedOperator_laplacian_of_poincare`), so the first mixed
  eigenvalue is the reciprocal of the square of the optimal Poincaré–Friedrichs constant.

On a bounded connected Lipschitz domain every hypothesis holds as soon as $`\Gamma` meets the
frontier in a set of positive surface measure: the Poincaré–Friedrichs inequality is
{name (full := TauCeti.W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain)}`W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain`
and the Rellich property is
{name (full := TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomain)}`W1p.isCompactOperator_value_of_isLipschitzDomain`,
both in the namespace TauCeti. The last section records the resulting statements. For
$`\Gamma = \partial\Omega` the mixed Laplacian is the Dirichlet Laplacian
({name}`TauCeti.PDE.mixedOperator_frontier`). Some condition on $`\Gamma` is needed: for
$`\Gamma = \emptyset` on a domain of finite measure the constants lie in $`H^1_{\Gamma}(\Omega)`
with zero gradient, so no Poincaré–Friedrichs inequality holds and $`0` is an eigenvalue of
$`-\Delta_{\Gamma}`.

## Main declarations

* {forward}`TauCeti.PDE.isCoercive_mixedForm_laplacian_of_poincare`: the energy form of $`-\Delta`
  is coercive on $`H^1_{\Gamma}(\Omega)`.
* {forward}`TauCeti.PDE.mem_continuousResolventSet_mixedOperator_laplacian_of_poincare`,
  {forward}`TauCeti.PDE.zero_mem_continuousResolventSet_mixedOperator_laplacian_of_poincare` and
  {forward}`TauCeti.PDE.resolvent_mixedOperator_laplacian_zero_of_poincare`: the spectrum lies in
  $`[P^{-2}, \infty)`, and the inverse of $`-\Delta_{\Gamma}` is the mixed solution operator.
* {forward}`TauCeti.PDE.one_le_mul_sq_of_mem_spectrum_mixedOperator_laplacian` and
  {forward}`TauCeti.PDE.pos_of_mem_spectrum_mixedOperator_laplacian_of_poincare`: every spectral
  value $`\kappa` has $`1 \le \kappa P^2`, so it is positive.
* {forward}`TauCeti.PDE.isLeast_inv_sqrt_of_isLeast_spectrum_mixedOperator_laplacian`: under the
  Rellich property, a positive least spectral value $`\lambda_1` gives the optimal
  Poincaré–Friedrichs constant $`\lambda_1^{-1/2}`, by the Rayleigh principle
  {name}`TauCeti.PDE.isGreatest_of_isLeast_spectrum_mixedOperator_laplacian`.
* {forward}`TauCeti.PDE.isGreatest_inv_norm_resolvent_mixedOperator_laplacian_zero_of_poincare`,
  {forward}`TauCeti.PDE.isLeast_sqrt_norm_resolvent_mixedOperator_laplacian_zero_of_poincare` and
  {forward}`TauCeti.PDE.isLeast_spectrum_mixedOperator_laplacian_of_poincare`:
  $`\lambda_1 = \|R(0)\|^{-1}` is the optimal Poincaré constant, the reciprocal square of the
  optimal Poincaré–Friedrichs constant and the least spectral value.
* (in the namespace TauCeti.PDE)
  {forward (full := TauCeti.PDE.exists_isLeast_poincare_and_isLeast_spectrum_mixedOperator_laplacian_of_isLipschitzDomain)}`exists_isLeast_poincare_and_isLeast_spectrum_mixedOperator_laplacian_of_isLipschitzDomain`:
  the first mixed eigenvalue on Lipschitz domains. The invertibility there is
  {name}`TauCeti.PDE.zero_mem_continuousResolventSet_mixedOperator_laplacian_of_isLipschitzDomain`,
  in {module}`TauCeti.Analysis.PDE.Spectrum.Operator.Mixed`.

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_, Theorem 9.31
  and its proof (the Dirichlet case, whose argument carries over to $`H^1_{\Gamma}(\Omega)`).
* S. Bauer, D. Pauly, M. Schomburg, *The Maxwell compactness property in bounded weak Lipschitz
  domains with mixed boundary conditions*, SIAM J. Math. Anal. 48 (2016), Theorem 4.8 (the
  Poincaré–Friedrichs inequality on $`H^1_{\Gamma}(\Omega)`).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Module Set TopologicalSpace
open scoped NNReal InnerProductSpace

attribute [local instance] W1pVanishingOn.instNormedAddCommGroup
  W1pVanishingOn.instInnerProductSpace

section Poincare

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}
  {P : ℝ}

/-- The unshifted mixed form of $`-\Delta` is the Dirichlet integral
$`\int_{\Omega} \nabla u \cdot \nabla v`. -/
private theorem mixedForm_laplacian_zero_apply (u v : W1pVanishingOn mu Omega 2 Γ) :
    mixedForm (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
      (1 : Matrix ι ι ℝ)) Γ 0 u v =
      ⟪W1p.gradient (u : W1p mu Omega 2), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ := by
  rw [mixedForm_apply, zero_mul, add_zero, energyFormH1_one_zero_zero_eq_inner]

/-- The unshifted mixed form of $`-\Delta` is symmetric. -/
private theorem mixedForm_laplacian_zero_comm (u v : W1pVanishingOn mu Omega 2 Γ) :
    mixedForm (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
      (1 : Matrix ι ι ℝ)) Γ 0 u v =
      mixedForm (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
        (1 : Matrix ι ι ℝ)) Γ 0 v u := by
  rw [mixedForm_laplacian_zero_apply, mixedForm_laplacian_zero_apply, real_inner_comm]

/-- *The Gårding inequality of $`-\Delta - \kappa` from a Poincaré–Friedrichs inequality.* If
$`\|u\| \le P \|\nabla u\|` on $`H^1_{\Gamma}(\Omega)` and $`0 \le \kappa`, then
$`\frac{1 - \kappa P^2}{P^2 + 1} \|v\|_{H^1}^2 \le \|\nabla v\|^2 - \kappa \|v\|^2` on
$`H^1_{\Gamma}(\Omega)`. -/
private theorem garding_of_poincare
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖)
    {kappa : ℝ} (hkappa : 0 ≤ kappa) (v : W1pVanishingOn mu Omega 2 Γ) :
    (1 - kappa * P ^ 2) / (P ^ 2 + 1) * ‖(v : W1p mu Omega 2)‖ ^ 2 ≤
      energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p mu Omega 2) (v : W1p mu Omega 2) +
        -kappa * ‖W1p.value (v : W1p mu Omega 2)‖ ^ 2 :=
  W1p.mul_norm_sq_le_of_gradient_sub_value_bound (A := 1) (B := kappa) (by linarith)
    (by rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]; linarith)
    (hP _ v.property)

/-- *The energy form of $`-\Delta` is coercive on $`H^1_{\Gamma}(\Omega)`* under a
Poincaré–Friedrichs inequality $`\|u\|_{L^2} \le P \|\nabla u\|_{L^2}` on $`H^1_{\Gamma}(\Omega)`,
with constant $`1 / (P^2 + 1)`: no shift by a multiple of the $`L^2` inner product is needed. -/
theorem isCoercive_mixedForm_laplacian_of_poincare
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    IsCoercive (mixedForm (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
      (1 : Matrix ι ι ℝ)) Γ 0) :=
  isCoercive_mixedForm _ (by positivity : (0 : ℝ) < 1 / (P ^ 2 + 1)) fun v ↦ by
    simpa using garding_of_poincare hP le_rfl v

/-- *The spectrum of the mixed Laplacian lies in $`[P^{-2}, \infty)`* under a Poincaré–Friedrichs
inequality $`\|u\|_{L^2} \le P \|\nabla u\|_{L^2}` on $`H^1_{\Gamma}(\Omega)`: every $`\kappa` with
$`\kappa P^2 < 1` is a resolvent point of $`-\Delta_{\Gamma}`. No compactness is needed. -/
theorem mem_continuousResolventSet_mixedOperator_laplacian_of_poincare (hΓ : Disjoint Γ Omega)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖)
    {kappa : ℝ} (hkappa : kappa * P ^ 2 < 1) :
    kappa ∈ (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
      (1 : Matrix ι ι ℝ)) Γ).continuousResolventSet := by
  rcases lt_or_ge kappa 0 with hneg | hnonneg
  · exact mem_continuousResolventSet_mixedOperator_laplacian_of_neg hΓ hneg
  have h := neg_mem_continuousResolventSet_mixedOperator
    (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega) (1 : Matrix ι ι ℝ)) hΓ
    (div_pos (sub_pos.2 hkappa) (by positivity)) (garding_of_poincare hP hnonneg)
  rwa [neg_neg] at h

/-- *The mixed Laplacian is invertible* under a Poincaré–Friedrichs inequality on
$`H^1_{\Gamma}(\Omega)`: $`0` is a resolvent point of $`-\Delta_{\Gamma}`. -/
theorem zero_mem_continuousResolventSet_mixedOperator_laplacian_of_poincare (hΓ : Disjoint Γ Omega)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    (0 : ℝ) ∈ (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
      (1 : Matrix ι ι ℝ)) Γ).continuousResolventSet :=
  mem_continuousResolventSet_mixedOperator_laplacian_of_poincare hΓ hP
    (by rw [zero_mul]; exact one_pos)

/-- *The spectrum of $`-\Delta_{\Gamma}` lies above $`1 / P^2`* under a Poincaré–Friedrichs
inequality $`\|u\|_{L^2} \le P \|\nabla u\|_{L^2}` on $`H^1_{\Gamma}(\Omega)`: every $`\kappa` in it
has $`1 \le \kappa P^2`. -/
theorem one_le_mul_sq_of_mem_spectrum_mixedOperator_laplacian (hΓ : Disjoint Γ Omega)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖)
    {kappa : ℝ} (hkappa : kappa ∈ (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu)
      (Omega := Omega) (1 : Matrix ι ι ℝ)) Γ).spectrum) :
    1 ≤ kappa * P ^ 2 :=
  not_lt.1 fun h ↦ (LinearPMap.mem_spectrum_iff _ _).1 hkappa
    (mem_continuousResolventSet_mixedOperator_laplacian_of_poincare hΓ hP h)

/-- *The spectrum of $`-\Delta_{\Gamma}` is positive* under a Poincaré–Friedrichs inequality
$`\|u\|_{L^2} \le P \|\nabla u\|_{L^2}` on $`H^1_{\Gamma}(\Omega)`. -/
theorem pos_of_mem_spectrum_mixedOperator_laplacian_of_poincare (hΓ : Disjoint Γ Omega)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖)
    {kappa : ℝ} (hkappa : kappa ∈ (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu)
      (Omega := Omega) (1 : Matrix ι ι ℝ)) Γ).spectrum) :
    0 < kappa := by
  have h := one_le_mul_sq_of_mem_spectrum_mixedOperator_laplacian hΓ hP hkappa
  by_contra hle
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (sq_nonneg P)]

/-- *The inverse of the mixed Laplacian is the mixed solution operator*: under a Poincaré–Friedrichs
inequality on $`H^1_{\Gamma}(\Omega)`, the resolvent of $`-\Delta_{\Gamma}` at $`0` is minus the
operator sending $`f` to the solution $`u \in H^1_{\Gamma}(\Omega)` of
$`\int_{\Omega} \nabla u \cdot \nabla v = \int_{\Omega} f v` for every
$`v \in H^1_{\Gamma}(\Omega)`. -/
theorem resolvent_mixedOperator_laplacian_zero_of_poincare (hΓ : Disjoint Γ Omega)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
      (1 : Matrix ι ι ℝ)) Γ).resolvent 0 =
      -mixedSolutionOperator _ Γ (isCoercive_mixedForm_laplacian_of_poincare hP) := by
  have h := resolvent_mixedOperator_neg _ hΓ (isCoercive_mixedForm_laplacian_of_poincare hP)
  rwa [neg_zero] at h

/-- The norm of the inverse of the mixed Laplacian is the norm of the mixed solution operator. -/
private theorem norm_resolvent_mixedOperator_laplacian_zero_of_poincare (hΓ : Disjoint Γ Omega)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    ‖(mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
      (1 : Matrix ι ι ℝ)) Γ).resolvent 0‖ =
      ‖(isCoercive_mixedForm_laplacian_of_poincare hP).formSolutionOperator
        (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ))‖ := by
  rw [resolvent_mixedOperator_laplacian_zero_of_poincare hΓ hP, norm_neg, mixedSolutionOperator_def]

/-- *$`\lambda_1 = \|(-\Delta_{\Gamma})^{-1}\|^{-1}` is positive* on a nonempty open set, under a
Poincaré–Friedrichs inequality on $`H^1_{\Gamma}(\Omega)`. Under the Rellich property $`\lambda_1`
is the least point of the spectrum, the first mixed eigenvalue
({forward}`TauCeti.PDE.isLeast_spectrum_mixedOperator_laplacian_of_poincare`). -/
theorem inv_norm_resolvent_mixedOperator_laplacian_zero_pos_of_poincare (hΓ : Disjoint Γ Omega)
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    0 < ‖(mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
      (1 : Matrix ι ι ℝ)) Γ).resolvent 0‖⁻¹ := by
  rw [norm_resolvent_mixedOperator_laplacian_zero_of_poincare hΓ hP, inv_pos, norm_pos_iff]
  exact (isCoercive_mixedForm_laplacian_of_poincare hP).formSolutionOperator_ne_zero
    (W1pVanishingOn.valueL_ne_zero hΓ hOmega)

/-- *$`\lambda_1 = \|(-\Delta_{\Gamma})^{-1}\|^{-1}` is the optimal Poincaré constant of the
Dirichlet integral*: under a Poincaré–Friedrichs inequality on $`H^1_{\Gamma}(\Omega)`, on a
nonempty open set, it is the greatest $`C` with
$`C \|u\|_{L^2(\Omega)}^2 \le \|\nabla u\|_{L^2(\Omega)}^2` for every $`u \in H^1_{\Gamma}(\Omega)`.
No compactness is needed. -/
theorem isGreatest_inv_norm_resolvent_mixedOperator_laplacian_zero_of_poincare
    (hΓ : Disjoint Γ Omega) (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    IsGreatest {C : ℝ | ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ,
        C * ‖W1p.value u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2}
      ‖(mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
        (1 : Matrix ι ι ℝ)) Γ).resolvent 0‖⁻¹ := by
  have hset : {C : ℝ | ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ,
      C * ‖W1p.value u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2} =
      {C : ℝ | ∀ v : W1pVanishingOn mu Omega 2 Γ,
        C * ‖W1pVanishingOn.valueL v‖ ^ 2 ≤
          mixedForm (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
            (1 : Matrix ι ι ℝ)) Γ 0 v v} := by
    ext C
    simp only [mem_ofPred_eq, mixedForm_laplacian_zero_apply, real_inner_self_eq_norm_sq,
      W1pVanishingOn.valueL_apply]
    exact ⟨fun h v ↦ h _ v.property, fun h u hu ↦ h ⟨u, hu⟩⟩
  rw [hset, norm_resolvent_mixedOperator_laplacian_zero_of_poincare hΓ hP]
  exact (isCoercive_mixedForm_laplacian_of_poincare hP).isGreatest_inv_norm_formSolutionOperator
    mixedForm_laplacian_zero_comm (W1pVanishingOn.valueL_ne_zero hΓ hOmega)

/-- *$`\sqrt{\|(-\Delta_{\Gamma})^{-1}\|} = \lambda_1^{-1/2}` is the optimal Poincaré–Friedrichs
constant*: if $`\|u\|_{L^2(\Omega)} \le P \|\nabla u\|_{L^2(\Omega)}` on $`H^1_{\Gamma}(\Omega)` for
some {lean}`P`, on a nonempty open set, the least such nonnegative constant exists and is
$`\sqrt{\|}R(0)\|` for the resolvent $`R(0)` of $`-\Delta_{\Gamma}` at $`0`. -/
theorem isLeast_sqrt_norm_resolvent_mixedOperator_laplacian_zero_of_poincare
    (hΓ : Disjoint Γ Omega) (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ,
        ‖W1p.value u‖ ≤ Q * ‖W1p.gradient u‖}
      √‖(mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
        (1 : Matrix ι ι ℝ)) Γ).resolvent 0‖ := by
  set r := ‖(mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
    (1 : Matrix ι ι ℝ)) Γ).resolvent 0‖
  have hr : 0 < r :=
    inv_pos.1 (inv_norm_resolvent_mixedOperator_laplacian_zero_pos_of_poincare hΓ hOmega hP)
  obtain ⟨hmem, hgreatest⟩ :=
    isGreatest_inv_norm_resolvent_mixedOperator_laplacian_zero_of_poincare hΓ hOmega hP
  refine ⟨⟨Real.sqrt_nonneg r, fun u hu ↦ ?_⟩, fun Q ⟨hQ, hQu⟩ ↦ ?_⟩
  · -- `‖u‖² ≤ r ‖∇u‖²`, and taking square roots gives `‖u‖ ≤ √r ‖∇u‖`.
    have h : ‖W1p.value u‖ ^ 2 ≤ r * ‖W1p.gradient u‖ ^ 2 := (inv_mul_le_iff₀ hr).1 (hmem u hu)
    rw [← Real.sqrt_sq (norm_nonneg (W1p.gradient u)), ← Real.sqrt_mul hr.le]
    exact Real.le_sqrt_of_sq_le h
  · -- A constant `Q` is positive, since some `u` has nonzero value, and `Q⁻²` is a Poincaré
    -- constant of the Dirichlet integral, so `Q⁻² ≤ r⁻¹`.
    obtain ⟨v, hv⟩ : ∃ v : W1pVanishingOn mu Omega 2 Γ, W1pVanishingOn.valueL v ≠ 0 := by
      simpa only [zero_apply] using
        DFunLike.ne_iff.1 (W1pVanishingOn.valueL_ne_zero (p := 2) hΓ hOmega)
    rw [W1pVanishingOn.valueL_apply] at hv
    have hQ0 : 0 < Q := lt_of_le_of_ne hQ fun h ↦ by
      have := hQu _ v.property
      rw [← h, zero_mul, norm_le_zero_iff] at this
      exact hv this
    have hC : (Q ^ 2)⁻¹ ≤ r⁻¹ := hgreatest fun u hu ↦ by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hQu u hu) 2
      rw [mul_pow] at h
      exact (inv_mul_le_iff₀ (by positivity)).2 h
    exact (Real.sqrt_le_left hQ).2 ((inv_le_inv₀ (by positivity) hr).1 hC)

/-- *$`\lambda_1 = \|(-\Delta_{\Gamma})^{-1}\|^{-1}` is the least point of the spectrum of the mixed
Laplacian*, under a Poincaré–Friedrichs inequality on $`H^1_{\Gamma}(\Omega)`, on a nonempty open
set with the Rellich property that the value map $`H^1(\Omega) \to L^2(\Omega)` is compact. With
{name}`TauCeti.PDE.isLeast_sqrt_norm_resolvent_mixedOperator_laplacian_zero_of_poincare`, the first
mixed eigenvalue is the reciprocal of the square of the optimal Poincaré–Friedrichs constant. -/
theorem isLeast_spectrum_mixedOperator_laplacian_of_poincare (hΓ : Disjoint Γ Omega)
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2))) :
    IsLeast (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
        (1 : Matrix ι ι ℝ)) Γ).spectrum
      ‖(mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
        (1 : Matrix ι ι ℝ)) Γ).resolvent 0‖⁻¹ := by
  have hB := isCoercive_mixedForm_laplacian_of_poincare (mu := mu) (Omega := Omega) (Γ := Γ) hP
  rw [norm_resolvent_mixedOperator_laplacian_zero_of_poincare hΓ hP]
  refine ⟨?_, fun kappa hkappa ↦ ?_⟩
  · -- `‖S‖⁻¹` is a variational eigenvalue of the Dirichlet integral along the compact value map.
    obtain ⟨u, hu, heq⟩ := hB.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner
      (W1pVanishingOn.isCompactOperator_valueL hK) mixedForm_laplacian_zero_comm
      (W1pVanishingOn.valueL_ne_zero hΓ hOmega)
    refine (mem_spectrum_mixedOperator_laplacian_iff hΓ hK).2 ⟨u, hu, fun v ↦ ?_⟩
    have h := heq v
    rwa [mixedForm_laplacian_zero_apply, W1pVanishingOn.valueL_apply,
      W1pVanishingOn.valueL_apply] at h
  · -- An eigenfunction `u` of `κ` has `κ ‖u‖² = ‖∇u‖² ≥ ‖S‖⁻¹ ‖u‖²`, and `‖u‖ ≠ 0`.
    obtain ⟨u, hu, heq⟩ := (mem_spectrum_mixedOperator_laplacian_iff hΓ hK).1 hkappa
    have hlow := hB.inv_norm_formSolutionOperator_mul_norm_apply_sq_le
      W1pVanishingOn.valueL mixedForm_laplacian_zero_comm u
    rw [mixedForm_laplacian_zero_apply, heq u, real_inner_self_eq_norm_sq,
      W1pVanishingOn.valueL_apply] at hlow
    have hval : W1p.value (u : W1p mu Omega 2) ≠ 0 := fun h ↦
      hu (W1pVanishingOn.valueL_injective (by rw [W1pVanishingOn.valueL_apply, h, map_zero]))
    exact le_of_mul_le_mul_right hlow (by positivity)

/-- *The optimal Poincaré–Friedrichs constant is $`\lambda_1^{-1/2}`.* On a domain with the Rellich
property, if the least point $`\lambda_1` of the spectrum of the mixed Laplacian $`-\Delta_{\Gamma}`
is positive, then $`\lambda_1^{-1/2}` is the least $`Q \ge 0` with
$`\|u\|_{L^2(\Omega)} \le Q \|\nabla u\|_{L^2(\Omega)}` for every $`u \in H^1_{\Gamma}(\Omega)`.
Conversely any such inequality forces $`\lambda_1 > 0`
({name}`TauCeti.PDE.pos_of_mem_spectrum_mixedOperator_laplacian_of_poincare`). -/
theorem isLeast_inv_sqrt_of_isLeast_spectrum_mixedOperator_laplacian (hΓ : Disjoint Γ Omega)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2))) {lam : ℝ}
    (hlam : IsLeast (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu)
      (Omega := Omega) (1 : Matrix ι ι ℝ)) Γ).spectrum lam) (hpos : 0 < lam) :
    IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ,
      ‖W1p.value u‖ ≤ Q * ‖W1p.gradient u‖} (√lam)⁻¹ := by
  have hsqrt : 0 < √lam := Real.sqrt_pos.2 hpos
  refine ⟨⟨by positivity, fun u hu ↦ ?_⟩, fun Q ⟨_, hQ⟩ ↦ ?_⟩
  · have h := (isGreatest_of_isLeast_spectrum_mixedOperator_laplacian hΓ hK hlam).1 ⟨u, hu⟩
    rw [inv_mul_eq_div, le_div_iff₀ hsqrt]
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hpos.le, mul_comm]
    exact h
  · have h := one_le_mul_sq_of_mem_spectrum_mixedOperator_laplacian hΓ hQ hlam.1
    rw [inv_le_iff_one_le_mul₀' hsqrt]
    refine (one_le_pow_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
    rwa [mul_pow, Real.sq_sqrt hpos.le]

end Poincare

/-! ### Lipschitz domains

On a bounded connected Lipschitz domain, with a Dirichlet part $`\Gamma` of positive surface
measure, the Poincaré–Friedrichs inequality and the Rellich property hold, so the statements above
hold with no further hypothesis. -/

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {Γ : Set (EuclideanSpace ℝ ι)}

/-- *The first mixed eigenvalue on a Lipschitz domain is positive and is the reciprocal square of
the optimal Poincaré–Friedrichs constant.* On a bounded connected Lipschitz domain, with a Dirichlet
part $`\Gamma \subseteq \mathbb{R}^n \setminus \Omega` meeting the frontier in a set of positive
surface measure, there is a least constant $`C` with
$`\|u\|_{L^2(\Omega)} \le C \|\nabla u\|_{L^2(\Omega)}` for every $`u \in H^1_{\Gamma}(\Omega)`; it
is positive, and $`C^{-2}` is the least point of the spectrum of $`-\Delta_{\Gamma}`. Explicitly
$`C = \sqrt{\|}R(0)\|` for the resolvent $`R(0)` of $`-\Delta_{\Gamma}` at $`0`. -/
theorem exists_isLeast_poincare_and_isLeast_spectrum_mixedOperator_laplacian_of_isLipschitzDomain
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (hΓΩ : Disjoint Γ Omega) :
    ∃ C : ℝ, 0 < C ∧
      IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ u ∈ w1pVanishingOnSubmodule volume Omega 2 Γ,
        ‖W1p.value u‖ ≤ Q * ‖W1p.gradient u‖} C ∧
      IsLeast (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := volume)
        (Omega := Omega) (1 : Matrix ι ι ℝ)) Γ).spectrum (C ^ 2)⁻¹ := by
  obtain ⟨_, -, hP⟩ :=
    W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain
      (p := 2) ENNReal.ofNat_ne_top hΩ hb hconn hΓ
  -- A set of positive measure is nonempty, and a set with a frontier point is nonempty.
  obtain ⟨x, -, hx⟩ := nonempty_of_measure_ne_zero hΓ
  have hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty :=
    closure_nonempty_iff.1 ⟨x, frontier_subset_closure hx⟩
  have hr := inv_pos.1 (inv_norm_resolvent_mixedOperator_laplacian_zero_pos_of_poincare hΓΩ
    hOmega hP)
  refine ⟨_, Real.sqrt_pos.2 hr,
    isLeast_sqrt_norm_resolvent_mixedOperator_laplacian_zero_of_poincare hΓΩ hOmega hP, ?_⟩
  rw [Real.sq_sqrt hr.le]
  exact isLeast_spectrum_mixedOperator_laplacian_of_poincare hΓΩ hOmega hP
    (W1p.isCompactOperator_value_of_isLipschitzDomain hΩ hb)

end Lipschitz

end PDE

end TauCeti
