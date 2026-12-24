/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.TopPower
public import TauCeti.Geometry.Manifold.Complex.HessianEquation
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex Monge–Ampère equation as a complex Hessian equation

Let $`X` be a complex manifold of complex dimension $`n = \operatorname{finrank}(\mathbb{C}, E)`
with a Hermitian metric $`\kappa`, let $`\chi` be a real two-form of type (1,1) and $`\varphi` a
$`C^2` function, and write $`\chi_{\varphi} = \chi + i \partial\partial\operatorname{bar}(\varphi)`
for the real two-form $`\chi + \operatorname{ddbarForm}(E, \varphi)`. The Monge–Ampère pair is
$`f(\mu) = (\prod_i \mu_i)^{1/n}` on the positive orthant
$`\Gamma_n = \{\mu \mid \forall i,\ 0 < \mu_i\}` ({name}`TauCeti.isAdmissiblePair_prod_rpow`). This
file identifies the complex Hessian equation $`f(\lambda_{\kappa}[\chi_{\varphi}]) = c\cdot e^F` for
this pair with the complex Monge–Ampère equation $`\chi_{\varphi}^n = c^n e^{nF} \kappa^n`.

* $`\varphi` is $`(\chi, \Gamma_n)`-admissible exactly when it is $`C^2` and $`\chi_{\varphi} > 0`,
  that is, $`\chi_{\varphi}(v, J v) > 0` for every nonzero tangent vector $`v`
  ({forward}`TauCeti.isAdmissiblePotential_setOf_forall_pos_iff`).
* At every point, $`\chi_{\varphi}^n = (\prod_i \lambda_i[\chi_{\varphi}])\cdot\kappa^n`
  ({name}`TauCeti.SmoothTwoForm.Compatible.wedgePow_add_ddbarForm_eq_prod_smul`, in
  {module}`TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.TopPower`). So where the product of
  the eigenvalues is nonnegative, $`(\prod_i \lambda_i[\chi_{\varphi}])^{1/n} = y` for $`y \ge 0`
  exactly when $`\chi_{\varphi}^n = y^n\cdot\kappa^n`
  ({forward}`TauCeti.SmoothTwoForm.Compatible.prod_rpow_relEigenvalueFunction_eq_iff`).
* Consequently the normalized solutions for the Monge–Ampère pair are exactly the normalized
  $`C^2` potentials with $`\chi_{\varphi} > 0` and $`\chi_{\varphi}^n = c^n e^{nF} \kappa^n`
  ({forward}`TauCeti.isNormalizedSolution_prod_rpow_iff`).

These statements need $`n \ge 1`: in dimension $`0` both $`f` and every top power are constant $`1`,
so the equation $`1 = c\cdot e^F` is not a condition on top powers.

## References

* V. Tosatti and B. Weinkove, _The complex Monge–Ampère equation on compact Hermitian manifolds_, J.
  Amer. Math. Soc. 23 (2010), [arXiv:0910.1390](https://arxiv.org/abs/0910.1390). The introduction
  writes the equation as
  $`(\omega + i \partial\partial\operatorname{bar}(\varphi))^n = e^F \omega^n` with
  $`\omega + i \partial\partial\operatorname{bar}(\varphi) > 0`.
* B. Guo, D. H. Phong, and F. Tong, _On L∞ estimates for complex Monge–Ampère equations_,
  Ann. of Math. 198 (2023), [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1), where the
  Monge–Ampère equation is the case $`f = \sigma_n^{1/n}` of equation (1.1).
-/

public section

open Complex Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {χ : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ F : X → ℝ} {c : ℝ}

namespace SmoothTwoForm

variable {x : X}

/-- *The Monge–Ampère equation at a point.* On a Hermitian manifold of positive dimension $`n`,
where {lean}`χ` has type (1,1), {lean}`φ` is $`C^2` and the eigenvalues $`\lambda[\chi_{\varphi}]`
of $`\chi_{\varphi} = \chi + i \partial\partial\operatorname{bar}(\varphi)` have nonnegative
product, $`(\prod_i \lambda_i[\chi_{\varphi}])^{1/n} = y` for $`y \ge 0` exactly when
$`\chi_{\varphi}^n = y^n\cdot\kappa^n`. -/
theorem Compatible.prod_rpow_relEigenvalueFunction_eq_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x)
    (hprod : 0 ≤ ∏ i, relEigenvalueFunction E κ χ φ x i) (hn : finrank ℂ E ≠ 0) {y : ℝ}
    (hy : 0 ≤ y) :
    (∏ i, relEigenvalueFunction E κ χ φ x i) ^ (finrank ℂ E : ℝ)⁻¹ = y ↔
      ((χ + ddbarForm E φ) x).wedgePow (finrank ℂ E) =
        y ^ finrank ℂ E • (κ.val x).wedgePow (finrank ℂ E) := by
  rw [Real.rpow_inv_eq hprod hy (Nat.cast_ne_zero.2 hn), Real.rpow_natCast,
    hκ.wedgePow_add_ddbarForm_eq_prod_smul hχ hφ]
  exact (smul_left_injective ℝ (hκ.wedgePow_apply_ne_zero x)).eq_iff.symm

end SmoothTwoForm

/-- *Admissibility for the Monge–Ampère cone.* On a Hermitian manifold, for a background {lean}`χ`
of type (1,1), a potential {lean}`φ` is $`(\chi, \Gamma_n)`-admissible exactly when it is $`C^2` and
$`\chi_{\varphi} = \chi + i \partial\partial\operatorname{bar}(\varphi)` is positive:
$`\chi_{\varphi}(v, J v) > 0` for every nonzero tangent vector $`v`. -/
theorem isAdmissiblePotential_setOf_forall_pos_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) :
    IsAdmissiblePotential κ χ {μ | ∀ i, 0 < μ i} φ ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ ∧
        ∀ (x : X) (v : E), v ≠ 0 → 0 < (χ + ddbarForm E φ) x ![v, I • v] := by
  have key (x : X) (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
      (∀ i, 0 < relEigenvalueFunction E κ χ φ x i) ↔
        ∀ v : E, v ≠ 0 → 0 < (χ + ddbarForm E φ) x ![v, I • v] := by
    rw [hκ.forall_relEigenvalueFunction_pos_iff (hχ x) hφ]
    refine forall₂_congr fun v _ ↦ ?_
    rw [← twoFormHermitianForm_add_ddbarForm hφ, twoFormHermitianForm_def]
  refine ⟨fun h ↦ ⟨h.contMDiff, fun x ↦ (key x h.contMDiff.contMDiffAt).1 (h.mem_cone x)⟩,
    fun h ↦ ⟨h.1, fun x ↦ (key x h.1.contMDiffAt).2 (h.2 x)⟩⟩

/-- *Normalized solutions of the complex Monge–Ampère equation.* On a Hermitian manifold of positive
dimension $`n`, for a background {lean}`χ` of type (1,1), $`(c, \varphi)` is a normalized solution
for the Monge–Ampère pair $`((\prod_i \mu_i)^{1/n}, \Gamma_n)` exactly when $`c > 0`, {lean}`F` is
continuous, {lean}`φ` is $`C^2` with
$`\chi_{\varphi} = \chi + i \partial\partial\operatorname{bar}(\varphi) > 0`,
$`\chi_{\varphi}^n = c^n e^{nF} \kappa^n` at every point, and $`\varphi \le 0` with a zero. -/
theorem isNormalizedSolution_prod_rpow_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) (hn : finrank ℂ E ≠ 0) :
    IsNormalizedSolution κ χ {μ | ∀ i, 0 < μ i} (fun μ ↦ (∏ i, μ i) ^ (finrank ℂ E : ℝ)⁻¹)
        F c φ ↔
      0 < c ∧ Continuous F ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ ∧
        (∀ (x : X) (v : E), v ≠ 0 → 0 < (χ + ddbarForm E φ) x ![v, I • v]) ∧
        (∀ x, ((χ + ddbarForm E φ) x).wedgePow (finrank ℂ E) =
          (c ^ finrank ℂ E * Real.exp (finrank ℂ E * F x)) •
            (κ.val x).wedgePow (finrank ℂ E)) ∧
        (∀ x, φ x ≤ 0) ∧ ∃ x, φ x = 0 := by
  have heq (hφ : IsAdmissiblePotential κ χ {μ | ∀ i, 0 < μ i} φ) (hc : 0 < c) (x : X) :
      (∏ i, relEigenvalueFunction E κ χ φ x i) ^ (finrank ℂ E : ℝ)⁻¹ = c * Real.exp (F x) ↔
        ((χ + ddbarForm E φ) x).wedgePow (finrank ℂ E) =
          (c ^ finrank ℂ E * Real.exp (finrank ℂ E * F x)) •
            (κ.val x).wedgePow (finrank ℂ E) := by
    rw [Real.exp_natCast_mul, ← mul_pow]
    exact hκ.prod_rpow_relEigenvalueFunction_eq_iff (hχ x) hφ.contMDiff.contMDiffAt
      (Finset.prod_nonneg fun i _ ↦ (hφ.mem_cone x i).le) hn (by positivity)
  constructor
  · intro hs
    exact ⟨hs.constant_pos, hs.continuous_rhs, hs.admissible.contMDiff,
      ((isAdmissiblePotential_setOf_forall_pos_iff hκ hχ).1 hs.admissible).2,
      fun x ↦ (heq hs.admissible hs.constant_pos x).1 (hs.equation x), hs.nonpos,
      hs.exists_eq_zero⟩
  · rintro ⟨hc, hF, hφ, hpos, hMA, hnonpos, hzero⟩
    have hadm := (isAdmissiblePotential_setOf_forall_pos_iff hκ hχ).2 ⟨hφ, hpos⟩
    exact ⟨hc, hF, hadm, fun x ↦ (heq hadm hc x).2 (hMA x), hnonpos, hzero⟩

end TauCeti
