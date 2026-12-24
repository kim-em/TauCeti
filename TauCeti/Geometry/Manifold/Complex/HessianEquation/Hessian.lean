/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.MixedPower
public import TauCeti.Geometry.Manifold.Complex.HessianEquation
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex $`\sigma_k`-Hessian equation in terms of mixed wedge powers

Let $`X` be a complex manifold of complex dimension $`n = \operatorname{finrank}(\mathbb{C}, E)`
with a Hermitian metric $`\kappa`, let $`\chi` be a real two-form of type (1,1) and $`\varphi` a
$`C^2` function, and write $`\chi_{\varphi} = \chi + i \partial\partial\operatorname{bar}(\varphi)`
for the real two-form $`\chi` plus {name}`TauCeti.ddbarForm` of $`E` and $`\varphi`. For
$`1 \le k \le n`, the Hessian pair is $`f(\mu) = \sigma_k(\mu)^{1/k}` on the Hessian cone
$`\Gamma_k = \{\mu \mid \sigma_1(\mu) > 0, \ldots, \sigma_k(\mu) > 0\}`
({name}`TauCeti.hessianCone`,
{name (scope := "TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Pair")}`TauCeti.isAdmissiblePair_esymm_rpow`).
This file rewrites the complex Hessian equation $`f(\lambda_\kappa[\chi_{\varphi}]) = c \cdot e^F`
for this pair in terms of the mixed top-degree forms $`\chi_{\varphi}^j \land \kappa^{n-j}`, as it
is usually written for the complex Hessian equation.

The input is the mixed-power identity
$`\chi_{\varphi}^j \land \kappa^{n-j} = \binom{n}{j}^{-1} \sigma_j(\lambda_\kappa[\chi_{\varphi}]) \kappa^n`
({name}`TauCeti.SmoothTwoForm.Compatible.pairedWedge_wedgePow_add_ddbarForm_eq_esymm_mul`). Since
mixed powers are forms of degree $`2j + 2(n - j)`, they are compared with $`\kappa^n` after
reindexing the tangent frame along $`2j + 2(n - j) = 2n`.

* $`\sigma_j(\lambda_\kappa[\chi_{\varphi}]) > 0` exactly when
  $`\chi_{\varphi}^j \land \kappa^{n-j}` is positive on every tangent frame on which $`\kappa^n` is
  positive ({forward}`TauCeti.SmoothTwoForm.Compatible.esymm_relEigenvalueFunction_pos_iff`).
* Where $`\sigma_k(\lambda_\kappa[\chi_{\varphi}]) \ge 0`,
  $`\sigma_k(\lambda_\kappa[\chi_{\varphi}])^{1/k} = y` for $`y \ge 0` exactly when
  $`\chi_{\varphi}^k \land \kappa^{n-k} = \binom{n}{k}^{-1} y^k \kappa^n`
  ({forward}`TauCeti.SmoothTwoForm.Compatible.esymm_rpow_relEigenvalueFunction_eq_iff`).
* So $`\varphi` is $`(\chi, \Gamma_k)`-admissible exactly when it is $`C^2` and
  $`\chi_{\varphi}^j \land \kappa^{n-j} > 0` for $`1 \le j \le k`
  ({forward}`TauCeti.isAdmissiblePotential_hessianCone_iff`), and the normalized solutions for the
  Hessian pair are exactly the normalized admissible potentials with
  $`\chi_{\varphi}^k \land \kappa^{n-k} = \binom{n}{k}^{-1} c^k e^{kF} \kappa^n`
  ({forward}`TauCeti.isNormalizedSolution_esymm_rpow_iff`).

For $`k = n` the Hessian cone is the positive orthant
({name (scope := "TauCeti.Analysis.PDE.FullyNonlinear.HessianCone")}`TauCeti.hessianCone_self`) and
$`\sigma_n` is the product of the entries, so the Hessian pair is then the Monge–Ampère pair, whose
equation is written as $`\chi_{\varphi}^n = c^n e^{nF} \kappa^n` in
{module -checked}`TauCeti.Geometry.Manifold.Complex.HessianEquation.MongeAmpere`.

## References

* S. Dinew and S. Kołodziej, _A priori estimates for complex Hessian equations_, Anal. PDE 7 (2014),
  arXiv:1112.3063v1. The introduction writes the complex Hessian equation as
  $`(\omega + i \partial\partial\operatorname{bar}(u))^k \land \omega^{n-k} = f \omega^n`, with
  admissibility a condition on the mixed powers
  $`(\omega + i \partial\partial\operatorname{bar}(u))^j \land \omega^{n-j}` for $`j \le k`, and
  relates mixed powers to $`\sigma_j` by the form identity.
* B. Guo, D. H. Phong, and F. Tong, _On L∞ estimates for complex Monge–Ampère equations_,
  Ann. of Math. 198 (2023), [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1), where the
  Hessian equations are the cases $`f = \sigma_k^{1/k}` of equation (1.1).
-/

public section

open Complex Module ContinuousAlternatingMap MvPolynomial
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {χ : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ F : X → ℝ} {c : ℝ}

namespace SmoothTwoForm

variable {x : X}

/-- *Positivity of the mixed powers.* On a Hermitian manifold of dimension $`n`, where {lean}`χ` has
type (1,1) and {lean}`φ` is $`C^2`, for $`j \le n` the elementary symmetric function
$`\sigma_j(\lambda_\kappa[\chi_{\varphi}])` of the eigenvalues of
$`\chi_{\varphi} = \chi + i \partial\partial\operatorname{bar}(\varphi)` is positive exactly when
the mixed power $`\chi_{\varphi}^j \land \kappa^{n-j}` is positive on every tangent frame on which
$`\kappa^n` is positive. -/
theorem Compatible.esymm_relEigenvalueFunction_pos_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) {j : ℕ} (hj : j ≤ finrank ℂ E) :
    0 < eval (relEigenvalueFunction E κ χ φ x) (esymm (Fin (finrank ℂ E)) ℝ j) ↔
      ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
        0 < (κ.val x).wedgePow (finrank ℂ E) v →
          0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (((χ + ddbarForm E φ) x).wedgePow j) ((κ.val x).wedgePow (finrank ℂ E - j))
            (v ∘ Fin.cast (by omega)) := by
  have hC : (0 : ℝ) < j.factorial * (finrank ℂ E - j).factorial / (finrank ℂ E).factorial := by
    positivity
  refine ⟨fun hσ v hv ↦ ?_, fun h ↦ ?_⟩
  · rw [hκ.pairedWedge_wedgePow_add_ddbarForm_eq_esymm_mul hχ hφ (Nat.add_sub_cancel' hj)]
    exact mul_pos (mul_pos hC hσ) hv
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  -- Evaluate on a tangent basis positively oriented for the complex orientation.
  have : NeZero (finrank ℂ E) := ⟨by omega⟩
  obtain ⟨b, -, hb⟩ := hκ.tames.exists_basis_wedgePow_apply_pos x
  rw [SmoothForm.wedgePow_apply] at hb
  have hpos := h b hb
  rw [hκ.pairedWedge_wedgePow_add_ddbarForm_eq_esymm_mul hχ hφ (Nat.add_sub_cancel' hj)] at hpos
  exact (mul_pos_iff_of_pos_left hC).1 ((mul_pos_iff_of_pos_right hb).1 hpos)

/-- *The $`\sigma_k`-Hessian equation at a point.* On a Hermitian manifold of dimension $`n`, where
{lean}`χ` has type (1,1), {lean}`φ` is $`C^2` and $`\sigma_k(\lambda_\kappa[\chi_{\varphi}]) \ge 0`
for $`\chi_{\varphi} = \chi + i \partial\partial\operatorname{bar}(\varphi)`, for $`1 \le k \le n`
and $`y \ge 0`, $`\sigma_k(\lambda_\kappa[\chi_{\varphi}])^{1/k} = y` exactly when
$`\chi_{\varphi}^k \land \kappa^{n-k} = \binom{n}{k}^{-1} y^k \kappa^n`. -/
theorem Compatible.esymm_rpow_relEigenvalueFunction_eq_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ u v : E, χ x ![I • u, I • v] = χ x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ finrank ℂ E)
    (hσ : 0 ≤ eval (relEigenvalueFunction E κ χ φ x) (esymm (Fin (finrank ℂ E)) ℝ k)) {y : ℝ}
    (hy : 0 ≤ y) :
    eval (relEigenvalueFunction E κ χ φ x) (esymm (Fin (finrank ℂ E)) ℝ k) ^ (k : ℝ)⁻¹ = y ↔
      ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
        pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (((χ + ddbarForm E φ) x).wedgePow k) ((κ.val x).wedgePow (finrank ℂ E - k))
            (v ∘ Fin.cast (by omega)) =
          ((finrank ℂ E).choose k : ℝ)⁻¹ * y ^ k * (κ.val x).wedgePow (finrank ℂ E) v := by
  have hC : (k.factorial * (finrank ℂ E - k).factorial / (finrank ℂ E).factorial : ℝ) =
      ((finrank ℂ E).choose k : ℝ)⁻¹ := by
    rw [Nat.cast_choose ℝ hkn, inv_div]
  have hid := hκ.pairedWedge_wedgePow_add_ddbarForm_eq_esymm_mul hχ hφ (Nat.add_sub_cancel' hkn)
  simp only [hid, hC]
  rw [Real.rpow_inv_eq hσ hy (by positivity), Real.rpow_natCast]
  refine ⟨fun h v ↦ by rw [h], fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hκ.wedgePow_apply_ne_zero x)
  rw [zero_apply] at hv
  have hbinom : ((finrank ℂ E).choose k : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (Nat.choose_pos hkn).ne')
  exact mul_left_cancel₀ hbinom (mul_right_cancel₀ hv (h v))

end SmoothTwoForm

/-- *Admissibility for the Hessian cone.* On a Hermitian manifold of dimension $`n`, for a
background {lean}`χ` of type (1,1) and $`k \le n`, a potential {lean}`φ` is
$`(\chi, \Gamma_k)`-admissible exactly when it is $`C^2` and, for $`1 \le j \le k`, the mixed power
$`\chi_{\varphi}^j \land \kappa^{n-j}` of
$`\chi_{\varphi} = \chi + i \partial\partial\operatorname{bar}(\varphi)` is positive on every
tangent frame on which $`\kappa^n` is positive. -/
theorem isAdmissiblePotential_hessianCone_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) {k : ℕ}
    (hkn : k ≤ finrank ℂ E) :
    IsAdmissiblePotential κ χ (hessianCone (finrank ℂ E) k) φ ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ ∧
        ∀ (x : X) (j : ℕ), 1 ≤ j → ∀ hjk : j ≤ k,
          ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
            0 < (κ.val x).wedgePow (finrank ℂ E) v →
              0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
                (ContinuousLinearMap.mul ℝ ℝ).continuous₂
                (((χ + ddbarForm E φ) x).wedgePow j) ((κ.val x).wedgePow (finrank ℂ E - j))
                (v ∘ Fin.cast (by omega)) := by
  have key (x : X) (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) :
      relEigenvalueFunction E κ χ φ x ∈ hessianCone (finrank ℂ E) k ↔
        ∀ j : ℕ, 1 ≤ j → ∀ hjk : j ≤ k,
          ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
            0 < (κ.val x).wedgePow (finrank ℂ E) v →
              0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
                (ContinuousLinearMap.mul ℝ ℝ).continuous₂
                (((χ + ddbarForm E φ) x).wedgePow j) ((κ.val x).wedgePow (finrank ℂ E - j))
                (v ∘ Fin.cast (by omega)) := by
    simp only [mem_hessianCone, Finset.mem_Icc, and_imp]
    exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ forall_congr' fun hjk ↦
      hκ.esymm_relEigenvalueFunction_pos_iff (hχ x) hφ (hjk.trans hkn)
  exact ⟨fun h ↦ ⟨h.contMDiff, fun x ↦ (key x h.contMDiff.contMDiffAt).1 (h.mem_cone x)⟩,
    fun h ↦ ⟨h.1, fun x ↦ (key x h.1.contMDiffAt).2 (h.2 x)⟩⟩

/-- *Normalized solutions of the complex $`\sigma_k`-Hessian equation.* On a Hermitian manifold of
dimension $`n`, for a background {lean}`χ` of type (1,1) and $`1 \le k \le n`, $`(c, \varphi)` is a
normalized solution for the Hessian pair $`(\sigma_k^{1/k}, \Gamma_k)` exactly when $`c > 0`,
{lean}`F` is continuous, {lean}`φ` is $`C^2`, the mixed powers
$`\chi_{\varphi}^j \land \kappa^{n-j}` of
$`\chi_{\varphi} = \chi + i \partial\partial\operatorname{bar}(\varphi)` are positive for
$`1 \le j \le k` (on every tangent frame on which $`\kappa^n` is positive),
$`\chi_{\varphi}^k \land \kappa^{n-k} = \binom{n}{k}^{-1} c^k e^{kF} \kappa^n` at every point, and
$`\varphi \le 0` with a zero. -/
theorem isNormalizedSolution_esymm_rpow_iff
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hχ : ∀ (x : X) (u v : E), χ x ![I • u, I • v] = χ x ![u, v]) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ finrank ℂ E) :
    IsNormalizedSolution κ χ (hessianCone (finrank ℂ E) k)
        (fun μ ↦ eval μ (esymm (Fin (finrank ℂ E)) ℝ k) ^ (k : ℝ)⁻¹) F c φ ↔
      0 < c ∧ Continuous F ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ ∧
        (∀ (x : X) (j : ℕ), 1 ≤ j → ∀ hjk : j ≤ k,
          ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
            0 < (κ.val x).wedgePow (finrank ℂ E) v →
              0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
                (ContinuousLinearMap.mul ℝ ℝ).continuous₂
                (((χ + ddbarForm E φ) x).wedgePow j) ((κ.val x).wedgePow (finrank ℂ E - j))
                (v ∘ Fin.cast (by omega))) ∧
        (∀ (x : X) (v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x),
          pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
              (((χ + ddbarForm E φ) x).wedgePow k) ((κ.val x).wedgePow (finrank ℂ E - k))
              (v ∘ Fin.cast (by omega)) =
            ((finrank ℂ E).choose k : ℝ)⁻¹ * (c ^ k * Real.exp (k * F x)) *
              (κ.val x).wedgePow (finrank ℂ E) v) ∧
        (∀ x, φ x ≤ 0) ∧ ∃ x, φ x = 0 := by
  have heq (hφ : IsAdmissiblePotential κ χ (hessianCone (finrank ℂ E) k) φ) (hc : 0 < c)
      (x : X) :
      eval (relEigenvalueFunction E κ χ φ x) (esymm (Fin (finrank ℂ E)) ℝ k) ^ (k : ℝ)⁻¹ =
          c * Real.exp (F x) ↔
        ∀ v : Fin (2 * finrank ℂ E) → TangentSpace 𝓘(ℝ, E) x,
          pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
              (((χ + ddbarForm E φ) x).wedgePow k) ((κ.val x).wedgePow (finrank ℂ E - k))
              (v ∘ Fin.cast (by omega)) =
            ((finrank ℂ E).choose k : ℝ)⁻¹ * (c ^ k * Real.exp (k * F x)) *
              (κ.val x).wedgePow (finrank ℂ E) v := by
    rw [Real.exp_natCast_mul, ← mul_pow]
    exact hκ.esymm_rpow_relEigenvalueFunction_eq_iff (hχ x) hφ.contMDiff.contMDiffAt hk hkn
      (eval_esymm_pos_of_mem_hessianCone (hφ.mem_cone x)).le (by positivity)
  constructor
  · intro hs
    exact ⟨hs.constant_pos, hs.continuous_rhs, hs.admissible.contMDiff,
      ((isAdmissiblePotential_hessianCone_iff hκ hχ hkn).1 hs.admissible).2,
      fun x ↦ (heq hs.admissible hs.constant_pos x).1 (hs.equation x), hs.nonpos,
      hs.exists_eq_zero⟩
  · rintro ⟨hc, hF, hφ, hpos, hHess, hnonpos, hzero⟩
    have hadm := (isAdmissiblePotential_hessianCone_iff hκ hχ hkn).2 ⟨hφ, hpos⟩
    exact ⟨hc, hF, hadm, fun x ↦ (heq hadm hc x).2 (hHess x), hnonpos, hzero⟩

end TauCeti
