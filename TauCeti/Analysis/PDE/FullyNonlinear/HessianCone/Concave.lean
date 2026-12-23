/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Hyperbolic.Concave
public import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone
import TauCeti.RingTheory.MvPolynomial.Symmetric.PDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Concavity of $`\sigma_k^{1/k}` on the Hessian cone $`\Gamma_k`

The function $`\sigma_k^{1/k}` is concave on the Hessian cone $`\Gamma_k \subseteq \mathbb{R}^n`
({forward}`TauCeti.concaveOn_esymm_rpow`), and for $`k \ge 1` superadditive there
({forward}`TauCeti.eval_esymm_rpow_add_le`). Both are Gårding's theorem
({name}`MvPolynomial.IsHyperbolic.concaveOn_rpow`) for the elementary symmetric polynomial
$`\sigma_k`, hyperbolic of degree $`k` in the direction $`e = (1, \ldots, 1)` with Gårding cone
$`\Gamma_k` for $`k \le n`; for $`k > n` the cone is empty ({name}`TauCeti.hessianCone_eq_empty`).

Gårding's inequality ({name}`MvPolynomial.IsHyperbolic.mul_rpow_mul_rpow_le_eval_sum_smul_pderiv`)
for $`\sigma_{k+1}` is the tangent inequality
({forward}`TauCeti.mul_esymm_rpow_mul_esymm_rpow_le_sum_mul_eval_update_zero_esymm`): for $`\mu` and
$`\nu` in the closure of $`\Gamma_{k+1}`,

$`(k + 1) \sigma_{k+1}(\nu)^{1/(k+1)} \sigma_{k+1}(\mu)^{k/(k+1)} \le \sum_i \nu_i \sigma_{k;i}(\mu)`,

where $`\sigma_{k;i}(\mu) = \frac{\partial \sigma_{k+1}}{\partial \mu_i}(\mu)` is $`\sigma_k` of
$`\mu` with its $`i`-th entry set to zero ({name}`TauCeti.eval_pderiv_esymm_succ`).

## References

* J. Spruck, _Geometric aspects of the theory of fully nonlinear elliptic equations_, in
  _Global theory of minimal surfaces_, Clay Math. Proc. 2 (2005), §2.
-/

public section

open MvPolynomial

namespace TauCeti

variable {n k : ℕ}

/-- *$`\sigma_k^{1/k}` is superadditive on $`\Gamma_k`*, for $`k \ge 1`. -/
theorem eval_esymm_rpow_add_le (hk : 1 ≤ k) {μ ν : Fin n → ℝ} (hμ : μ ∈ hessianCone n k)
    (hν : ν ∈ hessianCone n k) :
    eval μ (esymm (Fin n) ℝ k) ^ (k : ℝ)⁻¹ + eval ν (esymm (Fin n) ℝ k) ^ (k : ℝ)⁻¹ ≤
      eval (μ + ν) (esymm (Fin n) ℝ k) ^ (k : ℝ)⁻¹ := by
  rcases le_or_gt k n with hkn | hkn
  · rw [← gardingCone_esymm_eq_hessianCone] at hμ hν
    exact (isHyperbolic_esymm (σ := Fin n) (by simpa using hkn)).eval_rpow_add_le hk hμ hν
  · simp [hessianCone_eq_empty hkn] at hμ

/-- *$`\sigma_k^{1/k}` is concave on $`\Gamma_k`.* For $`k = 0` it is the constant $`1` (the
exponent is the junk value $`0`), and for $`k > n` the cone is empty. -/
theorem concaveOn_esymm_rpow (n k : ℕ) :
    ConcaveOn ℝ (hessianCone n k) fun μ ↦ eval μ (esymm (Fin n) ℝ k) ^ (k : ℝ)⁻¹ := by
  rcases le_or_gt k n with hkn | hkn
  · rw [← gardingCone_esymm_eq_hessianCone]
    exact (isHyperbolic_esymm (σ := Fin n) (by simpa using hkn)).concaveOn_rpow
  · rw [hessianCone_eq_empty hkn]
    exact ⟨convex_empty, fun _ hx ↦ hx.elim⟩

/-- *The tangent inequality for $`\sigma_{k+1}^{1/(k+1)}`.* For {lean}`μ` and {lean}`ν` in the
closure of the Hessian cone $`\Gamma_{k+1}`,
$`(k + 1) \sigma_{k+1}(\nu)^{1/(k+1)} \sigma_{k+1}(\mu)^{1 - 1/(k+1)} \le \sum_i \nu_i \sigma_{k;i}(\mu)`,
where $`\sigma_{k;i}(\mu)` is $`\sigma_k` of {lean}`μ` with its $`i`-th entry set to zero. -/
theorem mul_esymm_rpow_mul_esymm_rpow_le_sum_mul_eval_update_zero_esymm (k : ℕ)
    {μ ν : Fin n → ℝ} (hμ : μ ∈ closure (hessianCone n (k + 1)))
    (hν : ν ∈ closure (hessianCone n (k + 1))) :
    ((k + 1 : ℕ) : ℝ) * eval ν (esymm (Fin n) ℝ (k + 1)) ^ ((k + 1 : ℕ) : ℝ)⁻¹ *
        eval μ (esymm (Fin n) ℝ (k + 1)) ^ (1 - ((k + 1 : ℕ) : ℝ)⁻¹) ≤
      ∑ i, ν i * eval (Function.update μ i 0) (esymm (Fin n) ℝ k) := by
  rcases le_or_gt (k + 1) n with hkn | hkn
  · rw [← gardingCone_esymm_eq_hessianCone] at hμ hν
    have h := (isHyperbolic_esymm (σ := Fin n) (by simpa using hkn))
      |>.mul_rpow_mul_rpow_le_eval_sum_smul_pderiv hμ hν
    simpa only [map_sum, smul_eval, eval_pderiv_esymm_succ] using h
  · simp [hessianCone_eq_empty hkn] at hμ

end TauCeti
