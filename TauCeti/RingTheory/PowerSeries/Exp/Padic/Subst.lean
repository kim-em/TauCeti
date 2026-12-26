/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.GaussNorm
public import TauCeti.RingTheory.PowerSeries.Exp.Padic.Basic
import Mathlib.Analysis.Normed.Algebra.Ultra
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of the exponential of a multivariate power series

Let $`K` be a normed field extending $`\mathbb{Q}_p` isometrically and $`c : \sigma \to \mathbb{R}`
nonnegative radii. If a multivariate power series $`B` over $`K` has no constant term and its
weighted coefficients satisfy
$`\|\operatorname{coeff}(m, B)\| \cdot \prod_i c_i^{m_i} \le p^{-1 / (p - 1)}`, then the weighted
coefficients of $`\exp(B)`, the substitution {name}`PowerSeries.subst` $`B` ({name}`PowerSeries.exp`
$`K`), are at most $`1`. In valuation language, with radii $`c_i = p^{-r_i}`: if
$`v_p(\operatorname{coeff}(m, B)) \ge 1 / (p - 1) - \sum_i m_i r_i` for all $`m`, then
$`v_p(\operatorname{coeff}(n, \exp(B))) \ge -\sum_i n_i r_i` for all $`n`.

The bound holds coefficient by coefficient: the coefficient of $`\exp(B)` at $`n` depends only on
those of $`B` at the exponents $`m \le n`, so the bound at $`n` assumes the bound for $`B` only
there. This gives the form read up to an exponent $`\kappa` (all $`n \le \kappa`) as well.

In Gauss-norm form, if $`B` has a Gauss norm at $`c` of size at most $`p^{-1 / (p - 1)}`, then
$`\exp(B)` has a Gauss norm at $`c` of size at most $`1`. A bound on the Gauss norm alone would not
do: Mathlib's Gauss norm of a series without one, such as $`\exp(X)` at radius $`1`, is $`0`.

The proof applies the ultrametric substitution bound
{name}`PowerSeries.norm_coeff_subst_mul_prod_le` to the exponential series, whose coefficients
$`1 / j!` satisfy $`\|1 / j!\| p^{-j / (p - 1)} \le 1` by Legendre's bound
$`v_p(j!) \le j / (p - 1)` ({name}`PowerSeries.gaussNorm_rescale_exp`).

## Main results

* {forward}`PowerSeries.norm_coeff_subst_exp_mul_prod_le_one`: the coefficientwise bound, at each
  exponent $`n` from the bound on $`B` at the exponents $`m \le n`.
* {forward}`PowerSeries.norm_coeff_subst_exp_smul_le_one`: the total-degree scalar-multiple
  specialization for $`\exp (a \cdot G)` with $`\|a\| \cdot r \le p^{-1 / (p - 1)}`.
* {forward}`PowerSeries.hasGaussNorm_subst_exp`, {forward}`PowerSeries.gaussNorm_subst_exp_le_one`:
  the Gauss-norm form.

## Provenance

{forward}`PowerSeries.norm_coeff_subst_exp_mul_prod_le_one` is adapted from the source's lemma
bounding the coefficients of the substituted exponential (file
[src/Lib/General/Algebra/SeriesBounds.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/General/Algebra/SeriesBounds.lean))
in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which
treats $`\mathbb{C}_p` at radius $`1`, with the bound read up to a total degree; the generalisation
to any normed field extending $`\mathbb{Q}_p`, to arbitrary radii, to the truncation below an
exponent and the Gauss-norm form are new here.

## References

* N. Koblitz, _p-adic Numbers, p-adic Analysis, and Zeta-Functions_, 2nd ed., GTM 58,
  Chapter IV, §1.
-/

public section

namespace PowerSeries

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [Algebra ℚ K] [NormedAlgebra ℚ_[p] K]
  {σ : Type*} {c : σ → ℝ}

/-- *Integrality of $`\exp(B)`, coefficientwise.* If {lean}`B` has no constant term and its weighted
coefficients $`\|\operatorname{coeff}(m, B)\| \cdot \prod_i c_i^{m_i}` are at most
$`p^{-1 / (p - 1)}` for $`m \le n`, then the weighted coefficient of $`\exp(B)` at {lean}`n` is at
most $`1`. -/
theorem norm_coeff_subst_exp_mul_prod_le_one (hc : 0 ≤ c) {B : MvPowerSeries σ K}
    (hB : MvPowerSeries.constantCoeff B = 0) {n : σ →₀ ℕ}
    (hBn : ∀ m ≤ n, ‖MvPowerSeries.coeff m B‖ * m.prod (c · ^ ·) ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    ‖MvPowerSeries.coeff n ((exp K).subst B)‖ * n.prod (c · ^ ·) ≤ 1 := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hρ : 0 ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹) := by positivity
  -- The coefficients `1 / j!` of the exponential satisfy `‖1 / j!‖ p ^ (-j / (p - 1)) ≤ 1`.
  have h := hasGaussNorm_rescale_exp (p := p) (x := (1 : K)) hρ (by simp)
  have h1 := gaussNorm_rescale_exp (p := p) (x := (1 : K)) hρ (by simp)
  rw [rescale_one, RingHom.id_apply] at h h1
  exact norm_coeff_subst_mul_prod_le hc (.of_constantCoeff_zero hB) hBn
    fun j ↦ (le_gaussNorm _ _ _ h j).trans_eq h1

/-- If $`\|a\| \cdot r \le p^{-(p - 1 : \mathbb{R})^{-1}}` and {lean}`G` has zero constant term with
$`\|\operatorname{coeff}(d, G)\| \le r` for all $`\operatorname{degree}(d) \le B`, then
$`\exp (a \cdot G)` has integral coefficients in degrees at most {lean}`B`. -/
theorem norm_coeff_subst_exp_smul_le_one {a : K} {r : ℝ}
    (hr : ‖a‖ * r ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) {G : MvPowerSeries σ K}
    (hG : MvPowerSeries.constantCoeff G = 0) {B : ℕ}
    (h_le : ∀ d : σ →₀ ℕ, d.degree ≤ B → ‖MvPowerSeries.coeff d G‖ ≤ r)
    {m : σ →₀ ℕ} (hm : m.degree ≤ B) :
    ‖MvPowerSeries.coeff m ((exp K).subst (a • G))‖ ≤ 1 := by
  have haG : MvPowerSeries.constantCoeff (a • G) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_smul,
      MvPowerSeries.coeff_zero_eq_constantCoeff, hG, mul_zero]
  have h1 := norm_coeff_subst_exp_mul_prod_le_one (p := p) (K := K)
    (c := fun _ : σ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) haG (n := m) fun d hd ↦ by
      have hprod : d.prod (fun _ n ↦ (1 : ℝ) ^ n) = 1 := by simp [Finsupp.prod]
      rw [hprod, mul_one, MvPowerSeries.coeff_smul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (h_le d ((Finsupp.degree_mono hd).trans hm))
        (norm_nonneg a)).trans hr
  simpa [Finsupp.prod] using h1

/-- *Integrality of $`\exp(B)`.* If {lean}`B` has no constant term and a Gauss norm at radii
{lean}`c` of size at most $`p^{-1 / (p - 1)}`, then $`\exp(B)` has a Gauss norm at {lean}`c`. -/
theorem hasGaussNorm_subst_exp (hc : 0 ≤ c) {B : MvPowerSeries σ K}
    (hB : MvPowerSeries.constantCoeff B = 0) (hB' : MvPowerSeries.HasGaussNorm norm c B)
    (hBρ : MvPowerSeries.gaussNorm norm c B ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    MvPowerSeries.HasGaussNorm norm c ((exp K).subst B) :=
  ⟨1, Set.forall_mem_range.2 fun _ ↦ norm_coeff_subst_exp_mul_prod_le_one hc hB
    fun m _ ↦ (MvPowerSeries.le_gaussNorm _ _ _ hB' m).trans hBρ⟩

/-- *Integrality of $`\exp(B)`.* If {lean}`B` has no constant term and a Gauss norm at radii
{lean}`c` of size at most $`p^{-1 / (p - 1)}`, then the Gauss norm of $`\exp(B)` at {lean}`c` is at
most $`1`. -/
theorem gaussNorm_subst_exp_le_one (hc : 0 ≤ c) {B : MvPowerSeries σ K}
    (hB : MvPowerSeries.constantCoeff B = 0) (hB' : MvPowerSeries.HasGaussNorm norm c B)
    (hBρ : MvPowerSeries.gaussNorm norm c B ≤ (p : ℝ) ^ (-(p - 1 : ℝ)⁻¹)) :
    MvPowerSeries.gaussNorm norm c ((exp K).subst B) ≤ 1 :=
  ciSup_le fun _ ↦ norm_coeff_subst_exp_mul_prod_le_one hc hB
    fun m _ ↦ (MvPowerSeries.le_gaussNorm _ _ _ hB' m).trans hBρ

end PowerSeries
