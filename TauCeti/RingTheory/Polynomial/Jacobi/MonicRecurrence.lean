/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Jacobi.Recurrence
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import scripts.DocRoles

set_option doc.verso true

/-!
# The monic three-term recurrence of the Jacobi polynomials

Over $`\mathbb{R}`, for $`-2 < \alpha + \beta`, the Jacobi polynomial $`P_n^{(\alpha,\beta)}` =
{forward_lean}`Polynomial.jacobi α β n` has degree $`n`, and dividing it by its leading coefficient
gives the monic polynomials of a three-term recurrence
$`p_{n+2} = (X - a_{n+1}) p_{n+1} - c_{n+1} p_n`, that is {name}`Polynomial.monicThreeTerm` applied
to $`a` and $`c`, with the explicit coefficients (DLMF 18.9.2, divided by the leading coefficients)

* $`a_0 = (\beta - \alpha) / (\alpha + \beta + 2)` and
  $`a_k = (\beta^2 - \alpha^2) / ((2k + \alpha + \beta) (2k + \alpha + \beta + 2))` for $`k \ge 1`;
* $`c_1 = 4 (1 + \alpha) (1 + \beta) / ((\alpha + \beta + 2)^2 (\alpha + \beta + 3))` and
  $`c_k = 4k (k + \alpha) (k + \beta) (k + \alpha + \beta) / ((2k + \alpha + \beta)^2 ((2k + \alpha + \beta)^2 - 1))`
  for $`k \ge 2`.

The indices $`0` and $`1` are listed separately because the uniform formulas read $`0 / 0` there, at
$`\alpha + \beta = 0` and at $`\alpha + \beta = -1` respectively. This is the form in which the
recurrence coefficients of the Jacobi polynomials can be fed to statements about general three-term
recurrences, for instance about the asymptotic distribution of their zeros: as $`k \to \infty`,
$`a_k \to 0` and $`c_k \to 1/4`.

The proof compares the coefficients of $`X^{n+2}` in the three-term recurrence
{name}`Polynomial.jacobi_succ_succ` to get the ratio of consecutive leading coefficients, and then
divides the recurrence by the leading coefficient of $`P_{n+2}^{(\alpha,\beta)}`.

## Main results

* {forward}`Polynomial.jacobi_eq_C_mul_monicThreeTerm`: $`P_n^{(\alpha,\beta)}` is its leading
  coefficient times $`\operatorname{monicThreeTerm}(a, c, n)`.

## References

* _NIST Digital Library of Mathematical Functions_, {url}`https://dlmf.nist.gov/18`, 18.9.1, 18.9.2.
* G. Szegő, _Orthogonal Polynomials_, AMS Colloquium Publications 23, (4.5.1).
-/

public section

namespace Polynomial

/-- Comparing the coefficients of $`X^{n+2}` in the three-term recurrence
{name}`Polynomial.jacobi_succ_succ` relates the coefficient of $`X^{n+2}` in
$`P_{n+2}^{(\alpha,\beta)}` to the coefficient of $`X^{n+1}` in $`P_{n+1}^{(\alpha,\beta)}`. -/
private theorem coeff_jacobi_add_two {R : Type*} [CommRing R] [Algebra ℚ R] (α β : R) (n : ℕ) :
    2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2) * (jacobi α β (n + 2)).coeff (n + 2) =
      (2 * n + α + β + 3) * ((2 * n + α + β + 4) * (2 * n + α + β + 2)) *
        (jacobi α β (n + 1)).coeff (n + 1) := by
  have h := congrArg (fun p : R[X] ↦ p.coeff (n + 2)) (jacobi_succ_succ α β n)
  have h₁ : (jacobi α β (n + 1)).coeff (n + 2) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_jacobi_le α β (n + 1)).trans_lt (by omega))
  have h₀ : (jacobi α β n).coeff (n + 2) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_jacobi_le α β n).trans_lt (by omega))
  simpa only [coeff_C_mul, coeff_sub, mul_assoc, add_mul, coeff_add, coeff_X_mul, h₀, h₁,
    mul_zero, add_zero, sub_zero] using h

/-- The Jacobi polynomial of degree one in monic form,
$`P_1^{(\alpha,\beta)} = ((\alpha + \beta + 2) / 2) (X - (\beta - \alpha) / (\alpha + \beta + 2))`,
when $`\alpha + \beta + 2 \ne 0`. -/
private theorem jacobi_one_eq_C_mul {α β : ℝ} (h : α + β + 2 ≠ 0) :
    jacobi α β 1 = C ((α + β + 2) / 2) * (X - C ((β - α) / (α + β + 2))) := by
  have hinv : C (2⁻¹ : ℝ) * 2 = 1 := by
    rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1]
  have h₁ : C ((α + β + 2) / 2) = C 2⁻¹ * C (α + β + 2) := by
    rw [← C_mul, div_eq_inv_mul]
  have h₂ : C ((α + β + 2) / 2) * C ((β - α) / (α + β + 2)) = C 2⁻¹ * C (β - α) := by
    rw [← C_mul, ← C_mul]
    congr 1
    field_simp
  rw [jacobi_one, Algebra.smul_def, algebraMap_apply]
  simp only [one_div, map_inv₀, map_ofNat, map_add, map_sub, map_one] at h₁ h₂ ⊢
  linear_combination -X * h₁ + h₂ - (C α + 1) * hinv

/-- The scalar identity behind the coefficient $`a_{n+1}` of the monic recurrence:
$`D \mathcal{l}_{n+2} a_{n+1} = -(2n + \alpha + \beta + 3) (\alpha^2 - \beta^2) \mathcal{l}_{n+1}`,
where $`D` is the factor in front of $`P_{n+2}^{(\alpha,\beta)}` in
{name}`Polynomial.jacobi_succ_succ` and $`\mathcal{l}_k` is the coefficient of $`X^k` in
$`P_k^{(\alpha,\beta)}`. -/
private theorem coeff_jacobi_mul_recA {α β : ℝ} (h : -2 < α + β) (n : ℕ) :
    2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2) * (jacobi α β (n + 2)).coeff (n + 2) *
        (if n + 1 = 0 then (β - α) / (α + β + 2)
          else (β ^ 2 - α ^ 2) /
            ((2 * ((n + 1 : ℕ) : ℝ) + α + β) * (2 * ((n + 1 : ℕ) : ℝ) + α + β + 2))) =
      -((2 * n + α + β + 3) * (α ^ 2 - β ^ 2) * (jacobi α β (n + 1)).coeff (n + 1)) := by
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have h₁ : (0 : ℝ) < 2 * n + α + β + 2 := by linarith
  have h₂ : (0 : ℝ) < 2 * n + α + β + 4 := by linarith
  have hden : (2 * ((n + 1 : ℕ) : ℝ) + α + β) * (2 * ((n + 1 : ℕ) : ℝ) + α + β + 2) =
      (2 * n + α + β + 2) * (2 * n + α + β + 4) := by
    push_cast
    ring
  rw [ite_eq_right n.add_one_ne_zero, coeff_jacobi_add_two, hden]
  field_simp
  ring

/-- The scalar identity behind the coefficient $`c_{n+1}` of the monic recurrence:
$`D \mathcal{l}_{n+2} c_{n+1} = 2 (n + 1 + \alpha) (n + 1 + \beta) (2n + \alpha + \beta + 4) \mathcal{l}_n`,
with $`D` and $`\mathcal{l}_k` as in {name}`coeff_jacobi_mul_recA`. -/
private theorem coeff_jacobi_mul_recC {α β : ℝ} (h : -2 < α + β) (n : ℕ) :
    2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2) * (jacobi α β (n + 2)).coeff (n + 2) *
        (if n + 1 = 1 then 4 * (1 + α) * (1 + β) / ((α + β + 2) ^ 2 * (α + β + 3))
          else 4 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) + α) * ((n + 1 : ℕ) + β) *
              ((n + 1 : ℕ) + α + β) /
            ((2 * ((n + 1 : ℕ) : ℝ) + α + β) ^ 2 * ((2 * ((n + 1 : ℕ) : ℝ) + α + β) ^ 2 - 1))) =
      2 * (n + 1 + α) * (n + 1 + β) * (2 * n + α + β + 4) * (jacobi α β n).coeff n := by
  rw [coeff_jacobi_add_two]
  rcases n with _ | m
  · have h₂ : 0 < α + β + 2 := by linarith
    have h₃ : 0 < α + β + 3 := by linarith
    rw [jacobi_one_eq_C_mul h₂.ne']
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, ↓reduceIte, jacobi_zero,
      AddMonoidAlgebra.coeff_one_zero, coeff_C_mul, coeff_sub, coeff_X_one, coeff_C_succ, sub_zero,
      mul_one]
    field_simp
    ring
  -- For `n = m + 1`, express the coefficient of `X^{m+2}` in `Pₘ₊₂^{(α,β)}` through the one of
  -- `X^{m+1}` in `Pₘ₊₁^{(α,β)}`, by `coeff_jacobi_add_two` at `m`.
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  have h₁ : (0 : ℝ) < m + α + β + 2 := by linarith
  have h₂ : (0 : ℝ) < 2 * m + α + β + 2 := by linarith
  have h₃ : (0 : ℝ) < 2 * m + α + β + 3 := by linarith
  have h₅ : (0 : ℝ) < 2 * m + α + β + 5 := by linarith
  have hsq : (2 * ((m + 1 + 1 : ℕ) : ℝ) + α + β) ^ 2 - 1 =
      (2 * m + α + β + 3) * (2 * m + α + β + 5) := by
    push_cast
    ring
  have hℓ : (jacobi α β (m + 2)).coeff (m + 2) =
      (2 * m + α + β + 3) * ((2 * m + α + β + 4) * (2 * m + α + β + 2)) *
        (jacobi α β (m + 1)).coeff (m + 1) /
          (2 * (m + 2) * (m + α + β + 2) * (2 * m + α + β + 2)) :=
    eq_div_of_mul_eq (by positivity) (by rw [mul_comm]; exact coeff_jacobi_add_two α β m)
  rw [ite_eq_right (by omega : m + 1 + 1 ≠ 1), hsq, hℓ]
  push_cast
  have h₆ : (0 : ℝ) < 2 * (m + 1 + 1) + α + β := by linarith
  field_simp
  ring

/-- *The monic three-term recurrence of the Jacobi polynomials* (DLMF 18.9.2 divided by the leading
coefficients). For $`-2 < \alpha + \beta`, the Jacobi polynomial $`P_n^{(\alpha,\beta)}` is its
leading coefficient times the {lean}`n`-th monic polynomial of the three-term recurrence with
coefficients $`a_0 = (\beta - \alpha) / (\alpha + \beta + 2)`,
$`a_k = (\beta^2 - \alpha^2) / ((2k + \alpha + \beta) (2k + \alpha + \beta + 2))` for $`k \ge 1`,
$`c_1 = 4 (1 + \alpha) (1 + \beta) / ((\alpha + \beta + 2)^2 (\alpha + \beta + 3))` and
$`c_k = 4k (k + \alpha) (k + \beta) (k + \alpha + \beta) / ((2k + \alpha + \beta)^2 ((2k + \alpha + \beta)^2 - 1))`
for $`k \ge 2`. -/
theorem jacobi_eq_C_mul_monicThreeTerm {α β : ℝ} (h : -2 < α + β) (n : ℕ) :
    jacobi α β n = C (jacobi α β n).leadingCoeff *
      monicThreeTerm
        (fun k : ℕ => if k = 0 then (β - α) / (α + β + 2)
          else (β ^ 2 - α ^ 2) / ((2 * k + α + β) * (2 * k + α + β + 2)))
        (fun k : ℕ => if k = 1 then 4 * (1 + α) * (1 + β) / ((α + β + 2) ^ 2 * (α + β + 3))
          else 4 * k * (k + α) * (k + β) * (k + α + β) /
            ((2 * k + α + β) ^ 2 * ((2 * k + α + β) ^ 2 - 1))) n := by
  set a : ℕ → ℝ := fun k : ℕ => if k = 0 then (β - α) / (α + β + 2)
    else (β ^ 2 - α ^ 2) / ((2 * k + α + β) * (2 * k + α + β + 2)) with ha
  set c : ℕ → ℝ := fun k : ℕ =>
    if k = 1 then 4 * (1 + α) * (1 + β) / ((α + β + 2) ^ 2 * (α + β + 3))
    else 4 * k * (k + α) * (k + β) * (k + α + β) /
      ((2 * k + α + β) ^ 2 * ((2 * k + α + β) ^ 2 - 1)) with hc
  rw [leadingCoeff, natDegree_jacobi α β n (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add h n)]
  clear_value a c
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [jacobi_one_eq_C_mul (by linarith), monicThreeTerm_one, ha]
    simp
  | more n ih₀ ih₁ =>
    -- Multiply the claimed identity by the leading coefficient of the recurrence
    -- `Polynomial.jacobi_succ_succ`, substitute the induction hypotheses, and compare the
    -- coefficients of `X pₙ₊₁`, `pₙ₊₁` and `pₙ` with the three scalar identities `e₁`, `e₂`, `e₃`.
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    have hD : (2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2) : ℝ) ≠ 0 := by
      have h₁ : (0 : ℝ) < n + α + β + 2 := by linarith
      have h₂ : (0 : ℝ) < 2 * n + α + β + 2 := by linarith
      positivity
    have e₁ := congrArg C (coeff_jacobi_add_two α β n)
    have e₂ : C (2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2) *
        (jacobi α β (n + 2)).coeff (n + 2) * a (n + 1)) =
          C (-((2 * n + α + β + 3) * (α ^ 2 - β ^ 2) * (jacobi α β (n + 1)).coeff (n + 1))) := by
      rw [ha]
      exact congrArg C (coeff_jacobi_mul_recA h n)
    have e₃ : C (2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2) *
        (jacobi α β (n + 2)).coeff (n + 2) * c (n + 1)) =
          C (2 * (n + 1 + α) * (n + 1 + β) * (2 * n + α + β + 4) * (jacobi α β n).coeff n) := by
      rw [hc]
      exact congrArg C (coeff_jacobi_mul_recC h n)
    rw [monicThreeTerm_add_two]
    refine mul_left_cancel₀ (C_ne_zero.mpr hD) ?_
    rw [jacobi_succ_succ, ih₀, ih₁]
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_natCast, map_ofNat,
      map_one] at e₁ e₂ e₃ ⊢
    linear_combination -(X * monicThreeTerm a c (n + 1)) * e₁ +
      monicThreeTerm a c (n + 1) * e₂ + monicThreeTerm a c n * e₃

end Polynomial
