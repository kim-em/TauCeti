/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Algebra.Polynomial.AevalDerivative
public import TauCeti.NumberTheory.MultipleZeta.Basic
import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# The comparison operator between the regularizations of multiple zeta values

The divergent multiple zeta values $`\zeta(1, \ldots)` can be regularized in two ways, through the
truncated sums (the _stuffle_ regularization $`Z_*`) and through iterated integrals (the _shuffle_
regularization $`Z_{\mathrm{sh}}`). Both are polynomials in a formal divergence parameter $`T`, and
Ihara, Kaneko and Zagier showed that they differ by an explicit $`\mathbb{R}`-linear operator
$`\rho` on $`\mathbb{R}[T]`: $`Z_{\mathrm{sh}} = \rho \circ Z_*`.

The operator is built from the power series
```
A (u) = exp (∑_{n ≥ 2} (-1)ⁿ ζ(n) uⁿ / n) = ∑ₖ aₖ uᵏ
```
(classically the Taylor expansion of $`e^{\gamma u} \Gamma(1 + u)` at $`u = 0`, a fact not used
here) by $`\rho (e^{T u}) = A (u) e^{T u}`, coefficientwise in $`u`. Equivalently,
$`\rho = A (d / dT)` is the power series $`A` in the derivative, and on monomials
```
ρ (Tᵐ) = ∑_{k ≤ m} (m! / (m - k)!) aₖ T^(m - k).
```
Since $`a_0 = 1`, the series $`A` is invertible and $`\rho` is a linear automorphism of
$`\mathbb{R}[T]`, with inverse $`A^{-1} (d / dT)`. It is not a ring homomorphism: $`\rho (T) = T`
but $`\rho (T^2) = T^2 + \zeta(2)`.

## Main definitions

* {forward}`TauCeti.MultipleZeta.logComparisonSeries`: the series
  $`\sum_{n \ge 2} (-1)^n \zeta(n) u^n / n`.
* {forward}`TauCeti.MultipleZeta.comparisonSeries`: its exponential $`A(u)`.
* {forward}`TauCeti.MultipleZeta.comparisonOperator`: the comparison operator $`\rho`, as a linear
  automorphism of $`\mathbb{R}[T]`.

## Main statements

* {forward}`TauCeti.MultipleZeta.comparisonOperator_X_pow`: the formula for $`\rho (T^m)`.
* {forward}`TauCeti.MultipleZeta.mk_comparisonOperator_coeff_rescale_exp`:
  $`\rho (e^{T u}) = A (u) e^{T u}`.
* {forward}`TauCeti.MultipleZeta.comparisonOperator_symm_apply`: the inverse of $`\rho` is
  $`A^{-1} (d / dT)`.
* The first coefficients $`a_0 = 1`, $`a_1 = 0`, $`a_2 = \zeta(2) / 2`, $`a_3 = -\zeta(3) / 3`, and
  the values $`\rho (1) = 1`, $`\rho (T) = T`, $`\rho (T^2) = T^2 + \zeta(2)` and
  $`\rho (T^3) = T^3 + 3 \zeta(2) T - 2 \zeta(3)`.
* {forward}`TauCeti.MultipleZeta.comparisonOperator_X_mul_X_ne`:
  $`\rho (T \cdot T) \ne \rho (T) \cdot \rho (T)`, so $`\rho` is not multiplicative.

## References

* K. Ihara, M. Kaneko, D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compositio Math. 142 (2006), §2, (2.1)–(2.2).
-/

public section

noncomputable section

open Finset Polynomial

namespace TauCeti

namespace MultipleZeta

/-- The series $`\sum_{n \ge 2} (-1)^n \zeta(n) u^n / n`, the logarithm of the comparison series. -/
def logComparisonSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if 2 ≤ n then (-1) ^ n * multipleZeta [n] / n else 0

/-- The coefficient of $`u^n` in the logarithm of the comparison series is $`(-1)^n \zeta(n) / n`
for $`n \ge 2`, and $`0` for $`n \le 1`. -/
@[simp]
theorem coeff_logComparisonSeries (n : ℕ) :
    PowerSeries.coeff n logComparisonSeries =
      if 2 ≤ n then (-1) ^ n * multipleZeta [n] / n else 0 :=
  PowerSeries.coeff_mk _ _

/-- The logarithm of the comparison series is divisible by $`u^2`. -/
theorem X_sq_dvd_logComparisonSeries : PowerSeries.X ^ 2 ∣ logComparisonSeries :=
  PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ by
    rw [coeff_logComparisonSeries, ite_eq_right (by omega)]

@[simp]
theorem constantCoeff_logComparisonSeries :
    PowerSeries.constantCoeff logComparisonSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logComparisonSeries,
    ite_eq_right (by omega)]

/-- *The comparison series* $`A (u) = \exp (\sum_{n \ge 2} (-1)^n \zeta(n) u^n / n)`. -/
def comparisonSeries : PowerSeries ℝ :=
  (PowerSeries.exp ℝ).subst logComparisonSeries

/-- The comparison series is the substitution of its logarithm into the exponential series. -/
theorem comparisonSeries_eq_subst :
    comparisonSeries = (PowerSeries.exp ℝ).subst logComparisonSeries :=
  (rfl)

/-- $`a_0 = 1`. -/
@[simp]
theorem constantCoeff_comparisonSeries : PowerSeries.constantCoeff comparisonSeries = 1 := by
  rw [comparisonSeries_eq_subst, PowerSeries.constantCoeff_subst_of_constantCoeff_zero'
    constantCoeff_logComparisonSeries, PowerSeries.constantCoeff_exp, map_one]

/-- $`a_1 = 0`. -/
@[simp]
theorem coeff_one_comparisonSeries : PowerSeries.coeff 1 comparisonSeries = 0 := by
  rw [comparisonSeries_eq_subst, PowerSeries.coeff_one_subst constantCoeff_logComparisonSeries,
    coeff_logComparisonSeries, ite_eq_right (by omega), mul_zero]

/-- $`a_2 = \zeta(2) / 2`. -/
@[simp]
theorem coeff_two_comparisonSeries :
    PowerSeries.coeff 2 comparisonSeries = multipleZeta [2] / 2 := by
  rw [comparisonSeries_eq_subst, PowerSeries.coeff_two_subst constantCoeff_logComparisonSeries,
    coeff_logComparisonSeries, coeff_logComparisonSeries]
  simp [PowerSeries.coeff_exp]

/-- $`a_3 = -\zeta(3) / 3`. -/
@[simp]
theorem coeff_three_comparisonSeries :
    PowerSeries.coeff 3 comparisonSeries = -multipleZeta [3] / 3 := by
  obtain ⟨h, hh⟩ := X_sq_dvd_logComparisonSeries
  -- the powers `(u² h) ^ k` with `k ≥ 2` have no `u³` term
  have hpow (k : ℕ) (hk : 2 ≤ k) : PowerSeries.coeff 3 (logComparisonSeries ^ k) = 0 := by
    rw [hh, mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [comparisonSeries_eq_subst, PowerSeries.coeff_subst_eq_sum_range _
    constantCoeff_logComparisonSeries, sum_range_succ, sum_range_succ, hpow 3 (by omega),
    hpow 2 (by omega), sum_range_succ, sum_range_one, pow_one, coeff_logComparisonSeries]
  norm_num [PowerSeries.coeff_exp, PowerSeries.coeff_one]

private theorem aevalDerivative_comparisonSeries_mul_inv :
    aevalDerivative comparisonSeries * aevalDerivative comparisonSeries⁻¹ = 1 := by
  rw [← map_mul, PowerSeries.mul_inv_cancel _ (by simp), map_one]

private theorem aevalDerivative_inv_mul_comparisonSeries :
    aevalDerivative comparisonSeries⁻¹ * aevalDerivative comparisonSeries = 1 := by
  rw [← map_mul, PowerSeries.inv_mul_cancel _ (by simp), map_one]

/-- *The comparison operator* $`\rho = A (d / dT)` of Ihara, Kaneko and Zagier, as a linear
automorphism of $`\mathbb{R}[T]`. It is characterized by $`\rho (e^{T u}) = A (u) e^{T u}`,
coefficientwise in $`u`, and its inverse is $`A^{-1} (d / dT)`. -/
def comparisonOperator : ℝ[X] ≃ₗ[ℝ] ℝ[X] :=
  .ofLinearMap (aevalDerivative comparisonSeries) (aevalDerivative comparisonSeries⁻¹)
    aevalDerivative_comparisonSeries_mul_inv aevalDerivative_inv_mul_comparisonSeries

/-- The comparison operator is the power series $`A` in the derivative $`d / dT`. -/
theorem comparisonOperator_apply (p : ℝ[X]) :
    comparisonOperator p = aevalDerivative comparisonSeries p :=
  (rfl)

/-- The inverse of the comparison operator is $`A^{-1} (d / dT)`. -/
theorem comparisonOperator_symm_apply (p : ℝ[X]) :
    comparisonOperator.symm p = aevalDerivative comparisonSeries⁻¹ p :=
  (rfl)

/-- *The comparison operator on monomials.*
$`\rho (T^m) = \sum_{k \le m} (m! / (m - k)!) a_k T^{m - k}`. -/
theorem comparisonOperator_X_pow (m : ℕ) :
    comparisonOperator (X ^ m) = ∑ k ∈ range (m + 1),
      C ((m.descFactorial k : ℝ) * PowerSeries.coeff k comparisonSeries) * X ^ (m - k) := by
  rw [comparisonOperator_apply, aevalDerivative_X_pow]

/-- *The comparison operator on the exponential generating series.* Coefficientwise in $`u`,
$`\rho (e^{T u}) = A (u) e^{T u}`. -/
theorem mk_comparisonOperator_coeff_rescale_exp :
    PowerSeries.mk (fun m ↦ comparisonOperator
        (PowerSeries.coeff m (PowerSeries.rescale X (PowerSeries.exp ℝ[X])))) =
      PowerSeries.map C comparisonSeries * PowerSeries.rescale X (PowerSeries.exp ℝ[X]) := by
  simp only [comparisonOperator_apply]
  exact mk_aevalDerivative_coeff_rescale_exp comparisonSeries

/-- $`\rho (1) = 1`. -/
@[simp]
theorem comparisonOperator_one : comparisonOperator 1 = 1 := by
  simpa using comparisonOperator_X_pow 0

/-- $`\rho (T) = T`. -/
@[simp]
theorem comparisonOperator_X : comparisonOperator X = X := by
  simpa [sum_range_succ] using comparisonOperator_X_pow 1

/-- $`\rho (T^2) = T^2 + \zeta(2)`. -/
@[simp]
theorem comparisonOperator_X_sq : comparisonOperator (X ^ 2) = X ^ 2 + C (multipleZeta [2]) := by
  rw [comparisonOperator_X_pow]
  simp [sum_range_succ, Nat.descFactorial_succ, -map_mul, mul_div_cancel₀]

/-- $`\rho (T^3) = T^3 + 3 \zeta(2) T - 2 \zeta(3)`. -/
@[simp]
theorem comparisonOperator_X_pow_three :
    comparisonOperator (X ^ 3) =
      X ^ 3 + C (3 * multipleZeta [2]) * X - C (2 * multipleZeta [3]) := by
  -- the terms `k = 2, 3` carry `a₂ = ζ(2) / 2` and `a₃ = -ζ(3) / 3`, scaled by `3!/1! = 3!/0! = 6`
  have h₂ : (6 : ℝ) * (multipleZeta [2] / 2) = 3 * multipleZeta [2] := by ring
  have h₃ : (6 : ℝ) * (-multipleZeta [3] / 3) = -(2 * multipleZeta [3]) := by ring
  rw [comparisonOperator_X_pow]
  simp [sum_range_succ, Nat.descFactorial_succ, -map_mul, h₂, h₃, sub_eq_add_neg]

/-- *The comparison operator is not multiplicative*: $`\rho (T \cdot T) = T^2 + \zeta(2)`, while
$`\rho (T) \cdot \rho (T) = T^2`. -/
theorem comparisonOperator_X_mul_X_ne :
    comparisonOperator (X * X) ≠ comparisonOperator X * comparisonOperator X := by
  rw [comparisonOperator_X, ← sq, comparisonOperator_X_sq, ne_eq, add_eq_left, C_eq_zero]
  exact (multipleZeta_pos (admissible_cons.mpr ⟨le_rfl, positiveIndex_nil⟩)).ne'

end MultipleZeta

end TauCeti
