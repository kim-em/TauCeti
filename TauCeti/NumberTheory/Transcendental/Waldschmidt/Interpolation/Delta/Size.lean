/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Delta.Operator
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.EntryPolynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The size of the delta-row entries of Waldschmidt's interpolation matrix

In the homogeneous rational case of Waldschmidt's lower bound for linear forms in logarithms, the
linear form is $`a_1 \lambda_1 + \cdots + a_m \lambda_m` with integers $`a_j`, $`a_m \ne 0`, so the
normalized coefficients $`\beta_0 = 0`, $`\beta_j = -a_j / a_m` are rational, and the rows of the
interpolation matrix are Baker's delta polynomials $`\prod_i \Delta(q z_i; \tau_i)` with $`q = a_m`
({name}`TauCeti.waldschmidtDelta`), $`\Delta(X; k) = (X + 1) \cdots (X + k) / k!`. At rational
coefficients $`b`, an entry is a rational number times the exponential factor
$`\alpha_1^{t s_1} \cdots \alpha_m^{t s_m}` ({name}`TauCeti.waldschmidtOperatorEntry_map_algebraMap`
and {name}`TauCeti.map_waldschmidtDelta`): the rational number is the value at $`b` of
{name}`TauCeti.waldschmidtEntryPolynomial`. Liouville's inequality for a nonzero minor of the matrix
then needs the denominators of these rational numbers, given by
{name}`Subring.mul_waldschmidtOperatorEntry_waldschmidtDelta_mem`, and their absolute values, which
this file bounds.

By the formula {name}`TauCeti.waldschmidtOperatorEntry_prod_aeval_X` for separated rows, the
rational factor of the entry of the operator $`P(\partial/\partial z_0)` at the grid point
$`x = s \cdot y` is

$`\left(\sum_k k! P^{[k]}(t) q^k \Delta^{[k]}(q x_0; \tau_0)\right) \Delta(q x_1; \tau_1) \cdots \Delta(q x_{m-1}; \tau_{m-1})`,

where $`{}^{[k]}` denotes the $`k`-th Hasse derivative and the factor $`q^k` comes from the
rescaling $`z_0 \mapsto q z_0`
({name (scope := "TauCeti.Algebra.Polynomial.Taylor")}`Polynomial.eval_hasseDeriv_comp_C_mul_X`). If
$`|q x_i| \le N_i`, Baker's size bound
{name}`TauCeti.abs_eval_hasseDeriv_multichoose_X_add_one_pow_le` bounds each value of $`\Delta` and
of its Hasse derivatives by $`2^{N_i + \tau_i + 1}`, and the factorial-weighted sum
$`\sum_{k \le \tau_0} k! |q|^k` is at most $`(1 + \tau_0 |q|)^{\tau}_0`
({name (scope := "TauCeti.Data.Nat.Choose.Bounds")}`Nat.sum_range_factorial_mul_pow_le`). In the
homogeneous rational case $`q x_0 = 0` and $`q x_j = a_m s_j - a_j s_m`
({name}`TauCeti.mul_waldschmidtPoint_waldschmidtNormalize_zero` and
{name}`TauCeti.mul_waldschmidtPoint_waldschmidtNormalize_succ`), so $`|s_j| \le S_j` allows
$`N_0 = 0` and $`N_j = |a_m| S_j + |a_j| S_m`
({forward}`TauCeti.abs_intCast_mul_waldschmidtPoint_waldschmidtNormalize_le`). For the
delta-operator columns $`\delta_k(\partial/\partial z_0; \sigma)` and $`|t| \le T_1`, the Hasse
derivatives of the operator are bounded by
{name}`TauCeti.abs_eval_intCast_hasseDeriv_waldschmidtDeltaOperator_le`. All the integer grid,
derivative, degree and denominator parameters are kept separate.

## Main results

* {forward}`TauCeti.abs_intCast_mul_waldschmidtPoint_waldschmidtNormalize_le`: the bounds $`N_i` on
  the grid coordinates for integer coefficients.
* {forward}`TauCeti.abs_eval_waldschmidtEntryPolynomial_waldschmidtDelta_le`: if
  $`|P^{[k]}(t)| \le H` for $`k \le \tau_0` and $`|q x_i| \le N_i`, this rational number has
  absolute value at most $`H (1 + \tau_0 |q|)^{\tau_0} 2^{\sum_i (N_i + \tau_i + 1)}`.
* {forward}`TauCeti.abs_eval_waldschmidtEntryPolynomial_waldschmidtDelta_waldschmidtDeltaOperator_le`:
  the same with $`H = 2^{\lfloor \sigma / k \rfloor (T_1 + k + 1) + (T_1 + (\sigma \bmod k) + 1)}`
  for the delta-operator columns.

* {forward}`TauCeti.l1Norm_waldschmidtDelta_le`: the coefficient-length bound for the delta rows.
* {forward}`TauCeti.l1Norm_waldschmidtEntryPolynomial_waldschmidtDelta_le`: a parameter-only bound
  on the coefficient length of the entry polynomial in the normalized coefficients.
* {forward}`TauCeti.l1Norm_waldschmidtEntryPolynomial_waldschmidtDelta_waldschmidtDeltaOperator_le`:
  the coefficient-length bound with the explicit delta-operator bound substituted for $`H`.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Springer (2000),
  §9.2.1, Lemma 9.11, and §9.3.2.
* A. Baker, _A sharpening of the bounds for linear forms in logarithms_, Acta Arith. *21*
  (1972), 117–129.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {n : ℕ}

/-- *The grid in the rational case.* Let the linear form
$`a_0 + a_1 \lambda_1 + \cdots + a_m \lambda_m` have integer coefficients with $`a_m \ne 0`,
normalized to the coefficients $`\beta_0 = -a_0 / a_m`, $`\beta_j = -a_j / a_m`, and let
$`|s_j| \le S_j`. Then the coordinates of $`a_m (s \cdot y)` are bounded by $`|a_0| S_m` for $`z_0`
and by $`|a_m| S_j + |a_j| S_m` for $`z_j`, so $`q = a_m` and these bounds are admissible in
{forward}`TauCeti.abs_eval_waldschmidtEntryPolynomial_waldschmidtDelta_le`. -/
theorem abs_intCast_mul_waldschmidtPoint_waldschmidtNormalize_le (a₀ : ℤ) {a : Fin (n + 1) → ℤ}
    (ha : a (Fin.last n) ≠ 0) {s : Fin (n + 1) → ℤ} {S : Fin (n + 1) → ℕ}
    (hs : ∀ j, (s j).natAbs ≤ S j) (i : Fin (n + 1)) :
    |(a (Fin.last n) : ℚ) * waldschmidtPoint (waldschmidtNormalize (a₀ : ℚ) fun j ↦ (a j : ℚ)) s i|
      ≤ (Fin.cons (a₀.natAbs * S (Fin.last n)) fun k ↦
          (a (Fin.last n)).natAbs * S k.castSucc + (a k.castSucc).natAbs * S (Fin.last n) :
        Fin (n + 1) → ℕ) i := by
  have ha' : ((a (Fin.last n) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have habs (z : ℤ) : |(z : ℚ)| = z.natAbs := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
  have hs' (j : Fin (n + 1)) : |(s j : ℚ)| ≤ S j := by
    rw [habs]
    exact_mod_cast hs j
  cases i using Fin.cases with
  | zero =>
    rw [mul_waldschmidtPoint_waldschmidtNormalize_zero (c := fun j ↦ (a j : ℚ)) ha', Fin.cons_zero,
      abs_neg, abs_mul, habs a₀, Nat.cast_mul, mul_comm]
    gcongr
    exact hs' _
  | succ k =>
    rw [mul_waldschmidtPoint_waldschmidtNormalize_succ (c := fun j ↦ (a j : ℚ)) ha',
      Fin.cons_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · rw [habs]
      gcongr
      exact hs' _
    · rw [habs (a k.castSucc), mul_comm]
      gcongr
      exact hs' _

/-- *The size of the delta-row entries.* Let the coefficients {lean}`b` be rational, let {lean}`q`
be an integer with $`|q x_i| \le N_i` for the coordinates of the grid point $`x = s \cdot y`, and
let the operator {lean}`P` satisfy $`|P^{[k]}(t)| \le H` for its Hasse derivatives of order
$`k \le \tau_0`. Then the rational factor of the entry of $`P(\partial/\partial z_0)` on the delta
row $`\prod_i \Delta(q z_i; \tau_i)` has absolute value at most
$`H (1 + \tau_0 |q|)^{\tau_0} 2^{\sum_i (N_i + \tau_i + 1)}`. -/
theorem abs_eval_waldschmidtEntryPolynomial_waldschmidtDelta_le {b : Fin (n + 1) → ℚ} {t : ℤ}
    {s : Fin (n + 1) → ℤ} {q : ℤ} {N : Fin (n + 1) → ℕ}
    (hx : ∀ i, |(q : ℚ) * waldschmidtPoint b s i| ≤ N i) {τ : Fin (n + 1) →₀ ℕ}
    {P : Polynomial ℚ} {H : ℚ} (hP : ∀ k ≤ τ 0, |(Polynomial.hasseDeriv k P).eval (t : ℚ)| ≤ H) :
    |eval b (waldschmidtEntryPolynomial t s P (waldschmidtDelta q τ))| ≤
      H * (1 + τ 0 * |(q : ℚ)|) ^ τ 0 * 2 ^ ∑ i, (N i + τ i + 1) := by
  have hH : 0 ≤ H := (abs_nonneg _).trans (hP 0 (Nat.zero_le _))
  -- The factors `Δ(q xᵢ; τᵢ)` of the coordinates other than `z₀`.
  have hprod : |∏ i : Fin n, ((Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ) (τ i.succ)).comp
      (Polynomial.C (q : ℚ) * Polynomial.X)).eval (waldschmidtPoint b s i.succ)| ≤
      ∏ i : Fin n, (2 : ℚ) ^ (N i.succ + τ i.succ + 1) := by
    rw [abs_prod]
    exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      simpa only [Polynomial.hasseDeriv_zero', pow_zero, pow_one, one_mul] using
        abs_eval_hasseDeriv_multichoose_X_add_one_pow_comp_C_mul_X_le (hx i.succ) (τ i.succ) 1 0
  have hentry := waldschmidtOperatorEntry_eq_aeval (fun _ ↦ (1 : ℚ)) b t s
    (waldschmidtDelta q τ) P
  simp only [aeval_eq_eval, one_zpow, prod_const_one, mul_one] at hentry
  rw [← hentry, waldschmidtDelta_def, waldschmidtOperatorEntry_prod_aeval_X]
  simp only [Algebra.algebraMap_self, Polynomial.map_id, one_zpow, prod_const_one, mul_one]
  rw [abs_mul, Fin.sum_univ_succ, pow_add, ← mul_assoc]
  have h0 :=
    abs_sum_eval_iterate_derivative_mul_eval_hasseDeriv_multichoose_X_add_one_comp_C_mul_X_le
      (hx 0) hP
  exact mul_le_mul h0 (hprod.trans_eq (prod_pow_eq_pow_sum _ _ _)) (abs_nonneg _) (by positivity)

/-- *The coefficient length of the delta rows.* The product $`\prod_i \Delta(q X_i; \tau_i)` has
length at most $`\prod_i (\tau_i + 1) \max(1, \|q\|)^{\tau_i}`. -/
theorem l1Norm_waldschmidtDelta_le (q : ℤ) (τ : Fin (n + 1) →₀ ℕ) :
    (waldschmidtDelta (K := ℚ) q τ).l1Norm ≤
      ∏ i, ((τ i + 1 : ℝ) * max 1 ‖(q : ℚ)‖ ^ τ i) := by
  rw [waldschmidtDelta_def]
  refine (l1Norm_prod_le _ _).trans (prod_le_prod₀ (fun _ _ ↦ l1Norm_nonneg _) fun i _ ↦ ?_)
  simp only [Algebra.algebraMap_self, Polynomial.map_id]
  refine (Polynomial.l1Norm_toMvPolynomial i _).le.trans
    ((Polynomial.l1Norm_comp_le _ _).trans ?_)
  have hΔ : (Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ) (τ i)).l1Norm ≤ τ i + 1 := by
    simpa using l1Norm_taylor_multichoose_X_add_one_le (x := 0) (n := 0) (by simp) (τ i)
  rw [natDegree_multichoose_X_add_one, Polynomial.C_mul_X_eq_monomial,
    Polynomial.l1Norm_monomial]
  exact mul_le_mul_of_nonneg_right hΔ (by positivity)

/-- *The coefficient length of the delta-row entries.* If $`|s_j| \le S` and the Hasse derivatives
of {lean}`P` at {lean}`t` have norm at most {lean}`H`, then the entry polynomial in the normalized
coefficients has length at most
$`H \prod_i \left((\tau_i + 1) \max(1, \|q\|)^{\tau_i}\right) (|\tau| + 2 S + 1)^{|\tau|}`. This
bound depends only on the grid, row degrees, rescaling, and operator bound. -/
theorem l1Norm_waldschmidtEntryPolynomial_waldschmidtDelta_le {t : ℤ} {P : Polynomial ℚ} {H : ℝ}
    (hP : ∀ k, ‖(Polynomial.hasseDeriv k P).eval (t : ℚ)‖ ≤ H)
    {s : Fin (n + 1) → ℤ} {S : ℕ} (hs : ∀ j, (s j).natAbs ≤ S)
    (q : ℤ) (τ : Fin (n + 1) →₀ ℕ) :
    (waldschmidtEntryPolynomial t s P (waldschmidtDelta q τ)).l1Norm ≤
      H * (∏ i, ((τ i + 1 : ℝ) * max 1 ‖(q : ℚ)‖ ^ τ i)) *
        (τ.degree + 2 * S + 1 : ℝ) ^ τ.degree := by
  have hH : 0 ≤ H := (norm_nonneg _).trans (hP 0)
  have hs' (j : Fin (n + 1)) : ‖(s j : ℚ)‖ ≤ S := by
    rw [Int.norm_cast_rat, Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hs j
  have hdeg : (waldschmidtDelta (K := ℚ) q τ).totalDegree ≤ τ.degree :=
    (mem_restrictTotalDegree _ _ _).1 (waldschmidtDelta_mem_restrictTotalDegree q le_rfl)
  have hweight (μ : Fin (n + 1) →₀ ℕ) (hμ : μ ∈ (waldschmidtDelta (K := ℚ) q τ).support) :
      (μ 0 + ‖(s (Fin.last n) : ℚ)‖) ^ μ 0 *
        ∏ i : Fin n, (‖(s i.castSucc : ℚ)‖ + ‖(s (Fin.last n) : ℚ)‖) ^ μ i.succ ≤
          (τ.degree + 2 * S + 1 : ℝ) ^ τ.degree := by
    have hμ0 : μ 0 ≤ τ.degree :=
      (monomial_le_degreeOf 0 hμ).trans ((degreeOf_le_totalDegree _ _).trans hdeg)
    have hμd : ∑ i, μ i ≤ τ.degree := by
      simpa only [μ.sum_fintype (fun _ e ↦ e) (fun _ ↦ rfl)] using
        (le_totalDegree hμ).trans hdeg
    calc _ ≤ (τ.degree + 2 * S + 1 : ℝ) ^ μ 0 *
          ∏ i : Fin n, (τ.degree + 2 * S + 1 : ℝ) ^ μ i.succ := by
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · refine pow_le_pow_left₀ (by positivity) ?_ _
              have : (μ 0 : ℝ) ≤ τ.degree := by exact_mod_cast hμ0
              linarith [hs' (Fin.last n)]
            · refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
              refine pow_le_pow_left₀ (by positivity) ?_ _
              linarith [hs' i.castSucc, hs' (Fin.last n)]
      _ = (τ.degree + 2 * S + 1 : ℝ) ^ (∑ i, μ i) := by
        rw [prod_pow_eq_pow_sum, ← pow_add, Fin.sum_univ_succ]
      _ ≤ (τ.degree + 2 * S + 1 : ℝ) ^ τ.degree := by
        apply pow_le_pow_right₀ _ hμd
        linarith [Nat.cast_nonneg (α := ℝ) τ.degree, Nat.cast_nonneg (α := ℝ) S]
  refine (l1Norm_waldschmidtEntryPolynomial_le hP s _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hH
  exact (sum_le_sum fun μ hμ ↦ mul_le_mul_of_nonneg_left (hweight μ hμ) (norm_nonneg _)).trans
    (by rw [← sum_mul, ← l1Norm_def]; gcongr; exact l1Norm_waldschmidtDelta_le q τ)

/-- *The coefficient length of delta rows with delta-operator columns.* If $`|s_j| \le S` and
$`|t| \le T_1`, the coefficient length of the entry polynomial is bounded solely by the grid,
row degrees, rescaling, and delta-operator parameters. -/
theorem l1Norm_waldschmidtEntryPolynomial_waldschmidtDelta_waldschmidtDeltaOperator_le
    {t : ℤ} {T₁ : ℕ} (ht : t.natAbs ≤ T₁) {s : Fin (n + 1) → ℤ} {S : ℕ}
    (hs : ∀ j, (s j).natAbs ≤ S) (q : ℤ) (k σ : ℕ) (τ : Fin (n + 1) →₀ ℕ) :
    (waldschmidtEntryPolynomial t s (waldschmidtDeltaOperator k σ) (waldschmidtDelta q τ)).l1Norm ≤
      (2 : ℝ) ^ (σ / k * (T₁ + k + 1) + (T₁ + σ % k + 1)) *
        (∏ i, ((τ i + 1 : ℝ) * max 1 ‖(q : ℚ)‖ ^ τ i)) *
        (τ.degree + 2 * S + 1 : ℝ) ^ τ.degree :=
  l1Norm_waldschmidtEntryPolynomial_waldschmidtDelta_le
    (norm_eval_intCast_hasseDeriv_waldschmidtDeltaOperator_le ht k σ) hs q τ

/-- *The size of the delta-row entries with delta-operator columns.* Let the coefficients {lean}`b`
be rational, let {lean}`q` be an integer with $`|q x_i| \le N_i` for the coordinates of the grid
point $`x = s \cdot y`, and let $`|t| \le T_1`. Let $`p = \sigma / k` and $`r` = {lean}`σ % k` be
the natural quotient and remainder, so $`\sigma = k p + r` with $`r < k` when $`k > 0`, and
$`p = 0`, $`r = \sigma` when $`k = 0`. Then the rational factor of the entry of the operator
$`\delta_k(\partial/\partial z_0; \sigma)` on the delta row $`\prod_i \Delta(q z_i; \tau_i)` has
absolute value at most
$`2^{p (T_1 + k + 1) + (T_1 + r + 1)} (1 + \tau_0 |q|)^{\tau_0} 2^{\sum_i (N_i + \tau_i + 1)}`. -/
theorem abs_eval_waldschmidtEntryPolynomial_waldschmidtDelta_waldschmidtDeltaOperator_le
    {b : Fin (n + 1) → ℚ} {t : ℤ} {s : Fin (n + 1) → ℤ} {q : ℤ} {N : Fin (n + 1) → ℕ}
    (hx : ∀ i, |(q : ℚ) * waldschmidtPoint b s i| ≤ N i) {T₁ : ℕ} (ht : t.natAbs ≤ T₁)
    (k σ : ℕ) (τ : Fin (n + 1) →₀ ℕ) :
    |eval b (waldschmidtEntryPolynomial t s (waldschmidtDeltaOperator k σ) (waldschmidtDelta q τ))|
      ≤ 2 ^ (σ / k * (T₁ + k + 1) + (T₁ + σ % k + 1)) * (1 + τ 0 * |(q : ℚ)|) ^ τ 0 *
        2 ^ ∑ i, (N i + τ i + 1) :=
  abs_eval_waldschmidtEntryPolynomial_waldschmidtDelta_le hx
    fun κ _ ↦ abs_eval_intCast_hasseDeriv_waldschmidtDeltaOperator_le ht k σ κ

end TauCeti
