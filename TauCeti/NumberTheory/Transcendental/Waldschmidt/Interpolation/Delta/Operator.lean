/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Delta.Basic
import TauCeti.Algebra.Polynomial.Lifts
import scripts.DocRoles

set_option doc.verso true

/-!
# The delta operators of Waldschmidt's interpolation matrix

In the arithmetic estimate of Waldschmidt's interpolation determinant, the columns of iterated
derivatives $`\partial^{\sigma}/\partial z_0^{\sigma}`, $`\sigma < N`, are replaced by the columns
of the differential operators $`\delta_k(\partial/\partial z_0; \sigma)`, built from Baker's
binomial polynomial $`\Delta(X; k) = (X + 1) \cdots (X + k) / k!`: writing $`\sigma = k q + r` with
$`0 \le r < k`,

$`\delta_k(X; \sigma) = \Delta(X; k)^{q} \Delta(X; r)`

({forward_lean}`TauCeti.waldschmidtDeltaOperator k σ`; in the proof $`k` is the parameter
$`S_0^{\sharp}`). These polynomials have degree $`\sigma`, so they form a polynomial sequence
({forward}`TauCeti.waldschmidtDeltaSequence`), and the columns of the operators
$`\delta_k(\partial/\partial z_0; \sigma)`, $`\sigma < N`, span the same space as the columns of the
iterated derivatives
({forward}`TauCeti.span_image_waldschmidtOperatorEntry_waldschmidtDeltaOperator`); the interpolation
matrix keeps its rank.

The point of the change of basis is arithmetic. By the Leibniz formula
{name}`TauCeti.waldschmidtOperatorEntry_eq_sum_hasseDeriv`, the entries of the operator
$`P(\partial/\partial z_0)` on the auxiliary function with exponent $`t` involve the numbers
$`P^{[\kappa]}(t)`, the Hasse derivatives of $`P` at the integer $`t`. For the iterated derivatives
these are the binomial numbers $`\binom{\sigma}{\kappa} t^{\sigma - \kappa}`, as large as
$`|t|^{\sigma}`, whereas for $`\delta_k(X; \sigma)` the exponent $`\sigma` is replaced by the
quotient $`q = \sigma / k`: if $`|x| \le n` then
$`|\delta_k^{[\kappa]}(x; \sigma)| \le 2^{q (n + k + 1) + (n + r + 1)}`
({forward}`TauCeti.abs_eval_hasseDeriv_waldschmidtDeltaOperator_le`). The price is a denominator: if
$`L` is an integer divisible by each of $`1, \ldots, k`, then
$`L^{\kappa} \delta_k^{[\kappa]}(x; \sigma)` is an integer for every integer $`x`
({forward}`TauCeti.pow_mul_eval_hasseDeriv_waldschmidtDeltaOperator_mem_range_intCast`). These give
common denominators of the interpolation matrices with delta-operator columns, both with rows of
polynomials with integral coefficients
({forward}`Subring.pow_mul_waldschmidtInterpolationMatrix_waldschmidtDeltaOperator_mem`) and with
Baker's delta rows $`\prod_i \Delta(q z_i; \tau_i)` of the homogeneous rational case
({forward}`Subring.pow_mul_waldschmidtInterpolationMatrix_waldschmidtDelta_waldschmidtDeltaOperator_mem`).

## Main definitions

* {forward_lean}`TauCeti.waldschmidtDeltaOperator k σ`: the polynomial
  $`\delta_k(X; \sigma) = \Delta(X; k)^{q} \Delta(X; r)`.
* {forward}`TauCeti.waldschmidtDeltaSequence` applied to $`K` and $`k`: the polynomials
  $`\delta_k(X; \sigma)` as a polynomial sequence over a field $`K` of characteristic zero.

## Main results

* {forward}`TauCeti.natDegree_waldschmidtDeltaOperator`: $`\delta_k(X; \sigma)` has degree
  $`\sigma`.
* {forward}`TauCeti.span_image_waldschmidtOperatorEntry_waldschmidtDeltaOperator`: the columns of
  the operators $`\delta_k(\partial/\partial z_0; \sigma)`, $`\sigma < N`, span the same space as
  those of the iterated derivatives.
* {forward}`TauCeti.pow_mul_eval_hasseDeriv_waldschmidtDeltaOperator_mem_range_intCast`: the
  denominator bound $`L^{\kappa} \delta_k^{[\kappa]}(x; \sigma) \in \mathbb{Z}` for integral $`x`.
* {forward}`TauCeti.abs_eval_hasseDeriv_waldschmidtDeltaOperator_le`: the size bound.
* {forward}`TauCeti.abs_eval_intCast_hasseDeriv_waldschmidtDeltaOperator_le` and
  {forward}`TauCeti.norm_eval_intCast_hasseDeriv_waldschmidtDeltaOperator_le`: the size bound at
  integers $`t` with $`|t| \le N`.
* {forward}`Subring.pow_mul_waldschmidtInterpolationMatrix_waldschmidtDeltaOperator_mem` and
  {forward}`Subring.pow_mul_waldschmidtInterpolationMatrix_waldschmidtDelta_waldschmidtDeltaOperator_mem`:
  common denominators of the interpolation matrices with delta-operator columns.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Springer (2000),
  §§9.2.1, 9.3.2.
* A. Baker, _A sharpening of the bounds for linear forms in logarithms_, Acta Arith. *21*
  (1972), 117–129.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- Waldschmidt's delta polynomial $`\delta_k(X; \sigma) = \Delta(X; k)^{q} \Delta(X; r)`, where
$`\sigma = k q + r` with $`0 \le r < k` and $`\Delta(X; k) = (X + 1) \cdots (X + k) / k!` is Baker's
binomial polynomial. For $`k = 0` it is $`\Delta(X; \sigma)`. Used as the differential operator
$`\delta_k(\partial/\partial z_0; \sigma)`, it replaces the iterated derivative
$`\partial^{\sigma}/\partial z_0^{\sigma}` in the columns of the interpolation matrix. -/
noncomputable def waldschmidtDeltaOperator (k σ : ℕ) : ℚ[X] :=
  Ring.multichoose (X + 1 : ℚ[X]) k ^ (σ / k) * Ring.multichoose (X + 1 : ℚ[X]) (σ % k)

/-- The defining formula of {lean}`waldschmidtDeltaOperator k σ`. -/
theorem waldschmidtDeltaOperator_def (k σ : ℕ) :
    waldschmidtDeltaOperator k σ =
      Ring.multichoose (X + 1 : ℚ[X]) k ^ (σ / k) * Ring.multichoose (X + 1 : ℚ[X]) (σ % k) :=
  (rfl)

/-- Below the block length, $`\delta_k(X; \sigma)` is Baker's binomial polynomial
$`\Delta(X; \sigma)`. -/
@[simp]
theorem waldschmidtDeltaOperator_of_lt {k σ : ℕ} (h : σ < k) :
    waldschmidtDeltaOperator k σ = Ring.multichoose (X + 1 : ℚ[X]) σ := by
  rw [waldschmidtDeltaOperator_def, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, pow_zero, one_mul]

/-- $`\delta_k(X; 0) = 1`. -/
@[simp]
theorem waldschmidtDeltaOperator_zero (k : ℕ) : waldschmidtDeltaOperator k 0 = 1 := by
  simp [waldschmidtDeltaOperator_def]

/-- *The recursion of the delta polynomials.*
$`\delta_k(X; \sigma + k) = \Delta(X; k) \, \delta_k(X; \sigma)`. For $`k > 0`, together with
{name}`TauCeti.waldschmidtDeltaOperator_of_lt` this determines $`\delta_k(X; \sigma)` for all
{lean}`σ`. -/
theorem waldschmidtDeltaOperator_add (k σ : ℕ) :
    waldschmidtDeltaOperator k (σ + k) =
      Ring.multichoose (X + 1 : ℚ[X]) k * waldschmidtDeltaOperator k σ := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  rw [waldschmidtDeltaOperator_def, waldschmidtDeltaOperator_def, Nat.add_div_right _ hk,
    Nat.add_mod_right, pow_succ']
  ring

/-- The delta polynomial $`\delta_k(X; \sigma)` has natural degree {lean}`σ`. -/
@[simp]
theorem natDegree_waldschmidtDeltaOperator (k σ : ℕ) :
    (waldschmidtDeltaOperator k σ).natDegree = σ := by
  rw [waldschmidtDeltaOperator_def, natDegree_mul (pow_ne_zero _ (multichoose_X_add_one_ne_zero k))
    (multichoose_X_add_one_ne_zero _), natDegree_pow, natDegree_multichoose_X_add_one,
    natDegree_multichoose_X_add_one, mul_comm, Nat.div_add_mod]

/-- The delta polynomial $`\delta_k(X; \sigma)` is nonzero. -/
theorem waldschmidtDeltaOperator_ne_zero (k σ : ℕ) : waldschmidtDeltaOperator k σ ≠ 0 := by
  rw [waldschmidtDeltaOperator_def]
  exact mul_ne_zero (pow_ne_zero _ (multichoose_X_add_one_ne_zero k))
    (multichoose_X_add_one_ne_zero _)

/-- The delta polynomial $`\delta_k(X; \sigma)` has degree {lean}`σ`. -/
@[simp]
theorem degree_waldschmidtDeltaOperator (k σ : ℕ) : (waldschmidtDeltaOperator k σ).degree = σ := by
  rw [degree_eq_natDegree (waldschmidtDeltaOperator_ne_zero k σ),
    natDegree_waldschmidtDeltaOperator]

/-- The delta polynomials $`\delta_k(X; \sigma)`, mapped to $`K[X]` for a field {lean}`K` of
characteristic zero, form a polynomial sequence: $`\delta_k(X; \sigma)` has degree $`\sigma`. -/
noncomputable def waldschmidtDeltaSequence (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    Polynomial.Sequence K where
  elems' σ := (waldschmidtDeltaOperator k σ).map (algebraMap ℚ K)
  degree_eq' σ := by
    rw [degree_map_eq_of_injective (algebraMap ℚ K).injective, degree_waldschmidtDeltaOperator]

/-- The {lean}`σ`-th term of {lean}`TauCeti.waldschmidtDeltaSequence K k` is $`\delta_k(X; \sigma)`.
-/
@[simp]
theorem waldschmidtDeltaSequence_apply (K : Type*) [Field K] [CharZero K] (k σ : ℕ) :
    waldschmidtDeltaSequence K k σ = (waldschmidtDeltaOperator k σ).map (algebraMap ℚ K) :=
  (rfl)

/-- *Change of basis to the delta operators.* Fix a family of rows, the $`r`-th built from the
polynomial $`F(r)` and the integer $`t(r)`, and a grid point {lean}`s`. The columns of entries of
the operators $`\delta_k(\partial/\partial z_0; \sigma)`, $`\sigma < N`, span the same space as the
columns of entries of the iterated derivatives $`\partial^{\sigma}/\partial z_0^{\sigma}`,
$`\sigma < N`. -/
theorem span_image_waldschmidtOperatorEntry_waldschmidtDeltaOperator {n : ℕ} {K : Type*}
    [Field K] [CharZero K] {ι : Type*} (α b : Fin (n + 1) → K)
    (F : ι → MvPolynomial (Fin (n + 1)) K) (t : ι → ℤ) (s : Fin (n + 1) → ℤ) (k N : ℕ) :
    Submodule.span K ((fun σ r ↦ waldschmidtOperatorEntry α b (t r) s (F r)
        ((waldschmidtDeltaOperator k σ).map (algebraMap ℚ K))) '' Set.Iio N) =
      Submodule.span K ((fun σ r ↦ waldschmidtEntry α b (F r) (t r) σ s) '' Set.Iio N) := by
  simpa only [waldschmidtDeltaSequence_apply] using
    span_image_waldschmidtOperatorEntry_sequence α b F t s (waldschmidtDeltaSequence K k) N

/-- *The denominator bound for the delta polynomials.* Let $`k > 0` and let {lean}`L` be an integer
divisible by each of $`1, \ldots, k`. Then for every integer {lean}`x` and every {lean}`κ`,
$`L^{\kappa} \frac{1}{\kappa!} \left(\frac{d}{dx}\right)^{\kappa} \delta_k(x; \sigma)` is an
integer. -/
theorem pow_mul_eval_hasseDeriv_waldschmidtDeltaOperator_mem_range_intCast {k : ℕ} (hk : 0 < k)
    {L : ℤ} (hL : ∀ j ∈ Icc 1 k, (j : ℤ) ∣ L) (σ κ : ℕ) (x : ℤ) :
    (L : ℚ) ^ κ * (hasseDeriv κ (waldschmidtDeltaOperator k σ)).eval (x : ℚ) ∈
      Set.range (Int.cast : ℤ → ℚ) := by
  refine pow_mul_eval_hasseDeriv_mem_range_intCast_of_comp_mem_lifts ?_ κ
  rw [waldschmidtDeltaOperator_def, mul_comp, pow_comp]
  -- The remainder `σ % k` is below `k`, so `1, …, σ % k` also divide `L`.
  refine mul_mem (pow_mem (multichoose_X_add_one_comp_C_add_C_mul_X_mem_lifts hL x) _)
    (multichoose_X_add_one_comp_C_add_C_mul_X_mem_lifts (fun j hj ↦ hL j ?_) x)
  rw [mem_Icc] at hj ⊢
  exact ⟨hj.1, hj.2.trans (Nat.mod_lt σ hk).le⟩

/-- *The size bound for the delta polynomials.* If {lean}`x` is rational with $`|x| \le n`, then for
$`\sigma = k q + r` with $`0 \le r < k` and every {lean}`κ`,
$`\left|\frac{1}{\kappa!} \left(\frac{d}{dx}\right)^{\kappa} \delta_k(x; \sigma)\right| \le 2^{q (n + k + 1) + (n + r + 1)}`.
-/
theorem abs_eval_hasseDeriv_waldschmidtDeltaOperator_le {x : ℚ} {n : ℕ} (hx : |x| ≤ n)
    (k σ κ : ℕ) :
    |(hasseDeriv κ (waldschmidtDeltaOperator k σ)).eval x| ≤
      2 ^ (σ / k * (n + k + 1) + (n + σ % k + 1)) := by
  have hlen (j : ℕ) : (taylor x (Ring.multichoose (X + 1 : ℚ[X]) j)).l1Norm ≤ 2 ^ (n + j + 1) :=
    (l1Norm_taylor_multichoose_X_add_one_le hx j).trans
      (by exact_mod_cast Nat.choose_le_two_pow _ _)
  have h : ‖(hasseDeriv κ (waldschmidtDeltaOperator k σ)).eval x‖ ≤
      2 ^ (σ / k * (n + k + 1) + (n + σ % k + 1)) := by
    rw [← taylor_coeff, waldschmidtDeltaOperator_def, taylor_mul, taylor_pow, pow_add, pow_mul']
    refine (norm_coeff_le_l1Norm _ κ).trans ((l1Norm_mul_le _ _).trans ?_)
    exact mul_le_mul ((l1Norm_pow_le _ _).trans (pow_le_pow_left₀ (l1Norm_nonneg _) (hlen k) _))
      (hlen _) (l1Norm_nonneg _) (by positivity)
  rw [← Rat.cast_le (K := ℝ)]
  simpa [← Rat.norm_cast_real, Real.norm_eq_abs] using h

/-- *The size bound for the delta polynomials at integers.* If {lean}`t` is an integer with
$`|t| \le N`, then
$`|\delta_k^{[\kappa]}(t; \sigma)| \le 2^{(\sigma / k) (N + k + 1) + (N + \sigma \% k + 1)}`, with
the natural quotient $`\sigma / k` and remainder {lean}`σ % k` (which are $`0` and {lean}`σ` when
$`k = 0`). -/
theorem abs_eval_intCast_hasseDeriv_waldschmidtDeltaOperator_le {t : ℤ} {N : ℕ}
    (ht : t.natAbs ≤ N) (k σ κ : ℕ) :
    |(hasseDeriv κ (waldschmidtDeltaOperator k σ)).eval (t : ℚ)| ≤
      2 ^ (σ / k * (N + k + 1) + (N + σ % k + 1)) := by
  refine abs_eval_hasseDeriv_waldschmidtDeltaOperator_le ?_ k σ κ
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast ht

/-- The size bound {name}`TauCeti.abs_eval_intCast_hasseDeriv_waldschmidtDeltaOperator_le` for the
norm of $`\mathbb{Q}`, as used by coefficient-length estimates. -/
theorem norm_eval_intCast_hasseDeriv_waldschmidtDeltaOperator_le {t : ℤ} {N : ℕ}
    (ht : t.natAbs ≤ N) (k σ κ : ℕ) :
    ‖(hasseDeriv κ (waldschmidtDeltaOperator k σ)).eval (t : ℚ)‖ ≤
      (2 : ℝ) ^ (σ / k * (N + k + 1) + (N + σ % k + 1)) := by
  rw [← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.cast_abs]
  exact_mod_cast abs_eval_intCast_hasseDeriv_waldschmidtDeltaOperator_le ht k σ κ

end TauCeti

namespace Subring

open TauCeti

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] (A : Subring K)

/-- *A common denominator of the interpolation matrix with delta-operator columns.* Let the rows
have polynomials {lean}`F r` with coefficients in {lean}`A` and total degree at most {lean}`T` and
exponents {lean}`|t r| ≤ T₁`, and let the columns be the operators
$`\delta_k(\partial/\partial z_0; \sigma(c))` at grid points with $`|s_j| \le S_j`. Let $`k > 0` and
let {lean}`L` be an integer divisible by each of $`1, \ldots, k`. If $`d \in A` is a common
denominator of the $`\beta_i` and $`a_j \in A` a common denominator of $`\alpha_j` and
$`\alpha_j^{-1}`, then $`L^{T} d^{T} \prod_j a_j^{T_1 S_j}` times every entry of the interpolation
matrix lies in {lean}`A`. -/
theorem pow_mul_waldschmidtInterpolationMatrix_waldschmidtDeltaOperator_mem {ι κ : Type*}
    {α a b : Fin (n + 1) → K} {F : ι → MvPolynomial (Fin (n + 1)) K} {t : ι → ℤ}
    {σ : κ → ℕ} {s : κ → Fin (n + 1) → ℤ} {T T₁ : ℕ} {S : Fin (n + 1) → ℕ} {d : K} {k : ℕ}
    (hk : 0 < k) {L : ℤ} (hL : ∀ j ∈ Icc 1 k, (j : ℤ) ∣ L) (hF : ∀ r m, (F r).coeff m ∈ A)
    (hFT : ∀ r, (F r).totalDegree ≤ T) (ht : ∀ r, (t r).natAbs ≤ T₁)
    (hs : ∀ c j, (s c j).natAbs ≤ S j) (hd : d ∈ A) (hb : ∀ i, d * b i ∈ A)
    (ha : ∀ j, a j ∈ A) (hα : ∀ j, a j * α j ∈ A) (hα' : ∀ j, a j * (α j)⁻¹ ∈ A) (r : ι)
    (c : κ) :
    (L : K) ^ T * d ^ T * (∏ j, a j ^ (T₁ * S j)) * waldschmidtInterpolationMatrix α b F t
      (fun c ↦ (waldschmidtDeltaOperator k (σ c)).map (algebraMap ℚ K)) s r c ∈ A :=
  mul_waldschmidtInterpolationMatrix_mem A hF hFT ht hs hd hb
    (fun r c _ hκ ↦ pow_mul_eval_hasseDeriv_map_mem A
      (pow_mul_eval_hasseDeriv_waldschmidtDeltaOperator_mem_range_intCast hk hL (σ c) _ (t r))
      hκ) ha hα hα' r c

/-- *A common denominator of the interpolation matrix with delta rows and delta-operator columns.*
Let the rows be the delta polynomials $`\prod_i \Delta(q z_i; \tau_i)` with $`\tau_0 \le T` and
exponents $`|t| \le T_1`, and let the columns be the operators
$`\delta_k(\partial/\partial z_0; \sigma(c))` at grid points with $`|s_j| \le S_j`. Let
$`q \beta_i \in \mathbb{Z}` for every coefficient $`\beta_i`, let {lean}`L` be an integer divisible
by each of $`1, \ldots, T`, let $`k > 0` and let {lean}`L'` be an integer divisible by each of
$`1, \ldots, k`. If $`a_j \in A` is a common denominator of $`\alpha_j` and $`\alpha_j^{-1}`, then
$`{L'}^{T} L^{T} \prod_j a_j^{T_1 S_j}` times every entry of the interpolation matrix lies in
{lean}`A`. -/
theorem pow_mul_waldschmidtInterpolationMatrix_waldschmidtDelta_waldschmidtDeltaOperator_mem
    {ι κ : Type*} {α a b : Fin (n + 1) → K} {q : ℤ} {τ : ι → Fin (n + 1) →₀ ℕ} {t : ι → ℤ}
    {σ : κ → ℕ} {s : κ → Fin (n + 1) → ℤ} {T T₁ : ℕ} {S : Fin (n + 1) → ℕ} {L : ℤ} {k : ℕ}
    (hk : 0 < k) {L' : ℤ} (hL' : ∀ j ∈ Icc 1 k, (j : ℤ) ∣ L') (hτ : ∀ r, τ r 0 ≤ T)
    (ht : ∀ r, (t r).natAbs ≤ T₁) (hs : ∀ c j, (s c j).natAbs ≤ S j)
    (hb : ∀ i, (q : K) * b i ∈ Set.range (Int.cast : ℤ → K)) (hL : ∀ j ∈ Icc 1 T, (j : ℤ) ∣ L)
    (ha : ∀ j, a j ∈ A) (hα : ∀ j, a j * α j ∈ A) (hα' : ∀ j, a j * (α j)⁻¹ ∈ A) (r : ι)
    (c : κ) :
    (L' : K) ^ T * (L : K) ^ T * (∏ j, a j ^ (T₁ * S j)) *
      waldschmidtInterpolationMatrix α b (fun r ↦ waldschmidtDelta q (τ r)) t
        (fun c ↦ (waldschmidtDeltaOperator k (σ c)).map (algebraMap ℚ K)) s r c ∈ A := by
  refine mul_waldschmidtInterpolationMatrix_waldschmidtDelta_mem A hτ ht hs hb hL
    (fun r c j hj ↦ ?_) ha hα hα' r c
  -- The `j`-th derivative is `j!` times the `j`-th Hasse derivative.
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul, mul_left_comm]
  exact mul_mem (natCast_mem A _)
    (pow_mul_eval_hasseDeriv_map_mem A
      (pow_mul_eval_hasseDeriv_waldschmidtDeltaOperator_mem_range_intCast hk hL' (σ c) _ (t r)) hj)

end Subring
