/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.Delta
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Matrix
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Subring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Denominators of Waldschmidt's interpolation matrix

The entries of Waldschmidt's interpolation matrix are the coefficient-field factors

$`\gamma_P = \left(\sum_k P^{[k]}(t) \, \frac{\partial^k F}{\partial z_0^k}(s \cdot y)\right) \alpha_1^{t s_1} \cdots \alpha_m^{t s_m}`

of the differential operators $`P(\partial/\partial z_0)` applied to the auxiliary functions
$`F(z) \exp(t (z_0 + \lambda_1 z_1 + \cdots))` at the grid points $`s \cdot y`
({name}`TauCeti.waldschmidtOperatorEntry_eq_sum_hasseDeriv`). For the lower bound of Liouville type
on a nonzero minor of the matrix, these algebraic numbers are made integral by a common denominator.
This file computes such a denominator, relative to an arbitrary subring $`A` of the coefficient
field $`K` (in the application, the ring of integers of a number field). It is a product of three
factors, one for each part of the entry.

* *The polynomial.* If $`F` has coefficients in $`A` and total degree at most $`T`, and $`d \in A`
  is a common denominator of $`\beta_0, \ldots, \beta_{m-1}`, then $`d` is a common denominator of
  the coordinates $`s_m \beta_0` and $`s_j + s_m \beta_j` of the grid point, so $`d^T` clears the
  denominators of all the values $`\frac{\partial^k F}{\partial z_0^k}(s \cdot y)`, which vanish for
  $`k > T`.
* *The operator.* If $`c P^{[k]}(t) \in A` for $`k \le T`, then $`c` clears the denominators of the
  operator. For the iterated derivatives $`P = X^{\sigma}` the values
  $`P^{[k]}(t) = \binom{\sigma}{k} t^{\sigma - k}` are integers and $`c = 1`. For powers of Baker's
  binomial polynomial $`P = \Delta(X; k)^l` one may take $`c = L^T` with $`L` any integer divisible
  by $`1, \ldots, k`, by Baker's denominator bound
  {name}`TauCeti.pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`.
* *The exponential factor.* If $`a_j \in A` is a common denominator of $`\alpha_j` and
  $`\alpha_j^{-1}` and $`|t s_j| \le N_j`, then $`\prod_j a_j^{N_j}` clears the denominator of
  $`\alpha_1^{t s_1} \cdots \alpha_m^{t s_m}` ({name}`Subring.prod_pow_mul_prod_zpow_mem`).

When the rows have $`|t| \le T_1` and the columns have $`|s_j| \le S_j`, the exponents
$`N_j = T_1 S_j` serve for all entries at once, so a single element of $`A` clears the denominators
of every entry of the matrix ({forward}`Subring.mul_waldschmidtInterpolationMatrix_mem`).

## Main results

* {forward}`Subring.mul_waldschmidtOperatorEntry_mem`: $`c d^T e \gamma_P \in A`, for denominators
  $`c` of the operator, $`d` of the coefficients $`\beta_i` and $`e` of the exponential factor.
* {forward}`Subring.mul_waldschmidtEntry_mem`: for the iterated derivatives, $`d^T e \gamma \in A`.
* {forward}`Subring.mul_waldschmidtOperatorEntry_prod_aeval_X_mem`: denominators of the entries of a
  separated row $`\prod_i Q_i(z_i)`, in terms of the denominators of the operator and of the factors
  $`Q_i`.
* {forward}`Subring.pow_mul_waldschmidtOperatorEntry_multichoose_mem`: for the operators
  $`\Delta(\partial/\partial z_0; k)^l` built from Baker's binomial polynomial,
  $`L^T d^T e \gamma \in A`.
* {forward}`Subring.mul_waldschmidtInterpolationMatrix_mem`: a common denominator of all the entries
  of the interpolation matrix.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Springer (2000),
  §§9.2.1, 9.3.2.
* A. Baker, _A sharpening of the bounds for linear forms in logarithms_, Acta Arith. *21*
  (1972), 117–129.
-/

public section

open Finset MvPolynomial TauCeti

namespace Subring

variable {n : ℕ}

/-- A common denominator {lean}`d` of the coefficients $`\beta_0, \ldots, \beta_{m-1}` is a common
denominator of the coordinates $`s_m \beta_0` and $`s_j + s_m \beta_j` of every grid point
$`s \cdot y`. -/
theorem mul_waldschmidtPoint_mem {R : Type*} [CommRing R] (A : Subring R) {b : Fin (n + 1) → R}
    {d : R} (hd : d ∈ A) (hb : ∀ i, d * b i ∈ A) (s : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    d * waldschmidtPoint b s i ∈ A := by
  cases i using Fin.cases with
  | zero =>
    rw [waldschmidtPoint_apply_zero, mul_left_comm]
    exact mul_mem (intCast_mem A _) (hb 0)
  | succ k =>
    rw [waldschmidtPoint_apply_succ, mul_add, mul_comm d, mul_left_comm]
    exact add_mem (mul_mem (intCast_mem A _) hd) (mul_mem (intCast_mem A _) (hb k.succ))

variable {K : Type*} [Field K] (A : Subring K)

/-- *Denominators of the operator entries.* Let {lean}`F` have coefficients in the subring {lean}`A`
and total degree at most {lean}`T`, let $`d \in A` with $`d \beta_i \in A` for all $`i`, let
{lean}`c` clear the denominators of the Hasse derivatives of the operator at {lean}`t`, in the sense
that $`c P^{[k]}(t) \in A` for $`k \le T`, and let {lean}`e` clear the denominator of the
exponential factor $`\alpha_1^{t s_1} \cdots \alpha_m^{t s_m}`. Then $`c d^T e \gamma_P \in A`. -/
theorem mul_waldschmidtOperatorEntry_mem {α b : Fin (n + 1) → K} {t : ℤ} {s : Fin (n + 1) → ℤ}
    {F : MvPolynomial (Fin (n + 1)) K} {P : Polynomial K} {T : ℕ} {c d e : K}
    (hF : ∀ m, F.coeff m ∈ A) (hFT : F.totalDegree ≤ T) (hd : d ∈ A) (hb : ∀ i, d * b i ∈ A)
    (hP : ∀ k ≤ T, c * (Polynomial.hasseDeriv k P).eval (t : K) ∈ A)
    (he : e * ∏ j, α j ^ (t * s j) ∈ A) :
    c * d ^ T * e * waldschmidtOperatorEntry α b t s F P ∈ A := by
  have h (x y : K) : c * d ^ T * e * (x * y) = c * d ^ T * x * (e * y) := by ring
  rw [waldschmidtOperatorEntry_eq_sum_hasseDeriv, h, Finset.mul_sum]
  refine mul_mem (sum_mem fun k _ ↦ ?_) he
  rw [mul_mul_mul_comm]
  rcases le_or_gt k T with hk | hk
  · exact mul_mem (hP k hk) (pow_mul_eval_mem (coeff_iterate_pderiv_mem hF 0 k)
      ((totalDegree_iterate_pderiv_le 0 k F).trans ((Nat.sub_le _ _).trans hFT)) hd
      (mul_waldschmidtPoint_mem A hd hb s))
  · rw [iterate_pderiv_eq_zero_of_degreeOf_lt
      ((degreeOf_le_totalDegree F 0).trans_lt (hFT.trans_lt hk)), map_zero, mul_zero, mul_zero]
    exact zero_mem A

/-- *Denominators of the derivative entries.* For the iterated derivatives
$`\partial^{\sigma}/\partial z_0^{\sigma}`, the Hasse derivatives
$`\binom{\sigma}{k} t^{\sigma - k}` of $`X^{\sigma}` at {lean}`t` are integers, so
$`d^T e \gamma \in A` under the hypotheses of {name}`Subring.mul_waldschmidtOperatorEntry_mem` on
{lean}`F`, {lean}`d` and {lean}`e`. -/
theorem mul_waldschmidtEntry_mem {α b : Fin (n + 1) → K} {t : ℤ} {s : Fin (n + 1) → ℤ}
    {F : MvPolynomial (Fin (n + 1)) K} {T : ℕ} {d e : K} (hF : ∀ m, F.coeff m ∈ A)
    (hFT : F.totalDegree ≤ T) (hd : d ∈ A) (hb : ∀ i, d * b i ∈ A)
    (he : e * ∏ j, α j ^ (t * s j) ∈ A) (σ : ℕ) :
    d ^ T * e * waldschmidtEntry α b F t σ s ∈ A := by
  have h := mul_waldschmidtOperatorEntry_mem A (c := 1) (P := Polynomial.X ^ σ) hF hFT hd hb
    (fun k _ ↦ ?_) he
  · rwa [one_mul, waldschmidtOperatorEntry_X_pow] at h
  rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.hasseDeriv_monomial,
    Polynomial.eval_monomial, one_mul, mul_one]
  exact mul_mem (natCast_mem A _) (pow_mem (intCast_mem A _) _)

/-- *Denominators of the entries of a separated row.* Let $`x = s \cdot y`. Suppose that {lean}`u`
clears the denominators of the derivatives of the operator, $`u P^{(k)}(t) \in A`, and {lean}`c`
those of the Hasse derivatives of the first factor, $`c Q_0^{[k]}(x_0) \in A`, for
$`k \le \deg Q_0`; that $`d_i Q_i(x_i) \in A` for the other factors; and that {lean}`e` clears the
denominator of the exponential factor $`\alpha_1^{t s_1} \cdots \alpha_m^{t s_m}`. Then
$`u c \left(\prod_i d_i\right) e \gamma_P \in A` for the entry $`\gamma_P` of the operator
$`P(\partial/\partial z_0)` on the row $`\prod_i Q_i(z_i)`. -/
theorem mul_waldschmidtOperatorEntry_prod_aeval_X_mem {α b : Fin (n + 1) → K} {t : ℤ}
    {s : Fin (n + 1) → ℤ} {Q : Fin (n + 1) → Polynomial K} {P : Polynomial K} {u c e : K}
    {d : Fin n → K}
    (hP : ∀ k ≤ (Q 0).natDegree, u * (Polynomial.derivative^[k] P).eval (t : K) ∈ A)
    (hQ₀ : ∀ k ≤ (Q 0).natDegree,
      c * (Polynomial.hasseDeriv k (Q 0)).eval (waldschmidtPoint b s 0) ∈ A)
    (hQ : ∀ i : Fin n, d i * (Q i.succ).eval (waldschmidtPoint b s i.succ) ∈ A)
    (he : e * ∏ j, α j ^ (t * s j) ∈ A) :
    u * c * (∏ i, d i) * e *
      waldschmidtOperatorEntry α b t s (∏ i, Polynomial.aeval (X i) (Q i)) P ∈ A := by
  have h (x y z : K) : u * c * (∏ i, d i) * e * (x * y * z) =
      u * c * x * ((∏ i, d i) * y) * (e * z) := by ring
  rw [waldschmidtOperatorEntry_prod_aeval_X, h, mul_sum, ← prod_mul_distrib]
  refine mul_mem (mul_mem (sum_mem fun k _ ↦ ?_) (prod_mem fun i _ ↦ hQ i)) he
  rcases le_or_gt k (Q 0).natDegree with hk | hk
  · rw [mul_mul_mul_comm]
    exact mul_mem (hP k hk) (hQ₀ k hk)
  · rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ hk, Polynomial.eval_zero, mul_zero,
      mul_zero]
    exact zero_mem A

/-- *Denominators of Baker's operator entries.* Let {lean}`L` be an integer divisible by each of
$`1, \ldots, k`. For the operator $`\Delta(\partial/\partial z_0; k)^l`, the {lean}`l`-th power of
Baker's binomial polynomial $`\Delta(X; k) = (X + 1) \cdots (X + k) / k!`, the number $`L^T` clears
the denominators of the operator, so $`L^T d^T e \gamma \in A` under the hypotheses of
{name}`Subring.mul_waldschmidtOperatorEntry_mem` on {lean}`F`, {lean}`d` and {lean}`e`. -/
theorem pow_mul_waldschmidtOperatorEntry_multichoose_mem [CharZero K] {α b : Fin (n + 1) → K}
    {t : ℤ} {s : Fin (n + 1) → ℤ} {F : MvPolynomial (Fin (n + 1)) K} {T : ℕ} {d e : K}
    (hF : ∀ m, F.coeff m ∈ A) (hFT : F.totalDegree ≤ T) (hd : d ∈ A) (hb : ∀ i, d * b i ∈ A)
    (he : e * ∏ j, α j ^ (t * s j) ∈ A) {k : ℕ} {L : ℤ}
    (hL : ∀ j ∈ Finset.Icc 1 k, (j : ℤ) ∣ L) (l : ℕ) :
    (L : K) ^ T * d ^ T * e * waldschmidtOperatorEntry α b t s F
      ((Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ) k ^ l).map (algebraMap ℚ K)) ∈ A := by
  refine mul_waldschmidtOperatorEntry_mem A hF hFT hd hb (fun κ hκ ↦ ?_) he
  exact pow_mul_eval_hasseDeriv_map_mem A
    (pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast hL l κ t) hκ

/-- *A common denominator of the interpolation matrix.* Let the rows have polynomials {lean}`F r`
with coefficients in {lean}`A` and total degree at most {lean}`T` and exponents {lean}`|t r| ≤ T₁`,
let the columns have grid points with $`|s_j| \le S_j`, and let {lean}`u` clear the denominators of
the operators of all columns at all the exponents of the rows, in the sense that
$`u (P c)^{[k]}(t r) \in A` for $`k \le T`. If $`d \in A` is a common denominator of the $`\beta_i`
and $`a_j \in A` a common denominator of $`\alpha_j` and $`\alpha_j^{-1}`, then
$`u d^T \prod_j a_j^{T_1 S_j}` times every entry of the interpolation matrix lies in {lean}`A`. -/
theorem mul_waldschmidtInterpolationMatrix_mem {ι κ : Type*} {α a b : Fin (n + 1) → K}
    {F : ι → MvPolynomial (Fin (n + 1)) K} {t : ι → ℤ} {P : κ → Polynomial K}
    {s : κ → Fin (n + 1) → ℤ} {T T₁ : ℕ} {S : Fin (n + 1) → ℕ} {u d : K}
    (hF : ∀ r m, (F r).coeff m ∈ A) (hFT : ∀ r, (F r).totalDegree ≤ T) (ht : ∀ r, (t r).natAbs ≤ T₁)
    (hs : ∀ c j, (s c j).natAbs ≤ S j) (hd : d ∈ A) (hb : ∀ i, d * b i ∈ A)
    (hP : ∀ r c, ∀ k ≤ T, u * (Polynomial.hasseDeriv k (P c)).eval (t r : K) ∈ A)
    (ha : ∀ j, a j ∈ A) (hα : ∀ j, a j * α j ∈ A) (hα' : ∀ j, a j * (α j)⁻¹ ∈ A) (r : ι)
    (c : κ) :
    u * d ^ T * (∏ j, a j ^ (T₁ * S j)) * waldschmidtInterpolationMatrix α b F t P s r c ∈ A := by
  rw [waldschmidtInterpolationMatrix_apply]
  refine mul_waldschmidtOperatorEntry_mem A (hF r) (hFT r) hd hb (hP r c)
    (A.prod_pow_mul_prod_zpow_mem (fun j _ ↦ ha j) (fun j _ ↦ hα j) (fun j _ ↦ hα' j)
      fun j _ ↦ ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (ht r) (hs c j)

end Subring
