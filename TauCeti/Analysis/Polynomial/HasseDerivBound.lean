/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Polynomial.Eval.SMul
import TauCeti.Analysis.Normed.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds on evaluated Hasse derivatives

The $`k`-th Hasse derivative of $`f = \sum_j c_j X^j` at a point $`a` is
$`\sum_j c_j \cdot \binom{j}{k} \cdot a^{j - k}`, so the triangle inequality bounds its norm by the
binomial-weighted sum of the coefficient norms. This file records that bound, its form for a
polynomial of degree at most $`d` with coefficients of norm at most $`H` evaluated at a point of
norm at most $`A`, its $`k!` multiple for the ordinary derivative, the coarser bound
$`H (d + 1) 2^d \max(1, A)^d`, and the resulting bounds on the family $`j \mapsto D^k (X^j) (a)`
over a finite set of exponents, which is a row of a confluent Vandermonde matrix. The multivariate
bounds are in {module -checked}`TauCeti.Analysis.MvPolynomial.HasseDerivBound`.

The length form
$`\|D^k f (a)\| \le 2^{\operatorname{natDegree}(f)} \|f\|_1 \max(1, \|a\|)^{\operatorname{natDegree}(f)}`
is the composite of
{name (scope := "TauCeti.Analysis.Polynomial.L1Norm")}`Polynomial.norm_eval_le_l1Norm_mul`,
{name (scope := "TauCeti.Analysis.Polynomial.L1Norm")}`Polynomial.l1Norm_hasseDeriv_le` and
{name}`Polynomial.natDegree_hasseDeriv_le`, and is not restated here.

## Main results

* {forward}`Polynomial.norm_eval_hasseDeriv_monomial_le`: the entry bound
  $`\|D^k (c X^j) (a)\| \le \|c\| \cdot \binom{j}{k} \cdot \|a\|^{j - k}` of a jet matrix.
* {forward}`Polynomial.norm_eval_hasseDeriv_le_sum_support`: the coefficient-weighted
  $`\mathcal{l}^1` bound
  $`\|D^k f (a)\| \le \sum_{j \in \operatorname{supp} f} \|c_j\| \cdot \binom{j}{k} \cdot \|a\|^{j - k}`.
* {forward}`Polynomial.norm_eval_hasseDeriv_le`: for $`\operatorname{natDegree}(f) \le d`,
  $`\|c_j\| \le H` and $`\|a\| \le A`,
  $`\|D^k f (a)\| \le H \sum_{j = k}^{d} \binom{j}{k} \cdot A^{j - k}`.
* {forward}`Polynomial.norm_eval_iterate_derivative_le`: the same bound for the ordinary derivative
  $`f^{(k)} = k! \cdot D^k f`, with the extra factor $`k!`.
* {forward}`Polynomial.norm_eval_hasseDeriv_le_mul_two_pow_mul`: the coarse bound
  $`\|D^k f (a)\| \le H (d + 1) 2^d \max(1, A)^d`, from {name}`Nat.sum_Icc_choose_mul_pow_le`.
* {forward}`Polynomial.norm_eval_hasseDeriv_X_pow_le_sup'` and
  {forward}`Polynomial.sum_sq_norm_eval_hasseDeriv_X_pow_le`: for $`\|a\| \le A` and a finite set
  $`s` of exponents, the bounds on the family $`j \mapsto D^k (X^j) (a)`, $`j \in s`, in the maximum
  form consumed by row-dependent determinant bounds and the Euclidean form consumed by Hadamard's
  inequality. The row of the jet $`\langle i, k\rangle` of the confluent Vandermonde matrix with
  nodes $`a` is this family at the point $`a(i)`.

## References

* H. Iwaniec, E. Kowalski, _Analytic Number Theory_, p. 282, for
  $`E^k X^n = \binom{n}{k} X^{n - k}`.
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [SeminormedRing R]

/-- The entry bound of a jet matrix:
$`\|D^k (c X^j) (a)\| \le \|c\| \cdot \binom{j}{k} \cdot \|a\|^{j - k}`. -/
theorem norm_eval_hasseDeriv_monomial_le (k j : ℕ) (c a : R) :
    ‖(hasseDeriv k (monomial j c)).eval a‖ ≤ ‖c‖ * ((j.choose k : ℝ) * ‖a‖ ^ (j - k)) := by
  rw [hasseDeriv_monomial, eval_monomial, ← nsmul_eq_mul]
  calc
    ‖(j.choose k • c) * a ^ (j - k)‖ ≤ ‖j.choose k • c‖ * ‖a‖ ^ (j - k) :=
      TauCeti.norm_mul_pow_le _ _ _
    _ ≤ ‖c‖ * ((j.choose k : ℝ) * ‖a‖ ^ (j - k)) := by
      rw [mul_left_comm, ← mul_assoc]
      gcongr
      exact norm_nsmul_le

/-- The entry bound of a confluent Vandermonde matrix:
$`\|D^k (X^j) (a)\| \le \binom{j}{k} \cdot \|a\|^{j - k}`. -/
theorem norm_eval_hasseDeriv_X_pow_le [NormOneClass R] (k j : ℕ) (a : R) :
    ‖(hasseDeriv k (X ^ j : R[X])).eval a‖ ≤ (j.choose k : ℝ) * ‖a‖ ^ (j - k) := by
  simpa [← monomial_one_right_eq_X_pow] using norm_eval_hasseDeriv_monomial_le k j (1 : R) a

/-- The evaluated Hasse derivative is bounded by the binomial-weighted sum of the coefficient
norms over any finite set containing the support. -/
theorem norm_eval_hasseDeriv_le_sum_of_support_subset (k : ℕ) {f : R[X]} {s : Finset ℕ}
    (hs : f.support ⊆ s) (a : R) :
    ‖(hasseDeriv k f).eval a‖ ≤ ∑ j ∈ s, ‖f.coeff j‖ * ((j.choose k : ℝ) * ‖a‖ ^ (j - k)) := by
  have hf : f = ∑ j ∈ s, monomial j (f.coeff j) := f.as_sum_support.trans <|
    sum_subset hs fun j _ hj ↦ by rw [notMem_support_iff.1 hj, map_zero]
  conv_lhs => rw [hf, map_sum, eval_finsetSum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ norm_eval_hasseDeriv_monomial_le k j _ a)

/-- The evaluated Hasse derivative is bounded by the binomial-weighted sum of the coefficient norms:
$`\|D^k f (a)\| \le \sum_{j \in \operatorname{supp} f} \|c_j\| \cdot \binom{j}{k} \cdot \|a\|^{j - k}`.
-/
theorem norm_eval_hasseDeriv_le_sum_support (k : ℕ) (f : R[X]) (a : R) :
    ‖(hasseDeriv k f).eval a‖ ≤
      ∑ j ∈ f.support, ‖f.coeff j‖ * ((j.choose k : ℝ) * ‖a‖ ^ (j - k)) :=
  norm_eval_hasseDeriv_le_sum_of_support_subset k subset_rfl a

/-- *The evaluated Hasse derivative bound*: for {lean}`natDegree f ≤ d`, coefficients of norm at
most {lean}`H` and $`\|a\| \le A`,
$`\|D^k f (a)\| \le H \sum_{j = k}^{d} \binom{j}{k} \cdot A^{j - k}`. For $`k > d` the sum is empty
and the left side is $`0`. -/
theorem norm_eval_hasseDeriv_le {f : R[X]} {d : ℕ} (hd : f.natDegree ≤ d) {H : ℝ}
    (hcoeff : ∀ j ≤ d, ‖f.coeff j‖ ≤ H) {a : R} {A : ℝ} (ha : ‖a‖ ≤ A) (k : ℕ) :
    ‖(hasseDeriv k f).eval a‖ ≤ H * ∑ j ∈ Icc k d, (j.choose k : ℝ) * A ^ (j - k) := by
  have hs : f.support ⊆ range (d + 1) := fun j hj ↦
    mem_range.2 (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp j hj).trans hd))
  refine (norm_eval_hasseDeriv_le_sum_of_support_subset k hs a).trans ?_
  rw [mul_sum, ← sum_subset (s₁ := Icc k d) (fun j hj ↦ mem_range.2 (by grind)) fun j hj hj' ↦ by
    rw [Nat.choose_eq_zero_of_lt (by grind)]; simp]
  refine sum_le_sum fun j hj ↦ ?_
  have hj : j ≤ d := (mem_Icc.1 hj).2
  gcongr
  · exact (norm_nonneg _).trans (hcoeff j hj)
  · exact hcoeff j hj

/-- *The evaluated derivative bound*: for {lean}`natDegree f ≤ d`, coefficients of norm at most
{lean}`H` and $`\|a\| \le A`, the {lean}`k`-th ordinary derivative satisfies
$`\|f^{(k)} (a)\| \le k! H \sum_{j = k}^{d} \binom{j}{k} \cdot A^{j - k}`, since
$`f^{(k)} = k! \cdot D^k f`. -/
theorem norm_eval_iterate_derivative_le {f : R[X]} {d : ℕ} (hd : f.natDegree ≤ d) {H : ℝ}
    (hcoeff : ∀ j ≤ d, ‖f.coeff j‖ ≤ H) {a : R} {A : ℝ} (ha : ‖a‖ ≤ A) (k : ℕ) :
    ‖(derivative^[k] f).eval a‖ ≤
      k.factorial * H * ∑ j ∈ Icc k d, (j.choose k : ℝ) * A ^ (j - k) := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, mul_assoc]
  exact norm_nsmul_le.trans (by gcongr; exact norm_eval_hasseDeriv_le hd hcoeff ha k)

/-- The coarse evaluated Hasse derivative bound: for {lean}`natDegree f ≤ d`, coefficients of norm
at most {lean}`H` and $`\|a\| \le A`, $`\|D^k f (a)\| \le H (d + 1) 2^d \max(1, A)^d`. -/
theorem norm_eval_hasseDeriv_le_mul_two_pow_mul {f : R[X]} {d : ℕ} (hd : f.natDegree ≤ d) {H : ℝ}
    (hcoeff : ∀ j ≤ d, ‖f.coeff j‖ ≤ H) {a : R} {A : ℝ} (ha : ‖a‖ ≤ A) (k : ℕ) :
    ‖(hasseDeriv k f).eval a‖ ≤ H * ((d + 1) * 2 ^ d * max 1 A ^ d) :=
  (norm_eval_hasseDeriv_le hd hcoeff ha k).trans <| mul_le_mul_of_nonneg_left
    (Nat.sum_Icc_choose_mul_pow_le k d ((norm_nonneg a).trans ha))
    ((norm_nonneg _).trans (hcoeff 0 d.zero_le))

section Row

variable [NormOneClass R] {a : R} {A : ℝ}

/-- The row bound of a confluent Vandermonde matrix in maximum form: for $`\|a\| \le A` and an
exponent {lean}`j` in a finite set {lean}`s`, $`\|D^k (X^j) (a)\|` is at most the maximum over
$`j' \in s` of $`\binom{j'}{k} \cdot A^{j' - k}`. -/
theorem norm_eval_hasseDeriv_X_pow_le_sup' (ha : ‖a‖ ≤ A) (k : ℕ) {s : Finset ℕ} {j : ℕ}
    (hj : j ∈ s) :
    ‖(hasseDeriv k (X ^ j : R[X])).eval a‖ ≤
      s.sup' ⟨j, hj⟩ fun j' ↦ (j'.choose k : ℝ) * A ^ (j' - k) :=
  (norm_eval_hasseDeriv_X_pow_le k j a).trans <|
    le_sup'_of_le _ hj (by gcongr)

/-- The row bound of a confluent Vandermonde matrix in Euclidean form: for $`\|a\| \le A` and a
finite set {lean}`s` of exponents,
$`\sum_{j \in s} \|D^k (X^j) (a)\|^2 \le \sum_{j \in s} \left(\binom{j}{k} \cdot A^{j - k}\right)^2`.
-/
theorem sum_sq_norm_eval_hasseDeriv_X_pow_le (ha : ‖a‖ ≤ A) (k : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, ‖(hasseDeriv k (X ^ j : R[X])).eval a‖ ^ 2 ≤
      ∑ j ∈ s, ((j.choose k : ℝ) * A ^ (j - k)) ^ 2 :=
  sum_le_sum fun j _ ↦ by
    gcongr
    exact (norm_eval_hasseDeriv_X_pow_le k j a).trans (by gcongr)

end Row

end Polynomial
