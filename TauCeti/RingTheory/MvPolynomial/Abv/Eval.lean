/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Data.Finsupp.Interval
import scripts.DocRoles

set_option doc.verso true

/-!
# Absolute values of values of polynomials

Let $`P` be a polynomial over a commutative ring $`R` with partial degrees
$`\operatorname{degreeOf}(i, P) \le L(i)` and coefficients of absolute value at most $`B` under an
absolute value $`v` on $`R`. Then $`P(x)` is a sum of at most $`\prod_i (L(i) + 1)` terms, each at
most $`B \prod_i \max(v(x_i), 1)^{L(i)}`, so

* $`v(P(x)) \le B \prod_i (L(i) + 1) \prod_i \max(v(x_i), 1)^{L(i)}`;
* if $`v` is nonarchimedean, the ultrametric inequality removes the count:
  $`v(P(x)) \le B \prod_i \max(v(x_i), 1)^{L(i)}`.

For an integer polynomial $`P \in \mathbb{Z}[X_i : i \in \iota]` with length
$`\mathcal{l}(P) = \sum_s |c_s|`, the sum of the absolute values of its coefficients, the value at a
point $`x` of $`R` satisfies:

* $`v(P(x)) \le \ell(P) \prod_i \max(v(x_i), 1)^{L(i)}`;
* if $`v` is nonarchimedean, the integer coefficients have $`v(c_s) \le 1`, so
  $`v(P(x)) \le \prod_i \max(v(x_i), 1)^{L(i)}`.

These are the local estimates behind height bounds for values of polynomials.

## Main results

* {forward}`MvPolynomial.one_le_sum_abs_coeff`: a nonzero integer polynomial has length
  $`\mathcal{l}(P) \ge 1`.
* {forward}`AbsoluteValue.apply_prod_pow_le`:
  $`v\left(\prod_i x_i^{s_i}\right) \le \prod_i \max(v(x_i), 1)^{L(i)}` for $`s \le L`.
* {forward}`AbsoluteValue.apply_coeff_mul_prod_pow_le`: the same bound
  $`v(c_s) \prod_i \max(v(x_i), 1)^{L(i)}` for a single term $`c_s \prod_i x_i^{s_i}` of $`P(x)`.
* {forward}`AbsoluteValue.apply_eval_le`, {forward}`IsNonarchimedean.apply_eval_le`: the bounds for
  a polynomial over $`R` with coefficients of absolute value at most $`B`.
* {forward}`AbsoluteValue.apply_eval_le_card_support_mul`,
  {forward}`IsNonarchimedean.apply_eval_le_of_forall_mem_support`: the bounds from a bound $`M` on
  every term $`v(c_s) \prod_i v(x_i)^{s_i}`, which may depend on the exponent $`s`.
* {forward}`AbsoluteValue.apply_aeval_le`: $`v(P(x)) \le \ell(P) \prod_i \max(v(x_i), 1)^{L(i)}`.
* {forward}`IsNonarchimedean.apply_aeval_le`: $`v(P(x)) \le \prod_i \max(v(x_i), 1)^{L(i)}` for
  nonarchimedean $`v`.
* {forward}`AbsoluteValue.apply_aeval_le_of_totalDegree_le` and
  {forward}`IsNonarchimedean.apply_aeval_le_of_totalDegree_le`: bounds in terms of a common
  coordinate bound raised to the total degree.
* {forward}`IsNonarchimedean.eval_mvPolynomial_le_iSup_coeff_mul_pow`: over a commutative semiring,
  the coefficient supremum times the degree power of the indexed supremum of the coordinate absolute
  values bounds homogeneous evaluation. The coordinate supremum is a maximum for a nonempty finite
  coordinate type. This extends Mathlib's field-level
  {name (scope := "Mathlib.NumberTheory.Height.MvPolynomial")}`IsNonarchimedean.eval_mvPolynomial_le`,
  using {name}`IsNonarchimedean.apply_sum_le_sup`.
* {forward}`IsNonarchimedean.eval_mvPolynomial_le_pow_of_coeff_le_one`: for integral coefficients
  the coefficient supremum can be replaced by one.

## References

* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press
  (2006), §1.6.
* M. Baker and R. Rumely, *Equidistribution of small points, rational dynamics, and potential
  theory*, Remark 3.3 (homogeneous evaluation).
-/

public section

open Finset MvPolynomial

variable {ι : Type*}

namespace MvPolynomial

/-- A nonzero integer polynomial has length $`\mathcal{l}(P) \ge 1`: the sum of the absolute values
of its coefficients is at least $`1`, since it has a nonzero integer coefficient. -/
theorem one_le_sum_abs_coeff {P : MvPolynomial ι ℤ} (hP : P ≠ 0) :
    1 ≤ ∑ s ∈ P.support, |(P.coeff s : ℝ)| := by
  obtain ⟨s, hs⟩ := support_nonempty.mpr hP
  refine le_trans ?_ (single_le_sum (fun s _ ↦ abs_nonneg _) hs)
  exact_mod_cast Int.one_le_abs (mem_support_iff.mp hs)

end MvPolynomial

variable [Fintype ι]

namespace AbsoluteValue

variable {R : Type*} [CommRing R]

/-- A monomial $`\prod_i x_i^{s_i}` with exponents $`s_i \le L i` has absolute value at most
$`\prod_i \max(v(x_i), 1)^{L(i)}`. -/
theorem apply_prod_pow_le (v : AbsoluteValue R ℝ) {s L : ι → ℕ} (hs : ∀ i, s i ≤ L i)
    (x : ι → R) : v (∏ i, x i ^ s i) ≤ ∏ i, max (v (x i)) 1 ^ L i := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (∏ i, x i ^ s i) 0, map_zero]
    positivity
  rw [map_prod]
  refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
  rw [v.map_pow]
  exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
    (pow_le_pow_right₀ (le_max_right _ _) (hs i))

omit [Fintype ι] in
/-- If $`B \ge 1` bounds the absolute values of all coordinates, then $`B^d` bounds any monomial
whose total degree is at most {lean}`d`. -/
theorem apply_finsupp_prod_pow_le (v : AbsoluteValue R ℝ) {s : ι →₀ ℕ} {d : ℕ}
    (hs : s.sum (fun _ e ↦ e) ≤ d) {B : ℝ} (hB : 1 ≤ B) {x : ι → R}
    (hx : ∀ i, v (x i) ≤ B) :
    v (s.prod fun i e ↦ x i ^ e) ≤ B ^ d := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (s.prod fun i e ↦ x i ^ e) 0, v.map_zero]
    positivity
  rw [Finsupp.prod, map_prod]
  calc
    _ ≤ ∏ i ∈ s.support, B ^ s i := prod_le_prod₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ by
      rw [v.map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (hx i) _
    _ ≤ B ^ d := by
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hB (by simpa only [Finsupp.sum] using hs)

/-- A term $`c_s \prod_i x_i^{s_i}` of the value at {lean}`x` of an integer polynomial {lean}`P`
with partial degrees $`\operatorname{degreeOf}(i, P) \le L(i)` has absolute value at most
$`v(c_s) \prod_i \max(v(x_i), 1)^{L(i)}`. -/
theorem apply_coeff_mul_prod_pow_le (v : AbsoluteValue R ℝ) {P : MvPolynomial ι ℤ} {L : ι → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) (x : ι → R) {s : ι →₀ ℕ} :
    v (algebraMap ℤ R (P.coeff s) * ∏ i, x i ^ s i) ≤
      v (P.coeff s : R) * ∏ i, max (v (x i)) 1 ^ L i := by
  by_cases hs : s ∈ P.support
  swap
  · rw [notMem_support_iff.1 hs]
    simp
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact mul_le_mul_of_nonneg_left
    (v.apply_prod_pow_le (fun i ↦ (monomial_le_degreeOf i hs).trans (hL i)) x) (v.nonneg _)

/-- The value of an integer polynomial {lean}`P` with partial degrees
$`\operatorname{degreeOf}(i, P) \le L(i)` at a point {lean}`x` has absolute value at most
$`\ell(P) \prod_i \max(v(x_i), 1)^{L(i)}`, where $`\mathcal{l}(P)` is the sum of the absolute values
of the coefficients of {lean}`P`. -/
theorem apply_aeval_le (v : AbsoluteValue R ℝ) {P : MvPolynomial ι ℤ} {L : ι → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) (x : ι → R) :
    v (aeval x P) ≤ (∑ s ∈ P.support, |(P.coeff s : ℝ)|) * ∏ i, max (v (x i)) 1 ^ L i := by
  rw [aeval_def, eval₂_eq', sum_mul]
  refine (v.sum_le _ _).trans <| sum_le_sum fun s _ ↦ ?_
  have hc : v (P.coeff s : R) ≤ |(P.coeff s : ℝ)| := by
    rw [← v.apply_natAbs_eq]
    exact (v.apply_nat_le_self _).trans_eq (by rw [Nat.cast_natAbs, Int.cast_abs])
  exact (v.apply_coeff_mul_prod_pow_le hL x).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

omit [Fintype ι] in
/-- An integer polynomial of total degree at most {lean}`d` evaluates to at most
$`\mathcal{l}(P) B^d` in absolute value, where $`B \ge 1` bounds the coordinate absolute values and
$`\mathcal{l}(P)` is its length. -/
theorem apply_aeval_le_of_totalDegree_le (v : AbsoluteValue R ℝ) {P : MvPolynomial ι ℤ}
    {d : ℕ} (hd : P.totalDegree ≤ d) {B : ℝ} (hB : 1 ≤ B) {x : ι → R}
    (hx : ∀ i, v (x i) ≤ B) :
    v (aeval x P) ≤ (∑ s ∈ P.support, |(P.coeff s : ℝ)|) * B ^ d := by
  rw [aeval_def, eval₂_eq, sum_mul]
  refine (v.sum_le _ _).trans (sum_le_sum fun s hs ↦ ?_)
  have hc : v (P.coeff s : R) ≤ |(P.coeff s : ℝ)| := by
    rw [← v.apply_natAbs_eq]
    exact (v.apply_nat_le_self _).trans_eq (by rw [Nat.cast_natAbs, Int.cast_abs])
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact mul_le_mul hc (v.apply_finsupp_prod_pow_le ((le_totalDegree hs).trans hd) hB hx)
    (v.nonneg _) (abs_nonneg _)

/-- *The trivial bound for the value of a polynomial.* If {lean}`P` has partial degrees
$`\operatorname{degreeOf}(i, P) \le L(i)` and coefficients of absolute value at most {lean}`B`, then
$`v(P(x)) \le B \prod_i (L(i) + 1) \prod_i \max(v(x_i), 1)^{L(i)}`. -/
theorem apply_eval_le (v : AbsoluteValue R ℝ) {P : MvPolynomial ι R} {L : ι → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) {B : ℝ} (hB : ∀ s, v (P.coeff s) ≤ B) (x : ι → R) :
    v (eval x P) ≤ B * (∏ i, ((L i : ℝ) + 1)) * ∏ i, max (v (x i)) 1 ^ L i := by
  have hB0 : 0 ≤ B := (v.nonneg _).trans (hB 0)
  have hle (s) (hs : s ∈ P.support) (i : ι) : s i ≤ L i := (monomial_le_degreeOf i hs).trans (hL i)
  rw [eval_eq']
  refine (v.sum_le _ _).trans <| (Finsupp.sum_le_prod_mul_of_forall_le hle
    (C := B * ∏ i, max (v (x i)) 1 ^ L i) (fun s hs ↦ ?_) (by positivity)).trans_eq (by ring)
  rw [v.map_mul]
  exact mul_le_mul (hB s) (v.apply_prod_pow_le (hle s hs) x) (v.nonneg _) hB0

/-- *The termwise bound for the value of a polynomial.* If every term of {lean}`P` satisfies
$`v(c_s) \prod_i v(x_i)^{s_i} \le M`, then {lean}`v (eval x P) ≤ #P.support * M`. Unlike
{name}`AbsoluteValue.apply_eval_le`, the bound on a term may depend on its exponent $`s`. -/
theorem apply_eval_le_card_support_mul (v : AbsoluteValue R ℝ) {P : MvPolynomial ι R}
    {x : ι → R} {M : ℝ} (hM : ∀ s ∈ P.support, v (P.coeff s) * ∏ i, v (x i) ^ s i ≤ M) :
    v (eval x P) ≤ #P.support * M := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim P 0]
  rw [eval_eq', ← nsmul_eq_mul]
  refine (v.sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun s hs ↦ ?_)
  simpa only [v.map_mul, map_prod, v.map_pow] using hM s hs

end AbsoluteValue

namespace IsNonarchimedean

variable {R : Type*} [CommRing R]

/-- *The termwise bound at a nonarchimedean absolute value.* If every term of {lean}`P` satisfies
$`v(c_s) \prod_i v(x_i)^{s_i} \le M` with $`0 \le M`, then $`v(P(x)) \le M`. -/
theorem apply_eval_le_of_forall_mem_support {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι R} {x : ι → R} {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ P.support, v (P.coeff s) * ∏ i, v (x i) ^ s i ≤ M) : v (eval x P) ≤ M := by
  rcases P.support.eq_empty_or_nonempty with hP | hP
  · rwa [support_eq_empty.mp hP, map_zero, v.map_zero]
  have : Nontrivial R := let ⟨s, hs⟩ := hP; nontrivial_of_ne _ _ (mem_support_iff.mp hs)
  rw [eval_eq']
  refine (hv.apply_sum_le_sup hP).trans <| sup'_le _ _ fun s hs ↦ ?_
  simpa only [v.map_mul, map_prod, v.map_pow] using hM s hs

/-- *The trivial bound at a nonarchimedean absolute value.* If {lean}`P` has partial degrees
$`\operatorname{degreeOf}(i, P) \le L(i)` and coefficients of absolute value at most {lean}`B`, then
$`v(P(x)) \le B \prod_i \max(v(x_i), 1)^{L(i)}`. -/
theorem apply_eval_le {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v) {P : MvPolynomial ι R}
    {L : ι → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) {B : ℝ} (hB : ∀ s, v (P.coeff s) ≤ B)
    (x : ι → R) : v (eval x P) ≤ B * ∏ i, max (v (x i)) 1 ^ L i := by
  have hB0 : 0 ≤ B := (v.nonneg _).trans (hB 0)
  refine hv.apply_eval_le_of_forall_mem_support (by positivity) fun s hs ↦ mul_le_mul (hB s) ?_
    (by positivity) hB0
  have : Nontrivial R := nontrivial_of_ne _ _ (mem_support_iff.mp hs)
  simpa only [map_prod, v.map_pow] using
    v.apply_prod_pow_le (fun i ↦ (monomial_le_degreeOf i hs).trans (hL i)) x

/-- At a nonarchimedean absolute value the value of an integer polynomial {lean}`P` with partial
degrees $`\operatorname{degreeOf}(i, P) \le L(i)` at a point {lean}`x` has absolute value at most
$`\prod_i \max(v(x_i), 1)^{L(i)}`: the integer coefficients have absolute value at most $`1`. -/
theorem apply_aeval_le {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι ℤ} {L : ι → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) (x : ι → R) :
    v (aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ L i := by
  rw [aeval_def, ← eval_map]
  refine (hv.apply_eval_le (fun i ↦ (degreeOf_map_le _ P i).trans (hL i)) (fun s ↦ ?_) x).trans_eq
    (one_mul _)
  rw [coeff_map, algebraMap_int_eq, eq_intCast]
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (Int.cast (P.coeff s) : R) 0, map_zero]
    exact zero_le_one
  exact hv.apply_intCast_le_one (by simp) v.map_one v.map_neg

omit [Fintype ι] in
/-- At a nonarchimedean absolute value, an integer polynomial of total degree at most {lean}`d`
evaluates to at most $`B^d` when $`B \ge 1` bounds the coordinate absolute values. -/
theorem apply_aeval_le_of_totalDegree_le {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι ℤ} {d : ℕ} (hd : P.totalDegree ≤ d) {B : ℝ} (hB : 1 ≤ B) {x : ι → R}
    (hx : ∀ i, v (x i) ≤ B) :
    v (aeval x P) ≤ B ^ d := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (aeval x P) 0, v.map_zero]
    positivity
  rw [aeval_def, eval₂_eq]
  rcases P.support.eq_empty_or_nonempty with hs | hs
  · rw [hs, sum_empty, v.map_zero]
    positivity
  refine (hv.apply_sum_le_sup hs).trans (sup'_le hs _ fun s hs ↦ ?_)
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact (mul_le_mul (hv.apply_intCast_le_one (by simp) v.map_one v.map_neg)
    (v.apply_finsupp_prod_pow_le ((le_totalDegree hs).trans hd) hB hx)
    (v.nonneg _) zero_le_one).trans_eq (one_mul _)

end IsNonarchimedean

/-- The nonarchimedean absolute value of a homogeneous polynomial evaluated at {lean}`x` is at most
the coefficient supremum times the degree power of the indexed supremum of the coordinate absolute
values. The latter is a maximum for nonempty finite coordinate types. This extends
{name (scope := "Mathlib.NumberTheory.Height.MvPolynomial")}`IsNonarchimedean.eval_mvPolynomial_le`
to coefficient semirings. -/
theorem IsNonarchimedean.eval_mvPolynomial_le_iSup_coeff_mul_pow {K ι : Type*}
    [CommSemiring K] [Finite ι] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι K} {d : ℕ} (hP : P.IsHomogeneous d) (x : ι → K) :
    v (P.eval x) ≤ (⨆ s : P.support, v (P.coeff s)) * (⨆ i, v (x i)) ^ d := by
  have hx := Real.iSup_nonneg_of_nonnegHomClass v x
  have hc := Real.iSup_nonneg_of_nonnegHomClass v (fun s : P.support ↦ P.coeff s)
  rcases P.support.eq_empty_or_nonempty with hs | hs
  · have hzero : P.eval x = 0 := by rw [support_eq_empty.mp hs, map_zero]
    rw [hzero, v.map_zero]
    exact mul_nonneg hc (pow_nonneg hx _)
  have : Nontrivial K := by
    obtain ⟨s, hs'⟩ := hs
    exact nontrivial_of_ne _ _ (mem_support_iff.mp hs')
  rw [eval_eq]
  refine (hv.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ fun t ht ↦ ?_)
  simp only [map_mul, map_prod, map_pow]
  rw [hP.degree_eq_sum_deg_support ht, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  · exact Finite.le_ciSup (fun s : P.support ↦ v (P.coeff s)) ⟨t, ht⟩
  · exact Finite.le_ciSup (fun j ↦ v (x j)) i

/-- At a nonarchimedean absolute value, a homogeneous polynomial with integral coefficients
has absolute value at most the degree power of the indexed supremum of the coordinate absolute
values. The supremum is a maximum when the finite coordinate type is nonempty. -/
theorem IsNonarchimedean.eval_mvPolynomial_le_pow_of_coeff_le_one {K ι : Type*}
    [CommSemiring K] [Finite ι] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι K} {d : ℕ} (hP : P.IsHomogeneous d)
    (hc : ∀ s, v (P.coeff s) ≤ 1) (x : ι → K) :
    v (P.eval x) ≤ (⨆ i, v (x i)) ^ d := by
  have hcoeff : (⨆ s : P.support, v (P.coeff s)) ≤ 1 :=
    Real.iSup_le (fun s ↦ hc s) zero_le_one
  exact (hv.eval_mvPolynomial_le_iSup_coeff_mul_pow hP x).trans
    ((mul_le_mul_of_nonneg_right hcoeff
      (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v x) _)).trans_eq (one_mul _))
