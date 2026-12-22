/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Data.Finsupp.Choose
public import TauCeti.Data.Finsupp.Interval

import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Algebra.Order.AbsoluteValue.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hasse derivatives of multivariate polynomials

For a multi-index $`d`, a finitely supported function $`\sigma \to \mathbb{N}`, the $`d`-th Hasse
(divided) partial derivative $`\partial^d` of a multivariate polynomial sends the monomial $`X^m` to
$`\left(\prod_j \binom{m_j}{d_j}\right) X^{m - d}`, which is zero unless $`d \le m`. It is defined
over any commutative semiring, so it preserves integrality of coefficients, and in a single variable
$`k! \cdot \partial^{k e_i}` is the $`k`-th partial derivative in $`X_i`
({forward}`MvPolynomial.factorial_smul_hasseDeriv_single`).

Hasse derivatives are the Taylor coefficients of a polynomial:
$`P(X + Y) = \sum_d (\partial^d P)(X)\, Y^d` (see
{module -checked}`TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor`). They are the jets used to
measure the vanishing of auxiliary polynomials at a point, as in the index of a polynomial in the
proof of Roth's theorem.

## Main definitions

* {forward}`MvPolynomial.hasseDeriv` $`d`: the $`d`-th Hasse derivative, as an $`R`-linear
  endomorphism of $`\operatorname{MvPolynomial}(\sigma, R)`.

## Main results

* {forward}`MvPolynomial.hasseDeriv_monomial`, {forward}`MvPolynomial.hasseDeriv_coeff`: the values
  on monomials and the coefficients
  $`[X^m]\, \partial^d P = \left(\prod_j \binom{m_j + d_j}{d_j}\right) [X^{m + d}]\, P`.
* {forward}`MvPolynomial.eval_const_hasseDeriv_monomial`: the jet $`\partial^d (a X^m)` at a
  diagonal point $`(x, \ldots, x)`.
* {forward}`MvPolynomial.abv_coeff_hasseDeriv_le`: for an absolute value $`v`,
  $`v([X^m]\, \partial^d P) \le 2^{|m + d|}\, v([X^{m + d}]\, P)`; with partial degrees $`\le r_i`
  the factor is at most $`2^{\sum_i r_i}`
  ({forward}`MvPolynomial.abv_coeff_hasseDeriv_le_of_degreeOf_le`), with coefficients also bounded
  by $`B` this is {forward}`MvPolynomial.abv_coeff_hasseDeriv_le_two_pow_mul`, and at a
  nonarchimedean $`v` the factor $`2^{|m + d|}` disappears
  ({forward}`MvPolynomial.abv_coeff_hasseDeriv_le_of_isNonarchimedean`).
* {forward}`MvPolynomial.hasseDeriv_zero`, {forward}`MvPolynomial.hasseDeriv_C`,
  {forward}`MvPolynomial.hasseDeriv_one`: $`\partial^0` is the identity and every other Hasse
  derivative kills constants.
* {forward}`MvPolynomial.hasseDeriv_map`, {forward}`MvPolynomial.hasseDeriv_rename`: Hasse
  derivatives commute with coefficient ring maps and with injective variable renamings.
* {forward}`MvPolynomial.hasseDeriv_eq_zero_of_degreeOf_lt`,
  {forward}`MvPolynomial.degreeOf_hasseDeriv_le`: the derivative lowers the degree in $`X_i` by
  $`d_i`; in particular {forward}`MvPolynomial.degreeOf_hasseDeriv_le_of_le` keeps any bound
  $`\operatorname{degreeOf}(i, P) \le L(i)`; and {forward}`MvPolynomial.totalDegree_hasseDeriv_le`
  lowers the total degree by $`|d|`, so that
  {forward}`MvPolynomial.hasseDeriv_eq_zero_of_totalDegree_lt` kills $`P` when $`|d|` exceeds its
  total degree.
* {forward}`MvPolynomial.factorial_smul_hasseDeriv_single`:
  $`k! \cdot \partial^{k e_i} P = (\partial/\partial X_i)^k P`; so evaluating
  $`(\partial/\partial X_i)^k P` multiplies $`(\partial^{k e_i} P)(x)` by $`k!`
  ({forward}`MvPolynomial.eval_iterate_pderiv_eq_factorial_mul`), and when $`k!` is a unit (for
  instance $`k < p` in characteristic $`p`), an ordinary jet vanishes exactly when the corresponding
  Hasse jet does ({forward}`MvPolynomial.eval_iterate_pderiv_eq_zero_iff_eval_hasseDeriv_eq_zero`).
* {forward}`MvPolynomial.hasseDeriv_single_toMvPolynomial`,
  {forward}`MvPolynomial.hasseDeriv_toMvPolynomial_eq_zero`: on a polynomial in the single variable
  $`X_i`, $`\partial^{k e_i}` is the univariate $`k`-th Hasse derivative, and $`\partial^d` vanishes
  whenever $`d` differentiates in another variable $`X_j`.
* {forward}`MvPolynomial.hasseDeriv_comp`:
  $`\partial^a \circ \partial^b = \left(\prod_j \binom{a_j + b_j}{a_j}\right) \cdot \partial^{a + b}`.
* {forward}`MvPolynomial.hasseDeriv_X`, {forward}`MvPolynomial.hasseDeriv_mul_X`: the value on a
  variable and the Leibniz rule $`\partial^d (P X_i) = \partial^{d - e_i} P + (\partial^d P) X_i`
  (the first term only when $`d_i \ne 0`).

## References

* L. Pottmeyer, _Diophantine Approximation_, lecture notes (2022), §2.6, Lemma 2.6.1 and
  §3.5.3.
* J.-H. Evertse, _Diophantine Approximation_, lecture notes (2019), ch. 6, p. 117.
* Mathlib's univariate Hasse derivative {name}`Polynomial.hasseDeriv`
  ({module}`Mathlib.Algebra.Polynomial.HasseDeriv`, Johan Commelin), whose definition by
  {name (full := Polynomial.lsum)}`lsum` over monomials and whose statements of
  {forward (full := MvPolynomial.hasseDeriv_map)}`hasseDeriv_map` and
  {forward (full := MvPolynomial.hasseDeriv_comp)}`hasseDeriv_comp` this file follows.
-/

public section

namespace MvPolynomial

open Finsupp

variable {R σ : Type*} [CommSemiring R]

/-- The {lean}`d`-th Hasse derivative $`\partial^d` of a multivariate polynomial, the linear map
sending the monomial $`a X^m` to $`\left(\prod_j \binom{m_j}{d_j}\right) a X^{m - d}`. The
coefficient vanishes unless $`d \le m`.
-/
noncomputable def hasseDeriv (d : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  Finsupp.lsum ℕ (fun m ↦ monomial (m - d) ∘ₗ
      DistribSMul.toLinearMap R R ((d.prod fun j k ↦ (m j).choose k : ℕ) : R)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The Hasse derivative of a monomial:
$`\partial^d (a X^m) = \left(\prod_j \binom{m_j}{d_j}\right) a X^{m - d}`. -/
@[simp]
theorem hasseDeriv_monomial (d m : σ →₀ ℕ) (a : R) :
    hasseDeriv d (monomial m a) =
      monomial (m - d) (((d.prod fun j k ↦ (m j).choose k : ℕ) : R) * a) := by
  simp [hasseDeriv]

/-- The jet $`\partial^d (a X^m)` at the diagonal point $`(x, \ldots, x)` is
$`\left(\prod_j \binom{m_j}{d_j}\right) a x^{\sum_j (m_j - d_j)}`. -/
theorem eval_const_hasseDeriv_monomial [Fintype σ] (x : R) (d m : σ →₀ ℕ) (a : R) :
    eval (fun _ ↦ x) (hasseDeriv d (monomial m a)) =
      ((∏ j, (m j).choose (d j) : ℕ) : R) * (a * x ^ ∑ j, (m j - d j)) := by
  simp only [hasseDeriv_monomial, eval_monomial, prod_fintype _ _ (fun _ ↦ pow_zero x),
    prod_fintype _ _ (fun j ↦ Nat.choose_zero_right (m j)), Finset.prod_pow_eq_pow_sum,
    tsub_apply]
  ring

/-- The coefficients of a Hasse derivative:
$`[X^m]\, \partial^d P = \left(\prod_j \binom{m_j + d_j}{d_j}\right) [X^{m + d}]\, P`. -/
@[simp]
theorem hasseDeriv_coeff (d m : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (hasseDeriv d P).coeff m =
      ((d.prod fun j k ↦ (m j + k).choose k : ℕ) : R) * P.coeff (m + d) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [hasseDeriv_monomial, coeff_monomial, coeff_monomial]
    by_cases h : n = m + d
    · subst h
      simp only [add_tsub_cancel_right, ↓reduceIte]
      exact congrArg (fun c : ℕ ↦ (c : R) * a)
        (Finsupp.prod_congr fun j _ ↦ by rw [add_apply])
    · rw [ite_eq_right (Ne.symm h), mul_zero, ite_eq_right_iff]
      intro h'
      by_cases hdn : d ≤ n
      · exact absurd ((tsub_eq_iff_eq_add_of_le hdn).1 h'.symm) h
      · simp [prod_choose_eq_zero_iff.2 hdn]
  | add p q hp hq => simp [hp, hq, mul_add]

/-- An absolute value of a coefficient of a Hasse derivative is at most $`2^{|m + d|}` times that of
the coefficient it comes from: $`v([X^m]\, \partial^d P) \le 2^{|m + d|}\, v([X^{m + d}]\, P)`. -/
theorem abv_coeff_hasseDeriv_le {S : Type*} [Semiring S] [PartialOrder S] [IsOrderedRing S]
    (abv : AbsoluteValue R S) (d m : σ →₀ ℕ) (P : MvPolynomial σ R) :
    abv ((hasseDeriv d P).coeff m) ≤ 2 ^ (m + d).degree * abv (P.coeff (m + d)) := by
  rw [hasseDeriv_coeff]
  refine (abv.apply_natCast_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (abv.nonneg _))
  have h : (d.prod fun j k ↦ (m j + k).choose k) = d.prod fun j k ↦ ((m + d) j).choose k :=
    Finsupp.prod_congr fun j _ ↦ by rw [add_apply]
  rw [h, ← Nat.cast_ofNat, ← Nat.cast_pow]
  exact Nat.mono_cast (Finsupp.prod_choose_le_two_pow_degree d (m + d))

/-- If {lean}`P` has partial degrees $`\operatorname{degreeOf}(i, P) \le r(i)`, then
$`v([X^m]\, \partial^d P) \le 2^{\sum_i r_i} \cdot v([X^{m + d}]\, P)`. -/
theorem abv_coeff_hasseDeriv_le_of_degreeOf_le {S : Type*} [Semiring S] [PartialOrder S]
    [IsOrderedRing S] [Fintype σ] (abv : AbsoluteValue R S) {P : MvPolynomial σ R}
    {r : σ → ℕ} (hdeg : ∀ i, P.degreeOf i ≤ r i) (d m : σ →₀ ℕ) :
    abv ((hasseDeriv d P).coeff m) ≤ 2 ^ (∑ i, r i) * abv (P.coeff (m + d)) := by
  by_cases hm : P.coeff (m + d) = 0
  · simp [hasseDeriv_coeff, hm]
  refine (abv_coeff_hasseDeriv_le abv d m P).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two ?_) (abv.nonneg _))
  rw [Finsupp.degree_eq_sum]
  exact Finset.sum_le_sum fun j _ ↦ (monomial_le_degreeOf j (mem_support_iff.2 hm)).trans (hdeg j)

/-- If {lean}`P` has partial degrees $`\operatorname{degreeOf}(i, P) \le r(i)` and coefficients of
absolute value at most {lean}`B`, then every coefficient of every Hasse derivative of {lean}`P` has
absolute value at most $`2^{\sum_i r_i} \cdot B`. -/
theorem abv_coeff_hasseDeriv_le_two_pow_mul {S : Type*} [Semiring S] [PartialOrder S]
    [IsOrderedRing S] [Fintype σ] (abv : AbsoluteValue R S) {P : MvPolynomial σ R}
    {r : σ → ℕ} (hdeg : ∀ i, P.degreeOf i ≤ r i) {B : S} (hB : ∀ μ, abv (P.coeff μ) ≤ B)
    (d m : σ →₀ ℕ) : abv ((hasseDeriv d P).coeff m) ≤ 2 ^ (∑ i, r i) * B :=
  (abv_coeff_hasseDeriv_le_of_degreeOf_le abv hdeg d m).trans
    (mul_le_mul_of_nonneg_left (hB _) (pow_nonneg zero_le_two _))

/-- At a nonarchimedean absolute value the binomial coefficients of a Hasse derivative are at
most $`1`, so $`v([X^m]\, \partial^d P) \le v([X^{m + d}]\, P)`. -/
theorem abv_coeff_hasseDeriv_le_of_isNonarchimedean {S : Type*} [Semiring S] [LinearOrder S]
    {abv : AbsoluteValue R S} (hv : IsNonarchimedean abv) (d m : σ →₀ ℕ) (P : MvPolynomial σ R) :
    abv ((hasseDeriv d P).coeff m) ≤ abv (P.coeff (m + d)) := by
  rw [hasseDeriv_coeff]
  exact hv.nmul_le (by simp)

/-- The $`0`-th Hasse derivative is the identity. -/
@[simp]
theorem hasseDeriv_zero :
    hasseDeriv (0 : σ →₀ ℕ) = (LinearMap.id : MvPolynomial σ R →ₗ[R] _) := by
  refine LinearMap.ext fun P ↦ ?_
  ext m
  simp [hasseDeriv_coeff]

/-- Every Hasse derivative of positive order kills constants. -/
@[simp]
theorem hasseDeriv_C {d : σ →₀ ℕ} (hd : d ≠ 0) (a : R) : hasseDeriv d (C a) = 0 := by
  rw [← monomial_zero', hasseDeriv_monomial,
    prod_choose_eq_zero_iff.2 (by simpa [nonpos_iff_eq_zero] using hd)]
  simp

/-- Every Hasse derivative of positive order kills the constant polynomial $`1`. -/
@[simp]
theorem hasseDeriv_one {d : σ →₀ ℕ} (hd : d ≠ 0) : hasseDeriv d (1 : MvPolynomial σ R) = 0 := by
  simpa only [map_one] using (hasseDeriv_C (R := R) hd 1)

/-- Hasse derivatives commute with coefficient ring maps. -/
@[simp]
theorem hasseDeriv_map {S : Type*} [CommSemiring S] (f : R →+* S) (d : σ →₀ ℕ)
    (P : MvPolynomial σ R) : hasseDeriv d (map f P) = map f (hasseDeriv d P) := by
  ext m
  simp [hasseDeriv_coeff, coeff_map, map_finsuppProd]

/-- Hasse derivatives commute with injective variable renamings, with the derivative multi-index
pushed forward along the renaming. -/
theorem hasseDeriv_rename {τ : Type*} {f : σ → τ} (hf : Function.Injective f) (d : σ →₀ ℕ)
    (P : MvPolynomial σ R) :
    hasseDeriv (d.mapDomain f) (rename f P) = rename f (hasseDeriv d P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [rename_monomial, hasseDeriv_monomial, hasseDeriv_monomial, rename_monomial,
      ← Finsupp.mapDomain_tsub hf, Finsupp.prod_mapDomain_index_inj hf]
    congr 3
    exact Finsupp.prod_congr fun i _ ↦ by rw [Finsupp.mapDomain_apply_of_injective hf]
  | add p q hp hq => simp [hp, hq]

/-- If the degree of {lean}`P` in $`X_i` is less than $`d_i`, then $`\partial^d P = 0`. -/
theorem hasseDeriv_eq_zero_of_degreeOf_lt {d : σ →₀ ℕ} {P : MvPolynomial σ R} {i : σ}
    (h : P.degreeOf i < d i) : hasseDeriv d P = 0 := by
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  have : P.coeff (m + d) = 0 := notMem_support_iff.1 fun hm ↦ by
    have := monomial_le_degreeOf i hm
    simp only [add_apply] at this
    omega
  simp [hasseDeriv_coeff, this]

/-- The Hasse derivative $`\partial^d` lowers the degree in $`X_i` by at least $`d_i`. -/
theorem degreeOf_hasseDeriv_le (d : σ →₀ ℕ) (P : MvPolynomial σ R) (i : σ) :
    (hasseDeriv d P).degreeOf i ≤ P.degreeOf i - d i := by
  refine degreeOf_le_iff.2 fun m hm ↦ ?_
  rw [mem_support_iff, hasseDeriv_coeff] at hm
  have := monomial_le_degreeOf i (mem_support_iff.2 (right_ne_zero_of_mul hm))
  simp only [add_apply] at this
  omega

/-- If {lean}`P` has partial degrees {lean}`degreeOf i P ≤ L i`, then so does every Hasse derivative
of {lean}`P`. -/
theorem degreeOf_hasseDeriv_le_of_le {P : MvPolynomial σ R} {L : σ → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) (d : σ →₀ ℕ) (i : σ) : (hasseDeriv d P).degreeOf i ≤ L i :=
  (degreeOf_hasseDeriv_le d P i).trans ((Nat.sub_le _ _).trans (hL i))

/-- A Hasse derivative $`\partial^d` of order $`|d|` greater than the total degree of {lean}`P`
kills {lean}`P`. -/
theorem hasseDeriv_eq_zero_of_totalDegree_lt {d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (h : P.totalDegree < d.degree) : hasseDeriv d P = 0 := by
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  have hm : P.totalDegree < ∑ i ∈ (m + d).support, (m + d) i := by
    rw [← Finsupp.degree_apply, map_add]
    omega
  simp [coeff_eq_zero_of_totalDegree_lt hm]

/-- The Hasse derivative $`\partial^d` lowers the total degree by at least $`|d|`. -/
theorem totalDegree_hasseDeriv_le (d : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (hasseDeriv d P).totalDegree ≤ P.totalDegree - d.degree := by
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, hasseDeriv_coeff] at hm
  -- `le_totalDegree` bounds `m.sum fun _ e ↦ e`, which is `Finsupp.degree m` by definition.
  have h : (m + d).degree ≤ P.totalDegree :=
    le_totalDegree (mem_support_iff.2 (right_ne_zero_of_mul hm))
  rw [map_add] at h
  exact (Nat.le_sub_of_add_le h : m.degree ≤ P.totalDegree - d.degree)

/-- Differentiating $`\partial^{k e_i}` with respect to $`X_i` gives
$`(k + 1)\, \partial^{(k + 1) e_i}`. -/
@[simp]
theorem pderiv_hasseDeriv_single (i : σ) (k : ℕ) (P : MvPolynomial σ R) :
    pderiv i (hasseDeriv (single i k) P) = (k + 1) • hasseDeriv (single i (k + 1)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    simp only [hasseDeriv_monomial, pderiv_monomial, prod_single_index, Nat.choose_zero_right,
      tsub_tsub, ← single_add, smul_monomial, tsub_apply, single_eq_same]
    congr 1
    rw [nsmul_eq_mul, mul_right_comm, ← Nat.cast_mul, ← Nat.choose_succ_right_eq]
    push_cast
    ring
  | add p q hp hq => simp [hp, hq]

/-- The Hasse derivative $`\partial^{k e_i}` is the {lean}`k`-th partial derivative in $`X_i`
divided by $`k!`: $`k! \cdot \partial^{k e_i} P = (\partial/\partial X_i)^k P`. -/
theorem factorial_smul_hasseDeriv_single (i : σ) (k : ℕ) (P : MvPolynomial σ R) :
    k.factorial • hasseDeriv (single i k) P = (pderiv i)^[k] P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, map_nsmul, pderiv_hasseDeriv_single, smul_smul,
      Nat.factorial_succ, mul_comm]

/-- Evaluating $`(\partial/\partial X_i)^k P` at a tuple {lean}`x` in an {lean}`R`-algebra {lean}`S`
gives $`k!` times the evaluated Hasse derivative $`\partial^{k e_i} P`. -/
theorem aeval_iterate_pderiv_eq_factorial_mul {S : Type*} [CommSemiring S] [Algebra R S]
    (i : σ) (k : ℕ) (x : σ → S) (P : MvPolynomial σ R) :
    aeval x ((pderiv i)^[k] P) = (k.factorial : S) * aeval x (hasseDeriv (single i k) P) := by
  rw [← factorial_smul_hasseDeriv_single, map_nsmul, nsmul_eq_mul]

/-- Evaluating $`(\partial/\partial X_i)^k P` at {lean}`x` gives $`k!` times
$`(\partial^{k e_i} P)(x)`. -/
theorem eval_iterate_pderiv_eq_factorial_mul (i : σ) (k : ℕ) (x : σ → R) (P : MvPolynomial σ R) :
    eval x ((pderiv i)^[k] P) = (k.factorial : R) * eval x (hasseDeriv (single i k) P) := by
  rw [← factorial_smul_hasseDeriv_single, map_nsmul, nsmul_eq_mul]

/-- If $`k!` is a unit, the {lean}`k`-th partial derivative in $`X_i` vanishes exactly when the
Hasse derivative along $`k \cdot e_i` does. -/
theorem iterate_pderiv_eq_zero_iff_hasseDeriv_eq_zero {k : ℕ} (hk : IsUnit (k.factorial : R))
    (i : σ) (P : MvPolynomial σ R) :
    (pderiv i)^[k] P = 0 ↔ hasseDeriv (single i k) P = 0 := by
  rw [← factorial_smul_hasseDeriv_single, ← Nat.cast_smul_eq_nsmul R, hk.smul_eq_zero]

/-- If $`k!` is a unit, the ordinary jet $`(\partial_i^k P)(a)` vanishes exactly when the Hasse jet
$`(\partial^{k e_i} P)(a)` does. -/
theorem eval_iterate_pderiv_eq_zero_iff_eval_hasseDeriv_eq_zero {k : ℕ}
    (hk : IsUnit (k.factorial : R)) (i : σ) (P : MvPolynomial σ R) (a : σ → R) :
    eval a ((pderiv i)^[k] P) = 0 ↔ eval a (hasseDeriv (single i k) P) = 0 := by
  rw [eval_iterate_pderiv_eq_factorial_mul, hk.mul_right_eq_zero]

/-- In characteristic {lean}`p`, for $`k < p` the ordinary jet $`(\partial_i^k P)(a)` vanishes
exactly when the Hasse jet $`(\partial^{k e_i} P)(a)` does. -/
theorem eval_iterate_pderiv_eq_zero_iff_eval_hasseDeriv_eq_zero_of_lt {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] {k : ℕ} (hk : k < p) (i : σ) (P : MvPolynomial σ R)
    (a : σ → R) : eval a ((pderiv i)^[k] P) = 0 ↔ eval a (hasseDeriv (single i k) P) = 0 :=
  eval_iterate_pderiv_eq_zero_iff_eval_hasseDeriv_eq_zero
    ((IsUnit.natCast_factorial_iff_of_charP p).2 hk) i P a

/-- On a polynomial in the single variable $`X_i`, the Hasse derivative $`\partial^{k e_i}` is the
univariate {lean}`k`-th Hasse derivative. -/
@[simp]
theorem hasseDeriv_single_toMvPolynomial (i : σ) (k : ℕ) (p : Polynomial R) :
    hasseDeriv (single i k) (p.toMvPolynomial i) =
      (Polynomial.hasseDeriv k p).toMvPolynomial i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [single_tsub]

/-- On a polynomial in the single variable $`X_i`, every Hasse derivative $`\partial^d` that
differentiates in another variable $`X_j` (that is, $`d_j \ne 0` for some $`j \ne i`) vanishes. -/
theorem hasseDeriv_toMvPolynomial_eq_zero {d : σ →₀ ℕ} {i j : σ} (hij : i ≠ j) (hd : d j ≠ 0)
    (p : Polynomial R) : hasseDeriv d (p.toMvPolynomial i) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.toMvPolynomial_monomial, hasseDeriv_monomial,
      prod_choose_eq_zero_iff.2 fun h ↦ hd ?_]
    · simp
    · simpa [hij, hij.symm] using Finsupp.le_def.1 h j

/-- The composition rule
$`\partial^a \circ \partial^b = \left(\prod_j \binom{a_j + b_j}{a_j}\right) \cdot \partial^{a + b}`.
-/
theorem hasseDeriv_comp (a b : σ →₀ ℕ) :
    (hasseDeriv a).comp (hasseDeriv b) =
      (a.prod fun j k ↦ (k + b j).choose k) •
        (hasseDeriv (a + b) : MvPolynomial σ R →ₗ[R] _) := by
  classical
  refine linearMap_ext fun m ↦ LinearMap.ext_ring ?_
  have ha : a.support ⊆ a.support ∪ b.support := Finset.subset_union_left
  have hb : b.support ⊆ a.support ∪ b.support := Finset.subset_union_right
  have hab : (a + b).support ⊆ a.support ∪ b.support := Finsupp.support_add
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hasseDeriv_monomial, smul_monomial,
    tsub_tsub, add_comm b a,
    Finsupp.prod_of_support_subset a ha (fun j k ↦ ((m - b) j).choose k)
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finsupp.prod_of_support_subset b hb (fun j k ↦ (m j).choose k)
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finsupp.prod_of_support_subset (a + b) hab (fun j k ↦ (m j).choose k)
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finsupp.prod_of_support_subset _ ha (fun j k ↦ (k + b j).choose k) fun _ _ ↦
      Nat.choose_zero_right _]
  congr 1
  rw [nsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  -- In each coordinate:
  -- `(m - b).choose a * m.choose b = (a + b).choose a * m.choose (a + b)`.
  have h := Nat.choose_mul (n := m j) (Nat.le_add_left (b j) (a j))
  rw [Nat.add_sub_cancel] at h
  rw [tsub_apply, add_apply, Nat.choose_symm_add]
  linarith

/-- The Leibniz rule for multiplication by a variable:
$`\partial^d (P X_i) = \partial^{d - e_i} P + (\partial^d P) X_i`, where the first term is present
only when $`d_i \ne 0`. -/
theorem hasseDeriv_mul_X (d : σ →₀ ℕ) (P : MvPolynomial σ R) (i : σ) :
    hasseDeriv d (P * X i) =
      (if d i = 0 then 0 else hasseDeriv (d - single i 1) P) + hasseDeriv d P * X i := by
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    -- A monomial whose coefficient carries the binomial factor of `d'` only depends on its
    -- exponent when `d' ≤ n`.
    have key {e e' d' : σ →₀ ℕ} (h : d' ≤ n → e = e') :
        monomial e (((d'.prod fun j k ↦ (n j).choose k : ℕ) : R) * a) =
          monomial e' (((d'.prod fun j k ↦ (n j).choose k : ℕ) : R) * a) := by
      by_cases hd : d' ≤ n
      · rw [h hd]
      · rw [prod_choose_eq_zero_iff.2 hd, Nat.cast_zero, zero_mul, monomial_zero, monomial_zero]
    rw [← pow_one (X i), ← monomial_add_single, hasseDeriv_monomial, hasseDeriv_monomial,
      hasseDeriv_monomial, ← monomial_add_single, prod_choose_add_single]
    split_ifs with hi
    · rw [add_zero, zero_add]
      exact key fun h ↦ (tsub_add_eq_add_tsub h).symm
    · rw [Nat.cast_add, add_mul, map_add, add_comm]
      congr 1
      · refine key fun h ↦ ?_
        ext j
        have hj := Finsupp.le_def.1 h j
        rcases eq_or_ne i j with rfl | hij
        · simp only [tsub_apply, add_apply, single_eq_same] at hj ⊢
          omega
        · simp [hij] at hj ⊢
      · exact key fun h ↦ (tsub_add_eq_add_tsub h).symm
  | add p q hp hq =>
    simp only [add_mul, map_add, hp, hq]
    split_ifs <;> abel

/-- The Hasse derivative of a variable is the variable in order zero, $`1` in its corresponding
first order, and $`0` in every other order. -/
@[simp]
theorem hasseDeriv_X [DecidableEq σ] (d : σ →₀ ℕ) (i : σ) :
    hasseDeriv d (X i : MvPolynomial σ R) =
      if d = 0 then X i else if d = single i 1 then 1 else 0 := by
  rw [← one_mul (X i), hasseDeriv_mul_X]
  by_cases hd : d = 0
  · subst d
    simp
  · by_cases hdi : d i = 0
    · have hds : d ≠ single i 1 := by
        intro h
        subst d
        simp at hdi
      simp [hd, hdi, hds]
    · by_cases hds : d = single i 1
      · subst d
        simp
      · have hsub : d - single i 1 ≠ 0 := by
          intro h
          apply hds
          rw [tsub_eq_zero_iff_le] at h
          exact le_antisymm h (single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hdi))
        simp [hd, hdi, hds, hsub]

/-- `∂^(2, 0) (X₀³ X₁) = 3 X₀ X₁` over `ℤ`. -/
example : hasseDeriv (single 0 2) (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℤ) = 3 * (X 0 * X 1) := by
  have h1 : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℤ) = monomial (single 0 3 + single 1 1) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]
  have h2 : (3 * (X 0 * X 1) : MvPolynomial (Fin 2) ℤ) = monomial (single 0 1 + single 1 1) 3 := by
    rw [X, X, monomial_mul_monomial, one_mul, ← map_ofNat C 3, C_mul_monomial, mul_one]
  have h3 : (single 0 3 + single 1 1 - single 0 2 : Fin 2 →₀ ℕ) = single 0 1 + single 1 1 := by
    ext j
    fin_cases j <;> simp
  rw [h1, h2, hasseDeriv_monomial, prod_single_index (by simp), h3]
  simp

/-- The divided derivative is not the ordinary one: `∂^(2) X₀² = 1`, while differentiating
`X₀²` twice gives `2`. -/
example : hasseDeriv (single 0 2) (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) = 1 ∧
    (pderiv 0)^[2] (X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) = 2 := by
  refine ⟨by simp [X_pow_eq_monomial], ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, X_pow_eq_monomial,
    pderiv_monomial, ← single_tsub]
  norm_num [monomial_zero', map_ofNat]

end MvPolynomial
