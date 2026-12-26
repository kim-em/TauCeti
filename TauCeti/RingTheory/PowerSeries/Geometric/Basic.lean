/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Polynomial.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# The geometric series in $`a X`

Mathlib's {name}`PowerSeries.mk_one_mul_one_sub_eq_one` says that $`\sum X^n` inverts $`1 - X`.
Rescaling $`X` by an element $`a` of the coefficient ring turns it into the statement that the
geometric series $`\sum a^n X^n` inverts $`1 - a X`, with no invertibility assumption on $`a`. This
is the one-variable factor of the generating functions of the complete homogeneous symmetric
polynomials, $`\prod_i (1 - x_i X)^{-1} = \sum_n h_n X^n`.

Its square $`(\sum X^n)^2 = \sum (n + 1) X^n` inverts $`(1 - X)^2`. Dividing a polynomial $`p` by
$`(1 - X)^2` therefore produces coefficients which, beyond the degree of $`p`, are the values
$`(n + 1) p(1) - p'(1)` of an affine function of $`n`. This is the shape of the coefficients of the
Lefschetz zeta function $`\det (1 - t P) / (1 - t)^2` of an orientation-preserving map of a closed
connected oriented surface acting by $`P` on its first cohomology.

Below the degree of $`p` the coefficients are no longer affine in $`n`, but when $`p` is
self-reciprocal of degree $`N`, $`X^N p (1 / X) = p (X)`, the coefficients in the degrees $`a` and
$`b` with $`a + b + 2 = N` differ by the same affine function:
$`c_a - c_b = (a + 1) p (1) - p' (1)`. For the Lefschetz zeta function of a surface map of degree
one, whose numerator $`\det(1 - t(P))` is self-reciprocal of degree $`2 g`, this relates the
coefficients in the degrees $`a` and $`2 g - 2 - a`.

## Main results

* {forward}`TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one`:
  $`(\sum a^n X^n) \cdot (1 - a X) = 1`.
* {forward}`TauCeti.powerSeries_prod_mk_pow_mul_prod_one_sub_C_mul_X_eq_one`: over a commutative
  ring, $`(\prod_i \sum a_i^n X^n) \cdot \prod_i (1 - a_i X) = 1` for a finite family $`a`.
* {forward}`TauCeti.powerSeries_eq_mk_pow_mul_mk_pow_of_mul_eq_one`: an inverse of
  $`(1 - a(X)) \cdot (1 - b(X))` is $`(\sum a^n X^n) \cdot (\sum b^n X^n)`.
* {forward}`TauCeti.powerSeries_X_mul_derivative_mk_pow`: the logarithmic derivative of the
  geometric series, $`X g' = g \cdot a X g` for $`g = \sum a^n X^n`.
* {forward}`TauCeti.powerSeries_one_sub_C_mul_X_mul_mk_sum_smul_pow`,
  {forward}`TauCeti.powerSeries_mk_sum_smul_pow_mul_one_sub_C_mul_X`: for scalars $`c(k)` in a
  commutative ring $`R` and an element $`a` of an $`R`-algebra, multiplying the series with
  coefficients $`\sum_{k \in \operatorname{range}(m + 1)} c(k) \bullet a^{m - k}` by $`1 - a X`, on
  either side, gives $`\sum c(k) X^k`. This series is the product of $`\sum c(k) X^k` with the
  geometric series $`\sum a^n X^n`.
* {forward}`PowerSeries.map_mk_one`: a ring homomorphism maps the geometric series $`\sum X^n` to
  the geometric series.
* {forward}`PowerSeries.mk_one_sq`: $`(\sum X^n)^2 = \sum (n + 1) X^n`.
* {forward}`Polynomial.coeff_coe_mul_mk_one_sq_eq_sum_range`: the $`a`-th coefficient of
  $`p / (1 - X)^2` is $`\sum p_i (a + 1 - i)_+`.
* {forward}`Polynomial.coeff_coe_mul_mk_one_sq`: the $`a`-th coefficient of $`p / (1 - X)^2` is
  $`(a + 1) p(1) - p'(1)` once $`p` has degree at most $`a + 1`.
* {forward}`Polynomial.coeff_coe_mul_mk_one_sq_sub_coeff_coe_mul_mk_one_sq_of_reflect_eq`: for $`p`
  self-reciprocal of degree $`a + b + 2`, the coefficients of $`p / (1 - X)^2` in the degrees $`a`
  and $`b` differ by $`(a + 1) p(1) - p'(1)`.
-/

public section

namespace TauCeti

/-- *The geometric series in $`a X`*: $`\sum a^n X^n` is a multiplicative inverse of $`1 - a X`, for
every element {lean}`a` of the coefficient ring. -/
theorem powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one {R : Type*} [Ring R] (a : R) :
    PowerSeries.mk (fun n => a ^ n) *
        (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc, PowerSeries.ext_iff]
  intro n
  cases n with
  | zero => simp
  | succ n => simp [pow_succ]

/-- *Inverting a finite product of linear factors.* Over a commutative ring, the product of the
geometric series $`\sum a_i^n X^n` over a finite set {lean}`s` is a multiplicative inverse of
$`\prod_{i \in s} (1 - a_i X)`. -/
theorem powerSeries_prod_mk_pow_mul_prod_one_sub_C_mul_X_eq_one {ι R : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) :
    (∏ i ∈ s, PowerSeries.mk fun n => a i ^ n) *
        ∏ i ∈ s, (1 - PowerSeries.C (a i) * PowerSeries.X) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (a i)

/-- *Inverting a product of two linear factors.* A power series {lean}`f` with
$`f \cdot ((1 - a(X)) \cdot (1 - b(X))) = 1` is the product $`(\sum a^n X^n) \cdot (\sum b^n X^n)`
of the two geometric series; its $`n`-th coefficient is therefore $`\sum_{i + j = n} a^i b^j`. -/
theorem powerSeries_eq_mk_pow_mul_mk_pow_of_mul_eq_one {R : Type*} [CommRing R]
    {f : PowerSeries R} {a b : R}
    (h : f * ((1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) = 1) :
    f = PowerSeries.mk (fun n => a ^ n) * PowerSeries.mk (fun n => b ^ n) := by
  have hab : PowerSeries.mk (fun n => a ^ n) * PowerSeries.mk (fun n => b ^ n) *
      ((1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) = 1 := by
    rw [mul_mul_mul_comm, powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one,
      powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one, one_mul]
  exact left_inv_eq_right_inv h ((mul_comm _ _).trans hab)

/-- *The logarithmic derivative of the geometric series* $`g = \sum a^n X^n = (1 - a X)^{-1}`:
$`X g' = g \cdot a X g`, that is $`X g' / g = a X / (1 - a X)`. -/
theorem powerSeries_X_mul_derivative_mk_pow {R : Type*} [CommSemiring R] (a : R) :
    PowerSeries.X * PowerSeries.derivative (R := R) (PowerSeries.mk fun n => a ^ n) =
      (PowerSeries.mk fun n => a ^ n) *
        (PowerSeries.C a * PowerSeries.X * PowerSeries.mk fun n => a ^ n) := by
  set g : PowerSeries R := PowerSeries.mk fun n => a ^ n
  -- Pull the factor `X` of the right side to the front, as on the left side, so that
  -- `PowerSeries.coeff_succ_X_mul` strips it from both sides at once; the remaining factor
  -- `C a * (g * g)` then has its coefficients given by `PowerSeries.coeff_C_mul` and
  -- `PowerSeries.coeff_mul`.
  rw [show g * (PowerSeries.C a * PowerSeries.X * g) = PowerSeries.X * (PowerSeries.C a * (g * g))
    by ring]
  -- Both sides have `(m + 1)`-th coefficient `(m + 1) aᵐ⁺¹`: the `m`-th coefficient of `g²` is a
  -- sum of `m + 1` copies of `aᵐ`.
  ext (_ | m)
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
    simp only [g, PowerSeries.coeff_mk]
    rw [Finset.sum_congr rfl fun x hx => by rw [← pow_add, Finset.mem_antidiagonal.1 hx],
      Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast
    ring

/-- *Convolution with the geometric series.* For scalars $`c(k)` and an element {lean}`a` of an
algebra, the series with coefficients
$`\sum_{k \in \operatorname{range}(m + 1)} c(k) \bullet a^{m - k}` is carried by $`1 - a X`,
multiplying on the left, to the series $`\sum c(k) X^k`. -/
theorem powerSeries_one_sub_C_mul_X_mul_mk_sum_smul_pow {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] (c : ℕ → R) (a : A) :
    (1 - PowerSeries.C a * PowerSeries.X) *
        PowerSeries.mk (fun m ↦ ∑ k ∈ Finset.range (m + 1), c k • a ^ (m - k)) =
      PowerSeries.map (algebraMap R A) (PowerSeries.mk c) := by
  ext (_ | m)
  · simp [Algebra.algebraMap_eq_smul_one]
  · simp [sub_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, sum_range_succ_smul_pow_sub,
      Algebra.algebraMap_eq_smul_one]

/-- *Convolution with the geometric series.* For scalars $`c(k)` and an element {lean}`a` of an
algebra, the series with coefficients
$`\sum_{k \in \operatorname{range}(m + 1)} c(k) \bullet a^{m - k}` is carried by $`1 - a X`,
multiplying on the right, to the series $`\sum c(k) X^k`. -/
theorem powerSeries_mk_sum_smul_pow_mul_one_sub_C_mul_X {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] (c : ℕ → R) (a : A) :
    PowerSeries.mk (fun m ↦ ∑ k ∈ Finset.range (m + 1), c k • a ^ (m - k)) *
        (1 - PowerSeries.C a * PowerSeries.X) =
      PowerSeries.map (algebraMap R A) (PowerSeries.mk c) := by
  ext (_ | m)
  · simp [Algebra.algebraMap_eq_smul_one]
  · simp [mul_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X, sum_range_succ_smul_pow_sub',
      Algebra.algebraMap_eq_smul_one]

/-- A ring homomorphism maps the geometric series $`\sum X^n` to the geometric series. -/
@[simp]
theorem _root_.PowerSeries.map_mk_one {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (PowerSeries.mk 1) = PowerSeries.mk 1 := by
  ext n
  simp

/-- The square of the geometric series: $`(\sum X^n)^2 = \sum (n + 1) X^n`. -/
theorem _root_.PowerSeries.mk_one_sq (R : Type*) [CommRing R] :
    (PowerSeries.mk 1 : PowerSeries R) ^ 2 = PowerSeries.mk fun n ↦ (n + 1 : R) := by
  rw [← one_add_one_eq_two, PowerSeries.mk_one_pow_eq_mk_choose_add]
  ext n
  simp [add_comm]

open Polynomial in
/-- The {lean}`a`-th coefficient of $`p / (1 - X)^2 = p \cdot (\sum X^n)^2` is
$`\sum p_i (a + 1 - i)_+`, the sum taken over the degrees $`i < n` for any $`n > a`. -/
theorem _root_.Polynomial.coeff_coe_mul_mk_one_sq_eq_sum_range {R : Type*} [CommRing R] (p : R[X])
    {a n : ℕ} (ha : a < n) :
    PowerSeries.coeff a ((p : PowerSeries R) * PowerSeries.mk 1 ^ 2) =
      ∑ i ∈ Finset.range n, p.coeff i * ((a + 1 - i : ℕ) : R) := by
  rw [PowerSeries.mk_one_sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- The weight `(a + 1 - i)₊` vanishes in the degrees `a < i < n`.
  rw [← Finset.sum_subset (Finset.range_subset_range.2 ha) fun i _ hi ↦ by
    rw [Finset.mem_range, not_lt] at hi
    simp [Nat.sub_eq_zero_of_le hi]]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

open Polynomial in
/-- The {lean}`a`-th coefficient of $`p / (1 - X)^2 = p \cdot (\sum X^n)^2` is
$`(a + 1) p(1) - p'(1)` whenever the polynomial {lean}`p` has degree at most $`a + 1`. -/
theorem _root_.Polynomial.coeff_coe_mul_mk_one_sq {R : Type*} [CommRing R] (p : R[X]) {a : ℕ}
    (hp : p.natDegree ≤ a + 1) :
    PowerSeries.coeff a ((p : PowerSeries R) * PowerSeries.mk 1 ^ 2) =
      (a + 1) * p.eval 1 - p.derivative.eval 1 := by
  rw [p.coeff_coe_mul_mk_one_sq_eq_sum_range (n := a + 2) (by omega), mul_comm (_ + 1),
    ← sum_range_coeff_mul_sub_natCast (by omega : p.natDegree < a + 2)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  push_cast
  ring

open Polynomial in
/-- *Reflected coefficients of $`p / (1 - X)^2`.* If the polynomial {lean}`p` is self-reciprocal of
degree $`a + b + 2`, that is $`X^{a + b + 2} p (1 / X) = p (X)`, then the coefficients of
$`p / (1 - X)^2 = p \cdot (\sum X^n)^2` in the degrees {lean}`a` and {lean}`b` differ by
$`(a + 1) p(1) - p'(1)`. -/
theorem _root_.Polynomial.coeff_coe_mul_mk_one_sq_sub_coeff_coe_mul_mk_one_sq_of_reflect_eq
    {R : Type*} [CommRing R] {p : R[X]} {a b : ℕ} (hp : p.natDegree ≤ a + b + 2)
    (h : p.reflect (a + b + 2) = p) :
    PowerSeries.coeff a ((p : PowerSeries R) * PowerSeries.mk 1 ^ 2) -
        PowerSeries.coeff b ((p : PowerSeries R) * PowerSeries.mk 1 ^ 2) =
      (a + 1) * p.eval 1 - p.derivative.eval 1 := by
  set N := a + b + 2
  -- Write both coefficients as sums over the degrees `i ≤ N`, and reflect the second one by
  -- `i ↦ N - i`, which keeps the coefficients of `p`. The weights become `(a + 1 - i)₊` and
  -- `(i - (a + 1))₊`, whose difference is `a + 1 - i`.
  rw [p.coeff_coe_mul_mk_one_sq_eq_sum_range (n := N + 1) (by omega),
    p.coeff_coe_mul_mk_one_sq_eq_sum_range (n := N + 1) (by omega),
    ← Finset.sum_range_reflect (fun i ↦ p.coeff i * ((b + 1 - i : ℕ) : R)) (N + 1),
    ← Finset.sum_sub_distrib, mul_comm (_ + 1),
    ← sum_range_coeff_mul_sub_natCast (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hc : p.coeff (N + 1 - 1 - i) = p.coeff i := by
    conv_rhs => rw [← h]
    rw [coeff_reflect, revAt_le hi, Nat.add_sub_cancel]
  rw [hc, ← mul_sub]
  congr 1
  rcases le_total i (a + 1) with hia | hia
  · rw [Nat.cast_sub hia, Nat.sub_eq_zero_of_le (by omega)]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le hia, show b + 1 - (N + 1 - 1 - i) = i - (a + 1) by omega,
      Nat.cast_sub hia]
    push_cast
    ring

end TauCeti
