/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Smeval
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Combinatorics.Enumerative.Lah
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Algebra.Group.BackwardDiff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Pochhammer polynomials

This module provides basic lemmas for descending Pochhammer polynomials
$`\operatorname{descPochhammer}(R, n)` over general rings, together with their sums over integer
intervals and their forward differences, evaluation identities for ascending Pochhammer polynomials
$`\operatorname{ascPochhammer}(R, n)` over general rings together with their backward differences,
the Chu–Vandermonde identity over commutative rings, and the nonvanishing of ascending Pochhammer
polynomials off the nonpositive integers.

The monicity result holds over any ring, and the degree results require only a nontrivial ring.
The summation identity also holds over arbitrary rings; no division by $`m + 1` is needed.
The Lah numbers {name}`Nat.lah` express the ascending Pochhammer polynomials in the descending ones
and, with alternating signs, the descending ones in the ascending ones, over every ring.

## Main declarations

* {forward}`TauCeti.monic_descPochhammer`: $`\operatorname{descPochhammer}(R, n)` is monic over any
  ring $`R`.
* {forward}`TauCeti.descPochhammer_natDegree`:
  $`\operatorname{natDegree}(\operatorname{descPochhammer}(R, n)) = n` for nontrivial $`R`.
* {forward}`TauCeti.descPochhammer_degree`:
  $`\operatorname{degree}(\operatorname{descPochhammer}(R, n)) = n` for nontrivial $`R`.
* {forward}`TauCeti.descPochhammer_eq_prod_range`: over a commutative ring,
  $`\operatorname{descPochhammer}(R, n)` is the product of the linear factors $`X - j` for $`j < n`.
* {forward}`TauCeti.descPochhammer_succ_eval_add_one`: the falling factorial of degree $`m + 1` at
  $`x + 1` is $`x + 1` times the one of degree $`m` at $`x`.
* {forward}`TauCeti.mul_descPochhammer_eval`: $`x` times the falling factorial of degree $`j` at
  $`x` is the one of degree $`j + 1` plus $`j` times the one of degree $`j`.
* {forward}`TauCeti.descPochhammer_succ_smeval_of_sq_eq_zero`: at a square-zero element
  $`\varepsilon`, the falling factorial of degree $`n + 1` is $`(-1)^n n! \varepsilon`.
* {forward}`TauCeti.factorial_dvd_descPochhammer_eval`: the values of the falling factorial of
  degree $`n` at the integers are divisible by $`n!`.
* {forward}`TauCeti.sum_Ico_descPochhammer_eval`: its sum over a half-open integer interval is the
  endpoint difference of the next falling factorial, after clearing the denominator.
* {forward}`TauCeti.mul_prod_sq_sub_sq_eq_descPochhammer_eval`: the odd polynomial
  $`x (x^2 - 1^2) \cdots (x^2 - k^2)` is the falling factorial of degree $`2k + 1` at $`x + k`.
* {forward}`TauCeti.factorial_dvd_mul_prod_sq_sub_sq`: its values at the integers are divisible by
  $`(2k + 1)!`.
* {forward}`TauCeti.two_mul_prod_sq_sub_sq_eq`: twice the even polynomial
  $`(x^2 - 0^2) \cdots (x^2 - k^2)` is the sum of the falling factorials of degree $`2k + 2` at
  $`x + k + 1` and at $`x + k`.
* {forward}`TauCeti.mul_factorial_dvd_prod_sq_sub_sq`: its values at the integers are divisible by
  $`(k + 1) (2k + 1)! = (2k + 2)! / 2`, which is its value at $`k + 1`
  ({forward}`TauCeti.prod_sq_sub_sq_eq_mul_factorial`).
* {forward}`TauCeti.prod_sub_mul_add_add_one_eq_descPochhammer_eval`: the polynomial
  $`\prod_{m < k} (x - m) (x + m + 1)` in $`x(x + 1)` is the falling factorial of degree $`2k` at
  $`x + k`.
* {forward}`TauCeti.two_mul_add_one_mul_prod_sub_mul_add_add_one_eq`: weighted by $`2x + 1`, it is
  the sum of the falling factorials of degree $`2k + 1` at $`x + k + 1` and at $`x + k`.
* {forward}`TauCeti.factorial_dvd_two_mul_add_one_mul_prod_sub_mul_add_add_one`: the values of the
  weighted polynomial at the integers are divisible by $`(2k + 1)!`.
* {forward}`TauCeti.fwdDiff_descPochhammer_succ_eval`: the forward difference of the falling
  factorial of degree $`n + 1` is $`n + 1` times the one of degree $`n`.
* {forward}`TauCeti.fwdDiff_iter_descPochhammer_eval`: the $`k`-th forward difference of the falling
  factorial of degree $`j` is $`j (j - 1) \cdots (j - k + 1)` times the falling factorial of degree
  $`j - k`.
* {forward}`TauCeti.bwdDiff_ascPochhammer_succ_eval`: the backward difference of the rising
  factorial of degree $`n + 1` is $`n + 1` times the one of degree $`n`.
* {forward}`TauCeti.bwdDiff_iter_ascPochhammer_eval`: the $`k`-th backward difference of the rising
  factorial of degree $`j` is $`j (j - 1) \cdots (j - k + 1)` times the rising factorial of degree
  $`j - k`.
* {forward}`TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`: in any ring, $`x^m` is
  the sum of the falling factorials of degree $`j` at $`x` weighted by the Stirling numbers of the
  second kind $`S(m, j)`.
* {forward}`TauCeti.ascPochhammer_add_eval`: $`(x)_{k+m} = (x)_k (x + k)_m`, with its form
  {forward}`TauCeti.ascPochhammer_eval_eq_mul_of_le`: $`(x)_n = (x)_k (x + k)_{n-k}` for $`k \le n`,
  {forward}`TauCeti.ascPochhammer_eval_ne_zero_of_le`: $`(x)_n \ne 0` implies $`(x)_k \ne 0` for
  $`k \le n`, and {forward}`TauCeti.ascPochhammer_succ_eval_left`: $`(x)_{n+1} = x (x + 1)_n`.
* {forward}`TauCeti.ascPochhammer_eq_prod_range`: $`\operatorname{ascPochhammer}(R, n)` is the
  product of the linear factors $`X + j` for $`j < n`.
* {forward}`TauCeti.ascPochhammer_eval_eq_prod_range`: $`(x)_n = x (x + 1) \cdots (x + n - 1)` as a
  product over {forward_lean}`Finset.range n`.
* {forward}`TauCeti.descPochhammer_eval_neg`: $`(-r)^{(n\downarrow)} = (-1)^n r^{(n\uparrow)}`.
* {forward}`TauCeti.ascPochhammer_eval_neg_natCast`: $`(-n)_k = (-1)^k k! C(n, k)`, and
  {forward}`TauCeti.ascPochhammer_eval_neg_natCast_ne_zero`: in characteristic zero, it does not
  vanish for $`k \le n`.
* {forward}`TauCeti.ascPochhammer_eval_neg_sub_add_one`: $`(-b - k + 1)_k = (-1)^k (b)_k`, and
  {forward}`TauCeti.ascPochhammer_eval_one_sub_sub_add`: its shifted form
  $`(1 - x - n + j)_{n-j} = (-1)^{n-j} (x)_{n-j}`.
* {forward}`TauCeti.ascPochhammer_eval_two_mul`: the duplication formula
  $`(2x)_{2k} = 4^k (x)_k (x + 1/2)_k`.
* {forward}`TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub`: the reflection
  $`(x)_j (1 - m - x)_{m-j} = (-1)^{m-j} (x)_m` for $`j \le m`.
* {forward}`List.prod_map_ascPochhammer_eval_mul_prod_map_ascPochhammer_eval_one_sub_sub`: the same
  reflection multiplied over a list of parameters in a commutative ring.
* {forward}`TauCeti.sum_range_succ_ascPochhammer_mul_pow`: the sums
  $`S_n = \sum_{k<n} (a + k + 1)_{n-k-1} z^k` satisfy $`S_{n+1} = (a + n) S_n + z^n`.
* {forward}`TauCeti.ascPochhammer_eval_sub_natCast_add_add_one`: the reindexing
  $`(a - n + k + 1)_{n-k-1} = (a - (n - 1 - k))_{n-1-k}`.
* {forward}`TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer`: the Chu–Vandermonde identity
  $`\sum_k (-1)^k C(n, k) (b)_k (c + k)_{n-k} = (c - b)_n`, from Mathlib's
  {name}`Ring.descPochhammer_smeval_add`.
* {forward}`TauCeti.ascPochhammer_eval_neg_div`: over a field of characteristic zero, the expansion
  $`(-x)_k / (-N)_k = \sum_j (-1)^j C(k, j) (x - N)_j / (-N)_j` for natural numbers $`k \le N`.
* {forward}`TauCeti.ascPochhammer_eval_ne_zero`: over a domain, the rising factorial $`(c)_k` does
  not vanish when $`c` is not a nonpositive integer, and
  {forward}`TauCeti.ascPochhammer_eval_one_sub_ne_zero`: $`(1 - x)_k` does not vanish when
  $`x \notin \{1, \ldots, k\}`.
* {forward}`TauCeti.descPochhammer_eval_ne_zero`: over a domain, the falling factorial does not
  vanish at a point that is not a natural number.
* {forward}`TauCeti.exists_forall_descPochhammer_mul_of_eventually`: a relation
  $`P(k) f(k) = Q(k) g(k)` holding for large $`k : \mathbb{N}` holds for every $`k` after
  multiplying $`P` and $`Q` by a falling factorial polynomial.
* {forward}`TauCeti.sum_choose_mul_descPochhammer_eval`: the Chu–Vandermonde identity
  $`\sum_{j \le n} C(n, j) u^{(j)} v^{(n - j)} = (u + v)^{(n)}` for falling factorials of commuting
  $`u` and $`v`.
* {forward}`TauCeti.sum_choose_mul_ascPochhammer_eval`: the finite form
  $`\sum_j C(n, j) (u)_j (v)_{n-j} = (u + v)_n` for commuting elements $`u`, $`v` of a ring.
* {forward}`Nat.choose_succ_mul_descPochhammer_succ_eval`: the recurrence
  $`C(n, k + 1) x^{(k + 1)} (k + 1) = C(n, k) x^{(k)} (n - k) (x - k)` of $`C(n, k) x^{(k)}` in
  $`k`, for the falling factorials $`x^{(k)}`.
* {forward}`TauCeti.ascPochhammer_eval_neg_mul_ascPochhammer_eval`,
  {forward}`TauCeti.ascPochhammer_eval_neg_mul_ascPochhammer_eval_add_two`: the products
  $`(-a)_k (a)_k = (-1)^k \prod_{l<k} (a^2 - l^2)` and
  $`(-a)_k (a + 2)_k = (-1)^k \prod_{l<k} ((a + 1)^2 - (l + 1)^2)`.
* {forward}`TauCeti.two_pow_mul_ascPochhammer_eval_div_two`: $`2^k (b/2)_k = \prod_{l<k} (2l + b)`.
* {forward}`TauCeti.prod_range_sub_two_mul`: $`\prod_{r<k} (x - 2r) = (-2)^k (-x/2)_k`.
* {forward}`TauCeti.prod_range_sq_sub_sq_eq_ascPochhammer_eval_mul`:
  $`\prod_{l<k} ((x + 2l + 1)^2 - y^2) = 4^k ((x - y + 1)/2)_k ((x + y + 1)/2)_k`.
* {forward}`TauCeti.ascPochhammer_eq_sum_lah`, {forward}`TauCeti.ascPochhammer_eval_eq_sum_lah`:
  $`(x)_n = \sum_{k \le n} L(n, k) [x]_k` in $`R[X]` and in $`R`, for every ring $`R`.
* {forward}`TauCeti.descPochhammer_eq_sum_lah`, {forward}`TauCeti.descPochhammer_eval_eq_sum_lah`:
  $`[x]_n = \sum_{k \le n} (-1)^{n - k} L(n, k) (x)_k` in $`R[X]` and in $`R`, for every ring $`R`.

## References

* [NIST Digital Library of Mathematical Functions, 5.2.9](https://dlmf.nist.gov/5.2.E9)
-/

public section

namespace TauCeti

open Polynomial

/-- The descending Pochhammer polynomial is monic over any ring. Unlike
{name}`_root_.monic_descPochhammer`, this needs neither {lean}`[Nontrivial R]` nor
{lean}`[NoZeroDivisors R]`. -/
theorem monic_descPochhammer {R : Type*} [Ring R] (n : ℕ) :
    Monic (descPochhammer R n) := by
  rw [← descPochhammer_map (Int.castRingHom R)]
  exact (_root_.monic_descPochhammer ℤ n).map (Int.castRingHom R)

/-- The degree of the descending Pochhammer polynomial over any nontrivial ring is {lean}`n`. Unlike
{name}`_root_.descPochhammer_natDegree`, this does not need {lean}`[NoZeroDivisors R]`. -/
@[simp]
theorem descPochhammer_natDegree {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) :
    (descPochhammer R n).natDegree = n := by
  rw [← descPochhammer_map (Int.castRingHom R),
    (_root_.monic_descPochhammer ℤ n).natDegree_map (Int.castRingHom R),
    _root_.descPochhammer_natDegree (R := ℤ)]

/-- The degree of the descending Pochhammer polynomial over any nontrivial ring is {lean}`n`. -/
@[simp]
theorem descPochhammer_degree {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) :
    (descPochhammer R n).degree = n := by
  rw [Polynomial.degree_eq_natDegree (monic_descPochhammer n).ne_zero,
    descPochhammer_natDegree n]

/-- Over a commutative ring, the falling factorial polynomial {lean}`descPochhammer R n` is the
product of the linear factors $`X - j` for $`j < n`. -/
theorem descPochhammer_eq_prod_range {R : Type*} [CommRing R] (n : ℕ) :
    descPochhammer R n = ∏ j ∈ Finset.range n, (X - (j : R[X])) := by
  induction n with
  | zero => simp
  | succ n ih => rw [descPochhammer_succ_right, ih, Finset.prod_range_succ]

/-- Shifting the argument of a falling factorial by one strips off its leading linear factor: the
degree $`m + 1` falling factorial at $`x + 1` is $`(x + 1)` times the degree {lean}`m` one at
{lean}`x`. -/
theorem descPochhammer_succ_eval_add_one {R : Type*} [Ring R] (m : ℕ) (x : R) :
    (descPochhammer R (m + 1)).eval (x + 1) = (x + 1) * (descPochhammer R m).eval x := by
  rw [← descPochhammer_map (Int.castRingHom R), ← descPochhammer_map (Int.castRingHom R) m,
    eval_map, eval_map, ← algebraMap_int_eq, ← aeval_def, ← aeval_def, descPochhammer_succ_left,
    map_mul, aeval_X, aeval_comp, map_sub, aeval_X, map_one, add_sub_cancel_right]

/-- Multiplying a falling factorial by its argument raises its degree by one, up to a multiple of
itself:
$`x \cdot x^{\operatorname{underline}(j)} = x^{\operatorname{underline}(j+1)} + j \cdot x^{\operatorname{underline}(j)}`.
-/
theorem mul_descPochhammer_eval {R : Type*} [Ring R] (j : ℕ) (x : R) :
    x * (descPochhammer R j).eval x
      = (descPochhammer R (j + 1)).eval x + (j : R) * (descPochhammer R j).eval x := by
  -- `x` commutes with every falling factorial at `x`
  have h : Commute x ((descPochhammer R j).eval x) := by
    induction j with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_eval]
      exact ih.mul_right ((Commute.refl x).sub_right (Nat.cast_commute n x).symm)
  rw [descPochhammer_succ_eval, mul_sub, h.eq, (Nat.cast_commute j _).eq]
  exact (sub_add_cancel _ _).symm

/-- The descending Pochhammer polynomial at a square-zero element keeps only its linear term:
$`\varepsilon (\varepsilon - 1) \cdots (\varepsilon - n) = (-1)^n n! \varepsilon`. -/
theorem descPochhammer_succ_smeval_of_sq_eq_zero {R : Type*} [Ring R] {ε : R} (hε : ε ^ 2 = 0)
    (n : ℕ) : (descPochhammer ℤ (n + 1)).smeval ε = ((-1) ^ n * n.factorial : ℤ) • ε := by
  induction n with
  | zero => simp [Polynomial.smeval_X]
  | succ n ih =>
    -- Multiplying by `ε - n` kills the square term and scales by `-n`.
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih]
    simp [Polynomial.smeval_X, Polynomial.smeval_natCast, -zsmul_eq_mul, mul_sub, ← sq, hε,
      Nat.factorial_succ, mul_add_one, -nsmul_eq_mul, ← nsmul_eq_mul' ε n]
    module

/-- The falling factorial of degree {lean}`n` at an integer is divisible by $`n!`: it is $`n!` times
the binomial coefficient ({name}`Ring.descPochhammer_eq_factorial_smul_choose`). -/
theorem factorial_dvd_descPochhammer_eval (n : ℕ) (y : ℤ) :
    (n.factorial : ℤ) ∣ (descPochhammer ℤ n).eval y :=
  ⟨Ring.choose y n, by
    rw [eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]⟩

/-! ### Sums over integer intervals -/

/-- *The discrete antiderivative of a falling factorial.* Summing the degree {lean}`m` falling
factorial over the integer range $`p \le t < q` gives the difference of the degree $`m + 1` falling
factorial at the endpoints, after multiplying the sum by $`m + 1`. The identity holds in any
coefficient ring; it does not require $`m + 1` to be invertible.

For $`q < p` the interval is empty while the endpoint difference need not vanish. -/
theorem sum_Ico_descPochhammer_eval {R : Type*} [Ring R] (m : ℕ) {p q : ℤ} (h : p ≤ q) :
    ((m : R) + 1) * ∑ t ∈ Finset.Ico p q, (descPochhammer R m).eval (t : R)
      = (descPochhammer R (m + 1)).eval (q : R)
        - (descPochhammer R (m + 1)).eval (p : R) := by
  -- Translate the integer interval to a range so that the range telescoping identity applies.
  rw [Int.Ico_eq_finset_map, Finset.sum_map, Finset.mul_sum]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  have hq : (((q - p).toNat : ℕ) : ℤ) = q - p := by omega
  have key := Finset.sum_range_sub
    (fun k : ℕ => (descPochhammer R (m + 1)).eval ((p + k : ℤ) : R))
    (q - p).toNat
  simp only [hq, Nat.cast_zero, add_zero] at key
  simp only [Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at key
  rw [Finset.sum_congr rfl (fun k _ => by
    have hdiff := Ring.descPochhammer_succ_succ_smeval ((p : R) + k) m
    simp only [← aeval_eq_smeval, aeval_def, algebraMap_int_eq, ← eval_map,
      descPochhammer_map, nsmul_eq_mul, Nat.cast_add_one] at hdiff
    simpa only [add_assoc, Int.cast_one] using sub_eq_iff_eq_add.mpr hdiff)] at key
  simpa using key

/-! ### An odd polynomial as a falling factorial -/

/-- *An odd polynomial as a falling factorial.* The product
$`x \cdot (x^2 - 1^2) (x^2 - 2^2) \cdots (x^2 - k^2)` is the product
$`(x + k) (x + k - 1) \cdots (x - k)` of the $`2k + 1` consecutive values centred at {lean}`x`, that
is, the falling factorial of degree $`2k + 1` evaluated at $`x + k`. -/
theorem mul_prod_sq_sub_sq_eq_descPochhammer_eval {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    x * ∏ m ∈ Finset.range k, (x ^ 2 - ((m : R) + 1) ^ 2)
      = (descPochhammer R (2 * k + 1)).eval (x + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Nat.cast_succ, ← add_assoc, Nat.mul_succ,
      descPochhammer_succ_eval_add_one (2 * k + 2), descPochhammer_succ_eval (2 * k + 1)]
    push_cast
    ring

/-- The product $`x \cdot (x^2 - 1^2) \cdots (x^2 - k^2)` is divisible by $`(2k + 1)!` at every
integer {lean}`x`, being the product $`(x - k) (x - k + 1) \cdots (x + k)` of $`2k + 1` consecutive
integers ({name}`TauCeti.factorial_dvd_descPochhammer_eval`). -/
theorem factorial_dvd_mul_prod_sq_sub_sq (k : ℕ) (x : ℤ) :
    ((2 * k + 1).factorial : ℤ) ∣ x * ∏ m ∈ Finset.range k, (x ^ 2 - ((m : ℤ) + 1) ^ 2) := by
  rw [mul_prod_sq_sub_sq_eq_descPochhammer_eval]
  exact factorial_dvd_descPochhammer_eval _ _

/-! ### An even polynomial as two falling factorials -/

/-- *An even polynomial as two falling factorials.* The product
$`(x^2 - 0^2) (x^2 - 1^2) \cdots (x^2 - k^2)` is {lean}`x` times the falling factorial of degree
$`2k + 1` at $`x + k`, so doubling it, as $`2x = (x + k + 1) + (x - k - 1)`, splits it into the
falling factorials of degree $`2k + 2` at $`x + k + 1` and at $`x + k`. -/
theorem two_mul_prod_sq_sub_sq_eq {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    2 * ∏ m ∈ Finset.range (k + 1), (x ^ 2 - (m : R) ^ 2)
      = (descPochhammer R (2 * k + 2)).eval (x + k + 1)
        + (descPochhammer R (2 * k + 2)).eval (x + k) := by
  rw [descPochhammer_succ_eval_add_one (2 * k + 1), descPochhammer_succ_eval (2 * k + 1),
    Finset.prod_range_succ', ← mul_prod_sq_sub_sq_eq_descPochhammer_eval]
  push_cast
  ring

/-- The product $`(x^2 - 0^2) (x^2 - 1^2) \cdots (x^2 - k^2)` is divisible by
$`(k + 1) (2k + 1)! = (2k + 2)! / 2` at every integer {lean}`x`: twice it is a sum of two falling
factorials of degree $`2k + 2` ({name}`TauCeti.two_mul_prod_sq_sub_sq_eq`), each a multiple of
$`(2k + 2)!` ({name}`TauCeti.factorial_dvd_descPochhammer_eval`). -/
theorem mul_factorial_dvd_prod_sq_sub_sq (k : ℕ) (x : ℤ) :
    ((k + 1) * (2 * k + 1).factorial : ℤ) ∣ ∏ m ∈ Finset.range (k + 1), (x ^ 2 - (m : ℤ) ^ 2) := by
  have hfac : ((2 * k + 2).factorial : ℤ) = 2 * ((k + 1) * (2 * k + 1).factorial) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h := dvd_add (factorial_dvd_descPochhammer_eval (2 * k + 2) (x + k + 1))
    (factorial_dvd_descPochhammer_eval (2 * k + 2) (x + k))
  rw [← two_mul_prod_sq_sub_sq_eq, hfac] at h
  exact (mul_dvd_mul_iff_left two_ne_zero).1 h

/-- The value of $`(x^2 - 0^2) (x^2 - 1^2) \cdots (x^2 - k^2)` at $`x = k + 1` is
$`(k + 1) (2k + 1)!`, which is $`(2k + 2)! / 2`. -/
theorem prod_sq_sub_sq_eq_mul_factorial {R : Type*} [CommRing R] (k : ℕ) :
    ∏ m ∈ Finset.range (k + 1), (((k + 1 : ℕ) : R) ^ 2 - (m : R) ^ 2)
      = (((k + 1) * (2 * k + 1).factorial : ℕ) : R) := by
  have hZ : ∏ m ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2)
      = (((k + 1) * (2 * k + 1).factorial : ℕ) : ℤ) := by
    have h := two_mul_prod_sq_sub_sq_eq k ((k + 1 : ℕ) : ℤ)
    have e1 : ((k + 1 : ℕ) : ℤ) + k + 1 = ((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ℤ) + k = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_self, Nat.descFactorial_of_lt (by omega), Nat.cast_zero, add_zero,
      Nat.factorial_succ] at h
    push_cast at h ⊢
    linarith
  simpa using congr(($hZ : R))

/-! ### A polynomial in $`x(x + 1)` as a falling factorial -/

/-- *A polynomial in $`x(x + 1)` as a falling factorial.* The product
$`\prod_{m < k} (x - m) (x + m + 1)`, whose factors are $`x(x + 1) - m(m + 1)`, is the product
$`(x + k) (x + k - 1) \cdots (x - k + 1)` of the $`2k` consecutive values centred at $`x + 1/2`,
that is, the falling factorial of degree $`2k` evaluated at $`x + k`. -/
theorem prod_sub_mul_add_add_one_eq_descPochhammer_eval {R : Type*} [CommRing R] (k : ℕ)
    (x : R) :
    ∏ m ∈ Finset.range k, (x - m) * (x + m + 1) = (descPochhammer R (2 * k)).eval (x + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_succ, ← add_assoc, Nat.mul_succ,
      descPochhammer_succ_eval_add_one (2 * k + 1), descPochhammer_succ_eval (2 * k)]
    push_cast
    ring

/-- *The weighted polynomial in $`x(x + 1)` as two falling factorials.*  Weighting
$`\prod_{m < k} (x - m) (x + m + 1)` by $`2x + 1 = (x + k + 1) + (x - k)` splits it into the falling
factorials of degree $`2k + 1` at $`x + k + 1` and at $`x + k`. -/
theorem two_mul_add_one_mul_prod_sub_mul_add_add_one_eq {R : Type*} [CommRing R] (k : ℕ)
    (x : R) :
    (2 * x + 1) * ∏ m ∈ Finset.range k, (x - m) * (x + m + 1)
      = (descPochhammer R (2 * k + 1)).eval (x + k + 1)
        + (descPochhammer R (2 * k + 1)).eval (x + k) := by
  rw [descPochhammer_succ_eval_add_one (2 * k), descPochhammer_succ_eval (2 * k),
    prod_sub_mul_add_add_one_eq_descPochhammer_eval]
  push_cast
  ring

/-- The weighted product $`(2x + 1) \prod_{m < k} (x - m) (x + m + 1)` is divisible by $`(2k + 1)!`
at every integer {lean}`x`, being a sum of two falling factorials of degree $`2k + 1`
({name}`TauCeti.factorial_dvd_descPochhammer_eval`). -/
theorem factorial_dvd_two_mul_add_one_mul_prod_sub_mul_add_add_one (k : ℕ) (x : ℤ) :
    ((2 * k + 1).factorial : ℤ)
      ∣ (2 * x + 1) * ∏ m ∈ Finset.range k, (x - m) * (x + m + 1) := by
  rw [two_mul_add_one_mul_prod_sub_mul_add_add_one_eq]
  exact dvd_add (factorial_dvd_descPochhammer_eval _ _) (factorial_dvd_descPochhammer_eval _ _)

/-! ### Forward and backward differences -/

open scoped fwdDiff

/-- *One forward difference of a falling factorial.* The forward difference of the falling
factorial of degree $`n + 1` is $`n + 1` times the falling factorial of degree {lean}`n`. -/
theorem fwdDiff_descPochhammer_succ_eval {R : Type*} [Ring R] (n : ℕ) :
    Δ_[1] (fun x : R ↦ (descPochhammer R (n + 1)).eval x) =
      fun x ↦ ((n + 1 : ℕ) : R) * (descPochhammer R n).eval x := by
  funext x
  -- the falling factorial at `x` commutes with `x`, as it is an integral polynomial in `x`
  have hx : Commute ((descPochhammer R n).eval x) x := by
    rw [← descPochhammer_map (Int.castRingHom R), eval_map, ← algebraMap_int_eq, ← aeval_def]
    simpa using (commute_X (descPochhammer ℤ n)).symm.map (aeval x)
  rw [fwdDiff, descPochhammer_succ_eval_add_one, descPochhammer_succ_eval,
    (hx.sub_right (Nat.cast_commute n _).symm).eq, ← sub_mul, add_sub_sub_cancel,
    Nat.cast_add_one, add_comm (1 : R)]

/-- Shifting a falling factorial by one adds its forward difference. -/
theorem descPochhammer_succ_comp_X_add_one {R : Type*} [Ring R] (n : ℕ) :
    (descPochhammer R (n + 1)).comp (X + 1) =
      descPochhammer R (n + 1) + (n + 1) • descPochhammer R n := by
  -- As for Mathlib's `descPochhammer_succ_comp_X_sub_one`: prove it over `ℤ`, then map.
  suffices (descPochhammer ℤ (n + 1)).comp (X + 1) =
      descPochhammer ℤ (n + 1) + (n + 1) * descPochhammer ℤ n by
    simpa [map_comp, nsmul_eq_mul] using congr(Polynomial.map (Int.castRingHom R) $this)
  conv_lhs => rw [descPochhammer_succ_left]
  rw [mul_comp, X_comp, comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X,
    descPochhammer_succ_right]
  ring

/-- *Forward differences of falling factorials.* The {lean}`k`-th forward difference of the falling
factorial $`x (x - 1) \cdots (x - j + 1)` of degree {lean}`j` is $`j (j - 1) \cdots (j - k + 1)`
times the falling factorial of degree $`j - k`. In particular it vanishes for $`k > j`. -/
theorem fwdDiff_iter_descPochhammer_eval {R : Type*} [Ring R] (j k : ℕ) :
    Δ_[1]^[k] (fun x : R ↦ (descPochhammer R j).eval x) =
      fun x ↦ (j.descFactorial k : R) * (descPochhammer R (j - k)).eval x := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases j with
    | zero => simp [Function.iterate_fixed]
    | succ i =>
      simp_rw [fwdDiff_descPochhammer_succ_eval, ← smul_eq_mul, ← Pi.smul_def]
      rw [fwdDiff_iter_const_smul, ih, Nat.succ_descFactorial_succ, Nat.add_sub_add_right]
      funext x
      simp [mul_assoc]

/-- *One backward difference of a rising factorial.* The backward difference of the rising factorial
$`(x)_{n+1} = x (x + 1) \cdots (x + n)` is $`n + 1` times the rising factorial $`(x)_n`. -/
theorem bwdDiff_ascPochhammer_succ_eval {R : Type*} [Ring R] (n : ℕ) :
    bwdDiff 1 (fun x : R ↦ (ascPochhammer R (n + 1)).eval x) =
      fun x ↦ ((n + 1 : ℕ) : R) * (ascPochhammer R n).eval x := by
  funext x
  -- evaluate the integral identity `(X + 1)_{n+1} = (X)_{n+1} + (n + 1) (X + 1)_n` at `x - 1`
  have hev (k : ℕ) (r : R) : (ascPochhammer R k).eval r = aeval r (ascPochhammer ℤ k) := by
    rw [← ascPochhammer_map (Int.castRingHom R), eval_map, ← algebraMap_int_eq, ← aeval_def]
  have h := congrArg (aeval (x - 1)) (ascPochhammer_succ_comp_X_add_one ℤ n)
  simp only [aeval_comp, map_add, map_nsmul, aeval_X, map_one, sub_add_cancel] at h
  rw [bwdDiff_apply, hev, hev, hev, h, add_sub_cancel_left, nsmul_eq_mul]

/-- *Backward differences of rising factorials.* The {lean}`k`-th backward difference of the rising
factorial $`x (x + 1) \cdots (x + j - 1)` of degree {lean}`j` is $`j (j - 1) \cdots (j - k + 1)`
times the rising factorial of degree $`j - k`. In particular it vanishes for $`k > j`. -/
theorem bwdDiff_iter_ascPochhammer_eval {R : Type*} [Ring R] (j k : ℕ) :
    (bwdDiff (1 : R))^[k] (fun x : R ↦ (ascPochhammer R j).eval x) =
      fun x ↦ (j.descFactorial k : R) * (ascPochhammer R (j - k)).eval x := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases j with
    | zero => simp [Function.iterate_fixed]
    | succ i =>
      simp_rw [bwdDiff_ascPochhammer_succ_eval, ← smul_eq_mul, ← Pi.smul_def]
      rw [bwdDiff_iter_const_smul, ih, Nat.succ_descFactorial_succ, Nat.add_sub_add_right]
      funext x
      simp [mul_assoc]

/-- *Powers in the falling-factorial basis.* In any ring, $`x^m` is the sum of the falling
factorials of degree $`j \le m` at {lean}`x`, weighted by the Stirling numbers of the second kind
$`S(m, j)`. This is the ring version of {name}`Nat.pow_eq_sum_stirlingSecond_mul_descFactorial`. -/
theorem pow_eq_sum_stirlingSecond_mul_descPochhammer_eval {R : Type*} [Ring R] (m : ℕ)
    (x : R) :
    x ^ m = ∑ j ∈ Finset.range (m + 1),
      (m.stirlingSecond j : R) * (descPochhammer R j).eval x := by
  -- the identity holds in `ℤ[X]`, since both sides agree at every natural number
  have hP : (X ^ m : ℤ[X]) =
      ∑ j ∈ Finset.range (m + 1), (m.stirlingSecond j : ℤ[X]) * descPochhammer ℤ j := by
    refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := (Nat.cast : ℕ → ℤ)) Nat.cast_injective fun n ↦ ?_)
    simp only [Set.mem_ofPred_eq, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_natCast,
      descPochhammer_eval_eq_descFactorial]
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n m
  have hD (j : ℕ) : aeval x (descPochhammer ℤ j) = (descPochhammer R j).eval x := by
    rw [aeval_def, algebraMap_int_eq, eval₂_eq_eval_map, descPochhammer_map]
  simpa [hD] using congrArg (aeval x) hP

/-- The Pochhammer symbol $`(c)_k` does not vanish when {lean}`c` is not a nonpositive integer. -/
theorem ascPochhammer_eval_ne_zero {R : Type*} [Ring R] [IsDomain R] {c : R}
    (hc : ∀ m : ℕ, c ≠ -m) (k : ℕ) : (ascPochhammer R k).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, -, hm⟩
  exact hc m (by rw [hm, neg_neg])

/-- The Pochhammer symbol $`(1 - x)_k` does not vanish when $`x \notin \{1, \ldots, k\}`. -/
theorem ascPochhammer_eval_one_sub_ne_zero {R : Type*} [Ring R] [IsDomain R] {x : R} {k : ℕ}
    (hx : ∀ j < k, x ≠ j + 1) : (ascPochhammer R k).eval (1 - x) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, hj, hjx⟩
  exact hx j hj (by rw [hjx]; abel)

/-- The falling factorial $`c (c - 1) \cdots (c - k + 1)` does not vanish when {lean}`c` is not a
natural number. -/
theorem descPochhammer_eval_ne_zero {R : Type*} [Ring R] [IsDomain R] {c : R}
    (hc : ∀ m : ℕ, c ≠ m) (k : ℕ) : (descPochhammer R k).eval c ≠ 0 := by
  have h := ascPochhammer_eval_ne_zero (c := -c) (fun m hm ↦ hc m (neg_inj.mp hm)) k
  rw [ascPochhammer_eval_neg_eq_descPochhammer] at h
  exact right_ne_zero_of_mul h

/-- A relation $`P(k) f(k) = Q(k) g(k)` that holds for large $`k : \mathbb{N}` holds for every $`k`
once {lean}`P` and {lean}`Q` are multiplied by the descending Pochhammer polynomial
$`X (X - 1) \cdots (X - N + 1)`, which vanishes at $`0, \ldots, N - 1`. -/
theorem exists_forall_descPochhammer_mul_of_eventually {R : Type*} [CommRing R] {f g : ℕ → R}
    {P Q : R[X]} (h : ∀ᶠ k : ℕ in Filter.atTop, P.eval (k : R) * f k = Q.eval (k : R) * g k) :
    ∃ N : ℕ, ∀ k : ℕ, (descPochhammer R N * P).eval (k : R) * f k =
      (descPochhammer R N * Q).eval (k : R) * g k := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N, fun k ↦ ?_⟩
  simp only [eval_mul, descPochhammer_eval_eq_descFactorial, mul_assoc]
  rcases lt_or_ge k N with hk | hk
  · simp [Nat.descFactorial_eq_zero_iff_lt.2 hk]
  · rw [hN k hk]

/-- *The Chu–Vandermonde identity* for falling factorials of commuting elements of a ring:
$`\sum_{j \le n} C(n, j) u^{(j)} v^{(n - j)} = (u + v)^{(n)}`, where $`u^{(j)}` is the falling
factorial {name}`Polynomial.eval` at {lean}`u` of {name}`descPochhammer` {lean}`R` $`j`. It is
Mathlib's {name}`Ring.descPochhammer_smeval_add`, written with polynomial evaluation. -/
theorem sum_choose_mul_descPochhammer_eval {R : Type*} [Ring R] (n : ℕ) {u v : R}
    (h : Commute u v) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (descPochhammer R j).eval u *
      (descPochhammer R (n - j)).eval v = (descPochhammer R n).eval (u + v) := by
  have hbridge (k : ℕ) (r : R) : (descPochhammer R k).eval r = (descPochhammer ℤ k).smeval r := by
    rw [descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval,
      descPochhammer_eval_eq_ascPochhammer]
  rw [hbridge, Ring.descPochhammer_smeval_add n h,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hbridge, hbridge, mul_assoc]

/-- *The Chu–Vandermonde identity* for rising factorials of commuting elements of a ring. -/
theorem sum_choose_mul_ascPochhammer_eval {R : Type*} [Ring R] (n : ℕ) {u v : R}
    (h : Commute u v) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (ascPochhammer R j).eval u *
      (ascPochhammer R (n - j)).eval v = (ascPochhammer R n).eval (u + v) := by
  rw [← neg_neg u, ← neg_neg v, ← neg_add, ascPochhammer_eval_neg_eq_descPochhammer,
    ← sum_choose_mul_descPochhammer_eval n h.neg_left.neg_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j + (n - j) = n := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hs : (-1 : R) ^ n = (-1) ^ j * (-1) ^ (n - j) := by rw [← pow_add, hjn]
  rw [ascPochhammer_eval_neg_eq_descPochhammer, ascPochhammer_eval_neg_eq_descPochhammer, hs]
  have hsign (x : R) : Commute x ((-1 : R) ^ (n - j)) :=
    (Commute.one_right x).neg_right.pow_right _
  rw [(Nat.cast_commute (n.choose j) ((-1 : R) ^ j)).left_comm, mul_assoc,
    (hsign _).left_comm, mul_assoc ((-1 : R) ^ j) ((-1 : R) ^ (n - j))]

/-- *The recurrence of $`C(n, k) x^{(k)}` in {lean}`k`*: for natural numbers {lean}`n` and {lean}`k`
and $`x : R`, $`C(n, k + 1) x^{(k + 1)} (k + 1) = C(n, k) x^{(k)} (n - k) (x - k)`, where $`x^{(k)}`
is the falling factorial {lean}`(descPochhammer R k).eval x`. -/
theorem _root_.Nat.choose_succ_mul_descPochhammer_succ_eval {R : Type*} [Ring R] (n k : ℕ)
    (x : R) :
    (n.choose (k + 1) : R) * (descPochhammer R (k + 1)).eval x * (k + 1) =
      n.choose k * (descPochhammer R k).eval x * ((n - k : ℕ) * (x - k)) := by
  rw [descPochhammer_succ_eval]
  calc (n.choose (k + 1) : R) * ((descPochhammer R k).eval x * (x - k)) * (k + 1)
      = ((n.choose (k + 1) * (k + 1) : ℕ) : R) * ((descPochhammer R k).eval x * (x - k)) := by
        rw [← Nat.cast_succ, mul_assoc, ← (Nat.cast_commute (k + 1) _).eq, ← mul_assoc,
          ← Nat.cast_mul]
    _ = n.choose k * ((n - k : ℕ) * ((descPochhammer R k).eval x * (x - k))) := by
        rw [Nat.choose_succ_right_eq, Nat.cast_mul, mul_assoc]
    _ = n.choose k * (descPochhammer R k).eval x * ((n - k : ℕ) * (x - k)) := by
        rw [← mul_assoc ((n - k : ℕ) : R), (Nat.cast_commute (n - k) _).eq, mul_assoc,
          ← mul_assoc]

section Ascending

variable {R : Type*}

/-- $`(x)_{k+m} = (x)_k (x + k)_m`. -/
theorem ascPochhammer_add_eval [Semiring R] (x : R) (k m : ℕ) :
    (ascPochhammer R (k + m)).eval x =
      (ascPochhammer R k).eval x * (ascPochhammer R m).eval (x + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, mul_assoc,
      Nat.cast_add, add_assoc]

/-- $`(x)_n = (x)_k (x + k)_{n-k}` for $`k \le n`: {name}`TauCeti.ascPochhammer_add_eval` with the
degree split at {lean}`k`. -/
theorem ascPochhammer_eval_eq_mul_of_le [Semiring R] (x : R) {k n : ℕ} (hkn : k ≤ n) :
    (ascPochhammer R n).eval x =
      (ascPochhammer R k).eval x * (ascPochhammer R (n - k)).eval (x + k) := by
  rw [← ascPochhammer_add_eval, Nat.add_sub_cancel' hkn]

/-- If $`(x)_n \ne 0`, then $`(x)_k \ne 0` for every $`k \le n`, since
$`(x)_n = (x)_k (x + k)_{n-k}`. -/
theorem ascPochhammer_eval_ne_zero_of_le [Semiring R] {x : R} {k n : ℕ} (hkn : k ≤ n)
    (h : (ascPochhammer R n).eval x ≠ 0) : (ascPochhammer R k).eval x ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [ascPochhammer_add_eval] at h
  exact left_ne_zero_of_mul h

/-- $`(x)_{n+1} = x (x + 1)_n`: the rising factorial with its first factor split off, the
counterpart of Mathlib's {name}`ascPochhammer_succ_eval`, which splits off the last one. -/
theorem ascPochhammer_succ_eval_left [Semiring R] (n : ℕ) (x : R) :
    (ascPochhammer R (n + 1)).eval x = x * (ascPochhammer R n).eval (x + 1) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_eval_succ]

/-- Over a commutative semiring, the rising factorial polynomial {lean}`ascPochhammer R n` is the
product of the linear factors $`X + j` for $`j < n`, the ascending counterpart of
{name}`descPochhammer_eq_prod_range`. -/
theorem ascPochhammer_eq_prod_range [CommSemiring R] (n : ℕ) :
    ascPochhammer R n = ∏ j ∈ Finset.range n, (X + (j : R[X])) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ]

/-- The rising factorial $`(x)_n` is the product $`x (x + 1) \cdots (x + n - 1)` over
{lean}`Finset.range n`, the ascending counterpart of {name}`descPochhammer_eval_eq_prod_range`. -/
theorem ascPochhammer_eval_eq_prod_range [CommSemiring R] (n : ℕ) (x : R) :
    (ascPochhammer R n).eval x = ∏ j ∈ Finset.range n, (x + j) := by
  simp [ascPochhammer_eq_prod_range, eval_prod]

/-- The multiplication formula for rising factorials on an equally spaced grid. -/
theorem prod_ascPochhammer_eval_div {K : Type*} [Semifield K] (x : K) (m n : ℕ) :
    ∏ i ∈ Finset.range m, (ascPochhammer K n).eval ((x + i) / m) =
      (ascPochhammer K (n * m)).eval x / (m : K) ^ (n * m) := by
  by_cases hm : (m : K) = 0
  · rcases eq_or_ne m 0 with rfl | hm'
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp [hm, hm', hn]
  simp_rw [ascPochhammer_eval_eq_prod_range]
  rw [Finset.prod_comm]
  have hterm (i j : ℕ) : (x + i) / (m : K) + j = (x + (i + m * j : ℕ)) / m := by
    simpa only [Nat.cast_add, Nat.cast_mul, add_assoc, mul_comm (j : K)] using
      div_add' (x + i) (j : K) (m : K) hm
  simp_rw [hterm, Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [Nat.mul_comm m n]
  congr 1
  -- The factor in column `i` and row `j` has index `i + m * j` in the full product.
  have h := (finProdFinEquiv (m := n) (n := m)).prod_comp
    (fun k : Fin (n * m) ↦ x + (k.val : K))
  simp_rw [← Fin.prod_univ_eq_prod_range]
  simpa only [Fintype.prod_prod_type, finProdFinEquiv_apply_val] using h

/-- The *duplication formula* for rising factorials: $`(2x)_{2k} = 4^k (x)_k (x + 1/2)_k`. -/
theorem ascPochhammer_eval_two_mul {K : Type*} [Semifield K] (x : K) (k : ℕ) :
    (ascPochhammer K (2 * k)).eval (2 * x) =
      4 ^ k * (ascPochhammer K k).eval x * (ascPochhammer K k).eval (x + 1 / 2) := by
  by_cases h2 : (2 : K) = 0
  · -- in characteristic two both sides vanish for `k ≠ 0`
    have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2 * 2 by norm_num, h2, mul_zero]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    simp [h2, h4, hk]
  have h := prod_ascPochhammer_eval_div (2 * x) 2 k
  rw [Finset.prod_range_succ, Finset.prod_range_one, Nat.cast_zero, Nat.cast_one, add_zero,
    Nat.cast_ofNat, mul_div_cancel_left₀ x h2, add_div, mul_div_cancel_left₀ x h2,
    mul_comm k 2, eq_div_iff (pow_ne_zero _ h2)] at h
  rw [← h, pow_mul, show (2 : K) ^ 2 = 4 by norm_num]
  ring

/-- The falling factorial at $`-r` is the signed rising factorial at {lean}`r`:
$`(-r)^{(n\downarrow)} = (-1)^n r^{(n\uparrow)}`, the companion of Mathlib's
{name}`ascPochhammer_eval_neg_eq_descPochhammer`. -/
theorem descPochhammer_eval_neg [Ring R] (r : R) (n : ℕ) :
    (descPochhammer R n).eval (-r) = (-1) ^ n * (ascPochhammer R n).eval r := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer (R := R) (-r) n
  rw [neg_neg] at h
  rw [h, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul]

/-- $`(-n)_k = (-1)^k k! C(n, k)`. -/
theorem ascPochhammer_eval_neg_natCast [Ring R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1) ^ k * k.factorial * n.choose k := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

/-- $`(-n)_k = (-1)^k k! C(n, k)` does not vanish for $`k \le n` in a ring of characteristic zero:
the terminating Pochhammer factors of a hypergeometric sum in the parameter $`-n` can be
cancelled up to degree {lean}`n`. -/
theorem ascPochhammer_eval_neg_natCast_ne_zero [Ring R] [CharZero R] {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer R k).eval (-(n : R)) ≠ 0 := by
  rw [ascPochhammer_eval_neg_natCast, mul_assoc, ← Nat.cast_mul, Ne,
    (isUnit_neg_one.pow k).mul_right_eq_zero, Nat.cast_eq_zero]
  exact mul_ne_zero k.factorial_ne_zero (Nat.choose_pos hk).ne'

/-- $`(-b - k + 1)_k = (-1)^k (b)_k`. -/
theorem ascPochhammer_eval_neg_sub_add_one [Ring R] (b : R) (k : ℕ) :
    (ascPochhammer R k).eval (-b - k + 1) = (-1) ^ k * (ascPochhammer R k).eval b := by
  -- `-b - k + 1` is `-r` for `r = b + k - 1`, and the falling factorial of `r` of length `k`
  -- is the rising factorial from `r - k + 1 = b`.
  have hneg : -b - k + 1 = -(b + k - 1) := by abel
  have hshift : b + k - 1 - k + 1 = b := by abel
  rw [hneg, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer,
    hshift]

/-- The shifted reflection $`(1 - x - n + j)_{n-j} = (-1)^{n-j} (x)_{n-j}`. -/
theorem ascPochhammer_eval_one_sub_sub_add [Ring R] (x : R) (n j : ℕ) :
    (ascPochhammer R (n - j)).eval (1 - x - n + j) =
      (-1) ^ (n - j) * (ascPochhammer R (n - j)).eval x := by
  rcases le_or_gt j n with hj | hj
  · rw [← ascPochhammer_eval_neg_sub_add_one, Nat.cast_sub hj]
    congr 1
    abel
  · simp [Nat.sub_eq_zero_of_le hj.le]

/-- The reflection of a rising factorial: $`(x)_j (1 - m - x)_{m-j} = (-1)^{m-j} (x)_m` for
$`j \le m`. Its second factor is $`(x + j)_{m-j} = (x + j) \cdots (x + m - 1)` read backwards with
the signs changed. Adapted from the source's reflection lemma for Pochhammer products in
the file DLMF/GeneralizedHypergeometric/Basic/SeriesProperties.lean of B. Braams' lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`, Apache-2.0). -/
theorem ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub [Ring R] (x : R) {m j : ℕ}
    (hj : j ≤ m) :
    (ascPochhammer R j).eval x * (ascPochhammer R (m - j)).eval (1 - m - x) =
      (-1) ^ (m - j) * (ascPochhammer R m).eval x := by
  have h := ascPochhammer_eval_neg_sub_add_one (x + j) (m - j)
  have harg : -(x + j) - ((m - j : ℕ) : R) + 1 = 1 - m - x := by rw [Nat.cast_sub hj]; abel
  rw [harg] at h
  rw [h, ← mul_assoc, ← ((Commute.neg_one_left ((ascPochhammer R j).eval x)).pow_left _).eq,
    mul_assoc, ← ascPochhammer_eval_eq_mul_of_le x hj]

/-- *The Chu–Vandermonde identity* in Pochhammer form:
$`\sum_k (-1)^k C(n, k) (b)_k (c + k)_{n-k} = (c - b)_n`. It is Mathlib's
{name}`Ring.descPochhammer_smeval_add` at $`r = -b`, $`s = c + n - 1`, rewritten with ascending
Pochhammer symbols. -/
theorem sum_neg_one_pow_mul_choose_ascPochhammer [CommRing R] (n : ℕ) (b c : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * n.choose k * (ascPochhammer R k).eval b *
      (ascPochhammer R (n - k)).eval (c + k) = (ascPochhammer R n).eval (c - b) := by
  have hD (r : R) (m : ℕ) :
      (descPochhammer ℤ m).smeval r = (ascPochhammer R m).eval (r - m + 1) := by
    rw [descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval]
  have h := Ring.descPochhammer_smeval_add (r := -b) (s := c + n - 1) n (Commute.all _ _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [hD] at h
  have hcb : -b + (c + n - 1) - n + 1 = c - b := by ring
  rw [hcb] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hck : c + (n : R) - 1 - ((n : R) - k) + 1 = c + k := by ring
  rw [ascPochhammer_eval_neg_sub_add_one, Nat.cast_sub hk', hck]
  ring

/-- The expansion of $`(-x)_k / (-N)_k` in the basis $`(x - N)_j / (-N)_j`, for natural numbers
$`k \le N` in a field of characteristic zero:
$`(-x)_k / (-N)_k = \sum_j (-1)^j C(k, j) (x - N)_j / (-N)_j`. It is the Chu–Vandermonde identity
{name}`TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer` at $`b = x - N`, $`c = -N`. -/
theorem ascPochhammer_eval_neg_div {K : Type*} [Field K] [CharZero K] {N k : ℕ} (hk : k ≤ N)
    (x : K) :
    (ascPochhammer K k).eval (-x) / (ascPochhammer K k).eval (-(N : K)) =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * k.choose j *
        ((ascPochhammer K j).eval (x - N) / (ascPochhammer K j).eval (-(N : K))) := by
  have hx : -x = -(N : K) - (x - N) := by ring
  rw [div_eq_iff (ascPochhammer_eval_neg_natCast_ne_zero hk), hx,
    ← sum_neg_one_pow_mul_choose_ascPochhammer, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hj0 := ascPochhammer_eval_neg_natCast_ne_zero (R := K) (hjk.trans hk)
  rw [ascPochhammer_eval_eq_mul_of_le (-(N : K)) hjk]
  field_simp

/-- The sums $`S_n = \sum_{k<n} (a + k + 1)_{n-k-1} z^k` satisfy $`S_{n+1} = (a + n) S_n + z^n`. -/
theorem sum_range_succ_ascPochhammer_mul_pow [Semiring R] (a z : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (ascPochhammer R (n + 1 - k - 1)).eval (a + k + 1) * z ^ k =
      (a + n) * ∑ k ∈ Finset.range n, (ascPochhammer R (n - k - 1)).eval (a + k + 1) * z ^ k +
        z ^ n := by
  -- The last term `k = n` has the empty Pochhammer symbol.
  have hlast : n + 1 - n - 1 = 0 := by omega
  rw [Finset.sum_range_succ, hlast, ascPochhammer_zero, eval_one, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k < n := Finset.mem_range.mp hk
  -- For `k < n` the Pochhammer length `n + 1 - k - 1` is one more than `n - k - 1`.
  have hlen : n + 1 - k - 1 = n - k - 1 + 1 := by omega
  -- The new factor `a + k + 1 + (n - k - 1)` is `a + n`, by an identity in `ℕ` cast to `R`.
  have hn : k + 1 + (n - k - 1) = n := by omega
  have hsum : (k : R) + 1 + ((n - k - 1 : ℕ) : R) = n := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → R) hn
  have hfac : a + k + 1 + ((n - k - 1 : ℕ) : R) = a + n := by
    simpa only [add_assoc] using congrArg (fun x : R => a + x) hsum
  -- The factor `a + n` commutes with the rising factorial at `a + k + 1`.
  have hc : Commute ((ascPochhammer R (n - k - 1)).eval (a + k + 1)) (a + n) := by
    rw [← hfac, ← ascPochhammer_smeval_eq_eval]
    exact smeval_commute_left ℕ _ ((Commute.refl _).add_right (Nat.cast_commute _ _).symm)
  rw [hlen, ascPochhammer_succ_eval, hfac, hc.eq, mul_assoc]

/-- The reindexing behind downward recurrences: $`(a - n + k + 1)_{n-k-1}` is $`f (n - 1 - k)`
for $`f j = (a - j)_j`. For $`n \le k` both lengths truncate to $`0` and both sides are $`1`. -/
theorem ascPochhammer_eval_sub_natCast_add_add_one [Ring R] (a : R) (n k : ℕ) :
    (ascPochhammer R (n - k - 1)).eval (a - n + k + 1) =
      (ascPochhammer R (n - 1 - k)).eval (a - ((n - 1 - k : ℕ) : R)) := by
  have hlen : n - k - 1 = n - 1 - k := by omega
  rw [hlen]
  rcases lt_or_ge k n with hk | hk
  · congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    abel
  · have h0 : n - 1 - k = 0 := by omega
    rw [h0, ascPochhammer_zero, eval_one, eval_one]

/-- $`(-a)_k (a)_k = (-1)^k \prod_{l<k} (a^2 - l^2)`. -/
theorem ascPochhammer_eval_neg_mul_ascPochhammer_eval [CommRing R] (a : R) (k : ℕ) :
    (ascPochhammer R k).eval (-a) * (ascPochhammer R k).eval a =
      (-1) ^ k * ∏ l ∈ Finset.range k, (a ^ 2 - (l : R) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Finset.prod_range_succ, pow_succ]
    linear_combination ((-a + k) * (a + k)) * ih

/-- $`(-a)_k (a + 2)_k = (-1)^k \prod_{l<k} ((a + 1)^2 - (l + 1)^2)`. -/
theorem ascPochhammer_eval_neg_mul_ascPochhammer_eval_add_two [CommRing R] (a : R) (k : ℕ) :
    (ascPochhammer R k).eval (-a) * (ascPochhammer R k).eval (a + 2) =
      (-1) ^ k * ∏ l ∈ Finset.range k, ((a + 1) ^ 2 - ((l : R) + 1) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Finset.prod_range_succ, pow_succ]
    linear_combination ((-a + k) * (a + 2 + k)) * ih

/-- $`2^k (b/2)_k = \prod_{l<k} (2l + b)`. -/
theorem two_pow_mul_ascPochhammer_eval_div_two {K : Type*} [Field K] [NeZero (2 : K)] (b : K)
    (k : ℕ) :
    2 ^ k * (ascPochhammer K k).eval (b / 2) = ∏ l ∈ Finset.range k, (2 * (l : K) + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, pow_succ, ← ih]
    -- Only `b / 2 * 2 = b` is needed, which uses `2 ≠ 0`.
    have h2 : b / 2 * 2 = b := div_mul_cancel₀ b two_ne_zero
    linear_combination (2 ^ k * (ascPochhammer K k).eval (b / 2)) * h2

/-- $`\prod_{r<k} (x - 2r) = (-2)^k (-x/2)_k`, the product of an arithmetic progression with step
$`-2`. -/
theorem prod_range_sub_two_mul {K : Type*} [Field K] [NeZero (2 : K)] (x : K) (k : ℕ) :
    ∏ r ∈ Finset.range k, (x - 2 * r) = (-2) ^ k * (ascPochhammer K k).eval (-x / 2) := by
  have h := Finset.prod_neg (s := Finset.range k) fun r : ℕ => 2 * (r : K) + -x
  rw [Finset.card_range] at h
  rw [neg_pow, mul_assoc, two_pow_mul_ascPochhammer_eval_div_two, ← h]
  exact Finset.prod_congr rfl fun r _ => by ring

/-- $`\prod_{l<k} ((x + 2l + 1)^2 - y^2) = 4^k ((x - y + 1)/2)_k ((x + y + 1)/2)_k`: each factor is
$`(2l + x - y + 1) (2l + x + y + 1)`. This is the coefficient $`a_k(x, y)` of the Lommel functions
(DLMF 11.9.4). -/
theorem prod_range_sq_sub_sq_eq_ascPochhammer_eval_mul {K : Type*} [Field K] [NeZero (2 : K)]
    (x y : K) (k : ℕ) :
    ∏ l ∈ Finset.range k, ((x + 2 * l + 1) ^ 2 - y ^ 2) =
      4 ^ k * (ascPochhammer K k).eval ((x - y + 1) / 2) *
        (ascPochhammer K k).eval ((x + y + 1) / 2) := by
  have h4 : (4 : K) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  calc ∏ l ∈ Finset.range k, ((x + 2 * l + 1) ^ 2 - y ^ 2)
      = (∏ l ∈ Finset.range k, (2 * (l : K) + (x - y + 1))) *
          ∏ l ∈ Finset.range k, (2 * (l : K) + (x + y + 1)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l _ => by ring
    _ = _ := by
        rw [← two_pow_mul_ascPochhammer_eval_div_two, ← two_pow_mul_ascPochhammer_eval_div_two, h4]
        ring

end Ascending

section Lah

open Finset

variable {R : Type*} [Ring R]

/-- *The Lah expansion* of the rising factorial in the falling factorials, as polynomials:
$`(X)_n = \sum_{k \le n} L(n, k) [X]_k`, where $`(X)_n = X (X + 1) \cdots (X + n - 1)` and
$`[X]_k = X (X - 1) \cdots (X - k + 1)` (DLMF 5.2.9). -/
theorem ascPochhammer_eq_sum_lah (n : ℕ) :
    ascPochhammer R n = ∑ k ∈ range (n + 1), (n.lah k : R[X]) * descPochhammer R k := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- `[X]ₖ (X + n) = [X]ₖ₊₁ + (n + k) [X]ₖ`.
    have hstep (k : ℕ) : descPochhammer R k * (X + (n : R[X])) =
        descPochhammer R (k + 1) + ((n + k : ℕ) : R[X]) * descPochhammer R k := by
      rw [descPochhammer_succ_right, Nat.cast_comm, ← mul_add]
      congr 1
      push_cast
      abel
    -- The boundary terms: `L(n, 0) n = 0` and `L(n, n + 1) = 0`.
    have h0 : n.lah 0 * n = 0 := by cases n <;> simp
    have hshift : ∑ k ∈ range (n + 1), ((n.lah k * (n + k) : ℕ) : R[X]) * descPochhammer R k =
        ∑ k ∈ range (n + 1), (((n + k + 1) * n.lah (k + 1) : ℕ) : R[X]) *
          descPochhammer R (k + 1) := by
      rw [sum_range_succ', sum_range_succ]
      simp only [add_zero, h0, Nat.lah_eq_zero_of_lt n.lt_succ_self, mul_zero, Nat.cast_zero,
        zero_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm (n.lah (k + 1)), add_assoc]
    calc ascPochhammer R (n + 1)
        = ∑ k ∈ range (n + 1), (n.lah k : R[X]) * (descPochhammer R k * (X + (n : R[X]))) := by
          rw [ascPochhammer_succ_right, ih, sum_mul]
          simp_rw [mul_assoc]
      _ = ∑ k ∈ range (n + 1), (n.lah k : R[X]) * descPochhammer R (k + 1) +
          ∑ k ∈ range (n + 1), ((n.lah k * (n + k) : ℕ) : R[X]) * descPochhammer R k := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_
          rw [hstep, mul_add, Nat.cast_mul, mul_assoc]
      _ = ∑ k ∈ range (n + 1 + 1), ((n + 1).lah k : R[X]) * descPochhammer R k := by
          rw [hshift, ← sum_add_distrib, sum_range_succ' _ (n + 1)]
          simp only [Nat.lah_succ_zero, Nat.cast_zero, zero_mul, add_zero]
          refine sum_congr rfl fun k _ => ?_
          rw [Nat.lah_succ_succ, Nat.cast_add, add_mul (R := R[X])]
          exact add_comm _ _

/-- *The Lah expansion* of the rising factorial in the falling factorials:
$`(x)_n = \sum_{k \le n} L(n, k) [x]_k`, where $`(x)_n = x (x + 1) \cdots (x + n - 1)` and
$`[x]_k = x (x - 1) \cdots (x - k + 1)` (DLMF 5.2.9). It is {name}`TauCeti.ascPochhammer_eq_sum_lah`
evaluated at {lean}`x`. -/
theorem ascPochhammer_eval_eq_sum_lah (x : R) (n : ℕ) :
    (ascPochhammer R n).eval x =
      ∑ k ∈ range (n + 1), (n.lah k : R) * (descPochhammer R k).eval x := by
  simp only [ascPochhammer_eq_sum_lah, eval_finsetSum, eval_natCast_mul]

/-- *The Lah expansion* of the falling factorial in the rising factorials:
$`[x]_n = \sum_{k \le n} (-1)^{n - k} L(n, k) (x)_k`, where $`[x]_n = x (x - 1) \cdots (x - n + 1)`
and $`(x)_k = x (x + 1) \cdots (x + k - 1)` (DLMF 5.2.9). -/
theorem descPochhammer_eval_eq_sum_lah (x : R) (n : ℕ) :
    (descPochhammer R n).eval x =
      ∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.lah k : R) * (ascPochhammer R k).eval x := by
  -- Two signs `(-1)ᵏ` cancel, since `(-1)ᵏ (-1)ᵏ = (-1)²ᵏ = 1`.
  have hsign (k : ℕ) (z : R) : (-1) ^ k * ((-1) ^ k * z) = z := by
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
  -- `[y]ₖ = (-1)ᵏ (-y)ₖ`, from `(-y)ₖ = (-1)ᵏ [y]ₖ`.
  have hdesc (k : ℕ) (y : R) :
      (descPochhammer R k).eval y = (-1) ^ k * (ascPochhammer R k).eval (-y) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, hsign]
  rw [hdesc, ascPochhammer_eval_eq_sum_lah, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkn
  rw [hdesc, neg_neg, Nat.add_sub_cancel, pow_add]
  simp only [mul_assoc, (Nat.cast_commute ((m + k).lah k) ((-1 : R) ^ k)).left_comm, hsign]

/-- *The Lah expansion* of the falling factorial in the rising factorials, as polynomials:
$`[X]_n = \sum_{k \le n} (-1)^{n - k} L(n, k) (X)_k` (DLMF 5.2.9). It is
{name}`TauCeti.descPochhammer_eval_eq_sum_lah` over the ring $`R[X]`, evaluated at {name}`X`. -/
theorem descPochhammer_eq_sum_lah (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.lah k : R[X]) * ascPochhammer R k := by
  have h := descPochhammer_eval_eq_sum_lah (R := R[X]) X n
  simp_rw [← descPochhammer_map C, ← ascPochhammer_map C, eval_map, eval₂_C_X] at h
  exact h

end Lah

end TauCeti

namespace List

open Polynomial

/-- The reflection $`(x)_j (1 - m - x)_{m-j} = (-1)^{m-j} (x)_m` for $`j \le m`, multiplied over a
list {lean}`l` of parameters in a commutative ring. Adapted from the source's reflection lemma for
Pochhammer products in the file DLMF/GeneralizedHypergeometric/Basic/SeriesProperties.lean of B.
Braams' lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`, Apache-2.0). -/
theorem prod_map_ascPochhammer_eval_mul_prod_map_ascPochhammer_eval_one_sub_sub {R : Type*}
    [CommRing R] (l : List R) {m j : ℕ} (hj : j ≤ m) :
    (l.map fun x => (ascPochhammer R j).eval x).prod *
        (l.map fun x => (ascPochhammer R (m - j)).eval (1 - (m : R) - x)).prod =
      (-1) ^ ((m - j) * l.length) * (l.map fun x => (ascPochhammer R m).eval x).prod := by
  -- Apply the scalar reflection to each factor, then split off the constant sign.
  rw [← List.prod_map_mul]
  simp only [TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub _ hj]
  rw [List.prod_map_mul, List.map_const', List.prod_replicate, ← pow_mul]

end List
