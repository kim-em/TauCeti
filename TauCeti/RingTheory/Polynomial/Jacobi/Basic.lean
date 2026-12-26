/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Data.Nat.Factorial.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobi polynomials

This file defines the Jacobi polynomials $`P_n^{(\alpha,\beta)}` over a commutative
$`\mathbb{Q}`-algebra $`R`, with the parameters $`\alpha \beta : R`, by the explicit sum (DLMF
18.5.8)

  $`P_n^{(\alpha,\beta)} = 2^{-n} \sum_{k \le n} \binom{n+\beta}{n-k} \binom{n+\alpha}{k} (X - 1)^{n-k} (X + 1)^k`,

where the generalized binomial coefficients are written with rising factorials,
$`\binom{n+\beta}{n-k} = (\beta + k + 1)_{n-k} / (n-k)!` and
$`\binom{n+\alpha}{k} = (\alpha + n - k + 1)_k / k!`. The rational factors act through a
$`\mathbb{Q}`-algebra structure on $`R` ({name}`Algebra`), so no division in $`R` is needed, and
$`\mathbb{R}` and $`\mathbb{C}` are instances rather than special cases. The parameter $`\beta`
travels with $`X - 1` and $`\alpha` with $`X + 1`; this pairing is the classical one, under which
$`P_n^{(\alpha,\beta)}(1) = (\alpha + 1)_n / n!`.

The Jacobi polynomials are the orthogonal polynomials for the weight
$`(1 - x)^{\alpha} (1 + x)^{\beta}` on $`(-1, 1)`; up to normalization, Legendre
($`\alpha = \beta = 0`), Chebyshev ($`\alpha = \beta = -1/2`) and Gegenbauer polynomials are
specializations. This file develops the algebraic facts that the orthogonality theory consumes.

## Main definitions and results

* {forward}`Polynomial.jacobiCoeff` α β i k: the coefficient of $`(X - 1)^i (X + 1)^k` in
  $`2^n P_n^{(\alpha,\beta)}`, $`i + k = n`, with the formula {forward}`Polynomial.jacobiCoeff_def`,
  the symmetry {forward}`Polynomial.jacobiCoeff_swap` and the values
  {forward}`Polynomial.jacobiCoeff_zero_fst`, {forward}`Polynomial.jacobiCoeff_zero_snd` when one
  index is $`0`. {forward}`Polynomial.jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_snd` and
  {forward}`Polynomial.jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_fst` relate the coefficients at the
  parameters $`(\alpha + 1, \beta + 1)` to those at $`(\alpha, \beta)` with $`k`, respectively $`i`,
  raised by one; identities between Jacobi polynomials of neighbouring indices and parameters reduce
  to them.
* {forward}`Polynomial.jacobi` α β n: the Jacobi polynomial $`P_n^{(\alpha,\beta)}`, with the
  defining sum {forward}`Polynomial.jacobi_def`.
* {forward}`Polynomial.coeff_jacobi_self`: the coefficient of $`X^n` is
  $`(n + \alpha + \beta + 1)_n / (2^n n!)`, by the Chu–Vandermonde identity
  {name}`Ring.descPochhammer_smeval_add`.
* {forward}`Polynomial.degree_jacobi`: $`P_n^{(\alpha,\beta)}` has degree $`n` as soon as
  $`(n + \alpha + \beta + 1)_n \ne 0`, and {forward}`Polynomial.degree_jacobi_real`: over
  $`\mathbb{R}` this holds for all $`n` when $`-2 < \alpha + \beta`, which covers the orthogonality
  range $`-1 < \alpha`, $`-1 < \beta`, because then $`(n + \alpha + \beta + 1)_n \ne 0`
  ({forward}`Polynomial.ascPochhammer_smeval_ne_zero_of_neg_two_lt_add`); then also the leading
  coefficient is nonzero, {forward}`Polynomial.leadingCoeff_jacobi_ne_zero_real`.
* {forward}`Polynomial.jacobi_comp_neg_X`: the reflection symmetry
  $`P_n^{(\alpha,\beta)}(-X) = (-1)^n P_n^{(\beta,\alpha)}(X)`.
* {forward}`Polynomial.eval_one_jacobi`, {forward}`Polynomial.eval_neg_one_jacobi`: the values at
  $`\pm1`.
* {forward}`Polynomial.eval_one_add_two_mul_jacobi`: the expansion about $`1`,
  $`P_n^{(\alpha,\beta)}(1 + 2u) = \sum_{i \le n} \operatorname{jacobiCoeff}(\alpha, \beta, i, n - i)\, u^i (1 + u)^{n-i}`.

## References

* DLMF, _NIST Digital Library of Mathematical Functions_, {url}`https://dlmf.nist.gov/18`: 18.5.8,
  Tables 18.3.1 and 18.6.1.
* G. Szegő, _Orthogonal Polynomials_, AMS Colloquium Publications 23, Chapter IV.
-/

public section

open Finset
open scoped Nat

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The coefficients of the defining sum -/

/-- The coefficient of $`(X - 1)^i (X + 1)^k` in $`2^n P_n^{(\alpha,\beta)}`, for $`i + k = n`:
$`(\beta + k + 1)_i (\alpha + i + 1)_k / (i! k!)`. The factor $`(\beta + k + 1)_i / i!` is
$`\binom{n+\beta}{i}` and $`(\alpha + i + 1)_k / k!` is $`\binom{n+\alpha}{k}`. -/
noncomputable def jacobiCoeff (α β : R) (i k : ℕ) : R :=
  ((1 : ℚ) / (i.factorial * k.factorial)) •
    ((ascPochhammer R i).smeval (β + k + 1) * (ascPochhammer R k).smeval (α + i + 1))

/-- The defining formula of {name}`Polynomial.jacobiCoeff`: a product of two rising factorials
divided by two factorials. -/
theorem jacobiCoeff_def (α β : R) (i k : ℕ) :
    jacobiCoeff α β i k = ((1 : ℚ) / (i.factorial * k.factorial)) •
      ((ascPochhammer R i).smeval (β + k + 1) * (ascPochhammer R k).smeval (α + i + 1)) := by
  rw [jacobiCoeff]

/-- At natural parameters the coefficients of the Jacobi polynomial are products of binomial
coefficients: $`(b + k + 1)_i (a + i + 1)_k / (i! k!) = C(b + k + i, i) C(a + i + k, k)`. -/
theorem jacobiCoeff_natCast (a b i k : ℕ) :
    jacobiCoeff (a : R) (b : R) i k = ((b + k + i).choose i * (a + i + k).choose k : ℕ) := by
  -- Identify the arguments as natural casts before evaluating the rising factorials.
  have hb : (b : R) + k + 1 = ((b + k + 1 : ℕ) : R) := by push_cast; ring
  have ha : (a : R) + i + 1 = ((a + i + 1 : ℕ) : R) := by push_cast; ring
  rw [jacobiCoeff_def, ← eval_eq_smeval, ← eval_eq_smeval, hb, ha,
    ascPochhammer_nat_eq_natCast_ascFactorial, ascPochhammer_nat_eq_natCast_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose]
  -- The factorials cancel in `ℚ`, which acts on `R` through `algebraMap`.
  have hq : (1 : ℚ) / (i ! * k !) * ((i ! * (b + k + i).choose i : ℕ) *
      (k ! * (a + i + k).choose k : ℕ)) = ((b + k + i).choose i * (a + i + k).choose k : ℕ) := by
    have hi : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    have hk : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    push_cast
    field_simp
  rw [Algebra.smul_def]
  simpa only [map_mul, map_natCast] using congrArg (algebraMap ℚ R) hq

/-- Exchanging the two parameters of {name}`Polynomial.jacobiCoeff` exchanges its two indices. This
is the coefficient form of the reflection {forward}`Polynomial.jacobi_comp_neg_X`, which exchanges
$`X - 1` and $`X + 1` up to sign. -/
theorem jacobiCoeff_swap (α β : R) (i k : ℕ) : jacobiCoeff α β i k = jacobiCoeff β α k i := by
  rw [jacobiCoeff_def, jacobiCoeff_def, mul_comm (i.factorial : ℚ),
    mul_comm ((ascPochhammer R i).smeval _)]

/-- The coefficient of $`(X + 1)^k` alone, the only term of the defining sum of
$`P_k^{(\alpha,\beta)}` that does not vanish at $`1`: $`(\alpha + 1)_k / k!`. -/
@[simp]
theorem jacobiCoeff_zero_fst (α β : R) (k : ℕ) :
    jacobiCoeff α β 0 k = ((1 : ℚ) / k.factorial) • (ascPochhammer R k).smeval (α + 1) := by
  simp [jacobiCoeff_def]

/-- The coefficient of $`(X - 1)^i` alone, the only term of the defining sum of
$`P_i^{(\alpha,\beta)}` that does not vanish at $`-1`: $`(\beta + 1)_i / i!`. -/
@[simp]
theorem jacobiCoeff_zero_snd (α β : R) (i : ℕ) :
    jacobiCoeff α β i 0 = ((1 : ℚ) / i.factorial) • (ascPochhammer R i).smeval (β + 1) := by
  rw [jacobiCoeff_swap, jacobiCoeff_zero_fst]

/-- Raising the second index of {name}`Polynomial.jacobiCoeff` by one: the coefficient at the
parameters $`(\alpha + 1, \beta + 1)` and the indices $`(i, k)`, times $`\alpha + 1 + i`, is
$`k + 1` times the coefficient at the parameters $`(\alpha, \beta)` and the indices $`(i, k + 1)`.
This is the rising factorial identity $`(x)_{k+1} = x (x + 1)_k` at $`x = \alpha + i + 1`. -/
theorem jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_snd (α β : R) (i k : ℕ) :
    jacobiCoeff (α + 1) (β + 1) i k * (α + 1 + i) = (k + 1) * jacobiCoeff α β i (k + 1) := by
  have hq : algebraMap ℚ R (1 / (i.factorial * k.factorial)) =
      algebraMap ℚ R (1 / (i.factorial * (k + 1).factorial)) * (k + 1) := by
    rw [Nat.one_div_factorial_mul_factorial_succ_right, map_mul, map_add, map_natCast, map_one]
  have hp : (ascPochhammer R (k + 1)).eval (α + i + 1) =
      (α + i + 1) * (ascPochhammer R k).eval (α + 1 + i + 1) := by
    rw [ascPochhammer_succ_eval, ← ascPochhammer_eval_succ]
    ring_nf
  simp only [jacobiCoeff_def, ← eval_eq_smeval, Algebra.smul_def, hq, hp, Nat.cast_add,
    Nat.cast_one]
  ring_nf

/-- Raising the first index of {name}`Polynomial.jacobiCoeff` by one: the coefficient at the
parameters $`(\alpha + 1, \beta + 1)` and the indices $`(i, k)`, times $`\beta + 1 + k`, is $`i + 1`
times the coefficient at the parameters $`(\alpha, \beta)` and the indices $`(i + 1, k)`. It is
{name}`Polynomial.jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_snd` with the parameters and the indices
exchanged by {name}`Polynomial.jacobiCoeff_swap`. -/
theorem jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_fst (α β : R) (i k : ℕ) :
    jacobiCoeff (α + 1) (β + 1) i k * (β + 1 + k) = (i + 1) * jacobiCoeff α β (i + 1) k := by
  rw [jacobiCoeff_swap (α + 1), jacobiCoeff_swap α]
  exact jacobiCoeff_mul_eq_mul_jacobiCoeff_succ_snd β α k i

/-! ### The polynomials -/

/-- The Jacobi polynomial $`P_n^{(\alpha,\beta)}` over a commutative $`\mathbb{Q}`-algebra (DLMF
18.5.8):
$`2^{-n} \sum_{k \le n} \frac{(\beta + k + 1)_{n-k} (\alpha + n - k + 1)_k}{(n-k)!\, k!} (X - 1)^{n-k} (X + 1)^k`,
with the coefficients {lean}`fun k : ℕ => Polynomial.jacobiCoeff α β (n - k) k`. The factor
$`(\beta + k + 1)_{n-k} / (n-k)!` is $`\binom{n+\beta}{n-k}` and $`(\alpha + n - k + 1)_k / k!` is
$`\binom{n+\alpha}{k}`, so {lean}`β` travels with $`X - 1` and {lean}`α` with $`X + 1`. -/
noncomputable def jacobi (α β : R) (n : ℕ) : R[X] :=
  ((1 : ℚ) / 2 ^ n) • ∑ k ∈ Finset.range (n + 1),
    jacobiCoeff α β (n - k) k • ((X - 1) ^ (n - k) * (X + 1) ^ k)

/-- The defining explicit sum of the Jacobi polynomial $`P_n^{(\alpha,\beta)}`, with the
coefficients {name}`Polynomial.jacobiCoeff`; their formula is {name}`Polynomial.jacobiCoeff_def`. -/
theorem jacobi_def (α β : R) (n : ℕ) :
    jacobi α β n = ((1 : ℚ) / 2 ^ n) • ∑ k ∈ Finset.range (n + 1),
      jacobiCoeff α β (n - k) k • ((X - 1) ^ (n - k) * (X + 1) ^ k) := by
  rw [jacobi]

omit [Algebra ℚ R] in
private lemma coeff_X_sub_one_pow_mul_X_add_one_pow (m k : ℕ) :
    ((X - 1 : R[X]) ^ m * (X + 1) ^ k).coeff (m + k) = 1 := by
  have hd₁ : ((X - 1 : R[X]) ^ m).natDegree ≤ m := by compute_degree
  have hd₂ : ((X + 1 : R[X]) ^ k).natDegree ≤ k := by compute_degree
  have h₁ := coeff_pow_of_natDegree_le (p := (X - 1 : R[X])) (m := m) (n := 1) (by compute_degree)
  have h₂ := coeff_pow_of_natDegree_le (p := (X + 1 : R[X])) (m := k) (n := 1) (by compute_degree)
  rw [mul_one] at h₁ h₂
  rw [coeff_mul_add_eq_of_natDegree_le hd₁ hd₂, h₁, h₂]
  simp [coeff_one]

omit [Algebra ℚ R] in
private lemma ascPochhammer_smeval_eq_descPochhammer (r s : R) (m : ℕ) (h : s = r - m + 1) :
    (ascPochhammer R m).smeval s = (descPochhammer ℤ m).smeval r := by
  rw [descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_cast, h]

/-- The Jacobi polynomial $`P_n^{(\alpha,\beta)}` has natural degree at most {lean}`n`. -/
theorem natDegree_jacobi_le (α β : R) (n : ℕ) : (jacobi α β n).natDegree ≤ n := by
  rw [jacobi_def]
  refine (natDegree_smul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
  refine (natDegree_smul_le _ _).trans ?_
  have : ((X - 1 : R[X]) ^ (n - k) * (X + 1) ^ k).natDegree ≤ n - k + k := by compute_degree
  rwa [Nat.sub_add_cancel (by simpa [Nat.lt_succ_iff] using hk)] at this

/-- The coefficient of $`X^n` in $`P_n^{(\alpha,\beta)}` is
$`(n + \alpha + \beta + 1)_n / (2^n n!)`, that is $`\binom{2n+\alpha+\beta}{n} / 2^n`. -/
theorem coeff_jacobi_self (α β : R) (n : ℕ) :
    (jacobi α β n).coeff n =
      ((1 : ℚ) / (2 ^ n * n.factorial)) • (ascPochhammer R n).smeval (n + α + β + 1) := by
  rw [ascPochhammer_smeval_eq_descPochhammer ((α + n) + (β + n)) _ _ (by ring),
    Ring.descPochhammer_smeval_add _ (Commute.all _ _), Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    smul_sum, jacobi_def, AddMonoidAlgebra.coeff_smul_apply, finsetSum_coeff, smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  have hc := coeff_X_sub_one_pow_mul_X_add_one_pow (R := R) (n - k) k
  rw [Nat.sub_add_cancel hkn] at hc
  rw [AddMonoidAlgebra.coeff_smul_apply, hc, smul_eq_mul, mul_one, jacobiCoeff_def,
    ascPochhammer_smeval_eq_descPochhammer (β + n) _ _ (by push_cast [Nat.cast_sub hkn]; ring),
    ascPochhammer_smeval_eq_descPochhammer (α + n) _ _ (by push_cast [Nat.cast_sub hkn]; ring),
    mul_comm (descPochhammer ℤ (n - k) |>.smeval _), smul_smul]
  dsimp only
  rw [← map_natCast (algebraMap ℚ R) (n.choose k), ← Algebra.smul_def, smul_smul]
  congr 1
  have hc0 : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  rw [← Nat.choose_mul_factorial_mul_factorial hkn]
  push_cast
  field_simp

/-- The Jacobi polynomial $`P_n^{(\alpha,\beta)}` has degree at most {lean}`n`. -/
theorem degree_jacobi_le (α β : R) (n : ℕ) : (jacobi α β n).degree ≤ n :=
  degree_le_of_natDegree_le (natDegree_jacobi_le α β n)

/-- The coefficient of $`X^n` in $`P_n^{(\alpha,\beta)}` is nonzero as soon as
$`(n + \alpha + \beta + 1)_n \ne 0`. -/
theorem coeff_jacobi_self_ne_zero {α β : R} {n : ℕ}
    (h : (ascPochhammer R n).smeval (n + α + β + 1) ≠ 0) : (jacobi α β n).coeff n ≠ 0 := by
  rw [coeff_jacobi_self]
  exact smul_ne_zero (by positivity) h

/-- The Jacobi polynomial $`P_n^{(\alpha,\beta)}` has degree {lean}`n` as soon as its candidate
leading coefficient $`(n + \alpha + \beta + 1)_n / (2^n n!)` is nonzero. Over a domain, with
$`z = n + \alpha + \beta + 1`, the rising factorial $`(z)_n` vanishes exactly when $`n \ge 1` and
$`z \in \{0, -1, \ldots, -(n-1)\}`; for instance {lean}`jacobi (-1 : R) (-1) 1 = 0`. -/
theorem degree_jacobi (α β : R) (n : ℕ)
    (h : (ascPochhammer R n).smeval (n + α + β + 1) ≠ 0) : (jacobi α β n).degree = n :=
  degree_eq_of_le_of_coeff_ne_zero (degree_jacobi_le α β n) (coeff_jacobi_self_ne_zero h)

/-- The Jacobi polynomial $`P_n^{(\alpha,\beta)}` has natural degree {lean}`n` as soon as
$`(n + \alpha + \beta + 1)_n \ne 0`. -/
theorem natDegree_jacobi (α β : R) (n : ℕ)
    (h : (ascPochhammer R n).smeval (n + α + β + 1) ≠ 0) : (jacobi α β n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_jacobi_le α β n) (coeff_jacobi_self_ne_zero h)

/-- The leading coefficient of $`P_n^{(\alpha,\beta)}` is $`(n + \alpha + \beta + 1)_n / (2^n n!)`
whenever this value is nonzero (DLMF Table 18.3.1). -/
theorem leadingCoeff_jacobi (α β : R) (n : ℕ)
    (h : (ascPochhammer R n).smeval (n + α + β + 1) ≠ 0) :
    (jacobi α β n).leadingCoeff =
      ((1 : ℚ) / (2 ^ n * n.factorial)) • (ascPochhammer R n).smeval (n + α + β + 1) := by
  rw [leadingCoeff, natDegree_jacobi α β n h, coeff_jacobi_self]

/-- Over $`\mathbb{R}`, the rising factorial $`(n + \alpha + \beta + 1)_n`, the nondegeneracy
hypothesis of {name}`degree_jacobi`, is nonzero for every {lean}`n` as soon as
$`-2 < \alpha + \beta`. -/
theorem ascPochhammer_smeval_ne_zero_of_neg_two_lt_add {α β : ℝ} (h : -2 < α + β) (n : ℕ) :
    (ascPochhammer ℝ n).smeval (n + α + β + 1 : ℝ) ≠ 0 := by
  rw [← eval_eq_smeval]
  rcases n with _ | n
  · simp
  · exact (ascPochhammer_pos _ _ (by push_cast; linarith)).ne'

/-- Over $`\mathbb{R}`, the Jacobi polynomial $`P_n^{(\alpha,\beta)}` has degree {lean}`n` for every
{lean}`n` as soon as $`-2 < \alpha + \beta`, in particular on the orthogonality range
$`-1 < \alpha`, $`-1 < \beta`. -/
theorem degree_jacobi_real {α β : ℝ} (h : -2 < α + β) (n : ℕ) :
    (jacobi α β n).degree = n :=
  degree_jacobi α β n (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add h n)

/-- Over $`\mathbb{R}`, the leading coefficient of $`P_n^{(\alpha,\beta)}` is nonzero for every
{lean}`n` as soon as $`-2 < \alpha + \beta`. -/
theorem leadingCoeff_jacobi_ne_zero_real {α β : ℝ} (h : -2 < α + β) (n : ℕ) :
    (jacobi α β n).leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.2 (ne_zero_of_coe_le_degree (degree_jacobi_real h n).ge)

/-- The Jacobi polynomial of degree $`0` is $`1`. -/
@[simp]
theorem jacobi_zero (α β : R) : jacobi α β 0 = 1 := by
  simp [jacobi_def]

/-- The Jacobi polynomial of degree $`1`:
$`P_1^{(\alpha,\beta)} = (\alpha + 1) + (\alpha + \beta + 2) (X - 1) / 2`. -/
theorem jacobi_one (α β : R) :
    jacobi α β 1 = C (α + 1) + ((1 : ℚ) / 2) • (C (α + β + 2) * (X - 1)) := by
  have h : C (algebraMap ℚ R 2⁻¹) * 2 = (1 : R[X]) := by
    rw [← C_ofNat, ← C_mul, TauCeti.algebraMap_inv_mul_ofNat two_ne_zero, C_1]
  simp only [jacobi_def, jacobiCoeff_def, pow_one, one_div, Nat.reduceAdd, mul_inv_rev,
    ascPochhammer_smeval_cast, smul_assoc, sum_range_succ, range_one, sum_singleton,
    Nat.factorial_zero, Nat.cast_one, inv_one, tsub_zero, Nat.factorial_one, mul_one,
    ascPochhammer_one, Nat.cast_zero, add_zero, smeval_X, ascPochhammer_zero, smeval_one, pow_zero,
    one_smul, tsub_self, one_mul, smul_add, map_add, map_one]
  simp only [Algebra.smul_def, algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, C_add,
    C_1, C_ofNat]
  linear_combination (C α + 1) * h

/-- The value of $`P_n^{(\alpha,\beta)}` at $`1` is $`(\alpha + 1)_n / n!`, that is
$`\binom{n+\alpha}{n}` (DLMF Table 18.6.1). -/
@[simp]
theorem eval_one_jacobi (α β : R) (n : ℕ) :
    (jacobi α β n).eval 1 = ((1 : ℚ) / n.factorial) • (ascPochhammer R n).smeval (α + 1) := by
  rw [jacobi_def, eval_smul, eval_finsetSum, sum_range_succ, sum_eq_zero fun k hk => ?_]
  · have h2 : ((1 : R) + 1) ^ n = algebraMap ℚ R (2 ^ n) := by
      rw [one_add_one_eq_two, map_pow, map_ofNat]
    simp only [eval_smul, eval_pow, eval_add, eval_X, eval_one, Nat.sub_self, pow_zero, one_mul,
      jacobiCoeff_zero_fst, zero_add, smul_eq_mul, h2]
    rw [mul_comm _ (algebraMap ℚ R _), ← Algebra.smul_def, smul_smul]
    simp
  · have hk : n - k ≠ 0 := Nat.sub_ne_zero_of_lt (mem_range.1 hk)
    simp [eval_smul, zero_pow hk]

/-- The reflection symmetry of the Jacobi polynomials:
$`P_n^{(\alpha,\beta)}(-X) = (-1)^n P_n^{(\beta,\alpha)}(X)` (DLMF Table 18.6.1). It is the analogue
of
{name (scope := "Mathlib.RingTheory.Polynomial.ShiftedLegendre")}`Polynomial.neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq`.
-/
theorem jacobi_comp_neg_X (α β : R) (n : ℕ) :
    (jacobi α β n).comp (-X) = (-1 : R) ^ n • jacobi β α n := by
  rw [jacobi_def, jacobi_def, smul_comp, sum_comp]
  conv_rhs => rw [smul_comm ((-1 : R) ^ n) ((1 : ℚ) / 2 ^ n), smul_sum, ← sum_range_reflect]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, smul_comp, smul_comm ((-1 : R) ^ n),
    jacobiCoeff_swap β α]
  congr 1
  have h3 : (-1 : R[X]) ^ n = (-1) ^ (n - k) * (-1) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [smul_eq_C_mul, C_pow, C_neg, C_1, h3, mul_comp, pow_comp, pow_comp, sub_comp, add_comp,
    X_comp, one_comp]
  have h1 : (-X - 1 : R[X]) ^ (n - k) = (-1) ^ (n - k) * (X + 1) ^ (n - k) := by
    rw [← mul_pow]; ring
  have h2 : (-X + 1 : R[X]) ^ k = (-1) ^ k * (X - 1) ^ k := by
    rw [← mul_pow]; ring
  rw [h1, h2]
  ring

/-- The value of $`P_n^{(\alpha,\beta)}` at $`-1` is $`(-1)^n (\beta + 1)_n / n!` (DLMF Table
18.6.1). -/
@[simp]
theorem eval_neg_one_jacobi (α β : R) (n : ℕ) :
    (jacobi α β n).eval (-1) =
      (-1) ^ n * ((1 : ℚ) / n.factorial) • (ascPochhammer R n).smeval (β + 1) := by
  simpa [eval_comp, eval_smul] using congrArg (eval 1) (jacobi_comp_neg_X α β n)

/-- The expansion of $`P_n^{(\alpha,\beta)}` about $`1`: with $`u = (x - 1) / 2`, so that
$`(x + 1) / 2 = 1 + u`,
$`P_n^{(\alpha,\beta)}(1 + 2u) = \sum_{i \le n} \frac{(\beta + n - i + 1)_i (\alpha + i + 1)_{n-i}}{i!\, (n-i)!} u^i (1 + u)^{n-i}`,
with the coefficients {lean}`fun i : ℕ => Polynomial.jacobiCoeff α β i (n - i)`. -/
theorem eval_one_add_two_mul_jacobi (α β u : R) (n : ℕ) :
    (jacobi α β n).eval (1 + 2 * u) =
      ∑ i ∈ Finset.range (n + 1), jacobiCoeff α β i (n - i) * (u ^ i * (1 + u) ^ (n - i)) := by
  have h2 : algebraMap ℚ R (1 / 2 ^ n) * 2 ^ n = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_pow, ← map_mul, one_div,
      inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), map_one]
  rw [jacobi_def, eval_smul, eval_finsetSum, Algebra.smul_def, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have e1 : 1 + 2 * u - 1 = 2 * u := by ring
  have e2 : 1 + 2 * u + 1 = 2 * (1 + u) := by ring
  have hpow : (2 : R) ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hi', eval_smul, eval_mul, eval_pow, eval_sub,
    eval_add, eval_X, eval_one, smul_eq_mul, e1, e2, mul_pow]
  rw [hpow] at h2
  linear_combination (jacobiCoeff α β i (n - i) * (u ^ i * (1 + u) ^ (n - i))) * h2

end Polynomial
