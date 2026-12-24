/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.NonnegCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Fejér sums on the closed unit disc

For $`\|u\| = 1`, *Fejér's identity*
$`\|\sum_{k=0}^J u^k\|^2 = J + 1 + 2 \sum_{j=1}^J (J + 1 - j) \operatorname{re}(u^j)` shows that the
trigonometric combination $`1 + 2 \sum_{j=1}^J (1 - j/(J+1)) re (w^j)` is nonnegative on the unit
circle, and {name}`TauCeti.trigonometricCombination_nonneg_of_boundary` extends this to the closed
unit disc: $`\sum_{j=1}^J (1 - j/(J+1)) re (w^j) \ge -1/2` there (*Fejér positivity*).

Writing $`\cos(j\theta) \operatorname{re}(w^j)` as the mean of
$`\operatorname{re}((w e^{\pm i\theta})^j)`, the sums with the weights
$`c_j = (1 - j/(J+1)) (1 + \cos j\theta)`, $`1 \le j \le J`, satisfy $`\sum_j c_j re (w^j) \ge -1`
on the closed disc and $`\sum_j c_j \cos j\theta \ge J/4 - 3/4`, the value at $`w = e^{i\theta}`.
These two bounds, with $`0 \le c_j \le 2`, are what the power-sum inequality with a dominant term in
{module -checked}`TauCeti.Analysis.Complex.DominantPowerSum` takes from Fejér's kernel.

## Main results

* {forward}`Complex.sq_norm_sum_range_pow_of_norm_eq_one`: Fejér's identity on the unit circle.
* {forward}`Real.fejer_cos_sum_nonneg`: positivity of the unnormalized Fejér kernel in cosine form.
* {forward}`Complex.neg_one_div_two_le_sum_one_sub_div_mul_re_pow`: Fejér positivity on the closed
  disc.
* {forward}`Complex.re_mul_exp_pow_add_re_mul_exp_neg_pow`:
  $`\operatorname{re}((w e^{i\theta})^j) + \operatorname{re}((w e^{-i\theta})^j)` is
  $`2 \cos(j \theta) \operatorname{re}(w^j)`.
* {forward}`Real.one_sub_div_mul_one_add_cos_nonneg`,
  {forward}`Real.one_sub_div_mul_one_add_cos_le_two`: the weights $`c_j` lie in $`[0, 2]`.
* {forward}`Complex.neg_one_le_sum_one_sub_div_mul_one_add_cos_mul_re_pow`,
  {forward}`Real.div_four_sub_le_sum_one_sub_div_mul_one_add_cos_mul_cos`: the two bounds for the
  weighted sums.

The Fejér kernel on the circle,
{name (scope := "TauCeti.Analysis.Fourier.Fejer")}`TauCeti.fejerKernel` in
{module -checked}`TauCeti.Analysis.Fourier.Fejer`, is the normalized squared norm of a sum of
Fourier monomials on {name}`AddCircle` $`T`, expanded there as a double sum. Fejér's identity is
stated here for a complex number of modulus one, with the triangular weights and real parts that the
nonnegativity criterion {name}`TauCeti.IsNonnegativeTrigonometricCombination` takes.

## References

* L. Alpöge's Lean formalization of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/leanprover-community/riemann-hypothesis`, is the source of the two bounds
  for the weights $`c_j`.
* L. Fejér, _Untersuchungen über Fouriersche Reihen_, Math. Ann. 58 (1904), 51–69.
-/

public section

open Finset Complex

/-- The Fejér weight $`(1 - j/(J+1)) (1 + \cos j\theta)` is nonnegative for $`j \le J + 1`. -/
theorem Real.one_sub_div_mul_one_add_cos_nonneg {j J : ℕ} (hj : j ≤ J + 1) (θ : ℝ) :
    0 ≤ (1 - j / (J + 1 : ℝ)) * (1 + Real.cos (j * θ)) := by
  have : (j : ℝ) / (J + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hj
  exact mul_nonneg (by linarith) (by linarith [Real.neg_one_le_cos (j * θ)])

/-- The Fejér weight $`(1 - j/(J+1)) (1 + \cos j\theta)` is at most $`2`. -/
theorem Real.one_sub_div_mul_one_add_cos_le_two (j J : ℕ) (θ : ℝ) :
    (1 - j / (J + 1 : ℝ)) * (1 + Real.cos (j * θ)) ≤ 2 := by
  have h₀ : 0 ≤ 1 + Real.cos (j * θ) := by linarith [Real.neg_one_le_cos (j * θ)]
  have h₂ : 1 + Real.cos (j * θ) ≤ 2 := by linarith [Real.cos_le_one (j * θ)]
  have h₁ : 1 - j / (J + 1 : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ j / (J + 1) := by positivity
    linarith
  simpa using mul_le_mul h₁ h₂ h₀ zero_le_one

namespace Complex

/-- The real part of $`\sum_{k<n} u^{k + 1}` is $`\sum_{j=1}^n re (u^j)`. -/
private theorem re_sum_range_pow_succ (u : ℂ) (n : ℕ) :
    (∑ k ∈ range n, u ^ (k + 1)).re = ∑ j ∈ Icc 1 n, (u ^ j).re := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, add_re, ih, sum_Icc_succ_top (by omega)]

/-- *Fejér's identity.* For $`\|u\| = 1`, the squared norm of $`1 + u + \cdots + u^J` is
$`J + 1 + 2 \sum_{j=1}^J (J + 1 - j) re (u^j)`. -/
theorem sq_norm_sum_range_pow_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (J : ℕ) :
    ‖∑ k ∈ range (J + 1), u ^ k‖ ^ 2 =
      J + 1 + 2 * ∑ j ∈ Icc 1 J, ((J : ℝ) + 1 - j) * (u ^ j).re := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hS : ∑ k ∈ range (J + 1 + 1), u ^ k = u * ∑ k ∈ range (J + 1), u ^ k + 1 := by
      simp [sum_range_succ' _ (J + 1), mul_sum, pow_succ']
    have hT : ∑ j ∈ Icc 1 (J + 1), (((J + 1 : ℕ) : ℝ) + 1 - j) * (u ^ j).re =
        ∑ j ∈ Icc 1 J, ((J : ℝ) + 1 - j) * (u ^ j).re + ∑ j ∈ Icc 1 (J + 1), (u ^ j).re := by
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega) (fun j ↦ (u ^ j).re),
        ← add_assoc, ← sum_add_distrib]
      push_cast
      congr 1
      · exact sum_congr rfl fun j _ ↦ by ring
      · ring
    have hu' : u * ∑ k ∈ range (J + 1), u ^ k = ∑ k ∈ range (J + 1), u ^ (k + 1) := by
      simp [mul_sum, pow_succ']
    -- Expand `‖v + 1‖² = ‖v‖² + 2 re v + 1` for `v = u * ∑_{k ≤ J} u ^ k`, of norm `‖∑ u ^ k‖`.
    have hv (v : ℂ) : ‖v + 1‖ ^ 2 = ‖v‖ ^ 2 + 1 + 2 * v.re := by
      simp only [Complex.sq_norm, normSq_add, map_one, mul_one]
    calc ‖∑ k ∈ range (J + 1 + 1), u ^ k‖ ^ 2
        = ‖∑ k ∈ range (J + 1), u ^ k‖ ^ 2 + 1 + 2 * (∑ k ∈ range (J + 1), u ^ (k + 1)).re := by
          rw [hS, hv, norm_mul, hu, one_mul, hu']
      _ = _ := by
          rw [ih, re_sum_range_pow_succ, hT]
          push_cast
          ring

/-- The unnormalized Fejér kernel $`J + 1 + 2 \sum_{j=1}^J (J + 1 - j) \cos(j \theta)` is
nonnegative. -/
theorem _root_.Real.fejer_cos_sum_nonneg (J : ℕ) (θ : ℝ) :
    0 ≤ (J : ℝ) + 1 + 2 * ∑ j ∈ Icc 1 J, ((J : ℝ) + 1 - j) * Real.cos (j * θ) := by
  simp_rw [← re_exp_ofReal_mul_I_pow, ← sq_norm_sum_range_pow_of_norm_eq_one
    (norm_exp_ofReal_mul_I θ)]
  positivity

/-- *Fejér positivity on the closed disc.* For $`\|w\| \le 1`,
$`\sum_{j=1}^J (1 - j/(J+1)) re (w^j) \ge -1/2`. -/
theorem neg_one_div_two_le_sum_one_sub_div_mul_re_pow (J : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    -1 / 2 ≤ ∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) * (w ^ j).re := by
  -- `1 + 2 ∑_j (1 - j/(J+1)) re (z ^ j)` is a trigonometric combination of frequencies `0, …, J`.
  let c : ℕ → ℂ := fun k ↦ if k = 0 then 1 else ((2 * (1 - k / (J + 1 : ℝ)) : ℝ) : ℂ)
  have hc (z : ℂ) : TauCeti.trigonometricCombination (insert 0 (Icc 1 J)) c id z =
      1 + 2 * ∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) * (z ^ j).re := by
    rw [TauCeti.trigonometricCombination_def, sum_insert (by simp), mul_sum]
    refine congrArg₂ (· + ·) (by simp [c]) (sum_congr rfl fun j hj ↦ ?_)
    have hj₀ : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
    simp only [c, id, hj₀, ↓reduceIte, re_ofReal_mul, mul_assoc]
  -- It is nonnegative on the unit circle, where `(J + 1)` times it is `‖1 + u + ⋯ + u ^ J‖²`,
  -- hence on the closed disc.
  have key := TauCeti.trigonometricCombination_nonneg_of_boundary (s := insert 0 (Icc 1 J))
    (c := c) (m := id) (fun u hu ↦ ?_) hw
  · rw [hc] at key
    linarith
  have hmul : (J + 1 : ℝ) * TauCeti.trigonometricCombination (insert 0 (Icc 1 J)) c id u =
      ‖∑ k ∈ range (J + 1), u ^ k‖ ^ 2 := by
    rw [hc, sq_norm_sum_range_pow_of_norm_eq_one hu, mul_add, mul_one, mul_left_comm, mul_sum]
    congr 2
    exact sum_congr rfl fun j _ ↦ by field_simp
  exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < J + 1)).mp (by rw [hmul]; positivity)

/-- The real parts of $`(w e^{i\theta})^j` and $`(w e^{-i\theta})^j` add up to
$`2 \cos(j \theta) \operatorname{re}(w^j)`. -/
theorem re_mul_exp_pow_add_re_mul_exp_neg_pow (θ : ℝ) (w : ℂ) (j : ℕ) :
    ((w * exp (θ * I)) ^ j).re + ((w * exp (-θ * I)) ^ j).re =
      2 * Real.cos (j * θ) * (w ^ j).re := by
  have h : (w * exp (θ * I)) ^ j + (w * exp (-θ * I)) ^ j =
      w ^ j * ((2 * Real.cos (j * θ) : ℝ) : ℂ) := by
    rw [mul_pow, mul_pow, ← mul_add, ← exp_natCast_mul, ← exp_natCast_mul]
    push_cast
    rw [two_cos]
    ring_nf
  rw [← add_re, h, re_mul_ofReal, mul_comm]

/-- The Fejér-weighted cosine sum is the Fejér sum at {lean}`w` plus half the Fejér sums at
$`w e^{\pm i\theta}`. -/
private theorem sum_fejer_cos_eq (J : ℕ) (θ : ℝ) (w : ℂ) :
    ∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) * (1 + Real.cos (j * θ)) * (w ^ j).re =
      ∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) * (w ^ j).re +
        (∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) * ((w * exp (θ * I)) ^ j).re) / 2 +
        (∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) * ((w * exp (-θ * I)) ^ j).re) / 2 := by
  simp only [sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  linear_combination -(1 - j / (J + 1 : ℝ)) / 2 * re_mul_exp_pow_add_re_mul_exp_neg_pow θ w j

/-- *Fejér weights, the disc bound.* For $`\|w\| \le 1` and real {lean}`θ`,
$`\sum_{j=1}^J (1 - j/(J+1)) (1 + \cos j\theta) \operatorname{re}(w^j) \ge -1`. -/
theorem neg_one_le_sum_one_sub_div_mul_one_add_cos_mul_re_pow (J : ℕ) (θ : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    -1 ≤ ∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) * (1 + Real.cos (j * θ)) * (w ^ j).re := by
  have h₁ : ‖w * exp (θ * I)‖ ≤ 1 := by rwa [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have h₂ : ‖w * exp (-θ * I)‖ ≤ 1 := by
    rwa [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
  rw [sum_fejer_cos_eq]
  linarith [neg_one_div_two_le_sum_one_sub_div_mul_re_pow J hw,
    neg_one_div_two_le_sum_one_sub_div_mul_re_pow J h₁,
    neg_one_div_two_le_sum_one_sub_div_mul_re_pow J h₂]

/-- The Fejér weights $`1 - j/(J+1)`, $`1 \le j \le J`, sum to $`J/2`. -/
private theorem sum_Icc_one_sub_div (J : ℕ) :
    ∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) = J / 2 := by
  -- Gauss's sum `Finset.sum_range_natCast` over `range (J + 1) = Icc 0 J`, whose term at `0`
  -- vanishes.
  have h := sum_range_natCast (K := ℝ) (J + 1)
  rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc J.zero_le,
    ← Icc_add_one_left_eq_Ioc] at h
  simp only [Nat.cast_zero, zero_add] at h
  rw [sum_sub_distrib, ← sum_div, h, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  field_simp
  push_cast
  ring

/-- *Fejér weights, the value at $`e^{i\theta}`.*
$`\sum_{j=1}^J (1 - j/(J+1)) (1 + \cos j\theta) \cos j\theta \ge J/4 - 3/4`. -/
theorem _root_.Real.div_four_sub_le_sum_one_sub_div_mul_one_add_cos_mul_cos (J : ℕ) (θ : ℝ) :
    (J : ℝ) / 4 - 3 / 4 ≤
      ∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) * (1 + Real.cos (j * θ)) * Real.cos (j * θ) := by
  have h₁ : ‖exp (θ * I) * exp (θ * I)‖ ≤ 1 := by rw [norm_mul, norm_exp_ofReal_mul_I]; simp
  have h₀ : exp (θ * I) * exp (-θ * I) = 1 := by rw [← exp_add]; simp
  have hsum : ∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) * (1 + Real.cos (j * θ)) * Real.cos (j * θ) =
      ∑ j ∈ Icc 1 J, (1 - j / (J + 1 : ℝ)) * (1 + Real.cos (j * θ)) * (exp (θ * I) ^ j).re :=
    sum_congr rfl fun j _ ↦ by rw [re_exp_ofReal_mul_I_pow]
  rw [hsum, sum_fejer_cos_eq, h₀]
  simp only [one_pow, one_re, mul_one, sum_Icc_one_sub_div]
  linarith [neg_one_div_two_le_sum_one_sub_div_mul_re_pow J (norm_exp_ofReal_mul_I θ).le,
    neg_one_div_two_le_sum_one_sub_div_mul_re_pow J h₁]

end Complex
