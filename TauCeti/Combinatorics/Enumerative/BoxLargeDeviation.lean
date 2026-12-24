/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import scripts.DocRoles

set_option doc.verso true

/-!
# Few lattice points of a box lie far below its centre

For positive integers $`r_i`, $`i : \iota`, the box $`\prod_i \{0, \ldots, r_i\}` has
$`\prod_i (r_i + 1)` points $`d`, and the normalized coordinate sum $`\sum_i d_i / r_i` has mean
$`n / 2`, where $`n = \#\iota`. This file proves that the points with
$`\sum_i d_i / r_i \le (n / 2) (1 - \varepsilon)` make up at most the fraction
$`\exp(-\varepsilon^2(n) / 2)` of the box.

This is the counting estimate behind the auxiliary polynomial in Roth's theorem. There the
unknowns are the coefficients of a polynomial in $`n` variables of partial degrees at most $`r_i`,
and vanishing to weighted index $`(n / 2) (1 - \varepsilon)` at a diagonal point imposes one linear
condition for each $`d` in the small set counted here. Once $`n` is large, the conditions are far
fewer than the unknowns, so Siegel's lemma gives a solution with small coefficients.

## Main results

* {forward}`TauCeti.card_piFinset_range`, {forward}`TauCeti.card_piFinset_range_le_two_pow`: the box
  has $`\prod_i (r_i + 1) \le 2^{\sum_i r_i}` points.
* {forward}`TauCeti.sum_range_exp_mul_div_sub_half_le`: Hoeffding's lemma on the grid
  $`\{0, 1 / r, \ldots, 1\}`, $`\sum_{k \le r} \exp(t (k / r - 1 / 2)) \le (r + 1) \exp(t^2 / 8)`.
* {forward}`TauCeti.card_filter_sum_div_le_mul_one_sub_le`: the count
  $`\#\{d : \sum_i d_i / r_i \le (n / 2) (1 - \varepsilon)\} \le \left(\prod_i (r_i + 1)\right) \exp(-\varepsilon^2 n / 2)`
  for $`\varepsilon \ge 0`.
* {forward}`TauCeti.two_mul_mul_card_filter_le`: if $`2 D \le \exp(\varepsilon^2(n) / 2)`, then
  $`2 D` times that count is at most the size $`\prod_i (r_i + 1)` of the box.
* {forward}`TauCeti.one_le_sum_of_le_exp`: such a bound with $`D > 0` forces $`n > 0`, so
  $`\sum_i r_i \ge 1`.

## Implementation notes

The proof is the Chernoff bound written as a count. Each point of the small set contributes at least
$`1` to $`\exp(2 \varepsilon ((n / 2) (1 - \varepsilon) - \sum_i d_i / r_i))`, and the sum of this
exponential over the whole box factors over the coordinates. In each coordinate, pairing $`k` with
$`r - k` turns the exponential sum into a sum of hyperbolic cosines, which
{name}`Real.cosh_le_exp_half_sq` bounds.

Mathlib's measure-theoretic Hoeffding inequality
{name (scope := "Mathlib.Probability.Moments.SubGaussian")}`ProbabilityTheory.measure_sum_ge_le_of_iIndepFun`
gives the same estimate, but applying it here would first require identifying the normalized
counting measure on the box with a product of uniform measures on the coordinates, which is longer
than the direct argument.

Pottmeyer states the bound with $`\exp(-\varepsilon^2(n) / 4)` and assumes $`\varepsilon < 1`. The
direct argument gives the exponent $`\varepsilon^2 n / 2` and needs only $`0 \le \varepsilon`; for
negative $`\varepsilon` the estimate fails, since the whole box can satisfy the condition.

## References

* L. Pottmeyer, _Diophantine Approximation_ (2022), Lemma 2.6.4.
* W. Hoeffding, _Probability inequalities for sums of bounded random variables_, J. Amer.
  Statist. Assoc. 58 (1963), 13–30.
-/

public section

open Finset Real

namespace TauCeti

/-- The box $`\prod_i \{0, \ldots, r_i\}` has {lean}`∏ i, (r i + 1)` points. -/
theorem card_piFinset_range {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ) :
    #(Fintype.piFinset fun i ↦ range (r i + 1)) = ∏ i, (r i + 1) := by
  simp [Fintype.card_piFinset]

/-- The box $`\prod_i \{0, \ldots, r_i\}` has at most {lean}`2 ^ (∑ i, r i)` points. -/
theorem card_piFinset_range_le_two_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ) :
    #(Fintype.piFinset fun i ↦ range (r i + 1)) ≤ 2 ^ ∑ i, r i := by
  rw [card_piFinset_range, ← prod_pow_eq_pow_sum]
  gcongr with i
  exact Nat.lt_two_pow_self

/-- *Hoeffding's lemma on the grid $`\{0, 1 / r, \ldots, 1\}`.* For $`r \ne 0` and every real
{lean}`t`, the exponential moment of the uniformly distributed centred point $`k / r - 1 / 2`
satisfies
$`\sum_{k \in \operatorname{range}(r + 1)} \exp(t (k / r - 1 / 2)) \le (r + 1) \exp(t^2 / 8)`. -/
theorem sum_range_exp_mul_div_sub_half_le {r : ℕ} (hr : r ≠ 0) (t : ℝ) :
    ∑ k ∈ range (r + 1), exp (t * ((k : ℝ) / r - 1 / 2)) ≤ (r + 1) * exp (t ^ 2 / 8) := by
  set f : ℕ → ℝ := fun k ↦ t * ((k : ℝ) / r - 1 / 2) with hf
  -- The reflection `k ↦ r - k` of `range (r + 1)` negates `f`.
  have hrefl : ∑ k ∈ range (r + 1), exp (-f k) = ∑ k ∈ range (r + 1), exp (f k) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [add_tsub_cancel_right, hf]
    push_cast [hk]
    congr 1
    field_simp
    ring
  have hsq : ∀ k ∈ range (r + 1), f k ^ 2 / 2 ≤ t ^ 2 / 8 := by
    intro k hk
    have h0 : 0 ≤ (k : ℝ) / r := by positivity
    have h1 : (k : ℝ) / r ≤ 1 :=
      div_le_one_of_le₀ (mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)) r.cast_nonneg
    -- `(x - 1 / 2) ^ 2 = 1 / 4 - x (1 - x)` for `x = k / r ∈ [0, 1]`.
    rw [hf]
    linarith [mul_nonneg (sq_nonneg t) (mul_nonneg h0 (sub_nonneg.mpr h1))]
  calc ∑ k ∈ range (r + 1), exp (f k)
      = ∑ k ∈ range (r + 1), cosh (f k) := by
        simp_rw [cosh_eq]
        rw [← Finset.sum_div, sum_add_distrib, hrefl]
        ring
    _ ≤ ∑ _k ∈ range (r + 1), exp (t ^ 2 / 8) :=
        sum_le_sum fun k hk ↦ (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr (hsq k hk))
    _ = (r + 1) * exp (t ^ 2 / 8) := by simp

/-- *Few points of a box lie far below its centre* (Pottmeyer, Lemma 2.6.4). Let $`r i \ne 0` for
$`i : \iota` and {forward_lean}`n = #ι`. Among the {lean}`∏ i, (r i + 1)` points $`d` of the box
$`\prod_i \{0, \ldots, r_i\}`, at most $`\left(\prod_i (r_i + 1)\right) \exp(-\varepsilon^2 n / 2)`
satisfy $`\sum_i d_i / r_i \le (n / 2) (1 - \varepsilon)`, for every $`\varepsilon \ge 0`. -/
theorem card_filter_sum_div_le_mul_one_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℕ} (hr : ∀ i, r i ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (#{d ∈ Fintype.piFinset fun i ↦ range (r i + 1) |
        ∑ i, (d i : ℝ) / r i ≤ Fintype.card ι / 2 * (1 - ε)} : ℝ) ≤
      (∏ i, ((r i : ℝ) + 1)) * exp (-(ε ^ 2 * Fintype.card ι / 2)) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set E : (ι → ℕ) → ℝ := fun d ↦ exp (2 * ε * (n / 2 * (1 - ε) - ∑ i, (d i : ℝ) / r i))
    with hE
  -- The Chernoff weight `E d` factors over the coordinates.
  have hfactor : ∀ d : ι → ℕ,
      E d = exp (-(ε ^ 2 * n)) * ∏ i, exp (-2 * ε * ((d i : ℝ) / r i - 1 / 2)) := by
    intro d
    rw [hE, ← exp_sum, ← exp_add, ← mul_sum, sum_sub_distrib]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← hn]
    congr 1
    ring
  calc (#{d ∈ Fintype.piFinset fun i ↦ range (r i + 1) |
          ∑ i, (d i : ℝ) / r i ≤ n / 2 * (1 - ε)} : ℝ)
      = ∑ d ∈ Fintype.piFinset fun i ↦ range (r i + 1) with
          ∑ i, (d i : ℝ) / r i ≤ n / 2 * (1 - ε), (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ Fintype.piFinset fun i ↦ range (r i + 1) with
          ∑ i, (d i : ℝ) / r i ≤ n / 2 * (1 - ε), E d :=
        sum_le_sum fun d hd ↦ one_le_exp (mul_nonneg (by positivity)
          (sub_nonneg.mpr (mem_filter.mp hd).2))
    _ ≤ ∑ d ∈ Fintype.piFinset fun i ↦ range (r i + 1), E d :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ (exp_pos _).le
    _ = exp (-(ε ^ 2 * n)) *
          ∏ i, ∑ k ∈ range (r i + 1), exp (-2 * ε * ((k : ℝ) / r i - 1 / 2)) := by
        simp_rw [hfactor, ← mul_sum, prod_univ_sum]
    _ ≤ exp (-(ε ^ 2 * n)) * ∏ i, (((r i : ℝ) + 1) * exp ((-2 * ε) ^ 2 / 8)) := by
        gcongr with i
        exact sum_range_exp_mul_div_sub_half_le (hr i) _
    _ = (∏ i, ((r i : ℝ) + 1)) * exp (-(ε ^ 2 * n / 2)) := by
        simp only [prod_mul_distrib, prod_const, card_univ, ← exp_natCast_mul, ← hn]
        rw [mul_left_comm, ← exp_add]
        congr 2
        ring

/-- Counting the equations: if $`2 D \le \exp(\varepsilon^2(n) / 2)`, then $`2 D` times the number
of points $`d` of the box $`\prod_i \{0, \ldots, r_i\}` with
$`\sum_i d_i / r_i \le (n / 2) (1 - \varepsilon)` is at most the number $`\prod_i (r_i + 1)` of all
points of the box. -/
theorem two_mul_mul_card_filter_le {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}
    (hr : ∀ i, r i ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) {D : ℕ}
    (hDε : 2 * (D : ℝ) ≤ exp (ε ^ 2 * Fintype.card ι / 2)) :
    2 * (D * #{d ∈ Fintype.piFinset fun i ↦ range (r i + 1) |
        ∑ i, (d i : ℝ) / r i ≤ Fintype.card ι / 2 * (1 - ε)}) ≤
      #(Fintype.piFinset fun i ↦ range (r i + 1)) := by
  have hcount := card_filter_sum_div_le_mul_one_sub_le hr hε
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at hcount
  rw [← Nat.cast_le (α := ℝ), card_piFinset_range]
  push_cast
  refine le_trans ?_ hcount
  rw [← mul_assoc, mul_comm _ (exp _)]
  gcongr

/-- If the number $`n` of variables satisfies $`2 D \le \exp(\varepsilon^2(n) / 2)` for some
$`D > 0`, then $`n` is positive, so the total degree $`\sum_i r_i` is at least one when every $`r_i`
is nonzero. -/
theorem one_le_sum_of_le_exp {ι : Type*} [Fintype ι] {r : ι → ℕ} (hr : ∀ i, r i ≠ 0) {ε : ℝ}
    {D : ℕ} (hD : 0 < D) (hDε : 2 * (D : ℝ) ≤ exp (ε ^ 2 * Fintype.card ι / 2)) : 1 ≤ ∑ i, r i := by
  have hι : Fintype.card ι ≠ 0 := by
    intro hι
    rw [hι] at hDε
    norm_num at hDε
    linarith [show (1 : ℝ) ≤ D by exact_mod_cast hD]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hι)
  exact (Nat.one_le_iff_ne_zero.mpr (hr i)).trans (single_le_sum (by simp) (mem_univ i))

end TauCeti
