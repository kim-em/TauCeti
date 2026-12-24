/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Combinatorics.Discrepancy.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import scripts.DocRoles

set_option doc.verso true

/-!
# The random colouring bound for the discrepancy of a matrix

If a real matrix $`A` has $`m` rows, each of squared Euclidean norm at most $`s`, then its
discrepancy is at most $`\sqrt{2 s \log(2m)}`. For the incidence matrix of $`m` sets on $`n` points
this reads $`\sqrt{2 n \log(2m)}`.

## Main results

* {forward}`Matrix.discrepancy_le_sqrt`: the random colouring bound
  $`\operatorname{discrepancy}(A) \le \sqrt{2 s \log(2m)}`.

## Implementation notes

The proof is the probabilistic method with the uniform distribution on the $`2^{|V|}` colourings
$`x : V \to \mathbb{Z}^x`, written as a count. For a row $`a` the summands $`a(j) \cdot x(j)` are
independent, centred and bounded by $`|a(j)|`, so by Hoeffding's inequality in the counting form
{name}`TauCeti.Probability.ncard_setOf_sum_sub_mean_ge_le_card_mul_exp`, fewer than
$`2^{|V| + 1} \exp (-\tau^2 / (2 s))` colourings put the row sum outside $`[-\tau, \tau]`
({name}`TauCeti.Probability.card_filter_lt_abs_sum_mul_units_lt`). The inequality is strict because
the row sum takes finitely many values, so the least value of $`\left|\sum_j a(j) \cdot x(j)\right|`
above $`\tau` is some $`\tau' > \tau`. At $`\tau = \sqrt{2 s \log(2m)}` this is fewer than
$`2^{|V|} / m` colourings per row, so by the union bound some colouring keeps every row sum within
$`[-\tau, \tau]`.

## References

* N. Bansal and A. Nikolov, _Discrepancy Theory: An Algorithmic and Geometric Perspective_,
  arXiv:2608.00140v1 (2026), §1.1.
* W. Hoeffding, _Probability inequalities for sums of bounded random variables_, J. Amer.
  Statist. Assoc. 58 (1963), 13–30.
-/

public section

open Finset Real

namespace Matrix

variable {ι V : Type*} [Fintype ι] [Fintype V]

/-- *The random colouring bound.* If every row of a real matrix {lean}`A` with $`m` rows has squared
Euclidean norm at most {lean}`s`, then the discrepancy of {lean}`A` is at most
$`\sqrt{2 s \log(2m)}`. -/
theorem discrepancy_le_sqrt (A : Matrix ι V ℝ) (s : ℝ) (hs : ∀ i, ∑ j, A i j ^ 2 ≤ s) :
    A.discrepancy ≤ √(2 * s * log (2 * Fintype.card ι)) := by
  classical
  set τ := √(2 * s * log (2 * Fintype.card ι)) with hτ
  rw [A.discrepancy_le_iff (sqrt_nonneg _)]
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨fun _ ↦ 1, isEmptyElim⟩
  | inr hι =>
  have hs0 : 0 ≤ s := (Finset.sum_nonneg fun j _ ↦ sq_nonneg (A hι.some j)).trans (hs hι.some)
  rcases hs0.eq_or_lt with rfl | hpos
  · -- With `s = 0` every entry vanishes, so every row sum is `0`.
    refine ⟨fun _ ↦ 1, fun i ↦ ?_⟩
    have h0 (j : V) : A i j = 0 := (Finset.sum_sq_eq_zero_iff _ _).1
      ((hs i).antisymm (Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))) j (Finset.mem_univ _)
    simp [h0]
  -- With `s > 0`, fewer than `2 ^ |V| / m` colourings are bad for each row: count them.
  by_contra hbad
  push Not at hbad
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlog : 0 ≤ log (2 * Fintype.card ι) := log_nonneg (by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith)
  have htail : exp (-(τ ^ 2 / (2 * s))) = (2 * (Fintype.card ι : ℝ))⁻¹ := by
    rw [hτ, sq_sqrt (by positivity), show 2 * s * log (2 * Fintype.card ι) / (2 * s) =
      log (2 * Fintype.card ι) by field_simp, exp_neg, exp_log (by positivity)]
  have hrow (i : ι) : (#{x : V → ℤˣ | τ < |∑ j, A i j * ((x j : ℤ) : ℝ)|} : ℝ) <
      2 ^ Fintype.card V / Fintype.card ι := by
    refine (TauCeti.Probability.card_filter_lt_abs_sum_mul_units_lt (A i) (sqrt_nonneg _)
      (hs i)).trans_eq ?_
    rw [htail, pow_succ]
    field_simp
  -- Every colouring is bad for some row, so the bad sets cover all `2 ^ |V|` colourings.
  have hcover : (Finset.univ : Finset (V → ℤˣ)) ⊆
      Finset.univ.biUnion fun i ↦ {x : V → ℤˣ | τ < |∑ j, A i j * ((x j : ℤ) : ℝ)|} := by
    intro x _
    obtain ⟨i, hi⟩ := hbad x
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hcard := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcard' : ((2 : ℝ) ^ Fintype.card V) ≤
      ∑ i, (#{x : V → ℤˣ | τ < |∑ j, A i j * ((x j : ℤ) : ℝ)|} : ℝ) := by
    have : (Finset.univ : Finset (V → ℤˣ)).card = 2 ^ Fintype.card V := by
      simp [Fintype.card_units_int]
    exact_mod_cast this ▸ hcard
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hrow i
  have hmass : ∑ _i : ι, (2 : ℝ) ^ Fintype.card V / Fintype.card ι = 2 ^ Fintype.card V := by
    simp [mul_div_cancel₀ _ hm.ne']
  rw [hmass] at hsum
  exact (hcard'.trans_lt hsum).false

end Matrix
