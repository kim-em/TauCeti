/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Int.Interval
public import TauCeti.Analysis.Matrix.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of squared Frobenius norms of coordinate-cut commutators

Given an integer weight $`w : n \to \mathbb{Z}` with values in $`[a, b]`, the coordinate projections
$`P_t = \operatorname{diagonal}(i \mapsto \text{if } t \le w(i) \text{ then } 1 \text{ else } 0)`
for $`t \in (a, b]` separate indices $`i` and $`j` at exactly $`|w(i) - w(j)|` thresholds.
Summing the squared Frobenius norms of the commutators $`[P_t, X]` over the integers
$`t \in (a, b]` therefore yields the
gap-weighted quadratic form $`\sum_i \sum_j |w(i) - w(j)| \cdot \|X(i, j)\|^2`.

## Main results

* {forward}`Matrix.sum_Ioc_frobenius_norm_lie_diagonal_ite_sq_eq_sum_abs_sub_mul`: for
  $`w : n \to \mathbb{Z}` bounded in $`[a, b]`,
  $`\sum_{t \in (a, b]} \|[P_t, X]\|^2 = \sum_i \sum_j |w(i) - w(j)| \cdot \|X(i, j)\|^2`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  the source's lemma on sums of squared norms of commutators with coordinate projections in
  [src/New/Appendix/DiscreteSeries/GaussianShape.lean][GaussianShape], generalized from
  $`\mathbb{C}` to arbitrary {forward_lean}`[SeminormedRing R]`.

[GaussianShape]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/GaussianShape.lean
-/

public section

open Finset
open scoped Matrix.Norms.Frobenius

namespace Matrix

/-- For an integer weight $`w : n \to \mathbb{Z}` with values in $`[a, b]`, the squared Frobenius
norms of the commutators $`[P_t, X]` with the coordinate projections $`P_t` onto
$`\{i \mid t \le w(i)\}` ($`a < t \le b`) sum to {lean}`∑ i, ∑ j, (|w i - w j| : ℝ) * ‖X i j‖ ^ 2`.
-/
theorem sum_Ioc_frobenius_norm_lie_diagonal_ite_sq_eq_sum_abs_sub_mul {n R : Type*} [Fintype n]
    [DecidableEq n] [SeminormedRing R] {a b : ℤ} {w : n → ℤ} (hw : ∀ i, a ≤ w i ∧ w i ≤ b)
    (X : Matrix n n R) :
    ∑ t ∈ Finset.Ioc a b,
        ‖⁅Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0), X⁆‖ ^ 2 =
      ∑ i : n, ∑ j : n, (|w i - w j| : ℝ) * ‖X i j‖ ^ 2 := by
  have hcard (i j : n) :
      (#({t ∈ Finset.Ioc a b | ¬(t ≤ w i ↔ t ≤ w j)}) : ℤ) = |w i - w j| := by
    have hfilt : {t ∈ Finset.Ioc a b | ¬(t ≤ w i ↔ t ≤ w j)} =
        Finset.Ioc (w i ⊓ w j) (w i ⊔ w j) := by
      ext t
      simp only [mem_filter, mem_Ioc, inf_lt_iff, le_sup_iff]
      have hi := hw i
      have hj := hw j
      omega
    rw [hfilt, Int.card_Ioc, max_sub_min_eq_abs', Int.toNat_of_nonneg (abs_nonneg _)]
  simp only [frobenius_norm_lie_diagonal_ite_sq_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  exact congrArg (· * ‖X i j‖ ^ 2) (by exact_mod_cast hcard i j)

end Matrix
