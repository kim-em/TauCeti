/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.Fourier
import scripts.DocRoles

set_option doc.verso true

/-!
# Parseval's identity over a range of coefficients

Mathlib's {name}`Polynomial.sum_sq_norm_coeff_eq_circleAverage` sums the squared norms of the
coefficients over the support of a complex polynomial. This file gives the same identity for a
sum over $`\operatorname{range}(N)`, for every $`N` above which all coefficients vanish.

## Main statements

* {forward}`Polynomial.sum_range_sq_norm_coeff_eq_circleAverage`: if
  {forward_lean (ns := Polynomial)}`(p : ℂ[X]).coeff i = 0` for every $`N \le i`, then
  {forward_lean (ns := Polynomial)}`∑ i ∈ Finset.range N, ‖(p : Polynomial ℂ).coeff i‖ ^ 2` is the
  circle average of $`\|p z\|^2` over the unit circle.
-/

public section

open Finset

namespace Polynomial

/-- Parseval's identity over {lean}`range N`: if every coefficient of index at least {lean}`N`
vanishes, the sum of {lean}`fun i ↦ ‖p.coeff i‖ ^ 2` over $`i < N` is the average of
{lean}`fun z ↦ ‖p.eval z‖ ^ 2` over the unit circle. -/
theorem sum_range_sq_norm_coeff_eq_circleAverage (p : ℂ[X]) {N : ℕ}
    (hp : ∀ i, N ≤ i → p.coeff i = 0) :
    ∑ i ∈ range N, ‖p.coeff i‖ ^ 2 = Real.circleAverage (fun z ↦ ‖p.eval z‖ ^ 2) 0 1 := by
  rw [← sum_sq_norm_coeff_eq_circleAverage]
  refine (sum_subset (fun i hi ↦ mem_range.2 ?_) fun i _ hi ↦ ?_).symm
  · by_contra h
    exact mem_support_iff.1 hi (hp i (not_lt.1 h))
  · rw [notMem_support_iff.1 hi, norm_zero, sq, mul_zero]

end Polynomial
