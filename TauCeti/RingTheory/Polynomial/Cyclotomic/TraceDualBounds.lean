/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand
public import TauCeti.Analysis.Polynomial.L1Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds for cyclotomic trace-dual coefficients

When the level is enlarged without introducing new primes, its cyclotomic polynomial is an expansion
of the base polynomial and retains its coefficient length.
{forward}`TauCeti.norm_coeff_cyclotomic_mul_divByMonic_X_sub_C_le` bounds the quotient coefficients
using that length.
{forward}`TauCeti.norm_mul_coeff_cyclotomic_mul_divByMonic_X_sub_C_div_eval_derivative_le` accounts
for the derivative in the denominator of the trace-dual basis, using
{name}`TauCeti.norm_eval_derivative_cyclotomic_mul`.

The trace-dual application follows
[New.Parameters.norm\_phi\_coeff\_cyclotomicQuotient\_le][ShortVectors-626] in
[grh/src/New/Derivatives/Vacuum/ShortVectors.lean][ShortVectors] of
lsernau/grh-lean at revision [72fead1][grhlean-72fead1]
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

[ShortVectors]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/ShortVectors.lean
[ShortVectors-626]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/ShortVectors.lean#L626
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Polynomial

namespace TauCeti

/-- At a cyclotomic level $`n \cdot m` with no new prime divisors, the coefficients after division
by {lean}`X - C z` for $`\|z\| \le 1` are bounded in norm by the coefficient length at level
{lean}`n`. -/
theorem norm_coeff_cyclotomic_mul_divByMonic_X_sub_C_le {R : Type*} [SeminormedCommRing R]
    {n m : ℕ} (h : m.primeFactors ⊆ n.primeFactors) {z : R} (hz : ‖z‖ ≤ 1) (i : ℕ) :
    ‖(cyclotomic (n * m) R /ₘ (X - C z)).coeff i‖ ≤ (cyclotomic n R).l1Norm := by
  obtain rfl | hm := eq_or_ne m 0
  · rw [mul_zero, cyclotomic_zero, coeff_divByMonic_X_sub_C, natDegree_one]
    simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_succ i), Finset.sum_empty, norm_zero]
    exact (cyclotomic n R).l1Norm_nonneg
  rw [← cyclotomic_expand_eq_cyclotomic_of_primeFactors_subset R hm h,
    ← l1Norm_expand (cyclotomic n R) hm.bot_lt]
  exact norm_coeff_divByMonic_X_sub_C_le_l1Norm _ hz i

/-- For $`\|z\| = 1`, bound the scaled quotient coefficient divided by the derivative at level
$`n \cdot m`. The numerator is bounded by {lean}`‖a‖ * (cyclotomic n ℂ).l1Norm`, and the denominator
retains the factor {lean}`m` from the derivative. If {lean}`z` is a primitive root of positive order
$`n \cdot m` and {lean}`i < (n * m).totient`, this is the scaled trace-dual coefficient. -/
theorem norm_mul_coeff_cyclotomic_mul_divByMonic_X_sub_C_div_eval_derivative_le
    {n m : ℕ} (h : m.primeFactors ⊆ n.primeFactors) {z : ℂ} (hz : ‖z‖ = 1) (a : ℂ) (i : ℕ) :
    ‖a * (cyclotomic (n * m) ℂ /ₘ (X - C z)).coeff i /
        (cyclotomic (n * m) ℂ).derivative.eval z‖ ≤
      ‖a‖ * (cyclotomic n ℂ).l1Norm / (m * ‖(cyclotomic n ℂ).derivative.eval (z ^ m)‖) := by
  rw [norm_div, norm_mul, TauCeti.norm_eval_derivative_cyclotomic_mul h hz]
  gcongr
  exact norm_coeff_cyclotomic_mul_divByMonic_X_sub_C_le h hz.le i

end TauCeti
