/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Negative real powers are completely monotone

This file proves that negative real powers are completely monotone on the open half-line.

For a real exponent $`s \ge 0` the $`n`-th derivative of $`y \mapsto y^{-s}` is
$`(\operatorname{descPochhammer}(\mathbb{R}, n))(-s) \cdot y^{-s-n}`, and the falling factorial
$`(-s)(-s-1)\cdots(-s-n+1)` carries the sign $`(-1)^n`, so $`(-1)^n` times the derivative is
$`s(s+1)\cdots(s+n-1) \cdot y^{-s-n} \ge 0`. Thus on the open half-line, $`t \mapsto t^{-s}` is
completely monotone for every $`s \ge 0`. The case $`s = 1` is $`t \mapsto 1/t`, whose (infinite)
representing measure is Lebesgue measure, the standard Hausdorff–Bernstein–Widder example on the
open half-line.

The iterated derivative of $`y \mapsto y^s` is Mathlib's {name}`Real.iter_deriv_rpow_const`, and the
sign of the falling factorial at a negative argument is packaged in the private lemma
{forward}`neg_one_pow_mul_descPochhammer_neg_nonneg`.

## Main declarations

* {forward}`TauCeti.isCompletelyMonotoneOnIoi_rpow_neg`: for $`s \ge 0`, $`t \mapsto t^{-s}` is
  completely monotone on the open half-line $`(0, \infty)`.

## References

* R. Schilling, R. Song, Z. Vondraček, _Bernstein Functions: Theory and Applications_
  (de Gruyter, 2nd ed. 2012).
-/

public section

open Set
open scoped ContDiff

namespace TauCeti

/-- The falling factorial
$`(-s)(-s-1)\cdots(-s-n+1) = (\operatorname{descPochhammer}(\mathbb{R}, n))(-s)` carries the sign
$`(-1)^n` when $`s \ge 0`: multiplying it by $`(-1)^n` yields the nonnegative rising factorial
$`s(s+1)\cdots(s+n-1)`. This is the sign bookkeeping behind complete monotonicity of
$`t \mapsto t^{-s}`. -/
private lemma neg_one_pow_mul_descPochhammer_neg_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n * (descPochhammer ℝ n).eval (-s) := by
  rw [← ascPochhammer_eval_neg_eq_descPochhammer ℝ (-s) n, neg_neg]
  obtain rfl | hs := hs.eq_or_lt
  · by_cases hn : n = 0 <;> simp [hn]
  · exact (ascPochhammer_pos n s hs).le

/-- For $`s \ge 0`, the negative power $`t \mapsto t^{-s}` is completely monotone on the open
half-line $`(0, \infty)`. The case $`s = 1` is $`t \mapsto 1/t`, whose representing measure is
(infinite) Lebesgue measure; the demand for smoothness only on $`(0, \infty)` is essential, as
$`t^{-s}` blows up at the boundary for $`s > 0`. -/
theorem isCompletelyMonotoneOnIoi_rpow_neg {s : ℝ} (hs : 0 ≤ s) :
    IsCompletelyMonotoneOnIoi (fun t => t ^ (-s)) := by
  refine ⟨fun t ht => (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp ht).ne').contDiffWithinAt,
    fun n t ht => ?_⟩
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, ← mul_assoc]
  exact mul_nonneg (neg_one_pow_mul_descPochhammer_neg_nonneg hs n)
    (Real.rpow_pos_of_pos ht _).le

end TauCeti
