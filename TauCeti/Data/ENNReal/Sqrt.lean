/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Real
import TauCeti.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Square-root identities in $`\mathbb{R}\ge0\infty`

For $`a b : \mathbb{R}\ge0`, the identity $`(\sqrt{b} - \sqrt{a})^2 + 2 \sqrt{a b} = a + b` and the
inequality $`\sqrt{a b} \le (\sqrt{b} - \sqrt{a})^2 + 2 a` hold in $`\mathbb{R}\ge0\infty`, with
$`(\sqrt{b} - \sqrt{a})^2` computed in $`\mathbb{R}` and mapped by {name}`ENNReal.ofReal`. They are
the pointwise steps that turn integrals of $`\sqrt{\rho_0 \rho_1}` into integrals of
$`\rho_0 + \rho_1` and of the squared Hellinger integrand $`(\sqrt{\rho}_1 - \sqrt{\rho}_0)^2`.

## Main results

* {forward}`ENNReal.coe_sqrt_mul_eq_ofReal`:
  $`\sqrt{a b} = \operatorname{ENNReal.ofReal}(\sqrt{a} \sqrt{b})`.
* {forward}`ENNReal.ofReal_sq_sqrt_sub_sqrt_add_two_mul_sqrt`:
  $`(\sqrt{b} - \sqrt{a})^2 + 2 \sqrt{a b} = a + b`.
* {forward}`ENNReal.coe_sqrt_mul_le_ofReal_sq_sqrt_sub_sqrt_add`:
  $`\sqrt{a b} \le (\sqrt{b} - \sqrt{a})^2 + 2 a`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- For $`a b : \mathbb{R}\ge0`, the square root of {lean}`a * b` in $`\mathbb{R}\ge0\infty` is
{lean}`ENNReal.ofReal (√a * √b)`. -/
theorem coe_sqrt_mul_eq_ofReal (a b : ℝ≥0) :
    (NNReal.sqrt (a * b) : ℝ≥0∞) = ENNReal.ofReal (√(a : ℝ) * √(b : ℝ)) := by
  rw [← Real.sqrt_mul a.coe_nonneg, ← NNReal.coe_mul, ← Real.coe_sqrt, ENNReal.ofReal_coe_nnreal]

/-- For $`a b : \mathbb{R}\ge0`, $`(\sqrt{b} - \sqrt{a})^2 + 2 \sqrt{a b} = a + b` in
$`\mathbb{R}\ge0\infty`. -/
theorem ofReal_sq_sqrt_sub_sqrt_add_two_mul_sqrt (a b : ℝ≥0) :
    ENNReal.ofReal ((√(b : ℝ) - √(a : ℝ)) ^ 2) + 2 * (NNReal.sqrt (a * b) : ℝ≥0∞) = a + b := by
  -- The identity in `ℝ`, mapped by `ENNReal.ofReal`.
  have h : (√(b : ℝ) - √(a : ℝ)) ^ 2 + 2 * (√(a : ℝ) * √(b : ℝ)) = a + b := by
    rw [Real.sq_sqrt_sub_sqrt b.coe_nonneg a.coe_nonneg, Real.sqrt_mul b.coe_nonneg]
    ring
  rw [coe_sqrt_mul_eq_ofReal]
  simpa (disch := positivity) [ENNReal.ofReal_add, ENNReal.ofReal_mul] using
    congrArg ENNReal.ofReal h

/-- For $`a b : \mathbb{R}\ge0`, $`\sqrt{a b} \le (\sqrt{b} - \sqrt{a})^2 + 2 a` in
$`\mathbb{R}\ge0\infty`. -/
theorem coe_sqrt_mul_le_ofReal_sq_sqrt_sub_sqrt_add (a b : ℝ≥0) :
    (NNReal.sqrt (a * b) : ℝ≥0∞) ≤ ENNReal.ofReal ((√(b : ℝ) - √(a : ℝ)) ^ 2) + 2 * a := by
  -- The inequality in `ℝ`: `(√b - √a)² + 2 a - √a √b = (√b - 3 √a / 2)² + 3 a / 4`.
  have h : √(a : ℝ) * √(b : ℝ) ≤ (√(b : ℝ) - √(a : ℝ)) ^ 2 + 2 * a := by
    nlinarith [Real.sq_sqrt a.coe_nonneg, sq_nonneg (√(b : ℝ) - 3 / 2 * √(a : ℝ)),
      sq_nonneg √(a : ℝ)]
  rw [coe_sqrt_mul_eq_ofReal]
  simpa (disch := positivity) [ENNReal.ofReal_add, ENNReal.ofReal_mul] using
    ENNReal.ofReal_le_ofReal h

end ENNReal
