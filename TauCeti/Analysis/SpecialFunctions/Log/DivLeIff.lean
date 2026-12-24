/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds on a scaled logarithm as bounds by an exponential

For $`x > 0` and $`c > 0`, a bound $`R` on $`\log x / c` or on $`-\log x / c` is the same as a bound
on $`x` by $`\exp (c \cdot R)` or $`\exp (-(c \cdot R))`. Logarithmic coordinates
$`-\log x / (2\pi)`, such as the longitudinal coordinates of the cylindrical ends of the
thrice-punctured sphere, turn bounds on the coordinate into bounds on a norm in this way.

## Main results

* {forward}`Real.log_div_le_iff`: $`\log x / c \le R \leftrightarrow x \le \exp (c \cdot R)`.
* {forward}`Real.le_log_div_iff`: $`R \le \log x / c \leftrightarrow \exp (c \cdot R) \le x`.
* {forward}`Real.neg_log_div_le_iff`:
  $`-\log x / c \le R \leftrightarrow \exp (-(c \cdot R)) \le x`.
-/

public section

namespace Real

variable {x c R : ℝ}

/-- For $`x > 0` and $`c > 0`, the bound {lean}`log x / c ≤ R` says {lean}`x ≤ exp (c * R)`. -/
theorem log_div_le_iff (hx : 0 < x) (hc : 0 < c) : log x / c ≤ R ↔ x ≤ exp (c * R) := by
  rw [div_le_iff₀ hc, ← log_le_iff_le_exp hx, mul_comm R]

/-- For $`x > 0` and $`c > 0`, the bound {lean}`R ≤ log x / c` says {lean}`exp (c * R) ≤ x`. -/
theorem le_log_div_iff (hx : 0 < x) (hc : 0 < c) : R ≤ log x / c ↔ exp (c * R) ≤ x := by
  rw [le_div_iff₀ hc, ← le_log_iff_exp_le hx, mul_comm R]

/-- For $`x > 0` and $`c > 0`, the bound $`-\log x / c \le R` says {lean}`exp (-(c * R)) ≤ x`. -/
theorem neg_log_div_le_iff (hx : 0 < x) (hc : 0 < c) :
    -log x / c ≤ R ↔ exp (-(c * R)) ≤ x := by
  rw [div_le_iff₀ hc, ← le_log_iff_exp_le hx, mul_comm R]
  constructor <;> intro h <;> linarith

end Real
