/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex exponentials with a real parameter

The derivative of $`t \mapsto \exp(c \cdot t)` for a complex constant $`c` is taken with respect to
real time. This is the derivative used for complex integrating factors in real-time ODEs. Along the
real line $`\exp(c \cdot t)` has modulus $`e^{(\operatorname{Re} c) t}`, so it decays as
$`t \to \infty` exactly when $`\operatorname{Re} c < 0`. For a real $`y` with $`|y| \le c`, the
modulus of $`\exp (z \cdot y)` is at most $`\exp (\|z\| \cdot c)`.

## Main results

* {forward}`Complex.hasDerivAt_exp_mul_ofReal`: $`t \mapsto \exp(c \cdot t)` has derivative
  $`c \cdot \exp(c \cdot t)`.
* {forward}`Complex.norm_exp_mul_ofReal`: $`\|\exp(c \cdot t)\| = e^{(\operatorname{Re} c) t}` for
  real $`t`.
* {forward}`Complex.norm_exp_mul_ofReal_le`: $`\|\exp(z \cdot y)\| \le \exp(\|z\| \cdot c)` when
  $`|y| \le c`.
-/

public section

namespace Complex

/-- Differentiation of a complex exponential along a real parameter line. -/
theorem hasDerivAt_exp_mul_ofReal (c : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ exp (c * r)) (c * exp (c * s)) s := by
  have h := ((hasDerivAt_id (s : ℂ)).const_mul c).cexp.comp_ofReal
  simpa [mul_comm] using h

/-- Along the real line $`\exp(c \cdot t)` has modulus $`e^{(\operatorname{Re} c) t}`. -/
theorem norm_exp_mul_ofReal (c : ℂ) (t : ℝ) : ‖exp (c * t)‖ = Real.exp (c.re * t) := by
  rw [norm_exp, re_mul_ofReal]

/-- For a real {lean}`y` with $`|y| \le c`, the modulus of $`\exp(z(y))` is at most
$`\exp (\|z\| c)`. -/
theorem norm_exp_mul_ofReal_le (z : ℂ) {y c : ℝ} (hy : |y| ≤ c) :
    ‖exp (z * y)‖ ≤ Real.exp (‖z‖ * c) := by
  refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg z)

end Complex
