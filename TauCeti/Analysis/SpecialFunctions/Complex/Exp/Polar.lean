/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
import scripts.DocRoles

set_option doc.verso true

/-!
# The polar form of a complex exponential

Splitting $`w = \operatorname{Re} w + i \operatorname{Im} w` writes $`\exp w` in polar form with
modulus $`\|\exp w\| = e^{\operatorname{Re} w}` and argument $`\operatorname{Im} w`:
$`\exp w = \|\exp w\| e^{i \operatorname{Im} w}`. Unlike Mathlib's
{name (scope := "Mathlib.Analysis.SpecialFunctions.Complex.Arg")}`Complex.norm_mul_exp_arg_mul_I`,
the angle here is $`\operatorname{Im} w`, which need not lie in $`(-\pi, \pi]`; this is the form in
which a continuous logarithm $`L` of a function gives a continuous argument $`\operatorname{Im} L`.

## Main results

* {forward}`Complex.norm_exp_mul_exp_im_mul_I`:
  $`\|\exp w\| \cdot \exp (\operatorname{Im} w \cdot I) = \exp w`.
-/

public section

namespace Complex

/-- *Polar form of {lean}`exp w` with angle $`\operatorname{Im} w`.*
$`\|\exp w\| e^{i \operatorname{Im} w} = \exp w`. -/
theorem norm_exp_mul_exp_im_mul_I (w : ℂ) : ‖exp w‖ * exp (w.im * I) = exp w := by
  rw [norm_exp, ofReal_exp, ← exp_add, re_add_im]

end Complex
