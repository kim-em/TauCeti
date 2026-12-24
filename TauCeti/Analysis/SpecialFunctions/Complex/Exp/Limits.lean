/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of the complex exponential at $`\operatorname{Re} \zeta \to +\infty`

As $`\operatorname{Re} \zeta \to +\infty`, $`\exp \zeta` tends to infinity (Mathlib's
{name}`Complex.tendsto_exp_comap_re_atTop`), so $`\exp (-\zeta)` tends to $`0`. In the logarithmic
coordinate $`z = \exp \zeta` this is $`z^{-1} \to 0` as $`z \to \infty`.

## Main results

* {forward}`Complex.tendsto_exp_neg_comap_re_atTop`: $`\exp (-\zeta) \to 0` as
  $`\operatorname{Re} \zeta \to +\infty`.
-/

public section

open Filter
open scoped Topology

namespace Complex

/-- $`\exp (-\zeta)` tends to $`0` as $`\operatorname{Re} \zeta \to +\infty`. -/
theorem tendsto_exp_neg_comap_re_atTop :
    Tendsto (fun ζ ↦ exp (-ζ)) (comap re atTop) (𝓝 0) := by
  simpa only [Function.comp_def, exp_neg] using
    tendsto_inv₀_cobounded.comp tendsto_exp_comap_re_atTop

end Complex
