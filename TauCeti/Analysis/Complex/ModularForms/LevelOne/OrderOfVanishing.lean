/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import TauCeti.NumberTheory.ModularForms.Order.OfVanishing
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import scripts.DocRoles

set_option doc.verso true

/-!
# The orders of vanishing of $`E_4` at $`\rho` and of $`E_6` at $`i`

$`E_4` has a simple zero at the elliptic point $`\rho = e^{2\pi i/3}` and $`E_6` a simple zero at
$`i`, as analytic orders in the coordinate of $`\mathbb{C}`
({name}`TauCeti.ModularForm.analyticOrderAt_E₄_comp_ofComplex_ρ`,
{name}`TauCeti.ModularForm.analyticOrderAt_E₆_comp_ofComplex_I`). This file reads them as the orders
of vanishing {name}`TauCeti.orderOfVanishingAt` that enter the valence formulas.

## Main results

* {forward}`TauCeti.ModularForm.orderOfVanishingAt_E₄_ρ`: $`E_4` vanishes to order $`1` at $`\rho`.
* {forward}`TauCeti.ModularForm.orderOfVanishingAt_E₆_I`: $`E_6` vanishes to order $`1` at $`i`.
-/

public section

open UpperHalfPlane ModularForm
open _root_.UpperHalfPlane (I)

namespace TauCeti.ModularForm

/-- {name}`E₄` has a simple zero at {name}`ρ`. -/
theorem orderOfVanishingAt_E₄_ρ : orderOfVanishingAt E₄ ρ = 1 := by
  rw [orderOfVanishingAt_def,
    (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo E₄)
      ρ.im_pos).meromorphicOrderAt_eq, analyticOrderAt_E₄_comp_ofComplex_ρ]
  simp

/-- {name}`E₆` has a simple zero at $`i`. -/
theorem orderOfVanishingAt_E₆_I : orderOfVanishingAt E₆ I = 1 := by
  rw [orderOfVanishingAt_def,
    (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo E₆)
      I.im_pos).meromorphicOrderAt_eq, coe_I, analyticOrderAt_E₆_comp_ofComplex_I]
  simp

end TauCeti.ModularForm
