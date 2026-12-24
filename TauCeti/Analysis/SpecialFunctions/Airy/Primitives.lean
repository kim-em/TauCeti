/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic

import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Values
import scripts.DocRoles

set_option doc.verso true

/-!
# Primitives of the Airy functions through the Scorer functions

The primitives of $`\operatorname{Ai}` and $`\operatorname{Bi}` that vanish at the origin are the
segment integrals $`\int_0^z f = \int_0^1 z\, f(s z)\, ds`. This file writes them in closed form
through the Scorer functions $`\operatorname{Gi}` and $`\operatorname{Hi}`, for every complex $`z`
(DLMF 9.10.1–9.10.3):

* $`\frac{1}{3} - \int_0^z \operatorname{Ai} = \pi \left(\operatorname{Ai}(z) \operatorname{Gi}'(z) - \operatorname{Ai}'(z) \operatorname{Gi}(z)\right)`;
* $`\frac{2}{3} + \int_0^z \operatorname{Ai} = \pi \left(\operatorname{Ai}(z) \operatorname{Hi}'(z) - \operatorname{Ai}'(z) \operatorname{Hi}(z)\right)`;
* $`\int_0^z \operatorname{Bi} = \pi \left(\operatorname{Bi}'(z) \operatorname{Gi}(z) - \operatorname{Bi}(z) \operatorname{Gi}'(z)\right) = \pi \left(\operatorname{Bi}(z) \operatorname{Hi}'(z) - \operatorname{Bi}'(z) \operatorname{Hi}(z)\right)`.

The variation-of-parameters formulas for $`\operatorname{Gi}`, $`\operatorname{Hi}`,
$`\operatorname{Gi}'` and $`\operatorname{Hi}'` ({name}`TauCeti.scorerGi_eq_airy_mul_integral` and
its companions in {module}`TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Values`) are two linear
equations for the two integrals. Each formula follows by solving them: their determinant is the
Wronskian of $`\operatorname{Ai}` and $`\operatorname{Bi}`, and
$`\pi\, \mathcal{W}\{\operatorname{Ai}, \operatorname{Bi}\} = 1`
({name}`TauCeti.pi_mul_wronskian_airyAi_airyBi`).

## Main results

* {forward}`TauCeti.one_div_three_sub_integral_airyAi_eq_scorerGi`,
  {forward}`TauCeti.two_div_three_add_integral_airyAi_eq_scorerHi`: the primitive of
  $`\operatorname{Ai}` through $`\operatorname{Gi}` and through $`\operatorname{Hi}` (DLMF
  9.10.1–9.10.2).
* {forward}`TauCeti.integral_airyBi_eq_scorerGi`, {forward}`TauCeti.integral_airyBi_eq_scorerHi`:
  the primitive of $`\operatorname{Bi}` through $`\operatorname{Gi}` and through
  $`\operatorname{Hi}` (DLMF 9.10.3).

## References

* NIST Digital Library of Mathematical Functions, §9.10(i), {url}`https://dlmf.nist.gov/9.10`.

The statements and proofs are adapted from B. Braams, lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`), file DLMF/Airy/Integrals/Primitives.lean (the
source's lemma for the primitive of Ai through Gi, the source's lemma for the primitive of Ai
through Hi, the source's lemma for the primitive of Bi).
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The primitives of $`\operatorname{Ai}` and $`\operatorname{Bi}` -/

/-- The primitive of $`\operatorname{Ai}` through $`\operatorname{Gi}` (DLMF 9.10.1): with
$`\int_0^z \operatorname{Ai} = \int_0^1 z\, \operatorname{Ai}(s z)\, ds`,
$`\frac{1}{3} - \int_0^z \operatorname{Ai} = \pi \left(\operatorname{Ai}(z) \operatorname{Gi}'(z) - \operatorname{Ai}'(z) \operatorname{Gi}(z)\right)`.
-/
theorem one_div_three_sub_integral_airyAi_eq_scorerGi (z : ℂ) :
    1 / 3 - ∫ s : ℝ in 0..1, z * airyAi (s * z) =
      π * (airyAi z * deriv scorerGi z - deriv airyAi z * scorerGi z) := by
  rw [deriv_scorerGi_eq_airy_mul_integral, scorerGi_eq_airy_mul_integral]
  linear_combination -(1 / 3 - ∫ s : ℝ in 0..1, z * airyAi (s * z)) *
    pi_mul_wronskian_airyAi_airyBi z

/-- The primitive of $`\operatorname{Ai}` through $`\operatorname{Hi}` (DLMF 9.10.2): with
$`\int_0^z \operatorname{Ai} = \int_0^1 z\, \operatorname{Ai}(s z)\, ds`,
$`\frac{2}{3} + \int_0^z \operatorname{Ai} = \pi \left(\operatorname{Ai}(z) \operatorname{Hi}'(z) - \operatorname{Ai}'(z) \operatorname{Hi}(z)\right)`.
-/
theorem two_div_three_add_integral_airyAi_eq_scorerHi (z : ℂ) :
    2 / 3 + ∫ s : ℝ in 0..1, z * airyAi (s * z) =
      π * (airyAi z * deriv scorerHi z - deriv airyAi z * scorerHi z) := by
  rw [deriv_scorerHi_eq_airy_mul_integral, scorerHi_eq_airy_mul_integral]
  linear_combination -(2 / 3 + ∫ s : ℝ in 0..1, z * airyAi (s * z)) *
    pi_mul_wronskian_airyAi_airyBi z

/-- The primitive of $`\operatorname{Bi}` through $`\operatorname{Gi}` (DLMF 9.10.3, first form):
with $`\int_0^z \operatorname{Bi} = \int_0^1 z\, \operatorname{Bi}(s z)\, ds`,
$`\int_0^z \operatorname{Bi} = \pi \left(\operatorname{Bi}'(z) \operatorname{Gi}(z) - \operatorname{Bi}(z) \operatorname{Gi}'(z)\right)`.
-/
theorem integral_airyBi_eq_scorerGi (z : ℂ) :
    ∫ s : ℝ in 0..1, z * airyBi (s * z) =
      π * (deriv airyBi z * scorerGi z - airyBi z * deriv scorerGi z) := by
  rw [deriv_scorerGi_eq_airy_mul_integral, scorerGi_eq_airy_mul_integral]
  linear_combination -(∫ s : ℝ in 0..1, z * airyBi (s * z)) * pi_mul_wronskian_airyAi_airyBi z

/-- The primitive of $`\operatorname{Bi}` through $`\operatorname{Hi}` (DLMF 9.10.3, second form):
with $`\int_0^z \operatorname{Bi} = \int_0^1 z\, \operatorname{Bi}(s z)\, ds`,
$`\int_0^z \operatorname{Bi} = \pi \left(\operatorname{Bi}(z) \operatorname{Hi}'(z) - \operatorname{Bi}'(z) \operatorname{Hi}(z)\right)`.
-/
theorem integral_airyBi_eq_scorerHi (z : ℂ) :
    ∫ s : ℝ in 0..1, z * airyBi (s * z) =
      π * (airyBi z * deriv scorerHi z - deriv airyBi z * scorerHi z) := by
  rw [deriv_scorerHi_eq_airy_mul_integral, scorerHi_eq_airy_mul_integral]
  linear_combination -(∫ s : ℝ in 0..1, z * airyBi (s * z)) * pi_mul_wronskian_airyAi_airyBi z

end TauCeti
