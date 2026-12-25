/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex form of the Euler integrand

Integrals in polar coordinates on $`\mathbb{C}`, such as
{name (scope := "TauCeti.MeasureTheory.Integral.PolarCoord")}`TauCeti.integral_fun_sq_norm_mul_pow_mul_conj_pow`,
turn a Gaussian-weighted monomial into a complex-valued radial integral $`\int e^{-t} t^k \, dt`
whose integrand is the Euler integrand cast to $`\mathbb{C}`. This file identifies such an integral,
against any measure on $`\mathbb{R}`, with the cast of the real integral $`\int t^k e^{-t} \, dt`,
the form in which the real Euler integrals
{name (scope := "TauCeti.MeasureTheory.Integral.Exp.Decay")}`TauCeti.integral_pow_mul_exp_neg_mul_Ioi`
and
{name (scope := "TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic")}`TauCeti.integral_pow_mul_exp_neg`
are stated.

## Main results

* {forward}`MeasureTheory.Measure.integral_ofReal_exp_neg_mul_pow`:
  $`\int (e^{-t} : \mathbb{C})\,(t : \mathbb{C})^k \, d\mu = \left(\left(\int t^k e^{-t} \, d\mu : \mathbb{R}\right) : \mathbb{C}\right)`.
-/

public section

namespace MeasureTheory.Measure

/-- The complex form of an Euler integral is the cast of the real one: for every measure {lean}`μ`
on $`\mathbb{R}`,
$`\int (e^{-t} : \mathbb{C})\,(t : \mathbb{C})^k \, d\mu = \left(\left(\int t^k e^{-t} \, d\mu : \mathbb{R}\right) : \mathbb{C}\right)`.
-/
theorem integral_ofReal_exp_neg_mul_pow (μ : Measure ℝ) (k : ℕ) :
    ∫ t, (Real.exp (-t) : ℂ) * (t : ℂ) ^ k ∂μ = ((∫ t, t ^ k * Real.exp (-t) ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun t ↦ by push_cast; ring)

end MeasureTheory.Measure
