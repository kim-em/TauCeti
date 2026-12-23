/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier coefficients of $`e^{\kappa \cos \theta}` on the circle

{module}`TauCeti.Analysis.SpecialFunctions.Bessel.I` evaluates the interval integrals
$`\int_{-\pi}^{\pi} e^{\kappa \cos \theta} e^{i n \theta} \, d\theta = 2\pi I_{|n|}(\kappa)`. This
file restates them on the circle $`\operatorname{AddCircle}(2\pi)` against its Haar probability
measure {name}`AddCircle.haarAddCircle`, with the cosine centred at a location $`m` on the circle.
Integrating against {name (full := AddCircle.haarAddCircle)}`haarAddCircle` is integrating over one
period against $`d\theta / (2\pi)`, so the factor $`2\pi` disappears and a rotation by $`m`
contributes the phase $`e^{i n m}`.

## Main results

* {forward}`Real.integral_exp_mul_cos_sub_mul_fourier` — the Fourier coefficients
  $`\int e^{\kappa \cos (\theta - m)} e^{i n \theta} \, d\theta / (2\pi) = e^{i n m} I_{|n|}(\kappa)`
  for integer $`n`.
* {forward}`Real.integral_exp_mul_cos_sub` — its order-zero case
  $`\int e^{\kappa \cos (\theta - m)} \, d\theta / (2\pi) = I_0(\kappa)`, the von Mises normalizer.
-/

public section

open MeasureTheory AddCircle
open scoped Real

namespace Real

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- *The Fourier coefficients of $`e^{\kappa \cos (\theta - m)}` on the circle.* Against the Haar
probability measure on {lean}`AddCircle (2 * π)`,
$`\int e^{\kappa \cos (\theta - m)} e^{i n \theta} \, d\theta / (2\pi) = e^{i n m} I_{|n|}(\kappa)`
for every integer {lean}`n`, location {lean}`m` and real {lean}`κ`. -/
theorem integral_exp_mul_cos_sub_mul_fourier (m : AddCircle (2 * π)) (κ : ℝ) (n : ℤ) :
    ∫ θ, (exp (κ * cos_periodic.lift (θ - m)) : ℂ) * AddCircle.fourier n θ ∂haarAddCircle =
      AddCircle.fourier n m * besselI n.natAbs κ := by
  -- Rotate the angle by `m`, then unfold one period `[-π, π]` of the circle.
  rw [← integral_add_right_eq_self _ m]
  simp only [add_sub_cancel_right, AddCircle.fourier_apply, smul_add, toCircle_add, Circle.coe_mul,
    ← mul_assoc]
  rw [integral_mul_const, integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ (-π),
    show -π + 2 * π = π by ring]
  have h : ∫ x in -π..π, (exp (κ * cos_periodic.lift (x : AddCircle (2 * π))) : ℂ) *
      (toCircle (n • (x : AddCircle (2 * π))) : ℂ) = 2 * π * besselI n.natAbs κ := by
    rw [← integral_exp_mul_cos_mul_cexp κ n]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Function.Periodic.lift_coe, AddCircle.fourier_coe_apply']
    congr 2
    push_cast
    field_simp
  rw [h, Complex.real_smul]
  push_cast
  field_simp

/-- *The circle integral of $`I_0`.* Against the Haar probability measure on
{lean}`AddCircle (2 * π)`, $`\int e^{\kappa \cos (\theta - m)} \, d\theta / (2\pi) = I_0(\kappa)`
for every location {lean}`m` and real {lean}`κ`. -/
theorem integral_exp_mul_cos_sub (m : AddCircle (2 * π)) (κ : ℝ) :
    ∫ θ, exp (κ * cos_periodic.lift (θ - m)) ∂haarAddCircle = besselI 0 κ := by
  have h := integral_exp_mul_cos_sub_mul_fourier m κ 0
  simp only [AddCircle.fourier_zero, mul_one, one_mul, Int.natAbs_zero,
    Nat.cast_zero, integral_complex_ofReal] at h
  exact_mod_cast h

end Real
