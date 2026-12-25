/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Average
import scripts.DocRoles

set_option doc.verso true

/-!
# Power means of nonnegative functions

For a function $`u` with values in $`[0, \infty]` and a real exponent $`p`, the $`p`-th power mean
of $`u` is $`\left(\mathop{{\int\!\!\!\!\!\!-}} u(x)^p \, d\mu(x)\right)^{p^{-1}}`. For every
exponent it is monotone in $`u` ({forward}`TauCeti.laverage_rpow_rpow_inv_mono_ae`). For $`p > 0` it
increases with the exponent ({forward}`TauCeti.laverage_rpow_rpow_inv_le_of_exponent_le`): this is
Jensen's inequality {name}`TauCeti.rpow_laverage_le_laverage_rpow` for the convex power
$`t \mapsto t^{r / p}` applied to $`u^p`. No measurability of $`u` and no finiteness of the measure
is needed; when the measure is zero or infinite, every average vanishes and both sides are zero.

Comparing normalized moments of different orders in this way is how bounds on mean oscillations
at one exponent pass to smaller exponents.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- *Power means are monotone.* If $`u \le v` almost everywhere, then for every real exponent
{lean}`p` the power mean {lean}`(⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹` is at most that of {lean}`v`. For a
negative exponent both powers reverse the order, and for $`p = 0` both sides are $`1`. -/
theorem laverage_rpow_rpow_inv_mono_ae {u v : X → ℝ≥0∞} {p : ℝ} (h : u ≤ᶠ[ae μ] v) :
    (⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹ ≤ (⨍⁻ x, v x ^ p ∂μ) ^ p⁻¹ := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · exact ENNReal.rpow_le_rpow_of_nonpos (laverage_mono_ae <| h.mono fun x hx ↦
      ENNReal.rpow_le_rpow_of_nonpos hx hp.le) (inv_lt_zero.2 hp).le
  · simp
  · exact ENNReal.rpow_le_rpow (laverage_mono_ae <| h.mono fun x hx ↦
      ENNReal.rpow_le_rpow hx hp.le) (inv_nonneg.2 hp.le)

/-- *Power means increase with the exponent.* For $`0 < p \le r`, the {lean}`p`-th power mean
{lean}`(⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹` of a function with values in $`[0, \infty]` is at most its
{lean}`r`-th power mean. -/
theorem laverage_rpow_rpow_inv_le_of_exponent_le {u : X → ℝ≥0∞} {p r : ℝ} (hp : 0 < p)
    (hpr : p ≤ r) : (⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹ ≤ (⨍⁻ x, u x ^ r ∂μ) ^ r⁻¹ := by
  have hr : 0 < r := hp.trans_le hpr
  -- Jensen for `t ↦ t ^ (r / p)`: `(⨍ u ^ p) ^ (r / p) ≤ ⨍ (u ^ p) ^ (r / p) = ⨍ u ^ r`.
  have hJ : (⨍⁻ x, u x ^ p ∂μ) ^ (r / p) ≤ ⨍⁻ x, u x ^ r ∂μ := by
    simpa only [← ENNReal.rpow_mul, mul_div_cancel₀ r hp.ne'] using
      rpow_laverage_le_laverage_rpow (μ := μ) (u := fun x ↦ u x ^ p) ((one_le_div hp).2 hpr)
  calc (⨍⁻ x, u x ^ p ∂μ) ^ p⁻¹ = ((⨍⁻ x, u x ^ p ∂μ) ^ (r / p)) ^ r⁻¹ := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
    _ ≤ (⨍⁻ x, u x ^ r ∂μ) ^ r⁻¹ := ENNReal.rpow_le_rpow hJ (inv_nonneg.2 hr.le)

end TauCeti
