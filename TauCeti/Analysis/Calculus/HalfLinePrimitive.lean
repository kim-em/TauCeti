/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The primitive of a function on the nonnegative half-line

Given $`f : \mathbb{R} \to E` with values in a real normed space, this file constructs
{forward}`TauCeti.halfLinePrimitive` applied to $`f`, the primitive $`t \mapsto \int_0^t f` of $`f`
on $`[0, \infty)`. To make the function total on $`\mathbb{R}`, the integrand is composed with
$`\max \cdot 0`, so on $`[0, \infty)` the value is the ordinary integral $`\int_0^t f`. When $`E` is
complete, the value on $`(-\infty, 0]` is the linear extension $`t \mapsto t \cdot f 0`.

The construction is generic calculus: it depends only on Mathlib's fundamental theorem of
calculus and on the interval integrability of the {name}`max` extension of a locally integrable
function.

## Main declarations

* {forward}`TauCeti.halfLinePrimitive`: the primitive $`\int_0^t f` of $`f` on the nonnegative
  half-line.
* {forward}`TauCeti.halfLinePrimitive_def`: the unconditional defining equation
  $`\operatorname{halfLinePrimitive}(f, t) = \int_0^t f(\max(x, 0))\,dx`.
* {forward}`TauCeti.halfLinePrimitive_eq_integral_of_nonneg`,
  {forward}`TauCeti.halfLinePrimitive_of_nonpos`: the value of the primitive on each half-line; the
  latter assumes $`E` is complete.
* {forward}`TauCeti.continuous_halfLinePrimitive`: the primitive is continuous on all of
  $`\mathbb{R}` whenever $`f` is locally integrable on $`[0, \infty)`.
* {forward}`TauCeti.hasDerivAt_halfLinePrimitive`, {forward}`TauCeti.deriv_halfLinePrimitive`: when
  $`E` is complete and $`f` is locally integrable on $`[0, \infty)`, the derivative of the primitive
  is $`f(t)` at every nonnegative point $`t` at which $`f` is continuous within $`[0, \infty)`.
-/

public section

open MeasureTheory Set intervalIntegral

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {t : ℝ}

/-- The primitive of {lean}`f` on the nonnegative half-line. The {name}`max` canonically extends the
integrand to negative arguments; on $`[0, \infty)` this is $`\int_0^t f`. -/
noncomputable def halfLinePrimitive (f : ℝ → E) (t : ℝ) : E :=
  ∫ x in (0 : ℝ)..t, f (max x 0)

/-- The unconditional defining equation of {name}`halfLinePrimitive`, usable in downstream files
where the body of the definition is not available. -/
theorem halfLinePrimitive_def (f : ℝ → E) (t : ℝ) :
    halfLinePrimitive f t = ∫ x in (0 : ℝ)..t, f (max x 0) := by rfl

/-- On the nonnegative half-line, {name}`halfLinePrimitive` is the ordinary integral of {lean}`f`
from zero. -/
@[grind =>]
theorem halfLinePrimitive_eq_integral_of_nonneg (ht : 0 ≤ t) :
    halfLinePrimitive f t = ∫ x in (0 : ℝ)..t, f x := by
  rw [halfLinePrimitive_def]
  refine integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le ht] at hx
  simp only [max_eq_left hx.1]

/-- On the nonpositive half-line, {name}`halfLinePrimitive` is the linear extension
$`t \mapsto t \cdot f 0`. -/
theorem halfLinePrimitive_of_nonpos [CompleteSpace E] (ht : t ≤ 0) :
    halfLinePrimitive f t = t • f 0 := by
  rw [halfLinePrimitive_def, integral_congr (g := fun _ ↦ f 0) fun x hx ↦ ?_]
  · simp
  · rw [uIcc_of_ge ht] at hx
    simp only [max_eq_right hx.2]

/-- The value of {lean}`halfLinePrimitive f` at the origin is $`0`. -/
@[simp]
theorem halfLinePrimitive_zero (f : ℝ → E) : halfLinePrimitive f 0 = 0 := by
  simp [halfLinePrimitive_def]

/-- If {lean}`f` is locally integrable on $`[0, \infty)`, then {lean}`halfLinePrimitive f` is
continuous on all of $`\mathbb{R}`; the {name}`max` extension of the integrand makes the primitive
continuous through the origin. -/
theorem continuous_halfLinePrimitive (hf : LocallyIntegrableOn f (Ici 0)) :
    Continuous (halfLinePrimitive f) := by
  unfold halfLinePrimitive
  exact continuous_primitive hf.intervalIntegrable_comp_max 0

/-- If {lean}`f` is locally integrable on $`[0, \infty)` and continuous within $`[0, \infty)` at
$`t \ge 0`, then {lean}`halfLinePrimitive f` has derivative {lean}`f t` at {lean}`t`. The
{name}`max` extension of the integrand makes the derivative at $`t = 0` two-sided. -/
theorem hasDerivAt_halfLinePrimitive [CompleteSpace E] (hf : LocallyIntegrableOn f (Ici 0))
    (hft : ContinuousWithinAt f (Ici 0) t) (ht : 0 ≤ t) :
    HasDerivAt (halfLinePrimitive f) (f t) t := by
  have hint := hf.intervalIntegrable_comp_max
  have hcont : ContinuousAt (fun x ↦ f (max x 0)) t :=
    (continuousWithinAt_univ _ _).1 <|
      hft.comp_of_eq (continuous_id.max continuous_const).continuousWithinAt
        (fun x _ ↦ le_max_right x 0) (max_eq_left ht)
  unfold halfLinePrimitive
  simpa only [max_eq_left ht] using integral_hasDerivAt_right (hint 0 t)
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem (hint (t - 1) (t + 1)).1.1
      (Ioc_mem_nhds (sub_one_lt t) (lt_add_one t))) hcont

/-- If {lean}`f` is locally integrable on $`[0, \infty)` and continuous within $`[0, \infty)` at
$`t \ge 0`, then the derivative of {lean}`halfLinePrimitive f` at {lean}`t` is {lean}`f t`. -/
@[grind =>]
theorem deriv_halfLinePrimitive [CompleteSpace E] (hf : LocallyIntegrableOn f (Ici 0))
    (hft : ContinuousWithinAt f (Ici 0) t) (ht : 0 ≤ t) :
    deriv (halfLinePrimitive f) t = f t :=
  (hasDerivAt_halfLinePrimitive hf hft ht).deriv

end TauCeti

end
