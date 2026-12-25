/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrating sliding-window integrals on the line

For $`f : \mathbb{R} \to \mathbb{R}\ge0\infty` and $`h : \mathbb{R}`, integrating the window
integrals $`\int^-_{r \in \operatorname{Ioc}(t, t + h)} f(r)` over all $`t` gives
$`\operatorname{ENNReal.ofReal}(h) \cdot \int^-_r f(r)`. For $`0 \le h` this is Tonelli's
theorem: the windows $`\operatorname{Ioc}(t, t + h)` of length $`h` cover each point of the line
for a set of $`t` of length $`h`; for $`h < 0` the windows are empty and both sides vanish.
Restricted to the starting points $`t \in \operatorname{Ioc}(a, b - h)`, whose windows lie in
$`\operatorname{Ioc}(a, b)`, this bounds the integrated window integrals by
$`\operatorname{ENNReal.ofReal}(h) \cdot \int^-_{r \in \operatorname{Ioc}(a, b)} f(r)`.

This is the averaging step that turns pointwise bounds of a difference quotient over a window of
length $`h > 0` by $`h^{-1} \cdot \int^-_{r \in \operatorname{Ioc}(t, t + h)} f(r)` into a bound of
its integral by $`\int^- f`.

## Main results

* {forward}`TauCeti.lintegral_setLIntegral_Ioc_add`:
  $`\int^-_t \int^-_{r \in \operatorname{Ioc}(t, t + h)} f(r) =
  \operatorname{ENNReal.ofReal}(h) \cdot \int^-_r f(r)`.
* {forward}`TauCeti.setLIntegral_setLIntegral_Ioc_add_le`: the windows starting in
  $`\operatorname{Ioc}(a, b - h)` give at most
  $`\operatorname{ENNReal.ofReal}(h) \cdot \int^-_{r \in \operatorname{Ioc}(a, b)} f(r)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- Integrating the integrals of {lean}`f` over the sliding windows $`\operatorname{Ioc}(t, t + h)`
over all starting points $`t` gives {lean}`ENNReal.ofReal h` times the integral of {lean}`f`: for
$`0 \le h` this is {lean}`h` times the integral, and for $`h < 0` the windows are empty and both
sides vanish.
-/
theorem lintegral_setLIntegral_Ioc_add {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f) (h : ℝ) :
    ∫⁻ t, ∫⁻ r in Ioc t (t + h), f r = ENNReal.ofReal h * ∫⁻ r, f r := by
  have hmeas : AEMeasurable (Function.uncurry fun t r ↦ (Ioc t (t + h)).indicator f r)
      (volume.prod volume) := by
    have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ q.1 + h} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const h))
    convert hf.comp_snd.indicator hS using 1
    ext ⟨t, r⟩
    simp [indicator, mem_Ioc]
  -- The window `Ioc t (t + h)` contains `r` exactly when `t ∈ Ico (r - h) r`.
  have hswap (t r : ℝ) :
      (Ioc t (t + h)).indicator f r = (Ico (r - h) r).indicator (fun _ ↦ f r) t := by
    grind [indicator]
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  rw [lintegral_lintegral_swap hmeas]
  simp_rw [hswap, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, sub_sub_cancel]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-- Integrating the integrals of {lean}`f` over the sliding windows $`\operatorname{Ioc}(t, t + h)`
that lie in {lean}`Ioc a b`, that is over the starting points $`t \in \operatorname{Ioc}(a, b - h)`,
gives at most {lean}`ENNReal.ofReal h` times the integral of {lean}`f` over {lean}`Ioc a b`. -/
theorem setLIntegral_setLIntegral_Ioc_add_le {f : ℝ → ℝ≥0∞} {a b : ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioc a b))) (h : ℝ) :
    ∫⁻ t in Ioc a (b - h), ∫⁻ r in Ioc t (t + h), f r ≤
      ENNReal.ofReal h * ∫⁻ r in Ioc a b, f r := by
  -- Inside `Ioc a b`, `f` agrees with its extension by zero, to which the global identity applies.
  calc ∫⁻ t in Ioc a (b - h), ∫⁻ r in Ioc t (t + h), f r
      = ∫⁻ t in Ioc a (b - h), ∫⁻ r in Ioc t (t + h), (Ioc a b).indicator f r :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ setLIntegral_congr_fun
          measurableSet_Ioc fun r hr ↦ (indicator_of_mem (by grind) f).symm
    _ ≤ ∫⁻ t, ∫⁻ r in Ioc t (t + h), (Ioc a b).indicator f r := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal h * ∫⁻ r in Ioc a b, f r := by
      rw [lintegral_setLIntegral_Ioc_add ((aemeasurable_indicator_iff measurableSet_Ioc).2 hf),
        lintegral_indicator measurableSet_Ioc]

end TauCeti
