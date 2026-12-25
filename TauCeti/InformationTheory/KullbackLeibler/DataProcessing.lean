/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import scripts.DocRoles

set_option doc.verso true

/-!
# Jensen's inequality for densities of image measures

Let $`\mu \ll \nu` be finite measures on $`X`, let $`g : X \to Y` be measurable, and let $`f` be
convex on $`[0, \infty)` and continuous at $`0` within $`[0, \infty)`. If $`f(d\mu/d\nu)` is
$`\nu`-integrable, then the integral of $`f` of the density of $`\operatorname{map}(g, \mu)` with
respect to $`\operatorname{map}(g, \nu)` is at most the integral of $`f(d\mu/d\nu)`. This is the
data processing inequality for the $`f`-divergence of absolutely continuous finite measures under a
measurable map. The density of the image measures is a conditional expectation of $`d\mu/d\nu`
({name (scope := "Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym")}`MeasureTheory.toReal_rnDeriv_map`),
so the inequality is Jensen's inequality for conditional expectations, through
{name}`ConvexOn.comp_rnDeriv_map_le`.

## Main statements

* {forward}`ConvexOn.integral_comp_rnDeriv_map_le`: the inequality above.
-/

public section

open MeasureTheory Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ} {g : X → Y}

/-- *Data processing inequality* for the integral of a convex function of a density: for finite
measures $`\mu \ll \nu`, a measurable map {lean}`g` and a function {lean}`f` that is convex on
$`[0, \infty)` and continuous at $`0` within $`[0, \infty)`, with $`f(d\mu/d\nu)` integrable,
$`\int f(d(\operatorname{map}(g, \mu))/d(\operatorname{map}(g, \nu))) \, d(\operatorname{map}(g, \nu)) \le \int f(d\mu/d\nu) \, d\nu`.
-/
theorem ConvexOn.integral_comp_rnDeriv_map_le (hf_cvx : ConvexOn ℝ (Ici 0) f) (hμν : μ ≪ ν)
    (hg : Measurable g) (hf : StronglyMeasurable f) (hf_cont_at : ContinuousWithinAt f (Ici 0) 0)
    (h_int : Integrable (fun x ↦ f (μ.rnDeriv ν x).toReal) ν) :
    ∫ y, f ((μ.map g).rnDeriv (ν.map g) y).toReal ∂(ν.map g) ≤
      ∫ x, f (μ.rnDeriv ν x).toReal ∂ν := by
  have hmeas : AEStronglyMeasurable (fun y ↦ f ((μ.map g).rnDeriv (ν.map g) y).toReal)
      (ν.map g) :=
    StronglyMeasurable.aestronglyMeasurable (by fun_prop)
  rw [integral_map hg.aemeasurable hmeas]
  conv_rhs => rw [← integral_condExp hg.comap_le]
  exact integral_mono_ae ((integrable_map_measure hmeas hg.aemeasurable).mp
      (hf_cvx.integrable_comp_rnDeriv_map hμν hg hf hf_cont_at h_int)) integrable_condExp
    (hf_cvx.comp_rnDeriv_map_le hμν hg hf hf_cont_at h_int)
