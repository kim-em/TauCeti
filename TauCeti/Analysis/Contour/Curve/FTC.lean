/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Contour.Curve.Integrability
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental theorem of calculus along a piecewise-$`C^1` curve

If $`F` has derivative $`f` at every point of a set $`U \subseteq \mathbb{C}` on which $`f` is
continuous, then the contour integral $`\int_a^b \gamma'(t) \cdot f(\gamma(t))\,dt` along a
piecewise-$`C^1` curve $`\gamma` in $`U` is the endpoint difference $`F(\gamma(b)) - F(\gamma(a))`.
A piecewise-$`C^1` curve is differentiable off a countable set of parameters, so this is Mathlib's
fundamental theorem of calculus with a countable exceptional set,
{name}`MeasureTheory.integral_eq_of_hasDerivAt_off_countable`, applied to $`F \circ \gamma`.
For curves differentiable at every interior point, see
{name (scope := "TauCeti.Analysis.Contour.ArcFTC")}`TauCeti.Contour.integral_deriv_smul_comp_eq_sub_of_hasDerivAt`.

## Main results

* {forward}`TauCeti.Contour.intervalIntegral_deriv_smul_eq_sub_of_hasDerivAt`: the fundamental
  theorem of calculus along a piecewise-$`C^1` curve.
-/

public section

namespace TauCeti.Contour

open Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set ℂ} {f : ℂ → E}

/-- *The fundamental theorem of calculus along a piecewise-$`C^1` curve.* If {lean}`F` has
derivative {lean}`f` on a set {lean}`U` containing a piecewise-$`C^1` curve {lean}`γ`, and {lean}`f`
is continuous on {lean}`U`, then the contour integral $`\int_a^b \gamma'(t) \cdot f(\gamma(t))\,dt`
is {lean}`F (γ b) - F (γ a)`. -/
theorem intervalIntegral_deriv_smul_eq_sub_of_hasDerivAt [CompleteSpace E] {F : ℂ → E}
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b) (hγU : MapsTo γ (uIcc a b) U)
    (hf : ContinuousOn f U) (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    ∫ t in a..b, deriv γ t • f (γ t) = F (γ b) - F (γ a) := by
  obtain ⟨P, hP, hPd⟩ := hγ.exists_countable_differentiableAt
  refine integral_eq_of_hasDerivAt_off_countable (fun t => F (γ t)) _ hP ?_ (fun t ht => ?_)
    (hγ.absolutelyContinuousOnInterval.intervalIntegrable_deriv_smul_comp_of_mapsTo hf hγU)
  · exact fun t ht => (hF _ (hγU ht)).continuousAt.comp_continuousWithinAt (hγ.continuousOn t ht)
  · have htu : t ∈ uIcc a b := by
      rw [← Icc_min_max]
      exact Ioo_subset_Icc_self ht.1
    exact (hF _ (hγU htu)).scomp t (hPd t ht).hasDerivAt

end TauCeti.Contour
