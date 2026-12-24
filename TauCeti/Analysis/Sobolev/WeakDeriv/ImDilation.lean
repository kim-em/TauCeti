/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
public import TauCeti.Analysis.Complex.ImDilation
import TauCeti.Analysis.Sobolev.WeakDeriv.AddHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak chain rule for dilations of the imaginary part

For $`c \ne 0`, the dilation {forward}`TauCeti.imDilation` $`c`, $`x + iy \mapsto x + i c y` of the
plane is a linear isomorphism that multiplies Lebesgue measure by $`|c|`. If $`g` has weak
derivative $`Dg` on an open set $`V`, then
{forward_lean (ns := TauCeti.HasWeakFDerivOn)}`g ∘ imDilation c` has weak derivative
$`z \mapsto Dg(\operatorname{imDilation}(c, z)) \circ \operatorname{imDilation}(c)` (a composition
of continuous linear maps) on every open set that
{forward_lean (ns := TauCeti.HasWeakFDerivOn)}`imDilation c` maps into $`V`.

The proof rescales Lebesgue measure by $`|c^{-1}|`, which preserves weak derivatives and makes the
dilation measure-preserving, and then applies
{name}`TauCeti.HasWeakFDerivOn.comp_measurePreserving`.

## Main declarations

* {forward}`TauCeti.HasWeakFDerivOn.comp_imDilation`: the weak chain rule for
  {forward_lean (ns := TauCeti.HasWeakFDerivOn)}`imDilation c`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped ENNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The weak chain rule for a dilation of the imaginary part: if {lean}`g` has weak derivative
{lean}`Dg` on {lean}`V`, then $`g \circ \sigma` has weak derivative
$`z \mapsto Dg(\sigma(z)) \circ \sigma` on every open set that $`\sigma` maps into {lean}`V`, for
{forward_lean}`σ = imDilation c`, $`c \ne 0`. -/
theorem HasWeakFDerivOn.comp_imDilation {c : ℝ} (hc : c ≠ 0) {U V : Opens ℂ}
    {g : ℂ → F} {Dg : ℂ → ℂ →L[ℝ] F} (hg : HasWeakFDerivOn volume V g Dg)
    (hUV : MapsTo (imDilation c) U V) :
    HasWeakFDerivOn volume U (fun z => g (imDilation c z))
      fun z => (Dg (imDilation c z)).comp (imDilation c) := by
  have := hg.completeSpace
  set a : ℝ≥0∞ := ENNReal.ofReal |c⁻¹|
  have ha0 : a ≠ 0 := by simp [a, hc]
  have hatop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have : (a • (volume : Measure ℂ)).IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul _ ha0 hatop
  -- Scaling the measure by a finite constant preserves weak derivatives.
  have hga : HasWeakFDerivOn (a • volume) V g Dg := hg.smul_measure hatop
  have hΦ : MeasurePreserving (imDilation c) volume (a • volume) :=
    ⟨(imDilation c).continuous.measurable, map_imDilation_volume hc⟩
  have h := hga.comp_measurePreserving hΦ
    (imDilation c).lipschitzWith.locallyLipschitz.locallyLipschitzOn hUV
  simpa [Function.comp_def, ContinuousLinearMap.fderiv] using h

end TauCeti
