/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.ReducedBoundary
public import TauCeti.Analysis.BoundedVariation.Convex
import Mathlib.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# The weighted perimeter of a convex set

For a $`C^1` weight $`W` with measure $`\mu = e^{-W} \cdot \operatorname{volume}`, in dimension
$`n \ge 2`, a convex set $`C` with nonempty interior, bounded or not, has weighted perimeter
$`P_\mu(C; \Omega) = \int_{\partial C \cap \Omega} e^{-W} \, d\mathcal{H}^{n-1} = \mu^{n-1}(\partial C \cap \Omega)`
in every open set $`\Omega` ({forward}`Convex.weightedPerimeter_eq_setLIntegral_frontier_inter`); in
particular this holds for every open convex set
({forward}`IsOpen.weightedPerimeter_eq_setLIntegral_frontier_inter_of_convex`), and for the Gaussian
perimeter ({forward}`Convex.gaussianPerimeter_eq_setLIntegral_frontier`).

The proof proceeds as follows: a convex set has locally finite Euclidean perimeter
({name}`Convex.exists_opens_totalVariationOn_indicator_ne_top`). The weighted perimeter is then the
weighted Hausdorff measure of the essential boundary
({name}`TauCeti.weightedPerimeter_eq_lintegral_essentialBoundary_inter`), and the essential boundary
of a convex set with nonempty interior is its frontier
({name}`Convex.essentialBoundary_eq_frontier`).

## References

* E. Milman, J. Neeman, _The Gaussian double-bubble and multi-bubble conjectures_, Ann. of Math.
  (2022).
* A. Cianchi, N. Fusco, F. Maggi, A. Pratelli, _On the isoperimetric deficit in Gauss space_,
  Amer. J. Math. (2011).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Module Metric
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : E → ℝ} {C : Set E}

/-- *The weighted perimeter of a convex set.* For a $`C^1` weight {lean}`W`, in dimension
$`n \ge 2`, a convex set {lean}`C` with nonempty interior, bounded or not, has
$`P_\mu(C; \Omega) = \int_{\partial C \cap \Omega} e^{-W} \, dH^{n-1}` in every open set {lean}`Ω`.
-/
theorem _root_.Convex.weightedPerimeter_eq_setLIntegral_frontier_inter (hW : ContDiff ℝ 1 W)
    (hn : 2 ≤ finrank ℝ E) (hC : Convex ℝ C) (hCi : (interior C).Nonempty) (Ω : Opens E) :
    weightedPerimeter W Ω C =
      ∫⁻ x in frontier C ∩ Ω, ENNReal.ofReal (Real.exp (-W x)) ∂μHE[finrank ℝ E - 1] := by
  have hu : LocallyIntegrableOn (C.indicator (1 : E → ℝ)) Ω volume :=
    locallyIntegrableOn_indicator_const
      ((hC.nullMeasurableSet (μ := volume)).mono Measure.restrict_le_self) 1
  rw [weightedPerimeter_eq_lintegral_essentialBoundary_inter hW hn hu
      fun _ hK _ => hC.exists_opens_totalVariationOn_indicator_ne_top hK.isBounded,
    hC.essentialBoundary_eq_frontier hCi]

/-- *The weighted perimeter of an open convex set.* For a $`C^1` weight {lean}`W`, in dimension
$`n \ge 2`, every open convex set {lean}`C`, bounded or not and possibly empty, has
$`P_\mu(C; \Omega) = \int_{\partial C \cap \Omega} e^{-W} \, dH^{n-1}` in every open set {lean}`Ω`.
-/
theorem _root_.IsOpen.weightedPerimeter_eq_setLIntegral_frontier_inter_of_convex
    (hW : ContDiff ℝ 1 W) (hn : 2 ≤ finrank ℝ E) (hCo : IsOpen C) (hC : Convex ℝ C)
    (Ω : Opens E) :
    weightedPerimeter W Ω C =
      ∫⁻ x in frontier C ∩ Ω, ENNReal.ofReal (Real.exp (-W x)) ∂μHE[finrank ℝ E - 1] := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [weightedPerimeter_empty]
  · exact hC.weightedPerimeter_eq_setLIntegral_frontier_inter hW hn (by rwa [hCo.interior_eq]) Ω

/-- *The Gaussian perimeter of a convex set.* In dimension $`n \ge 2`, a convex set {lean}`C` with
nonempty interior, bounded or not, has Gaussian perimeter
$`P_\gamma(C) = \int_{\partial C} e^{-W} \, dH^{n-1}` for the Gaussian weight $`W`, that is
$`\gamma^{n-1}(\partial C)`. -/
theorem _root_.Convex.gaussianPerimeter_eq_setLIntegral_frontier (hn : 2 ≤ finrank ℝ E)
    (hC : Convex ℝ C) (hCi : (interior C).Nonempty) :
    gaussianPerimeter C =
      ∫⁻ x in frontier C, ENNReal.ofReal (Real.exp (-gaussianWeight E x))
        ∂μHE[finrank ℝ E - 1] := by
  rw [gaussianPerimeter_def,
    hC.weightedPerimeter_eq_setLIntegral_frontier_inter contDiff_gaussianWeight hn hCi ⊤]
  simp

end TauCeti
