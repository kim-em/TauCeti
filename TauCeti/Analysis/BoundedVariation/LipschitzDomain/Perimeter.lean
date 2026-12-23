/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.FrontierCriterion
import TauCeti.Analysis.Sobolev.LipschitzDomain.EssentialBoundary
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# The perimeter of a Lipschitz domain

Let $`\Omega` be a Lipschitz domain in a finite-dimensional real inner product space $`F` of
dimension $`n \ge 2`, and write $`H^{n-1} = \mu H E[n - 1]` for the normalized
$`(n - 1)`-dimensional Euclidean Hausdorff measure. The perimeter of $`\Omega`, the total variation
of its indicator, is the Hausdorff measure of its topological frontier:

$`P(\Omega; U) = H^{n-1}(\operatorname{frontier}(\Omega) \cap U)` for every open $`U`, and
$`P(\Omega) = H^{n-1}(\operatorname{frontier}(\Omega))`

({forward}`Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier_inter`,
{forward}`Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier`). Neither
boundedness nor a uniform Lipschitz constant is assumed, and for unbounded $`\Omega` both sides may
be infinite. So the surface area of a Lipschitz domain, defined measure-theoretically as its
perimeter, is the Hausdorff area of its boundary, and $`H^{n-1}`-almost every frontier point lies in
the reduced boundary ({forward}`Set.IsLipschitzDomain.frontier_inter_ae_eq_reducedBoundary`). The
frontier has locally finite $`H^{n-1}`-measure
({name}`Set.IsLipschitzDomain.euclideanHausdorffMeasure_frontier_inter_lt_top` in
{module}`TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic`), so a bounded Lipschitz
domain has finite perimeter ({forward}`Set.IsLipschitzDomain.perimeter_lt_top`).

The proof combines three facts, as for convex sets in
{module -checked}`TauCeti.Analysis.BoundedVariation.SurfaceArea`.

* In a boundary chart the frontier is the graph of a Lipschitz function over a ball of the tangent
  space, so its $`H^{n-1}`-measure is finite there
  ({name}`Set.IsLipschitzChartWith.euclideanHausdorffMeasure_frontier_inter_le`). Federer's
  criterion then gives $`\Omega` locally finite perimeter.
* De Giorgi's theorem gives $`P(\Omega; U) = H^{n-1}(\partial^*\Omega)` for the reduced boundary
  $`\partial\cdot\Omega` of $`\Omega` in $`U`, and Federer's theorem says that
  $`\partial\cdot\Omega` and the part in $`U` of the essential boundary $`\partial^e\Omega` agree up
  to an $`H^{n-1}`-null set.
* At a frontier point a chart places, in every small ball, a ball of a fixed proportion of the
  radius inside $`\Omega`; the same holds for the exterior $`(\operatorname{closure}(\Omega))^c`,
  again a Lipschitz domain with the same frontier. So $`\Omega` has neither density zero nor density
  one there, and $`\partial^e\Omega = \operatorname{frontier}(\Omega)`
  ({name}`Set.IsLipschitzDomain.essentialBoundary_eq_frontier` in
  {module}`TauCeti.Analysis.Sobolev.LipschitzDomain.EssentialBoundary`).

## Main results

* {forward}`Set.IsLipschitzDomain.exists_opens_totalVariationOn_indicator_ne_top`: a Lipschitz
  domain has locally finite perimeter.
* {forward}`Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier_inter`:
  $`P(\Omega; U) = H^{n-1}(\operatorname{frontier}(\Omega) \cap U)`.
* {forward}`Set.IsLipschitzDomain.perimeter_eq_euclideanHausdorffMeasure_frontier`:
  $`P(\Omega) = H^{n-1}(\operatorname{frontier}(\Omega))`.
* {forward}`Set.IsLipschitzDomain.frontier_inter_ae_eq_reducedBoundary`: up to an $`H^{n-1}`-null
  set, the frontier is the reduced boundary.
* {forward}`Set.IsLipschitzDomain.perimeter_lt_top`: a bounded Lipschitz domain has finite
  perimeter.

## References

* G. Anzellotti, M. Giaquinta, _BV functions and traces_, Rend. Sem. Mat. Univ. Padova *60*
  (1978), Proposition 3.
* F. Maggi, _Sets of Finite Perimeter and Geometric Variational Problems_, Cambridge University
  Press, 2012, Theorem 15.9 and Theorem 16.2.
* L. C. Evans and R. F. Gariepy, _Measure Theory and Fine Properties of Functions_, revised
  edition, §5.8 and §5.11.
-/

public section

open MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Set.IsLipschitzDomain

section Perimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {Ω : Set F}

/-- *Lipschitz domains have locally finite perimeter.* Every compact set {lean}`K` lies in an open
set $`V` in which a Lipschitz domain {lean}`Ω` has finite perimeter,
$`\operatorname{totalVariationOn}(\mu, V, \operatorname{indicator}(\Omega, 1)) \ne \infty`. -/
theorem exists_opens_totalVariationOn_indicator_ne_top (hΩ : Ω.IsLipschitzDomain E) {K : Set F}
    (hK : IsCompact K) :
    ∃ V : Opens F, K ⊆ (V : Set F) ∧ totalVariationOn μ V (Ω.indicator 1) ≠ ∞ := by
  simpa only [perimeter_def] using
    exists_perimeter_ne_top_of_euclideanHausdorffMeasure_frontier_inter_ne_top (Ω := ⊤)
      (fun L hL _ ↦ (hΩ.euclideanHausdorffMeasure_frontier_inter_lt_top hL).ne) hK
      (subset_univ K)

/-- *Almost every frontier point of a Lipschitz domain is a reduced-boundary point.* In dimension
$`n \ge 2`, for every open {lean}`U` the part in {lean}`U` of the frontier of a Lipschitz domain
{lean}`Ω` and the reduced boundary of {lean}`Ω` in {lean}`U` agree up to an $`H^{n-1}`-null set. -/
theorem frontier_inter_ae_eq_reducedBoundary (hn : 2 ≤ finrank ℝ F) (hΩ : Ω.IsLipschitzDomain E)
    (U : Opens F) :
    (frontier Ω ∩ U : Set F) =ᵐ[μHE[finrank ℝ F - 1]] reducedBoundary μ U Ω := by
  simpa only [hΩ.essentialBoundary_eq_frontier] using
    essentialBoundary_inter_ae_eq_reducedBoundary hn
      (locallyIntegrableOn_indicator_const (μ := μ)
        hΩ.isOpen.measurableSet.nullMeasurableSet 1)
      fun _ hK _ ↦ hΩ.exists_opens_totalVariationOn_indicator_ne_top hK

/-- *The perimeter of a Lipschitz domain is the Hausdorff measure of its frontier.* In dimension
$`n \ge 2`, a Lipschitz domain {lean}`Ω` has
$`P(\Omega; U) = H^{n-1}(\operatorname{frontier}(\Omega) \cap U)` in every open set {lean}`U`. No
boundedness of {lean}`Ω` is needed. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier_inter (hn : 2 ≤ finrank ℝ F)
    (hΩ : Ω.IsLipschitzDomain E) (U : Opens F) :
    perimeter volume U Ω = μHE[finrank ℝ F - 1] (frontier Ω ∩ U) := by
  rw [perimeter_eq_euclideanHausdorffMeasure_reducedBoundary hn
      (locallyIntegrableOn_indicator_const hΩ.isOpen.measurableSet.nullMeasurableSet 1)
      fun _ hK _ ↦ hΩ.exists_opens_totalVariationOn_indicator_ne_top hK,
    ← measure_congr (hΩ.frontier_inter_ae_eq_reducedBoundary hn U)]

/-- *The perimeter of a Lipschitz domain is the Hausdorff measure of its frontier.* In dimension
$`n \ge 2`, a Lipschitz domain {lean}`Ω` has
$`P(\Omega) = H^{n-1}(\operatorname{frontier}(\Omega))`: its surface area, defined as its perimeter,
is the Hausdorff area of its boundary. For unbounded {lean}`Ω` both sides may be infinite. -/
theorem perimeter_eq_euclideanHausdorffMeasure_frontier (hn : 2 ≤ finrank ℝ F)
    (hΩ : Ω.IsLipschitzDomain E) : perimeter volume ⊤ Ω = μHE[finrank ℝ F - 1] (frontier Ω) := by
  simpa using hΩ.perimeter_eq_euclideanHausdorffMeasure_frontier_inter hn ⊤

/-- *A bounded Lipschitz domain has finite perimeter*, with respect to every additive Haar
measure. -/
theorem perimeter_lt_top (hΩ : Ω.IsLipschitzDomain E) (hb : Bornology.IsBounded Ω) :
    perimeter μ ⊤ Ω < ∞ := by
  refine (perimeter_le_mul_hausdorffMeasure_frontier_inter μ ⊤ Ω).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ?_)
  simpa using Measure.euclideanHausdorffMeasure_lt_top_iff.1
    (hΩ.euclideanHausdorffMeasure_frontier_lt_top hb)

end Perimeter

end Set.IsLipschitzDomain
