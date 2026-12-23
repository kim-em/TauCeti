/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.VariationMeasure
public import TauCeti.Analysis.BoundedVariation.FrontierCriterion
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Lebesgue.PositiveDensity
import TauCeti.MeasureTheory.Measure.Haar.Hausdorff.Frontier
import scripts.DocRoles

set_option doc.verso true

/-!
# The frontier bound for the weighted perimeter, and the Gaussian perimeter of a ball

For a $`C^1` weight $`W` with measure $`\mu = e^{-W} \cdot \operatorname{volume}`, the
codimension-one measure is $`\mu^{n-1} = e^{-W} \cdot \mu\mathrm{HE}[n - 1]`. In dimension
$`n \ge 2`, every set $`s`, measurable or not, has
$`P_{\mu}(s; \Omega) \le \mu^{n-1}(\partial s \cap \Omega)` in every open set $`\Omega`
({forward}`TauCeti.weightedPerimeter_le_setLIntegral_frontier_inter`). If the right side is finite,
the frontier has locally finite $`\mu\mathrm{HE}[n - 1]` measure
({name}`TauCeti.measure_inter_ne_top_of_setLIntegral_ne_top`), so $`s` agrees with its interior
almost everywhere in $`\Omega`
({name}`TauCeti.ae_eq_interior_of_forall_isCompact_hausdorffMeasure_frontier_inter_ne_top`), and the
interior has locally finite perimeter
({name}`TauCeti.exists_perimeter_interior_ne_top_of_euclideanHausdorffMeasure_frontier_inter_ne_top`).
Then $`P_{\mu}(s; \Omega) = \int e^{-W} \, d|D 1_s|`
({name}`TauCeti.weightedVariation_eq_lintegral_variationMeasure`), and the layer-cake formula
compares both sides on the open superlevel sets of $`e^{-W}`, where the Euclidean frontier bound
{name}`TauCeti.perimeter_le_euclideanHausdorffMeasure_frontier_inter` applies.

The perimeter measure $`|D 1_s|` lives on the frontier of $`s`
({name}`TauCeti.variationMeasure_indicator_compl_frontier_eq_zero`). So if $`e^{-W}` takes a
constant value $`a` on the frontier of a null-measurable set $`s` in $`\Omega`, then
$`P_{\mu}(s; \Omega) = a P(s; \Omega)`
({forward}`TauCeti.weightedPerimeter_eq_ofReal_mul_perimeter`), and if $`e^{-W} \le a` there, then
$`P_{\mu}(s; \Omega) \le a P(s; \Omega)`
({forward}`TauCeti.weightedPerimeter_le_ofReal_mul_perimeter`), in every dimension; so a set of
finite perimeter with bounded frontier has finite weighted perimeter. The Gaussian density is
constant on spheres about the origin, which gives the Gaussian perimeter of a ball in every
dimension $`n`: $`P_{\gamma}(B(0, r)) = (2\pi)^{-n/2} e^{-r^2/2} n \omega_n r^{n-1}` with
$`\omega_n` the volume of the unit ball ({forward}`TauCeti.gaussianPerimeter_ball`).

## References

* E. Milman, J. Neeman, _The Gaussian double-bubble and multi-bubble conjectures_, Ann. of Math.
  (2022).
* A. Cianchi, N. Fusco, F. Maggi, A. Pratelli, _On the isoperimetric deficit in Gauss space_,
  Amer. J. Math. (2011).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Module Metric Filter
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : E → ℝ} {Ω : Opens E} {s : Set E}

/-- *The frontier bound for the weighted perimeter.* For a $`C^1` weight {lean}`W`, in dimension
$`n \ge 2`, every set {lean}`s`, measurable or not, has
$`P_{\mu}(s; \Omega) \le \int_{\partial s \cap \Omega} e^{-W} \, dH^{n-1}` in every open set
{lean}`Ω`. -/
theorem weightedPerimeter_le_setLIntegral_frontier_inter (hW : ContDiff ℝ 1 W)
    (hn : 2 ≤ finrank ℝ E) (Ω : Opens E) (s : Set E) :
    weightedPerimeter W Ω s ≤
      ∫⁻ x in frontier s ∩ Ω, ENNReal.ofReal (Real.exp (-W x)) ∂μHE[finrank ℝ E - 1] := by
  by_cases hI : ∫⁻ x in frontier s ∩ Ω, ENNReal.ofReal (Real.exp (-W x))
      ∂μHE[finrank ℝ E - 1] = ∞
  · rw [hI]
    exact le_top
  have hρ : Continuous fun x : E => Real.exp (-W x) := hW.continuous.neg.rexp
  have hK (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :=
    measure_inter_ne_top_of_setLIntegral_ne_top hρ hK (fun x _ => Real.exp_pos (-W x)) hKΩ hI
  -- The frontier is Lebesgue-null in `Ω`, so `s` agrees with its interior almost everywhere there.
  have hH (K : Set E) (hK' : IsCompact K) (hKΩ : K ⊆ Ω) :
      μH[((finrank ℝ E - 1 : ℕ) : ℝ)] (frontier s ∩ K) ≠ ∞ :=
    (Measure.euclideanHausdorffMeasure_lt_top_iff.1 (lt_top_iff_ne_top.2 (hK K hK' hKΩ))).ne
  rw [weightedPerimeter_congr_ae
    (ae_eq_interior_of_forall_isCompact_hausdorffMeasure_frontier_inter_ne_top volume (by omega)
      hH)]
  set t := interior s
  have hu : LocallyIntegrableOn (t.indicator (1 : E → ℝ)) Ω :=
    ((locallyIntegrable_const 1).indicator isOpen_interior.measurableSet).locallyIntegrableOn _
  have hfin (K : Set E) (hK' : IsCompact K) (hKΩ : K ⊆ Ω) :
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U (t.indicator 1) ≠ ∞ := by
    simpa only [perimeter_def] using
      exists_perimeter_interior_ne_top_of_euclideanHausdorffMeasure_frontier_inter_ne_top
        (μ := volume) hK hK' hKΩ
  rw [weightedPerimeter_def, weightedVariation_eq_lintegral_variationMeasure hW hu hfin,
    lintegral_eq_lintegral_meas_lt _ (.of_forall fun _ => (Real.exp_pos _).le)
      (hρ.comp continuous_subtypeVal).measurable.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (.of_forall fun _ => (Real.exp_pos _).le)
      hρ.measurable.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun r _ => ?_
  -- Both sides are compared on the open superlevel set `U = {e^{−W} > r} ∩ Ω`.
  let U : Opens E := ⟨{y | r < Real.exp (-W y)} ∩ Ω,
    (isOpen_lt continuous_const hρ).inter Ω.isOpen⟩
  have hpre : {x : Ω | r < Real.exp (-W x)} = (↑) ⁻¹' (U : Set E) := by
    ext x
    simp [U]
  rw [hpre, variationMeasure_preimage_coe hu hfin (show U ≤ Ω from fun _ hx => hx.2),
    ← perimeter_def, Measure.restrict_apply (isOpen_lt continuous_const hρ).measurableSet]
  refine (perimeter_le_euclideanHausdorffMeasure_frontier_inter hn U t).trans
    (measure_mono fun x hx => ?_)
  exact ⟨hx.2.1, frontier_interior_subset hx.1, hx.2.2⟩

/-- *The perimeter measure lives on the frontier.* For a $`C^1` weight {lean}`W` and a set {lean}`s`
null-measurable in {lean}`Ω`, either {lean}`s` has infinite perimeter in {lean}`Ω`, infinite
weighted perimeter and frontier meeting {lean}`Ω`, or $`P_{\mu}(s; \Omega) = \int e^{-W} \, d\nu`
for a measure $`\nu` on {lean}`Ω` of total mass $`P(s; \Omega)` carried by $`\partial s`. -/
private theorem weightedPerimeter_eq_top_or_eq_lintegral (hW : ContDiff ℝ 1 W)
    (hs : NullMeasurableSet s (volume.restrict Ω)) :
    (perimeter volume Ω s = ∞ ∧ weightedPerimeter W Ω s = ∞ ∧ (frontier s ∩ Ω).Nonempty) ∨
      ∃ ν : Measure Ω, ν univ = perimeter volume Ω s ∧ (∀ᵐ x : Ω ∂ν, ↑x ∈ frontier s) ∧
        weightedPerimeter W Ω s = ∫⁻ x, ENNReal.ofReal (Real.exp (-W x)) ∂ν := by
  have hu : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω :=
    locallyIntegrableOn_indicator_const hs 1
  by_cases hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U (s.indicator 1) ≠ ∞
  · refine .inr ⟨variationMeasure volume Ω (s.indicator 1), by
      rw [variationMeasure_univ hu hfin, perimeter_def], ?_, by
      rw [weightedPerimeter_def, weightedVariation_eq_lintegral_variationMeasure hW hu hfin]⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (variationMeasure_indicator_compl_frontier_eq_zero (μ := volume) (Ω := Ω) (s := s))]
      with x hx
    exact not_not.1 hx
  -- Without locally finite perimeter both perimeters are infinite.
  have hW' : weightedPerimeter W Ω s = ∞ := by
    by_contra h
    rw [weightedPerimeter_def] at h
    exact hfin (exists_totalVariationOn_ne_top_of_weightedVariation_ne_top hW hu h)
  have hP : perimeter volume Ω s = ∞ := by
    by_contra h
    rw [perimeter_def] at h
    exact hfin fun K _ hKΩ => ⟨Ω, hKΩ, h⟩
  refine .inl ⟨hP, hW', ?_⟩
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h
  rw [perimeter_eq_zero_of_disjoint_frontier h] at hP
  exact ENNReal.zero_ne_top hP

/-- *A density constant on the frontier.* For a $`C^1` weight {lean}`W` and a set {lean}`s`
null-measurable in {lean}`Ω`, if $`e^{-W}` takes the constant value {lean}`a` on
$`\partial s \cap \Omega`, then $`P_{\mu}(s; \Omega) = a P(s; \Omega)`: the perimeter measure of
{lean}`s` lives on its frontier. -/
theorem weightedPerimeter_eq_ofReal_mul_perimeter (hW : ContDiff ℝ 1 W)
    (hs : NullMeasurableSet s (volume.restrict Ω)) {a : ℝ}
    (ha : ∀ x ∈ frontier s ∩ Ω, Real.exp (-W x) = a) :
    weightedPerimeter W Ω s = ENNReal.ofReal a * perimeter volume Ω s := by
  rcases weightedPerimeter_eq_top_or_eq_lintegral hW hs with ⟨hP, hW', x, hx⟩ | ⟨ν, hν, hfr, hW'⟩
  · rw [hW', hP, ENNReal.mul_top (by simpa [← ha x hx] using Real.exp_pos (-W x))]
  rw [hW', ← hν, ← lintegral_const]
  refine lintegral_congr_ae ?_
  filter_upwards [hfr] with x hx
  rw [ha x ⟨hx, x.property⟩]

/-- *A density bounded on the frontier.* For a $`C^1` weight {lean}`W` and a set {lean}`s`
null-measurable in {lean}`Ω`, if $`e^{-W} \le a` on $`\partial s \cap \Omega`, then
$`P_{\mu}(s; \Omega) \le a P(s; \Omega)`: the perimeter measure of {lean}`s` lives on its frontier.
In particular a set of finite perimeter with bounded frontier has finite weighted perimeter, in
every dimension. -/
theorem weightedPerimeter_le_ofReal_mul_perimeter (hW : ContDiff ℝ 1 W)
    (hs : NullMeasurableSet s (volume.restrict Ω)) {a : ℝ}
    (ha : ∀ x ∈ frontier s ∩ Ω, Real.exp (-W x) ≤ a) :
    weightedPerimeter W Ω s ≤ ENNReal.ofReal a * perimeter volume Ω s := by
  rcases weightedPerimeter_eq_top_or_eq_lintegral hW hs with ⟨hP, -, x, hx⟩ | ⟨ν, hν, hfr, hW'⟩
  · rw [hP, ENNReal.mul_top (ENNReal.ofReal_pos.2 ((Real.exp_pos _).trans_le (ha x hx))).ne']
    exact le_top
  rw [hW', ← hν, ← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [hfr] with x hx
  exact ENNReal.ofReal_le_ofReal (ha x ⟨hx, x.property⟩)

/-- *The Gaussian perimeter of a ball.* For $`r > 0`, the ball of radius {lean}`r` about the origin
has Gaussian perimeter $`(2\pi)^{-n/2} e^{-r^2/2} n \omega_n r^{n-1}`, where $`\omega_n` is the
volume of the unit ball. -/
theorem gaussianPerimeter_ball {r : ℝ} (hr : 0 < r) :
    gaussianPerimeter (ball (0 : E) r) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-(r ^ 2 / 2))) *
        (finrank ℝ E * ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * volume (ball (0 : E) 1)) := by
  rw [gaussianPerimeter_def, weightedPerimeter_eq_ofReal_mul_perimeter contDiff_gaussianWeight
    measurableSet_ball.nullMeasurableSet fun x hx => exp_neg_gaussianWeight_of_norm_eq ?_,
    perimeter_ball hr]
  simpa using frontier_ball_subset_sphere hx.1

end TauCeti
