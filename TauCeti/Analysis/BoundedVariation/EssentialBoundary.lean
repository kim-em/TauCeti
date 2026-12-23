/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
import TauCeti.Analysis.BoundedVariation.DeGiorgi
import TauCeti.Analysis.BoundedVariation.LowerDensityEstimates
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# The essential boundary and the reduced boundary

Let $`E` be a finite-dimensional real inner product space of dimension $`n \ge 2` with an additive
Haar measure $`\mu`, and let $`s` be a set of locally finite perimeter in an open set
$`\Omega \subseteq E`. The reduced boundary $`\partial\cdot s` ({name}`TauCeti.reducedBoundary`)
lies in the essential boundary $`\partial^e s` ({name}`TauCeti.essentialBoundary`, see
{name}`TauCeti.reducedBoundary_subset_essentialBoundary`). This file proves *Federer's theorem*: in
$`\Omega` the two differ by an $`H^{n-1}`-null set,

$`H^{n-1}((\partial^e s \cap \Omega) \setminus \partial\cdot s) = 0`

({forward}`TauCeti.euclideanHausdorffMeasure_essentialBoundary_inter_sdiff_reducedBoundary_eq_zero`),
where $`H^{n-1} = \mu_{HE}[n - 1]` is the normalized Euclidean Hausdorff measure. Equivalently,
$`\partial^e s \cap \Omega` and $`\partial\cdot s` agree $`H^{n-1}`-almost everywhere
({forward}`TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary`). Combined with De Giorgi's
theorem $`P(s; \Omega) = H^{n-1}(\partial\cdot s)`
({name}`TauCeti.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary`), this expresses the
perimeter as the measure of the essential boundary,
$`P(s; \Omega) = H^{n-1}(\partial^e s \cap \Omega)`
({forward}`TauCeti.perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter`).

## Proof

At a point $`x` of the essential boundary, the proportion of $`s` in
$`\operatorname{closedBall}(x, r)` tends neither to $`0` nor to $`1` as $`r \to 0^+`. It depends
continuously on $`r`, so for some $`a > 0` both $`s` and its complement fill a proportion at least
$`a` of arbitrarily small balls around $`x`
({name}`TauCeti.exists_pos_frequently_ofReal_mul_measure_closedBall_le`). The relative isoperimetric
inequality in those balls ({name}`TauCeti.min_measure_inter_measure_sdiff_rpow_le_perimeter`) then
gives $`c r^{n - 1} \le P(s; \operatorname{ball}(x, r))` for arbitrarily small $`r`, with $`c > 0`
depending on $`x` ({forward}`TauCeti.exists_pos_frequently_ofReal_mul_pow_le_perimeter_ball`). This
needs no assumption on the perimeter of $`s` beyond null-measurability near $`x`.

So the perimeter measure $`|D\chi_s|` has positive upper $`(n - 1)`-dimensional density at every
point of $`\partial^e s \cap \Omega`
({forward}`TauCeti.exists_pos_frequently_ofReal_mul_pow_le_variationMeasure_closedBall`). Sorting
these points by the size of that density, the density comparison
{name}`MeasureTheory.Measure.mul_hausdorffMeasure_le_measure` bounds the Hausdorff measure of each
part lying off $`\partial\cdot s` by a multiple of its perimeter measure. That vanishes, since the
perimeter measure is carried by the reduced boundary ({name}`TauCeti.ae_mem_reducedBoundary`).

## Main results

* {forward}`TauCeti.exists_pos_frequently_ofReal_mul_pow_le_perimeter_ball`: at a point of the
  essential boundary, $`c r^{n - 1} \le P(s; \operatorname{ball}(x, r))` for some $`c > 0` and
  arbitrarily small $`r > 0`.
* {forward}`TauCeti.exists_pos_frequently_ofReal_mul_pow_le_variationMeasure_closedBall`: the
  perimeter measure has positive upper $`(n - 1)`-dimensional density at every point of
  $`\partial^e s \cap \Omega`.
* {forward}`TauCeti.euclideanHausdorffMeasure_essentialBoundary_inter_sdiff_reducedBoundary_eq_zero`:
  *Federer's theorem*, $`H^{n-1}((\partial^e s \cap \Omega) \setminus \partial\cdot s) = 0`.
* {forward}`TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary`:
  $`\partial^e s \cap \Omega = \partial\cdot s` up to an $`H^{n-1}`-null set.
* {forward}`TauCeti.ae_forall_exists_hasDensityAt`: off an $`H^{n-1}`-null set, countably many sets
  of locally finite perimeter each have density $`0`, $`1/2` or $`1` at every point of $`\Omega`,
  with density $`1/2` exactly on the reduced boundary.
* {forward}`TauCeti.perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter`: the perimeter
  is the measure of the essential boundary, $`P(s; \Omega) = H^{n-1}(\partial^e s \cap \Omega)`.

## References

* F. Maggi, _Sets of Finite Perimeter and Geometric Variational Problems_, Cambridge University
  Press, 2012, Theorem 16.2.
* L. C. Evans and R. F. Gariepy, _Measure Theory and Fine Properties of Functions_, revised
  edition, §5.8, Lemma 5.5.
* L. Ambrosio, N. Fusco and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Theorem 3.61.
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {s : Set E} {x : E}

/-- *Perimeter lower bound at the essential boundary.* In dimension $`n \ge 2`, let {lean}`s` be
null-measurable near a point {lean}`x` of its essential boundary. Then for some $`c > 0` and
arbitrarily small radii $`r > 0`, the perimeter of {lean}`s` in $`\operatorname{ball}(x, r)` is at
least $`c r^{n - 1}`. This follows from the relative isoperimetric inequality, since both {lean}`s`
and its complement fill a fixed proportion of arbitrarily small balls around {lean}`x`. -/
theorem exists_pos_frequently_ofReal_mul_pow_le_perimeter_ball (hn : 2 ≤ finrank ℝ E)
    {U : Set E} (hU : U ∈ 𝓝 x) (hs : NullMeasurableSet s (μ.restrict U))
    (hx : x ∈ essentialBoundary μ s) :
    ∃ c > 0, ∃ᶠ r in 𝓝[>] 0,
      ENNReal.ofReal (c * r ^ (finrank ℝ E - 1)) ≤ perimeter μ ⟨ball x r, isOpen_ball⟩ s := by
  set n := finrank ℝ E
  obtain ⟨a, ha, hfreq⟩ := exists_pos_frequently_ofReal_mul_measure_closedBall_le hx
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  set m := μ.real (ball (0 : E) 1)
  have hm : 0 < m := ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  set K : ℝ := 2 ^ (n + 1) / m ^ (n : ℝ)⁻¹
  have hK : 0 < K := by positivity
  set p : ℝ := 1 - (n : ℝ)⁻¹
  have hp : 0 ≤ p := sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n)))
  have hnp : (n : ℝ) * p = ((n - 1 : ℕ) : ℝ) := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    simp only [p, mul_sub, mul_one, mul_inv_cancel₀ this]
  refine ⟨(a * m) ^ p / K, by positivity,
    (hfreq.and_eventually (Ioo_mem_nhdsGT hε)).mono fun r ⟨⟨h₁, h₂⟩, hr0, hrε⟩ => ?_⟩
  -- Closed and open balls agree up to a null set, so the proportions transfer to `ball x r`.
  have hcb := μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hr0.ne'
  have hlow : ENNReal.ofReal (a * m * r ^ n) ≤ min (μ (s ∩ ball x r)) (μ (ball x r \ s)) := by
    have e : ENNReal.ofReal (a * m * r ^ n) = ENNReal.ofReal a * μ (closedBall x r) := by
      rw [Measure.addHaar_closedBall μ x hr0.le, ← ofReal_measureReal measure_ball_lt_top.ne,
        ← ENNReal.ofReal_mul (pow_nonneg hr0.le n), ← ENNReal.ofReal_mul ha.le]
      congr 1
      ring
    rw [e]
    exact le_min (h₁.trans_eq (measure_congr (EventuallyEqSet.rfl.inter hcb)))
      (h₂.trans_eq (measure_congr (hcb.diff EventuallyEqSet.rfl)))
  -- The relative isoperimetric inequality in `ball x r`.
  have hiso := min_measure_inter_measure_sdiff_rpow_le_perimeter (μ := μ)
    (Ω := ⟨ball x r, isOpen_ball⟩) hn (c := x) (r := r)
    (hs.mono (Measure.restrict_mono ((ball_subset_ball hrε.le).trans hεU) le_rfl)) subset_rfl
  have hpow : ENNReal.ofReal (a * m * r ^ n) ^ p =
      ENNReal.ofReal ((a * m) ^ p * r ^ (n - 1)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp, Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_natCast r n, ← Real.rpow_mul hr0.le, hnp, Real.rpow_natCast]
  have key : ENNReal.ofReal ((a * m) ^ p * r ^ (n - 1)) ≤
      ENNReal.ofReal K * perimeter μ ⟨ball x r, isOpen_ball⟩ s :=
    hpow ▸ (ENNReal.rpow_le_rpow hlow hp).trans hiso
  rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos hK]
  exact ENNReal.div_le_of_le_mul (key.trans_eq (mul_comm _ _))

/-- *The perimeter measure at the essential boundary.* In dimension $`n \ge 2`, for a set {lean}`s`
of locally finite perimeter in an open set {lean}`Ω` and a point $`x \in \Omega` of the essential
boundary of {lean}`s`, the perimeter measure $`|D\chi_s|` has positive upper $`(n - 1)`-dimensional
density at {lean}`x`: for some $`c > 0` and arbitrarily small radii $`r > 0`,
$`c r^{n - 1} \le |D\chi_s|(\operatorname{closedBall}(x, r))`. -/
theorem exists_pos_frequently_ofReal_mul_pow_le_variationMeasure_closedBall
    (hn : 2 ≤ finrank ℝ E) (hu : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (s.indicator 1) ≠ ∞)
    (hxΩ : x ∈ Ω) (hx : x ∈ essentialBoundary μ s) :
    ∃ c > 0, ∃ᶠ r in 𝓝[>] 0, ENNReal.ofReal (c * r ^ (finrank ℝ E - 1)) ≤
      variationMeasure μ Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x r) := by
  obtain ⟨c, hc, hfreq⟩ := exists_pos_frequently_ofReal_mul_pow_le_perimeter_ball hn
    (Ω.isOpen.mem_nhds hxΩ)
    ((aemeasurable_indicator_const_iff (1 : ℝ)).1 hu.aestronglyMeasurable.aemeasurable) hx
  exact ⟨c, hc, (hfreq.and_eventually (eventually_perimeter_ball_le_variationMeasure_closedBall
    hu hfin hxΩ)).mono fun _ h => h.1.trans h.2⟩

/-- *Federer's theorem.* In dimension $`n \ge 2`, for a set {lean}`s` of locally finite perimeter in
an open set {lean}`Ω`, the part of the essential boundary $`\partial^e s` in {lean}`Ω` lying off the
reduced boundary $`\partial\cdot s` is $`H^{n-1}`-null. -/
theorem euclideanHausdorffMeasure_essentialBoundary_inter_sdiff_reducedBoundary_eq_zero
    (hn : 2 ≤ finrank ℝ E) (hu : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (s.indicator 1) ≠ ∞) :
    μHE[finrank ℝ E - 1] ((essentialBoundary μ s ∩ Ω) \ reducedBoundary μ Ω s) = 0 := by
  set n := finrank ℝ E
  set d : ℝ := ((n - 1 : ℕ) : ℝ)
  set lam := variationMeasure μ Ω (s.indicator 1)
  -- The points of `Ω` in the essential boundary but not in the reduced boundary.
  set A : Set Ω := (↑) ⁻¹' (essentialBoundary μ s \ reducedBoundary μ Ω s)
  have hA0 : lam A = 0 := measure_mono_null (t := {y : Ω | ↑y ∉ reducedBoundary μ Ω s})
    (fun _ hy => hy.2) (ae_iff.1 ae_mem_reducedBoundary)
  -- Sort the points of `A` by a lower bound `m⁻¹` on the upper density of `|Dχ_s|`.
  set S : ℕ → Set Ω := fun m => {y | y ∈ A ∧
    ∃ᶠ r in 𝓝[>] 0, (m : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * r) ^ d ≤ lam (closedBall y r)}
  have hS (m : ℕ) : μH[d] (S m) = 0 := by
    have h := Measure.mul_hausdorffMeasure_le_measure lam (d := d) (A := S m) fun _ hy => hy.2
    have hSA : S m ⊆ A := fun _ hy => hy.1
    have h0 : (m : ℝ≥0∞)⁻¹ * μH[d] (S m) = 0 :=
      nonpos_iff_eq_zero.1 (h.trans (measure_mono_null hSA hA0).le)
    simpa using h0
  have hAS : A ⊆ ⋃ m, S m := by
    intro y hy
    obtain ⟨c, hc, hfreq⟩ := exists_pos_frequently_ofReal_mul_pow_le_variationMeasure_closedBall
      hn hu hfin y.property hy.1
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt
      (ENNReal.ofReal_pos.2 (by positivity : 0 < c / 2 ^ (n - 1))).ne'
    simp_rw [Subtype.preimage_closedBall] at hfreq
    exact mem_iUnion.2 ⟨m, hy,
      (Measure.frequently_ofReal_div_mul_rpow_le_measure_closedBall hfreq).mono
        fun r hr => le_trans (by gcongr) hr⟩
  have hA : μH[d] A = 0 := measure_mono_null hAS (measure_iUnion_null hS)
  have himg : ((↑) : Ω → E) '' A = (essentialBoundary μ s ∩ Ω) \ reducedBoundary μ Ω s :=
    (Subtype.image_preimage_coe _ _).trans (by rw [← inter_sdiff_assoc, inter_comm])
  rw [Measure.euclideanHausdorffMeasure_eq_zero_iff, ← himg,
    isometry_subtypeVal.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _))]
  exact hA

/-- *The essential and reduced boundaries agree up to an $`H^{n-1}`-null set.* In dimension
$`n \ge 2`, for a set {lean}`s` of locally finite perimeter in an open set {lean}`Ω`, the part of
the essential boundary $`\partial^e s` in {lean}`Ω` and the reduced boundary $`\partial\cdot s`
agree $`H^{n-1}`-almost everywhere. -/
theorem essentialBoundary_inter_ae_eq_reducedBoundary (hn : 2 ≤ finrank ℝ E)
    (hu : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (s.indicator 1) ≠ ∞) :
    (essentialBoundary μ s ∩ Ω : Set E) =ᵐ[μHE[finrank ℝ E - 1]] reducedBoundary μ Ω s := by
  refine ae_eq_set.2
    ⟨euclideanHausdorffMeasure_essentialBoundary_inter_sdiff_reducedBoundary_eq_zero hn hu hfin, ?_⟩
  rw [sdiff_eq_empty.2 (subset_inter (reducedBoundary_subset_essentialBoundary hn)
    reducedBoundary_subset), measure_empty]

/-- *Densities of sets of locally finite perimeter.* In dimension $`n \ge 2`, for countably many
sets $`s(i)` of locally finite perimeter in an open set {lean}`Ω`, off an $`H^{n-1}`-null set every
$`s(i)` has density $`0`, $`1/2` or $`1` at each point of {lean}`Ω`, and density $`1/2` exactly on
its reduced boundary. -/
theorem ae_forall_exists_hasDensityAt {ι : Type*} [Countable ι]
    {s : ι → Set E} (hn : 2 ≤ finrank ℝ E)
    (hu : ∀ i, LocallyIntegrableOn ((s i).indicator (1 : E → ℝ)) Ω μ)
    (hfin : ∀ i K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U ((s i).indicator 1) ≠ ∞) :
    ∀ᵐ x ∂μHE[finrank ℝ E - 1], x ∈ Ω → ∀ i, ∃ d : ℝ≥0∞, (d = 0 ∨ d = 1 / 2 ∨ d = 1) ∧
      HasDensityAt μ (s i) x d ∧ (d = 1 / 2 ↔ x ∈ reducedBoundary μ Ω (s i)) := by
  have hne : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  have hne1 : (1 / 2 : ℝ≥0∞) ≠ 1 := (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).ne
  filter_upwards [ae_all_iff.2 fun i => essentialBoundary_inter_ae_eq_reducedBoundary hn (hu i)
    (hfin i)] with x hx hxΩ i
  by_cases hr : x ∈ reducedBoundary μ Ω (s i)
  · exact ⟨1 / 2, Or.inr (Or.inl rfl), hasDensityAt_of_mem_reducedBoundary hn hr,
      iff_of_true rfl hr⟩
  · have hb : x ∉ essentialBoundary μ (s i) := fun hb => hr ((hx i).1 ⟨hb, hxΩ⟩)
    simp only [mem_essentialBoundary, not_and_or, not_not, mem_essentialInterior,
      mem_essentialExterior] at hb
    rcases hb with h1 | h0
    · exact ⟨1, Or.inr (Or.inr rfl), h1, iff_of_false hne1.symm hr⟩
    · exact ⟨0, Or.inl rfl, h0, iff_of_false hne.symm hr⟩

/-- *The perimeter is the measure of the essential boundary.* In dimension $`n \ge 2`, a set
{lean}`s` of locally finite perimeter in an open set {lean}`Ω` has
$`P(s; \Omega) = H^{n-1}(\partial^e s \cap \Omega)`. -/
theorem perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter (hn : 2 ≤ finrank ℝ E)
    (hu : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω volume)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U (s.indicator 1) ≠ ∞) :
    perimeter volume Ω s = μHE[finrank ℝ E - 1] (essentialBoundary volume s ∩ Ω) := by
  rw [perimeter_eq_euclideanHausdorffMeasure_reducedBoundary hn hu hfin,
    measure_congr (essentialBoundary_inter_ae_eq_reducedBoundary hn hu hfin)]

end TauCeti
