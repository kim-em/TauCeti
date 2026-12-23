/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Rectifiable
import TauCeti.Geometry.Euclidean.Volume.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced boundary on the line

In dimension one the reduced boundary and the essential boundary agree. Let
$`s \subseteq \mathbb{R}` be null-measurable with locally finite perimeter in an open set $`\Omega`.
Then $`\partial^* s = \partial^e s \cap \Omega`
({forward}`TauCeti.Real.reducedBoundary_eq_essentialBoundary_inter`): the points of the reduced
boundary are the essential boundary points of $`s` in $`\Omega`, and each carries a unit atom of the
perimeter measure $`|D\chi_s|`. Null-measurability is only needed on $`\Omega`. Hence $`|D\chi_s|`
is counting measure on $`\partial^e s \cap \Omega`
({forward}`TauCeti.Real.variationMeasure_eq_count_restrict`), that is, the zero-dimensional
Hausdorff measure on the reduced boundary
({forward}`TauCeti.Real.variationMeasure_eq_comap_restrict_reducedBoundary`), the one-dimensional
case of
{name (scope := "TauCeti.Analysis.BoundedVariation.DeGiorgi")}`TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary`,
which assumes dimension at least two.

The inclusion $`\partial^* s \subseteq \partial^e s` needs neither measurability nor finiteness
({forward}`TauCeti.Real.reducedBoundary_subset_essentialBoundary`). In higher dimensions the
comparison is
{name (scope := "TauCeti.Analysis.BoundedVariation.LowerDensityEstimates")}`TauCeti.reducedBoundary_subset_essentialBoundary`
together with
{name (scope := "TauCeti.Analysis.BoundedVariation.EssentialBoundary")}`TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary`,
an equality only up to an $`H^{n-1}`-null set.

## Proof

The perimeter of $`s` in an open set $`U` is the number of essential boundary points in $`U`
({name}`TauCeti.Real.perimeter_eq_encard_essentialBoundary_inter_of_le`, which needs $`s`
null-measurable only on an open set containing $`U`), and on open subsets of $`\Omega` the perimeter
measure is the perimeter ({forward}`TauCeti.Real.variationMeasure_preimage_eq_encard`). So the
essential boundary is locally finite in $`\Omega`, and a small ball around a point of $`\Omega`
meets it at most in its centre. If the centre is not an essential boundary point, the perimeter
measure of the ball vanishes, while every point of the reduced boundary charges each closed ball
around it ({name}`TauCeti.variationMeasure_preimage_closedBall_ne_zero`). If it is one, the ball has
perimeter measure $`1` and the punctured ball $`0`, so the centre is an atom of the perimeter
measure; the perimeter measure is concentrated on the reduced boundary
({name}`TauCeti.ae_mem_reducedBoundary`), so the atom lies in it. The essential boundary points in
$`\Omega` thus form the reduced boundary, which is countable in dimension one
({name}`TauCeti.countable_reducedBoundary_of_finrank_le_one`), so the perimeter measure,
concentrated on it, is the sum of its unit atoms. If $`s` does not have locally finite perimeter in
$`\Omega`, the perimeter measure and the reduced boundary are both trivial.

## Main results

* {forward}`TauCeti.Real.variationMeasure_preimage_eq_encard`: the perimeter measure of an open
  $`U \subseteq \Omega` is the number of essential boundary points in $`U`.
* {forward}`TauCeti.Real.reducedBoundary_subset_essentialBoundary`:
  $`\partial^* s \subseteq \partial^e s` on the line.
* {forward}`TauCeti.Real.variationMeasure_singleton_eq_one`: a point of $`\partial^e s \cap \Omega`
  is a unit atom of the perimeter measure.
* {forward}`TauCeti.Real.reducedBoundary_eq_essentialBoundary_inter`:
  $`\partial^* s = \partial^e s \cap \Omega` for $`s` of locally finite perimeter in $`\Omega`.
* {forward}`TauCeti.Real.variationMeasure_eq_count_restrict`: $`|D\chi_s|` is counting measure on
  $`\partial^e s \cap \Omega`.
* {forward}`TauCeti.Real.variationMeasure_eq_comap_restrict_reducedBoundary`:
  $`|D\chi_s| = H^0 \llcorner \partial^* s`, for every $`s`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (sets of finite perimeter in one variable).
-/

public section

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal

namespace TauCeti.Real

variable {s : Set ℝ} {Ω : Opens ℝ} {x : ℝ}

/-- *The perimeter measure counts essential boundary points.* For {lean}`s` null-measurable and of
locally finite perimeter in {lean}`Ω`, the perimeter measure of {lean}`s` in {lean}`Ω` gives an open
set $`U \subseteq \Omega` the number of essential boundary points of {lean}`s` in {lean}`U`. -/
theorem variationMeasure_preimage_eq_encard (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞)
    {U : Opens ℝ} (hU : U ≤ Ω) :
    variationMeasure volume Ω (s.indicator 1) ((↑) ⁻¹' (U : Set ℝ)) =
      (essentialBoundary volume s ∩ U).encard := by
  rw [variationMeasure_indicator_preimage_coe hs hfin hU,
    perimeter_eq_encard_essentialBoundary_inter_of_le hs hU]

/-- Near a point of {lean}`Ω`, a set of locally finite perimeter in {lean}`Ω` has a ball inside
{lean}`Ω` meeting its essential boundary at most in the centre. -/
private theorem exists_ball_essentialBoundary_inter_subset
    (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞)
    (hx : x ∈ Ω) :
    ∃ ρ > 0, ball x ρ ⊆ Ω ∧ essentialBoundary volume s ∩ ball x ρ ⊆ {x} := by
  obtain ⟨U, hxU, hU⟩ := hfin {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  have hF : (essentialBoundary volume s ∩ ((U : Set ℝ) ∩ Ω)).Finite := by
    refine encard_lt_top_iff.mp (lt_top_iff_ne_top.mpr fun h ↦ hU (top_le_iff.mp ?_))
    rw [← ENat.toENNReal_top, ← h, ← Opens.coe_inf,
      ← perimeter_eq_encard_essentialBoundary_inter_of_le hs inf_le_right]
    exact perimeter_mono inf_le_left
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp
    ((U.isOpen.inter Ω.isOpen).inter (hF.sdiff (t := {x})).isClosed.isOpen_compl) x
    ⟨⟨singleton_subset_iff.mp hxU, hx⟩, fun h ↦ h.2 (mem_singleton x)⟩
  refine ⟨ρ, hρ, fun y hy ↦ (hball hy).1.2, fun y ⟨hy, hyb⟩ ↦ ?_⟩
  by_contra hyx
  exact (hball hyb).2 ⟨⟨hy, (hball hyb).1⟩, hyx⟩

/-- *On the line the reduced boundary lies in the essential boundary*, for every set {lean}`s` and
open set {lean}`Ω`. -/
theorem reducedBoundary_subset_essentialBoundary :
    reducedBoundary volume Ω s ⊆ essentialBoundary volume s := by
  intro x hx
  have hs := nullMeasurableSet_restrict_of_mem_reducedBoundary hx
  obtain ⟨-, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  simp only [← perimeter_def] at hfin
  obtain ⟨ρ, hρ, hball, hF⟩ :=
    exists_ball_essentialBoundary_inter_subset hs hfin (reducedBoundary_subset hx)
  by_contra hxb
  have hVΩ : (⟨ball x ρ, isOpen_ball⟩ : Opens ℝ) ≤ Ω := by
    rw [← SetLike.coe_subset_coe, Opens.coe_mk]
    exact hball
  have hF0 : essentialBoundary volume s ∩ ball x ρ = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ hxb (by rw [← mem_singleton_iff.mp (hF hy)]; exact hy.1)
  have hV := variationMeasure_preimage_eq_encard hs hfin hVΩ
  rw [Opens.coe_mk, hF0, encard_empty, ENat.toENNReal_zero] at hV
  refine variationMeasure_preimage_closedBall_ne_zero hx (half_pos hρ) (measure_mono_null ?_ hV)
  exact preimage_mono (closedBall_subset_ball (half_lt_self hρ))

/-- *Essential boundary points are unit atoms of the perimeter measure.* For {lean}`s`
null-measurable and of locally finite perimeter in {lean}`Ω` and $`x \in \partial^e s \cap \Omega`,
the perimeter measure $`|D\chi_s|` of $`\{x\}` is $`1`. -/
theorem variationMeasure_singleton_eq_one (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞)
    (hx : x ∈ essentialBoundary volume s) (hxΩ : x ∈ Ω) :
    variationMeasure volume Ω (s.indicator 1) {⟨x, hxΩ⟩} = 1 := by
  obtain ⟨ρ, hρ, hball, hF⟩ := exists_ball_essentialBoundary_inter_subset hs hfin hxΩ
  have hVΩ : (⟨ball x ρ, isOpen_ball⟩ : Opens ℝ) ≤ Ω := by
    rw [← SetLike.coe_subset_coe, Opens.coe_mk]
    exact hball
  have hWΩ : (⟨ball x ρ \ {x}, isOpen_ball.sdiff isClosed_singleton⟩ : Opens ℝ) ≤ Ω := by
    rw [← SetLike.coe_subset_coe, Opens.coe_mk]
    exact sdiff_subset.trans hball
  have hV := variationMeasure_preimage_eq_encard hs hfin hVΩ
  have hW := variationMeasure_preimage_eq_encard hs hfin hWΩ
  rw [Opens.coe_mk, Subset.antisymm hF (singleton_subset_iff.mpr ⟨hx, mem_ball_self hρ⟩),
    encard_singleton, ENat.toENNReal_one] at hV
  rw [Opens.coe_mk, ← inter_sdiff_assoc, sdiff_eq_empty.mpr hF, encard_empty,
    ENat.toENNReal_zero] at hW
  -- the ball is the punctured ball together with its centre
  have hsplit : ((↑) : Ω → ℝ) ⁻¹' ball x ρ = ((↑) : Ω → ℝ) ⁻¹' (ball x ρ \ {x}) ∪ {⟨x, hxΩ⟩} := by
    ext ⟨y, hy⟩
    by_cases hyx : y = x
    · subst hyx; simp [mem_ball_self hρ]
    · simp [hyx]
  have hdisj : Disjoint (((↑) : Ω → ℝ) ⁻¹' (ball x ρ \ {x})) {⟨x, hxΩ⟩} :=
    disjoint_singleton_right.mpr fun h ↦ (mem_preimage.mp h).2 (mem_singleton x)
  rwa [hsplit, measure_union hdisj (measurableSet_singleton _), hW, zero_add] at hV

/-- *Reduced and essential boundaries agree on the line.* For $`s \subseteq \mathbb{R}`
null-measurable and of locally finite perimeter in the open set {lean}`Ω`, the reduced boundary of
{lean}`s` in {lean}`Ω` is the set of its essential boundary points in {lean}`Ω`. -/
theorem reducedBoundary_eq_essentialBoundary_inter (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞) :
    reducedBoundary volume Ω s = essentialBoundary volume s ∩ Ω := by
  refine Subset.antisymm (fun x hx ↦ ⟨reducedBoundary_subset_essentialBoundary hx,
    reducedBoundary_subset hx⟩) fun x ⟨hx, hxΩ⟩ ↦ ?_
  by_contra hxr
  have hnull := ae_iff.mp (ae_mem_reducedBoundary (μ := volume) (Ω := Ω) (s := s))
  have h0 : variationMeasure volume Ω (s.indicator 1) {⟨x, hxΩ⟩} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hxr) hnull
  rw [variationMeasure_singleton_eq_one hs hfin hx hxΩ] at h0
  exact one_ne_zero h0

/-- The essential boundary points of {lean}`s` in {lean}`Ω`, as a subset of {lean}`Ω`, are countable
when {lean}`s` is null-measurable on {lean}`Ω` and has locally finite perimeter in {lean}`Ω`: they
form the reduced boundary, which is countable in dimension one. -/
private theorem countable_preimage_essentialBoundary
    (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞) :
    (((↑) : Ω → ℝ) ⁻¹' essentialBoundary volume s).Countable := by
  have h : (((↑) : Ω → ℝ) ⁻¹' reducedBoundary volume Ω s).Countable :=
    (countable_reducedBoundary_of_finrank_le_one (Module.finrank_self ℝ).le).preimage
      Subtype.val_injective
  rwa [reducedBoundary_eq_essentialBoundary_inter hs hfin, preimage_inter,
    Subtype.coe_preimage_self, inter_univ] at h

/-- *The perimeter measure on the line is counting measure.* For $`s \subseteq \mathbb{R}`
null-measurable on {lean}`Ω` and of locally finite perimeter in the open set {lean}`Ω`, the
perimeter measure $`|D\chi_s|` of {lean}`s` in {lean}`Ω` is counting measure on the essential
boundary points of {lean}`s` in {lean}`Ω`. -/
theorem variationMeasure_eq_count_restrict (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞) :
    variationMeasure volume Ω (s.indicator 1) =
      Measure.count.restrict (((↑) : Ω → ℝ) ⁻¹' essentialBoundary volume s) := by
  set B : Set Ω := ((↑) : Ω → ℝ) ⁻¹' essentialBoundary volume s
  have hB : B.Countable := countable_preimage_essentialBoundary hs hfin
  have hsub : Bᶜ ⊆ {y : Ω | (y : ℝ) ∉ reducedBoundary volume Ω s} :=
    fun y hy hyr ↦ hy (reducedBoundary_subset_essentialBoundary hyr)
  have hconc : variationMeasure volume Ω (s.indicator 1) Bᶜ = 0 :=
    measure_mono_null hsub (ae_iff.mp (ae_mem_reducedBoundary (μ := volume) (Ω := Ω) (s := s)))
  ext A hA
  have hAB : (A ∩ B).Countable := hB.mono inter_subset_right
  rw [Measure.restrict_apply hA,
    ← measure_inter_add_sdiff₀ (t := B) A hB.measurableSet.nullMeasurableSet,
    measure_mono_null (sdiff_subset_compl A B) hconc, add_zero]
  have key : ∀ μ : Measure Ω, μ (A ∩ B) = ∑' b : ↥(A ∩ B), μ {(b : Ω)} := fun μ ↦ by
    simpa using (tsum_measure_preimage_singleton hAB (f := id)
      (fun y _ ↦ measurableSet_singleton y) (μ := μ)).symm
  rw [key, key]
  refine tsum_congr fun b ↦ ?_
  rw [Measure.count_singleton]
  exact variationMeasure_singleton_eq_one hs hfin b.property.2 _

/-- *De Giorgi's structure theorem on the line.* For $`s \subseteq \mathbb{R}` and an open set
{lean}`Ω`, the perimeter measure $`|D\chi_s|` of {lean}`s` in {lean}`Ω` is the zero-dimensional
Euclidean Hausdorff measure {lean}`(μHE[0] : Measure ℝ)`, counting measure, restricted to the
reduced boundary of {lean}`s` and transported to the subtype {lean}`Ω`. When {lean}`s` does not have
locally finite perimeter in {lean}`Ω`, both sides vanish. -/
theorem variationMeasure_eq_comap_restrict_reducedBoundary :
    variationMeasure volume Ω (s.indicator 1) =
      ((μHE[0] : Measure ℝ).restrict (reducedBoundary volume Ω s)).comap ((↑) : Ω → ℝ) := by
  rcases (reducedBoundary volume Ω s).eq_empty_or_nonempty with hR | ⟨x, hx⟩
  · -- the perimeter measure is concentrated on the empty reduced boundary
    have h0 : variationMeasure volume Ω (s.indicator 1)
        {y : Ω | (y : ℝ) ∈ reducedBoundary volume Ω s}ᶜ = 0 := ae_mem_reducedBoundary
    simp only [hR, mem_empty_iff_false, ofPred_false, compl_empty,
      Measure.measure_univ_eq_zero] at h0
    rw [h0, hR, Measure.restrict_empty, Measure.comap_zero]
  have hs := nullMeasurableSet_restrict_of_mem_reducedBoundary hx
  obtain ⟨-, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  simp only [← perimeter_def] at hfin
  have hemb : MeasurableEmbedding ((↑) : Ω → ℝ) :=
    MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  set B : Set Ω := ((↑) : Ω → ℝ) ⁻¹' essentialBoundary volume s
  ext A hA
  -- `|Dχ_s|` counts the essential boundary points in `A`
  have hcount : variationMeasure volume Ω (s.indicator 1) A = (A ∩ B).encard := by
    rw [variationMeasure_eq_count_restrict hs hfin, Measure.restrict_apply hA,
      Measure.count_apply (hA.inter (countable_preimage_essentialBoundary hs hfin).measurableSet)]
  -- `H⁰` counts the reduced boundary points in the image of `A`
  have hH : (μHE[0] : Measure ℝ).restrict (reducedBoundary volume Ω s) ((↑) '' A) =
      ((↑) '' A ∩ reducedBoundary volume Ω s).encard := by
    rw [Measure.restrict_apply (hemb.measurableSet_image' hA),
      euclideanHausdorffMeasure_zero_apply]
  -- these are the same points, since `∂*s = ∂ᵉs ∩ Ω`
  have himage : (↑) '' A ∩ reducedBoundary volume Ω s = (↑) '' (A ∩ B) := by
    rw [reducedBoundary_eq_essentialBoundary_inter hs hfin, image_inter_preimage, ← inter_assoc,
      inter_eq_left.mpr (inter_subset_left.trans (image_subset_iff.mpr fun y _ ↦ y.property))]
  rw [hemb.comap_apply, hH, hcount, himage, Subtype.val_injective.injOn.encard_image]

end TauCeti.Real
