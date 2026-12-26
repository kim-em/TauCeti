/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.HazardRate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Order.UpperLower
import scripts.DocRoles

set_option doc.verso true

/-!
# Monotone maps preserve the likelihood ratio and hazard rate orders

For a nondecreasing map $`\varphi : \mathbb{R} \to \mathbb{R}` and finite measures $`\mu, \nu` on
$`\mathbb{R}`, the image measures {forward_lean}`(μ : MeasureTheory.Measure ℝ).map (φ : ℝ → ℝ)` and
{forward_lean}`(ν : MeasureTheory.Measure ℝ).map (φ : ℝ → ℝ)` are in the likelihood ratio order,
respectively the hazard rate order, when $`\mu` and $`\nu` are.

## Main results

* {forward}`TauCeti.LikelihoodRatioLE.map`: nondecreasing maps preserve the likelihood ratio order.
* {forward}`TauCeti.HazardRateLE.measureReal_mul_le_of_isUpperSet`: the hazard rate inequality
  $`\mu(V) \nu(U) \le \mu(U) \nu(V)` holds for all upper sets $`V \subseteq U` of $`\mathbb{R}`.
* {forward}`TauCeti.HazardRateLE.map`: nondecreasing maps preserve the hazard rate order.

## Implementation notes

The preimages {forward_lean}`A = φ ⁻¹' s` and {forward_lean}`B = φ ⁻¹' t` of sets $`s` below $`t`
need not lie one below the other: when $`\varphi` is not injective, a fibre of $`\varphi` over a
point of $`s \cap t` lies in both. The proof splits them into $`A \setminus B`, $`A \cap B` and
$`B \setminus A`; each of these three sets lies below each later one, and three instances of the
order on $`\mu, \nu` add up to the claim.

For the hazard rate order, {forward_lean}`(φ : ℝ → ℝ) ⁻¹' Set.Ioi (x : ℝ)` is an upper set of
$`\mathbb{R}`: empty, all of $`\mathbb{R}`, {forward_lean}`Set.Ioi (a : ℝ)` or
{forward_lean}`Set.Ici (a : ℝ)`. The masses of {forward_lean}`Set.Ici (a : ℝ)` and of $`\mathbb{R}`
are limits of masses of rays {forward_lean}`Set.Ioi (w : ℝ)`.

## References

* M. Shaked and J. G. Shanthikumar, _Stochastic Orders_, Springer Series in Statistics,
  Springer, New York, 2007: Theorem 1.B.2, p. 18, and Theorem 1.C.8, p. 46.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Nondecreasing maps preserve the likelihood ratio order. -/
theorem LikelihoodRatioLE.map (h : LikelihoodRatioLE μ ν) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    LikelihoodRatioLE (μ.map φ) (ν.map φ) := by
  have hm : Measurable φ := hφ.measurable
  rw [likelihoodRatioLE_def] at h ⊢
  intro s t hs ht hst
  rw [map_measureReal_apply hm hs, map_measureReal_apply hm ht, map_measureReal_apply hm hs,
    map_measureReal_apply hm ht]
  have hA : MeasurableSet (φ ⁻¹' s) := hm hs
  have hB : MeasurableSet (φ ⁻¹' t) := hm ht
  -- A point of `A` strictly above a point of `B` lies in `B`, and the lower point lies in `A`.
  have below : ∀ x ∈ φ ⁻¹' s, ∀ y ∈ φ ⁻¹' t, (x ∉ φ ⁻¹' t ∨ y ∉ φ ⁻¹' s) → x ≤ y := by
    intro x hx y hy hxy
    by_contra! hyx
    have heq : φ x = φ y := le_antisymm (hst _ hx _ hy) (hφ hyx.le)
    rcases hxy with hxy | hxy
    · exact hxy (heq ▸ hy : φ x ∈ t)
    · exact hxy (heq ▸ hx : φ y ∈ s)
  have h₁ := h _ _ (hA.diff hB) (hA.inter hB)
    fun x hx y hy ↦ below x hx.1 y hy.2 (Or.inl hx.2)
  have h₂ := h _ _ (hA.diff hB) (hB.diff hA)
    fun x hx y hy ↦ below x hx.1 y hy.1 (Or.inl hx.2)
  have h₃ := h _ _ (hA.inter hB) (hB.diff hA)
    fun x hx y hy ↦ below x hx.1 y hy.1 (Or.inr hy.2)
  rw [← measureReal_sdiff_add_inter (μ := μ) (s := φ ⁻¹' s) hB,
    ← measureReal_sdiff_add_inter (μ := μ) (s := φ ⁻¹' t) hA,
    ← measureReal_sdiff_add_inter (μ := ν) (s := φ ⁻¹' s) hB,
    ← measureReal_sdiff_add_inter (μ := ν) (s := φ ⁻¹' t) hA, inter_comm (φ ⁻¹' t)]
  linear_combination h₁ + h₂ + h₃

/-! ### The hazard rate order -/

/-- The hazard rate inequality for a ray {lean}`Ioi x` and an upper set inside it. -/
private theorem HazardRateLE.measureReal_mul_le_of_subset_Ioi (h : HazardRateLE μ ν) {x : ℝ}
    {V : Set ℝ} (hV : IsUpperSet V) (hVx : V ⊆ Ioi x) :
    μ.real V * ν.real (Ioi x) ≤ μ.real (Ioi x) * ν.real V := by
  rcases hV.eq_empty_or_univ_or_Ioi_or_Ici with rfl | rfl | ⟨b, rfl | rfl⟩
  · simp
  · exact absurd (hVx (mem_univ x)) (lt_irrefl x)
  · exact hazardRateLE_def.1 h x b (Ioi_subset_Ioi_iff.1 hVx)
  · have hxb : x < b := hVx (mem_Ici.2 le_rfl)
    refine le_of_tendsto_of_tendsto ((tendsto_measureReal_Ioi_nhdsLT (μ := μ) b).mul_const _)
      ((tendsto_measureReal_Ioi_nhdsLT (μ := ν) b).const_mul _) ?_
    filter_upwards [Ioo_mem_nhdsLT hxb] with w hw
    exact hazardRateLE_def.1 h x w hw.1.le

/-- The hazard rate inequality holds for all upper sets $`V \subseteq U` of $`\mathbb{R}`, not only
for the rays {forward_lean}`Set.Ioi (y : ℝ) ⊆ Set.Ioi (x : ℝ)`. -/
theorem HazardRateLE.measureReal_mul_le_of_isUpperSet (h : HazardRateLE μ ν) {U V : Set ℝ}
    (hU : IsUpperSet U) (hV : IsUpperSet V) (hVU : V ⊆ U) :
    μ.real V * ν.real U ≤ μ.real U * ν.real V := by
  rcases hU.eq_empty_or_univ_or_Ioi_or_Ici with rfl | rfl | ⟨a, rfl | rfl⟩
  · simp [subset_empty_iff.1 hVU]
  · by_cases hVu : V = univ
    · subst hVu
      exact le_rfl
    obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem V).1 hVu
    refine le_of_tendsto_of_tendsto ((tendsto_measureReal_Ioi_atBot ν).const_mul _)
      ((tendsto_measureReal_Ioi_atBot μ).mul_const _) ?_
    filter_upwards [eventually_lt_atBot w] with m hm
    refine h.measureReal_mul_le_of_subset_Ioi hV fun z hz ↦ ?_
    have hwz : w < z := lt_of_not_ge fun hzw ↦ hw (hV hzw hz)
    exact mem_Ioi.2 (hm.trans hwz)
  · exact h.measureReal_mul_le_of_subset_Ioi hV hVU
  · refine le_of_tendsto_of_tendsto ((tendsto_measureReal_Ioi_nhdsLT (μ := ν) a).const_mul _)
      ((tendsto_measureReal_Ioi_nhdsLT (μ := μ) a).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w < a)
    exact h.measureReal_mul_le_of_subset_Ioi hV
      (hVU.trans fun z (hz : a ≤ z) ↦ (lt_of_lt_of_le hw hz : w < z))

/-- Nondecreasing maps preserve the hazard rate order. -/
theorem HazardRateLE.map (h : HazardRateLE μ ν) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    HazardRateLE (μ.map φ) (ν.map φ) := by
  refine hazardRateLE_def.2 fun x y hxy ↦ ?_
  simp only [map_measureReal_apply hφ.measurable measurableSet_Ioi]
  exact h.measureReal_mul_le_of_isUpperSet ((IsUpperSet.Ioi _).preimage hφ)
    ((IsUpperSet.Ioi _).preimage hφ) (preimage_mono (Ioi_subset_Ioi hxy))

end TauCeti
