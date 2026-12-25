/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.Topology.Algebra.Group.LocallyConstant
import scripts.DocRoles

set_option doc.verso true

/-!
# The product Haar measure on the adelic unitary group

For a measure $`\nu` on $`G_{\infty}(s)`, {forward}`TauCeti.adelicUnitaryGroup.prodHaar` applied
to $`E`, $`s` and $`\nu` is the measure $`\nu \times \operatorname{vol}` on
$`G(s) = G_{\infty}(s) \times G_f`, where $`\operatorname{vol}` is the Haar measure of $`G_f` with
$`\operatorname{vol}(K_0) = 1`. It is a Haar measure when $`\nu` is one, and its integrals are
integrals over $`G_{\infty}(s) \times G_f`. When $`G_{\infty}(s)` is compact and $`\nu` is finite,
the integral over $`G_{\infty} \times u K` of a continuous $`F` is
$`[K_0 : K]^{-1} f(u)` when the level $`K` fixes $`f(g) = \int_{G_{\infty}} F(z, g) \, d\nu(z)`
({forward}`TauCeti.adelicUnitaryGroup.integral_prodHaar_indicator`).

## Attribution

This follows the product {name}`MeasureTheory.MeasureSpace` structure on the source's unitary group
$`G` in [src/Lib/Adelic/Unitary/Defs.lean][Defs] and the source's lemma on integrals of indicators
of cosets in [src/Lib/Adelic/Reduction/DefiniteClassSums.lean][DefiniteClassSums] of grh-lean
(commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC),
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/Defs.lean
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean

[Defs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/Defs.lean
[DefiniteClassSums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

open MeasureTheory Measure NumberField

namespace TauCeti.adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (E) in
/-- The measure $`\nu \times \operatorname{vol}` on $`G(s) = G_{\infty}(s) \times G_f`, for a
measure {lean}`ν` on $`G_{\infty}(s)` and the Haar measure $`\operatorname{vol}` of $`G_f` with
$`\operatorname{vol}(K_0) = 1`, transported along {name}`prodEquiv`. -/
def prodHaar (s : ι → ℤˣ) (ν : Measure (infiniteAdelicUnitaryGroup E s)) :
    Measure (adelicUnitaryGroup E s) :=
  (ν.prod (finiteAdelicUnitaryGroup.haar E ι)).map (prodEquiv E s).symm

variable {s : ι → ℤˣ} (ν : Measure (infiniteAdelicUnitaryGroup E s))

theorem prodHaar_def :
    prodHaar E s ν = (ν.prod (finiteAdelicUnitaryGroup.haar E ι)).map (prodEquiv E s).symm :=
  (rfl)

/-- For a Haar measure {lean}`ν` on $`G_{\infty}(s)`, the measure $`\nu \times \operatorname{vol}`
is a Haar measure on $`G(s)`. -/
instance [ν.IsHaarMeasure] : (prodHaar E s ν).IsHaarMeasure :=
  have := Measure.prod.instIsHaarMeasure ν (finiteAdelicUnitaryGroup.haar E ι)
  (prodEquiv E s).symm.isHaarMeasure_map _

/-- Integrals against $`\nu \times \operatorname{vol}` are integrals over
$`G_{\infty}(s) \times G_f`. -/
theorem integral_prodHaar {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : adelicUnitaryGroup E s → W) :
    ∫ g, F g ∂prodHaar E s ν =
      ∫ p, F ((prodEquiv E s).symm p) ∂ν.prod (finiteAdelicUnitaryGroup.haar E ι) :=
  integral_map_equiv (prodEquiv E s).symm.toHomeomorph.toMeasurableEquiv F

/-- A function is integrable for $`\nu \times \operatorname{vol}` if and only if it is integrable on
$`G_{\infty}(s) \times G_f`. -/
theorem integrable_prodHaar_iff {W : Type*} [NormedAddCommGroup W]
    {F : adelicUnitaryGroup E s → W} :
    Integrable F (prodHaar E s ν) ↔
      Integrable (F ∘ (prodEquiv E s).symm) (ν.prod (finiteAdelicUnitaryGroup.haar E ι)) :=
  integrable_map_equiv (prodEquiv E s).symm.toHomeomorph.toMeasurableEquiv F

/-- Pushing $`\nu \times \operatorname{vol}` forward along {name}`prodEquiv` gives back the product
measure. -/
@[simp]
theorem map_prodEquiv_prodHaar :
    (prodHaar E s ν).map (prodEquiv E s) = ν.prod (finiteAdelicUnitaryGroup.haar E ι) := by
  rw [prodHaar_def, Measure.map_map (g := ⇑(prodEquiv E s)) (f := ⇑(prodEquiv E s).symm)
    (map_continuous (prodEquiv E s)).measurable (map_continuous (prodEquiv E s).symm).measurable]
  simp only [ContinuousMulEquiv.self_comp_symm, Measure.map_id]

variable {W : Type*} [NormedAddCommGroup W] [CompactSpace (infiniteAdelicUnitaryGroup E s)]

/-- *The restriction to $`G_{\infty} \times u K` is integrable.* For compact $`G_{\infty}(s)`,
{lean}`F` continuous on $`G`, a finite measure {lean}`ν` on $`G_{\infty}` and a level {lean}`K`, the
restriction of {lean}`F` to the $`g` with $`g_f \in u K` is integrable for
$`\nu \times \operatorname{vol}`. -/
theorem integrable_prodHaar_indicator
    [IsFiniteMeasure ν] {F : adelicUnitaryGroup E s → W} (hF : Continuous F)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : IsUnitaryLevel K)
    (u : finiteAdelicUnitaryGroup E ι) :
    Integrable ({x | u⁻¹ * finitePart E s x ∈ K}.indicator F) (prodHaar E s ν) := by
  classical
  set T : Set (finiteAdelicUnitaryGroup E ι) := (u⁻¹ * ·) ⁻¹' K
  have hT : IsCompact T := (Homeomorph.mulLeft u⁻¹).isCompact_preimage.2 hK.isCompact
  have hC : IsCompact (Prod.snd ⁻¹' T : Set (infiniteAdelicUnitaryGroup E s ×
      finiteAdelicUnitaryGroup E ι)) := by
    simpa only [Set.univ_prod] using isCompact_univ.prod hT
  have h_eq : {x | u⁻¹ * finitePart E s x ∈ K}.indicator F ∘ (prodEquiv E s).symm =
      (Prod.snd ⁻¹' T).indicator (F ∘ (prodEquiv E s).symm) := by
    ext p
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_ofPred_eq,
      finitePart_prodEquiv_symm, Set.mem_preimage, SetLike.mem_coe, T]
  rw [integrable_prodHaar_iff, h_eq]
  exact ((hF.comp (prodEquiv E s).symm.continuous).continuousOn.integrableOn_compact
    hC).integrable_indicator hC.measurableSet

/-- *The integral over $`G_{\infty} \times u K`.* Let $`G_{\infty}(s)` be compact, {lean}`F`
continuous on $`G`, {lean}`ν` a finite measure on $`G_{\infty}`,
$`f(g) = \int_{G_{\infty}} F(z, g) \, d\nu(z)`, and let the level {lean}`K` fix {lean}`f` under
right translation. Then the integral of the restriction of {lean}`F` to the $`g` with $`g_f \in u K`
is $`[K_0 : K]^{-1} f(u)`. -/
theorem integral_prodHaar_indicator [NormedSpace ℝ W]
    [IsFiniteMeasure ν] {F : adelicUnitaryGroup E s → W} (hF : Continuous F)
    {f : finiteAdelicUnitaryGroup E ι → W}
    (hf : ∀ g, ∫ z, F ((prodEquiv E s).symm (z, g)) ∂ν = f g)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : IsUnitaryLevel K)
    (hfK : K ≤ rightTranslationStabilizer f) (u : finiteAdelicUnitaryGroup E ι) :
    ∫ g, {x | u⁻¹ * finitePart E s x ∈ K}.indicator F g ∂prodHaar E s ν =
      (K.relIndex (integralAdelicUnitaryGroup E ι) : ℝ)⁻¹ • f u := by
  classical
  by_cases hW : CompleteSpace W
  swap
  · -- Bochner integrals into an incomplete space vanish, and then so does `f`.
    simp only [integral_of_not_completeSpace hW] at hf ⊢
    rw [← hf u, smul_zero]
  set Φ := {x | u⁻¹ * finitePart E s x ∈ K}.indicator F
  have h_int := (integrable_prodHaar_iff ν).1 (integrable_prodHaar_indicator ν hF hK u)
  -- On `G_∞ × u K` the average of `F` is `f u`, as `K` fixes `f`.
  have h_slice (m : finiteAdelicUnitaryGroup E ι) :
      ∫ z, Φ ((prodEquiv E s).symm (z, u * m)) ∂ν =
        (K : Set (finiteAdelicUnitaryGroup E ι)).indicator (fun _ ↦ f u) m := by
    by_cases hm : m ∈ K
    · simp only [Φ, Set.indicator_apply, Set.mem_ofPred_eq, finitePart_prodEquiv_symm,
        inv_mul_cancel_left, SetLike.mem_coe, hm, ite_true, hf,
        mem_rightTranslationStabilizer.1 (hfK hm) u]
    · simp only [Φ, Set.indicator_apply, Set.mem_ofPred_eq, finitePart_prodEquiv_symm,
        inv_mul_cancel_left, SetLike.mem_coe, hm, ite_false, integral_zero]
  rw [integral_prodHaar, integral_prod_symm (fun p ↦ Φ ((prodEquiv E s).symm p)) h_int,
    ← integral_mul_left_eq_self (fun k ↦ ∫ z, Φ ((prodEquiv E s).symm (z, k)) ∂ν) u]
  simp only [h_slice]
  rw [integral_indicator_const _ hK.isOpen.measurableSet, hK.haar_real_eq_inv_relIndex]

end TauCeti.adelicUnitaryGroup
