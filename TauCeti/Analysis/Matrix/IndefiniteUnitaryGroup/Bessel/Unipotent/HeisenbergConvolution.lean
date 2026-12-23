/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Heisenberg
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.DualColumnGaussian
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Volume
import TauCeti.MeasureTheory.Measure.Lebesgue.GaussianBall

set_option doc.verso true

/-!
# The floor Heisenberg measures at {lean}`ℂ` convolve to the measure of the unipotent Bessel group

Let $`G = \operatorname{unitaryGroupOf}(\operatorname{splitGram}(\varrho, T))` for
$`T = \operatorname{middleGram}(1)` ({name}`Matrix.unitaryGroupOf`, {name}`TauCeti.splitGram`,
{name}`TauCeti.middleGram`): the unitary group of the split form with basis $`e_a`, $`x_i`, $`z`,
$`e^*_a` and $`h(z, z) = -1`. Let $`U = \operatorname{besselU}(\varrho, T)`
({name}`TauCeti.besselU`) be its unipotent Bessel group, with the measure
$`\mu_U = \operatorname{besselUVolume}(\varrho, \kappa, 1)` ({name}`TauCeti.besselUVolume`),
Lebesgue measure in the free entries of $`U`. At the place {lean}`ℂ` the floor Heisenberg measures
$`\eta_l` ({name}`TauCeti.HermitianPlace.floorHeisenbergMeasureAt`) are Lebesgue
measure on the Heisenberg groups of the floors, and their ascending convolution
$`\eta_0 \ast_m \cdots \ast_m \eta_{\varrho-1}` is $`\mu_U`, carried to $`G` by the inclusion
({forward}`TauCeti.ascConv_floorHeisenbergMeasureAt_eq_map_besselUVolume`).

The convolution is supported on $`U`
({name}`TauCeti.HermitianPlace.ae_ascConv_floorHeisenbergMeasureAt_mem_unipotentBelow`) and
invariant under right translation by $`U`
({name}`TauCeti.HermitianPlace.ascConv_floorHeisenbergMeasureAt_mconv_dirac`), so its pull-back to
$`U` is a scalar multiple of the unimodular Haar measure $`\mu_U`
({name}`MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`). Evaluating both sides on
{name}`TauCeti.dualColumnGaussian` gives integral one against the convolution
({name}`Matrix.IsHermitian.lintegral_dualColumnGaussian_ascConv`) and against $`\mu_U` (by
inversion invariance of $`\mu_U` together with {forward}`TauCeti.dualColumnSq_inv` and
{forward}`TauCeti.lintegral_dualColumnGaussian_inv_besselUVolume`), forcing the scalar to be $`1`.

## Main results

* {forward}`TauCeti.dualColumnSq_inv`: at $`y^{-1} = J y^* J`,
  $`\operatorname{dualColumnSq}_\varrho(y^{-1})` is the sum of squares of the free entries of $`y`.
* {forward}`TauCeti.lintegral_dualColumnGaussian_inv_besselUVolume`:
  $`y \mapsto \operatorname{dualColumnGaussian}_\varrho(y^{-1})` has integral one against
  $`\operatorname{besselUVolume}(\varrho, \kappa, 1)`.
* {forward}`TauCeti.ascConv_floorHeisenbergMeasureAt_eq_map_besselUVolume`: the ascending
  convolution of the floor Heisenberg measures at {lean}`ℂ` is $`\mu_U`.

## Provenance

Adapted from \[ShortProof\], file
[grh/src/New/Spanning/Frames/RealPlaceGauge.lean][RealPlaceGauge], declarations
[New.Floors.dualColumnGaussian\_inv][RealPlaceGauge-197],
[New.Floors.lintegral\_dualColumnGaussian\_inv\_besselHaar][RealPlaceGauge-214], and
[New.Floors.ascConv\_heisenbergMeasure\_eq\_besselHaar][RealPlaceGauge-234]. There the measure
of $`U` is [New.Shape.besselHaar][Basic-624]; here it is {name}`TauCeti.besselUVolume`.

## References

* \[ShortProof\]: [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026
  Anthropic, PBC).

[RealPlaceGauge]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/RealPlaceGauge.lean
[RealPlaceGauge-197]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/RealPlaceGauge.lean#L197
[RealPlaceGauge-214]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/RealPlaceGauge.lean#L214
[RealPlaceGauge-234]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/RealPlaceGauge.lean#L234
[Basic-624]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bessel/Basic.lean#L624
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix MeasureTheory Measure Finset
open scoped ENNReal Real

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- *At $`y^{-1}` the free entries of the columns $`e^*_b` are those of the rows $`e_b` of
{lean}`y`*: as $`y^{-1} = J y^* J`, the entry of $`y^{-1}` at $`(i, e^*_b)` is
$`\pm \operatorname{conj}(y(e_b, i'))` for the index $`i'` opposite to $`i`, and the entry at
$`(e_b, e^*_b)` is $`\operatorname{conj}(y(e_b, e^*_b))`. -/
theorem dualColumnSq_inv (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
    dualColumnSq ϱ y⁻¹ = ∑ x, ‖(besselUFreeEntries y.val.val).1 x‖ ^ 2 +
      ∑ b, (besselUFreeEntries y.val.val).2 b ^ 2 := by
  have hJ : splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * splitGram ϱ (middleGram (κ := κ) 1) = 1 :=
    splitGram_middleGram_one_mul_self
  have hinv : (y⁻¹).val.val = splitGram ϱ (middleGram (κ := κ) (1 : ℂ)) * star y.val.val *
      splitGram ϱ (middleGram (κ := κ) 1) := by
    rw [Subgroup.coe_inv, val_inv_of_mem_unitaryGroupOf ⟨⟨_, _, hJ, hJ⟩, rfl⟩ y.property,
      Matrix.inv_eq_left_inv hJ]
  have hentry (b : Fin ϱ) (i : BesselIndex ϱ κ) :
      ‖(y⁻¹).val.val i (.inr (.inr b))‖ = ‖y.val.val (.inl b) (oppositeSplitIndex i)‖ := by
    rw [hinv]
    rcases i with c | (k | u) | c <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hdiag (b : Fin ϱ) : ((y⁻¹).val.val (.inl b) (.inr (.inr b))).im =
      -(y.val.val (.inl b) (.inr (.inr b))).im := by
    rw [hinv]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hfree : ∑ x, ‖(besselUFreeEntries y.val.val).1 x‖ ^ 2 =
      ∑ b : Fin ϱ, ∑ i : BesselIndex ϱ κ with b.val < splitFloor i,
        ‖y.val.val (.inl b) i‖ ^ 2 := by
    simp only [besselUFreeEntries_fst_apply]
    refine (sum_subtype (univ.filter IsBesselUFreePos) (by simp)
      (fun x : Fin ϱ × BesselIndex ϱ κ ↦ ‖y.val.val (.inl x.1) x.2‖ ^ 2)).symm.trans ?_
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_filter]
    exact sum_congr rfl fun i _ ↦ by simp only [isBesselUFreePos_iff_lt_splitFloor]
  rw [dualColumnSq_def, prefixSum_of_le le_rfl, hfree, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_filter, sum_filter, ← Equiv.sum_comp (oppositeSplitIndex_involutive.toPerm _)]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Function.Involutive.coe_toPerm, splitFloor_oppositeSplitIndex, hentry,
      oppositeSplitIndex_oppositeSplitIndex]
  · refine sum_congr rfl fun b _ ↦ ?_
    rw [hdiag, neg_sq, besselUFreeEntries_snd_apply]

/-- *The function
{lean}`fun y : besselU ϱ (middleGram (κ := κ) (1 : ℂ)) => dualColumnGaussian ϱ y.val⁻¹` has integral
one against $`\mu_U`*: it is the standard Gaussian in the free entries of $`y`, which $`\mu_U`
carries to Lebesgue measure. -/
theorem lintegral_dualColumnGaussian_inv_besselUVolume :
    ∫⁻ y : besselU ϱ (middleGram (κ := κ) (1 : ℂ)), dualColumnGaussian ϱ y.val⁻¹
      ∂besselUVolume ϱ κ 1 = 1 := by
  have he := measurePreserving_besselUFreeEntriesMeasurableEquiv (ϱ := ϱ) (κ := κ) (N := 1)
    (star_one ℂ)
  have hgauss : ∫⁻ c : BesselUFreeCoords ϱ κ,
      ENNReal.ofReal (Real.exp (-π * (∑ x, ‖c.1 x‖ ^ 2 + ∑ b, c.2 b ^ 2))) = 1 := by
    rw [volume_eq_prod]
    exact lintegral_ofReal_exp_neg_pi_mul_add
      (f := fun v : {x : Fin ϱ × BesselIndex ϱ κ // IsBesselUFreePos x} → ℂ ↦ ∑ x, ‖v x‖ ^ 2)
      (g := fun w : Fin ϱ → ℝ ↦ ∑ b, w b ^ 2) (by fun_prop : Continuous _).aemeasurable
      (by fun_prop : Continuous _).aemeasurable
      lintegral_ofReal_exp_neg_pi_mul_sum_sq_norm
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        lintegral_ofReal_exp_neg_pi_mul_sum_sq_norm (α := fun _ : Fin ϱ ↦ ℝ))
  rw [← hgauss, ← he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun y ↦ ?_
  rw [dualColumnGaussian_def, dualColumnSq_inv, besselUFreeEntriesMeasurableEquiv_apply]

/-- *The ascending convolution of the floor Heisenberg measures at $`\mathbb{C}` is the measure of
the unipotent Bessel group*: $`\eta_0 \ast_m \cdots \ast_m \eta_{\varrho-1}` is
{lean}`TauCeti.besselUVolume ϱ κ 1`, Lebesgue measure in the free entries of $`U`, carried to $`G`
by the inclusion. -/
theorem ascConv_floorHeisenbergMeasureAt_eq_map_besselUVolume :
    ascConv (HermitianPlace.complex.floorHeisenbergMeasureAt ϱ
        (isHermitian_middleGram (κ := κ) (star_one ℂ))) ϱ =
      (besselUVolume ϱ κ 1).map Subtype.val := by
  have hT := isHermitian_middleGram (κ := κ) (star_one ℂ)
  set η := ascConv (HermitianPlace.complex.floorHeisenbergMeasureAt ϱ hT) ϱ
  set μU := besselUVolume ϱ κ (1 : ℂ)
  have : μU.IsHaarMeasure := isHaarMeasure_besselUVolume (star_one ℂ)
  have hemb : MeasurableEmbedding
      (Subtype.val : besselU ϱ (middleGram (κ := κ) (1 : ℂ)) → _) :=
    MeasurableEmbedding.subtypeVal (isClosed_besselU _).measurableSet
  set ν := η.comap (Subtype.val : besselU ϱ (middleGram (κ := κ) (1 : ℂ)) → _)
  have hmap : ν.map Subtype.val = η := by
    rw [hemb.map_comap, Subtype.range_coe_subtype]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards
      [HermitianPlace.complex.ae_ascConv_floorHeisenbergMeasureAt_mem_unipotentBelow ϱ hT ϱ]
      with x hx
    rwa [unipotentBelow_eq_besselU le_rfl] at hx
  have hinv : ν.IsMulRightInvariant := ⟨fun y ↦ by
    have hU : y.val ∈ unipotentBelow ϱ (middleGram (κ := κ) (1 : ℂ)) ϱ := by
      rw [unipotentBelow_eq_besselU le_rfl]
      exact y.property
    have hη := HermitianPlace.complex.ascConv_floorHeisenbergMeasureAt_mconv_dirac hT ϱ hU
    rw [Measure.mconv_dirac] at hη
    have hcomp : Subtype.val ∘ (· * y) = (· * y.val) ∘ Subtype.val :=
      funext fun x ↦ Subgroup.coe_mul _ x y
    refine hemb.map_injective ?_
    rw [Measure.map_map hemb.measurable (measurable_mul_const y), hcomp,
      ← Measure.map_map (measurable_mul_const y.val) hemb.measurable, hmap, hη]⟩
  obtain ⟨d, hd⟩ := exists_eq_smul_of_isMulRightInvariant μU (ν := ν)
  have hη_eq : η = d • μU.map Subtype.val := by
    rw [← hmap, hd, Measure.map_smul]
    exact hemb.measurable.aemeasurable
  have hd_eq : d = 1 := by
    have h1 : ∫⁻ g, dualColumnGaussian ϱ g ∂η = 1 := hT.lintegral_dualColumnGaussian_ascConv ϱ
    rw [hη_eq, lintegral_smul_measure, lintegral_map (measurable_dualColumnGaussian ϱ)
      hemb.measurable, ← lintegral_inv_eq_self (μ := μU) (fun y ↦ dualColumnGaussian ϱ y.val)] at h1
    simpa only [Subgroup.coe_inv, μU, lintegral_dualColumnGaussian_inv_besselUVolume, mul_one,
      smul_eq_mul] using h1
  rw [hη_eq, hd_eq, one_smul]

end TauCeti
