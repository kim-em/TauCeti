/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import scripts.DocRoles

set_option doc.verso true

/-!
# The coarea formula for linear maps

Let $`L : E \to F` be a linear map between finite-dimensional real inner product spaces of
dimensions $`n` and $`m`. Every nonempty fibre {forward_lean}`L ⁻¹' {y}` is a translate of
$`\ker L`; when $`L` is surjective it has dimension $`n - m`. Slicing Lebesgue measure on $`E` by
these fibres gives the linear coarea formula
$`\int^{-}_{F} \int^{-}_{L^{-1}(\{y\})} g(x)\, d\mu\mathrm{HE}[n - m](x)\, dy = J(L) \cdot \int^{-}_{E} g(x)\, dx`,
whose Jacobian $`J(L) = \operatorname{normDet}(\operatorname{adjoint}(L))` is the norm determinant
of the adjoint, together with its Bochner-integral counterpart
$`\int_{F} \int_{L^{-1}(\{y\})} g(x)\, d\mu\mathrm{HE}[n - m](x)\, dy = J(L) \cdot \int_{E} g(x)\, dx`
for Banach-space-valued integrands. The fibres carry the normalized Hausdorff measure
$`\mu\mathrm{HE}[n - m]` of the ambient space. The formula holds for every linear map and every
a.e.-measurable weight (or Bochner-integrable function). When $`L` is not surjective, both sides
vanish: the Jacobian is zero and almost every fibre is empty.

For the orthogonal projection onto a subspace the Jacobian is one. Its fibres are the affine
subspaces orthogonal to the subspace, so integrals over $`E` slice along those subspaces. Mathlib's
{name}`AffineSubspace.euclideanHausdorffMeasure_eq_lintegral` is the corresponding statement for
measurable sets, indexed by an affine subspace rather than by the projection.

The proof decomposes $`E` orthogonally as $`\ker L \times (\ker L)^{\perp}`. Mathlib's
{name}`Submodule.measurePreserving_measurableEquivProd` then reduces the formula to Tonelli's and
Fubini's theorems. The restriction of $`L` to $`(\ker L)^{\perp}` is an isomorphism onto $`F`, whose
Jacobian is computed by {name}`LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume`.

## Main statements

* {forward}`LinearMap.restrict_preimage_singleton_eq_map_ker`,
  {forward}`LinearMap.setLIntegral_preimage_singleton_eq_lintegral_ker`,
  {forward}`LinearMap.integrableOn_preimage_singleton_iff_integrable_ker`,
  {forward}`LinearMap.setIntegral_preimage_singleton_eq_integral_ker`: restricted Hausdorff measure
  and Lebesgue and Bochner integrals on an affine fibre {forward_lean}`L ⁻¹' {L w}` as translations
  of Lebesgue measure on $`\ker L`.
* {forward}`LinearMap.lintegral_setLIntegral_preimage_singleton`: the linear coarea formula.
* {forward}`LinearMap.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton`: its form for
  measurable sets.
* {forward}`LinearMap.measurable_setLIntegral_preimage_singleton`: measurability of the fibre
  integrals of a surjective linear map.
* {forward}`LinearMap.ae_euclideanHausdorffMeasure_inter_preimage_singleton_eq_zero`: almost every
  fibre of a Lebesgue-null set is Hausdorff-null.
* {forward}`LinearMap.ae_ae_eq_restrict_preimage_singleton`: ambient a.e. equality descends to
  almost every fibre.
* {forward}`LinearMap.aemeasurable_setLIntegral_preimage_singleton`: a.e.-measurable
  weights have a.e.-measurable fibre integrals.
* {forward}`LinearMap.ae_nullMeasurableSet_restrict_preimage_singleton`: Lebesgue-measurable sets
  are Hausdorff measurable on almost every fibre.
* {forward}`LinearMap.ae_integrableOn_preimage_singleton`,
  {forward}`LinearMap.integrable_setIntegral_preimage_singleton`,
  {forward}`LinearMap.integral_setIntegral_preimage_singleton`: fibre integrability, integrability
  of fibre integrals, and the Bochner coarea formula for linear maps.
* {forward}`Submodule.lintegral_setLIntegral_preimage_orthogonalProjectionOnto`,
  {forward}`Submodule.ae_integrableOn_preimage_orthogonalProjectionOnto`,
  {forward}`Submodule.integrable_setIntegral_preimage_orthogonalProjectionOnto`,
  {forward}`Submodule.integral_setIntegral_preimage_orthogonalProjectionOnto`: Lebesgue and Bochner
  slicing by orthogonal projections.

## References

* L. C. Evans, R. F. Gariepy, _Measure Theory and Fine Properties of Functions_, revised edition,
  §3.4.2 (the coarea formula for linear maps).
-/

public section

open MeasureTheory Measure Set Module
open scoped ENNReal

namespace LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section Module

variable [AddCommGroup F] [Module ℝ F]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Translation of {lean}`ker L` by {lean}`w` into {lean}`E` is an isometry. -/
private theorem isometry_add_ker (L : E →ₗ[ℝ] F) (w : E) :
    Isometry fun a : ker L ↦ w + (a : E) :=
  (isometry_add_left w).comp isometry_subtypeVal

/-- The normalized Hausdorff measure of dimension $`\dim(\ker L)` restricted to the affine fibre
{lean}`L ⁻¹' {L w}` is the pushforward of Lebesgue measure on {lean}`ker L` by translation by
{lean}`w`. -/
theorem restrict_preimage_singleton_eq_map_ker (L : E →ₗ[ℝ] F)
    [FiniteDimensional ℝ (ker L)] (w : E) :
    μHE[finrank ℝ (ker L)].restrict (L ⁻¹' {L w}) =
      (volume : Measure (ker L)).map (fun a : ker L ↦ w + a) := by
  have hrange : Set.range (fun a : ker L ↦ w + (a : E)) = L ⁻¹' {L w} := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨x - w, by simp_all⟩, by simp⟩⟩
    rintro ⟨a, rfl⟩
    simp
  rw [← hrange, ← (L.isometry_add_ker w).map_euclideanHausdorffMeasure,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- The integral of {lean}`g` over the fibre {lean}`L ⁻¹' {L w}`, with Hausdorff measure of the
dimension of {lean}`ker L`, equals the Lebesgue integral over {lean}`ker L` of
$`a \mapsto g (w + a)`. Only the kernel needs to be finite-dimensional; the codomain is an arbitrary
real module. -/
theorem setLIntegral_preimage_singleton_eq_lintegral_ker (L : E →ₗ[ℝ] F)
    [FiniteDimensional ℝ (ker L)] (w : E) (g : E → ℝ≥0∞) :
    ∫⁻ x in L ⁻¹' {L w}, g x ∂μHE[finrank ℝ (ker L)] = ∫⁻ a : ker L, g (w + a) := by
  rw [L.restrict_preimage_singleton_eq_map_ker w,
    (L.isometry_add_ker w).isClosedEmbedding.measurableEmbedding.lintegral_map]

/-- A function {lean}`g` is integrable on the affine fibre {lean}`L ⁻¹' {L w}` with respect to
Hausdorff measure of dimension $`\dim(\ker L)` if and only if $`a \mapsto g (w + a)` is Lebesgue
integrable on {lean}`ker L`. Only the kernel needs to be finite-dimensional; the codomain is an
arbitrary real module. -/
theorem integrableOn_preimage_singleton_iff_integrable_ker (L : E →ₗ[ℝ] F)
    [FiniteDimensional ℝ (ker L)] (w : E) {V : Type*} [NormedAddCommGroup V] (g : E → V) :
    IntegrableOn g (L ⁻¹' {L w}) μHE[finrank ℝ (ker L)] ↔
      Integrable fun a : ker L ↦ g (w + a) := by
  rw [IntegrableOn, L.restrict_preimage_singleton_eq_map_ker w,
    (L.isometry_add_ker w).isClosedEmbedding.measurableEmbedding.integrable_map_iff,
    Function.comp_def]

/-- The Bochner integral of {lean}`g` over the affine fibre {lean}`L ⁻¹' {L w}`, with Hausdorff
measure of dimension $`\dim(\ker L)`, equals the Lebesgue Bochner integral over {lean}`ker L` of
$`a \mapsto g (w + a)`. Only the kernel needs to be finite-dimensional; the codomain is an arbitrary
real module. -/
theorem setIntegral_preimage_singleton_eq_integral_ker (L : E →ₗ[ℝ] F)
    [FiniteDimensional ℝ (ker L)] (w : E) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : E → V) :
    ∫ x in L ⁻¹' {L w}, g x ∂μHE[finrank ℝ (ker L)] = ∫ a : ker L, g (w + a) := by
  rw [L.restrict_preimage_singleton_eq_map_ker w,
    (L.isometry_add_ker w).isClosedEmbedding.integral_map]

end Module

variable [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A surjective linear map restricts to an isomorphism $`e` from the orthogonal complement of its
kernel onto its codomain. The isomorphism scales Lebesgue measure by the Jacobian of the adjoint,
and {name}`ContinuousLinearEquiv.symm` of $`e` is a continuous linear right inverse of {lean}`L`. -/
private theorem exists_orthogonal_ker_equiv (L : E →ₗ[ℝ] F) (hL : Function.Surjective L) :
    ∃ e : (ker L)ᗮ ≃L[ℝ] F,
      (volume : Measure F) = ENNReal.ofReal L.adjoint.normDet •
        (volume : Measure (ker L)ᗮ).map e.toHomeomorph.toMeasurableEquiv ∧
      (∀ y : F, L (e.symm y : E) = y) ∧
      finrank ℝ E - finrank ℝ F = finrank ℝ (ker L) := by
  have hdim := L.finrank_orthogonal_ker_of_surjective hL
  have h₁ := (ker L).finrank_add_finrank_orthogonal
  set W := (ker L)ᗮ
  set M := L ∘ₗ W.subtype
  have hMinj : Function.Injective M := by
    refine (injective_iff_map_eq_zero M).2 fun w hw ↦ Subtype.ext ?_
    have hk : (w : E) ∈ ker L := by simpa [M] using hw
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hk w.property)
  have hMbij : Function.Bijective M :=
    ⟨hMinj, (injective_iff_surjective_of_finrank_eq_finrank hdim).mp hMinj⟩
  let e : W ≃L[ℝ] F := (LinearEquiv.ofBijective M hMbij).toContinuousLinearEquiv
  have he (w : W) : e w = L w := by
    simp [e, M, LinearEquiv.ofBijective_apply]
  refine ⟨e, ?_, fun y ↦ by rw [← he, e.apply_symm_apply], by omega⟩
  -- Lebesgue measure on `F` is the image of Lebesgue measure on `W`, scaled by the Jacobian.
  ext t _
  rw [_root_.smul_apply, MeasurableEquiv.map_apply, smul_eq_mul,
    normDet_adjoint_eq_normDet_comp_subtype L hL,
    ← M.euclideanHausdorffMeasure_image_eq_normDet_mul_volume, hdim,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  congr 1
  ext y
  exact ⟨fun hy ↦ ⟨e.symm y, by simpa [M, ← he] using hy, e.apply_symm_apply y⟩,
    by rintro ⟨w, hw, rfl⟩; simpa [M, ← he] using hw⟩

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem setLIntegral_preimage_singleton_eq_lintegral_ker_of_section (L : E →ₗ[ℝ] F)
    {e : (ker L)ᗮ ≃L[ℝ] F} (hsec : ∀ y : F, L (e.symm y : E) = y)
    (hdim : finrank ℝ E - finrank ℝ F = finrank ℝ (ker L)) (g : E → ℝ≥0∞) (y : F) :
    ∫⁻ x in L ⁻¹' {y}, g x ∂μHE[finrank ℝ E - finrank ℝ F] =
      ∫⁻ a : ker L, g ((e.symm y : E) + a) := by
  rw [← L.setLIntegral_preimage_singleton_eq_lintegral_ker (e.symm y), hsec y, hdim]

/-- The fibre integrals of a measurable function along a surjective linear map depend measurably
on the fibre. -/
theorem measurable_setLIntegral_preimage_singleton (L : E →ₗ[ℝ] F) (hL : Function.Surjective L)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun y ↦ ∫⁻ x in L ⁻¹' {y}, g x ∂μHE[finrank ℝ E - finrank ℝ F] := by
  obtain ⟨e, -, hsec, hdim⟩ := L.exists_orthogonal_ker_equiv hL
  simp_rw [L.setLIntegral_preimage_singleton_eq_lintegral_ker_of_section hsec hdim g]
  exact (Measurable.lintegral_prod_right' (f := fun q : (ker L)ᗮ × ker L ↦ g (q.1 + q.2))
    (hg.comp (measurable_fst.subtypeVal.add measurable_snd.subtypeVal))).comp
    e.symm.continuous.measurable

/-- *The coarea formula for linear maps.* Integrating over the fibres of {lean}`L`, each with the
normalized Hausdorff measure of dimension $`\dim E - \dim F`, gives the Jacobian {name}`normDet` of
the adjoint of {lean}`L` times the Lebesgue integral. Both sides vanish when {lean}`L` is not
surjective. -/
theorem lintegral_setLIntegral_preimage_singleton (L : E →ₗ[ℝ] F) {g : E → ℝ≥0∞}
    (hg : AEMeasurable g) :
    ∫⁻ y, ∫⁻ x in L ⁻¹' {y}, g x ∂μHE[finrank ℝ E - finrank ℝ F] =
      ENNReal.ofReal L.adjoint.normDet * ∫⁻ x, g x := by
  by_cases hL : Function.Surjective L
  · obtain ⟨e, hvol, hsec, hdim⟩ := L.exists_orthogonal_ker_equiv hL
    simp_rw [L.setLIntegral_preimage_singleton_eq_lintegral_ker_of_section hsec hdim g]
    rw [hvol, lintegral_smul_measure, lintegral_map_equiv, smul_eq_mul,
      (ker L).lintegral_eq_lintegral_lintegral_add hg]
    simp
  · have hJ : L.adjoint.normDet = 0 := by
      rw [normDet_eq_zero_iff_ker_ne_bot, ← orthogonal_range, Ne,
        Submodule.orthogonal_eq_bot_iff]
      exact mt range_eq_top.mp hL
    rw [hJ, ENNReal.ofReal_zero, zero_mul, ← lintegral_zero]
    exact lintegral_congr_ae
      ((L.ae_preimage_singleton_eq_empty volume hL).mono fun y hy ↦ by simp [hy])

end LinearMap

namespace LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The measurable-set form of linear coarea, used to pass to null sets and
Lebesgue-measurable sets. -/
private theorem lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_measurableSet
    (L : E →ₗ[ℝ] F) {t : Set E} (ht : MeasurableSet t) :
    ∫⁻ y, μHE[finrank ℝ E - finrank ℝ F] (t ∩ L ⁻¹' {y}) =
      ENNReal.ofReal L.adjoint.normDet * volume t := by
  have hind (y : F) :
      ∫⁻ x in L ⁻¹' {y}, t.indicator 1 x ∂μHE[finrank ℝ E - finrank ℝ F] =
        μHE[finrank ℝ E - finrank ℝ F] (t ∩ L ⁻¹' {y}) := by
    rw [lintegral_indicator_one ht, Measure.restrict_apply ht]
  simpa only [hind, lintegral_indicator_one ht] using
    L.lintegral_setLIntegral_preimage_singleton (measurable_one.indicator ht).aemeasurable

/-- Almost every fibre of a Lebesgue-null set is null for Hausdorff measure of dimension
$`\dim E - \dim F`. No measurability assumption on the set is needed. -/
theorem ae_euclideanHausdorffMeasure_inter_preimage_singleton_eq_zero (L : E →ₗ[ℝ] F)
    {s : Set E} (hs : volume s = 0) :
    ∀ᵐ y : F, μHE[finrank ℝ E - finrank ℝ F] (s ∩ L ⁻¹' {y}) = 0 := by
  by_cases hL : Function.Surjective L
  · let t := toMeasurable (volume : Measure E) s
    have ht : MeasurableSet t := measurableSet_toMeasurable _ _
    have htzero : volume t = 0 := by simpa only [t, measure_toMeasurable] using hs
    have hco := lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_measurableSet L ht
    have hmeas : Measurable fun y : F ↦
        μHE[finrank ℝ E - finrank ℝ F] (t ∩ L ⁻¹' {y}) := by
      simpa only [lintegral_indicator_one ht, Measure.restrict_apply ht] using
        L.measurable_setLIntegral_preimage_singleton hL (measurable_one.indicator ht)
    have hzero : (∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (t ∩ L ⁻¹' {y})) = 0 := by
      simpa only [htzero, mul_zero] using hco
    filter_upwards [(lintegral_eq_zero_iff hmeas).mp hzero] with y hy
    exact measure_mono_null (inter_subset_inter_left _ (subset_toMeasurable volume s)) hy
  · filter_upwards [L.ae_preimage_singleton_eq_empty volume hL] with y hy
    simp [hy]

end LinearMap

namespace LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- *The coarea formula for linear maps*, for Lebesgue-measurable sets: integrating the
$`(\dim E - \dim F)`-dimensional measures of the fibres of a set gives the Jacobian of the adjoint
times its volume. -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_singleton (L : E →ₗ[ℝ] F) {s : Set E}
    (hs : NullMeasurableSet s) :
    ∫⁻ y, μHE[finrank ℝ E - finrank ℝ F] (s ∩ L ⁻¹' {y}) =
      ENNReal.ofReal L.adjoint.normDet * volume s := by
  -- Squeeze `s` between measurable sets `t ⊆ s ⊆ u` differing by a null set.
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  set u := toMeasurable volume s
  have hut : volume (u \ t) = 0 :=
    (ae_eq_set.1 (hs.toMeasurable_ae_eq.trans hst.symm)).1
  -- Almost every fibre of the null set `u \ t` is null.
  have hnull := L.ae_euclideanHausdorffMeasure_inter_preimage_singleton_eq_zero hut
  rw [← measure_congr hst,
    ← L.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_measurableSet ht]
  refine lintegral_congr_ae (hnull.mono fun y hy ↦ le_antisymm ?_ (measure_mono ?_))
  · calc μHE[finrank ℝ E - finrank ℝ F] (s ∩ L ⁻¹' {y})
        ≤ μHE[finrank ℝ E - finrank ℝ F] (t ∩ L ⁻¹' {y} ∪ (u \ t) ∩ L ⁻¹' {y}) := by
          refine measure_mono fun x ⟨hxs, hxy⟩ ↦ ?_
          by_cases hxt : x ∈ t
          · exact .inl ⟨hxt, hxy⟩
          · exact .inr ⟨⟨subset_toMeasurable _ _ hxs, hxt⟩, hxy⟩
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hy, add_zero])
  · exact inter_subset_inter_left _ hts

end LinearMap

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *Slicing by orthogonal projections.* Integrating over the fibres of the orthogonal projection
onto {lean}`K`, which are the affine subspaces parallel to {lean}`Kᗮ`, recovers the Lebesgue
integral. -/
theorem lintegral_setLIntegral_preimage_orthogonalProjectionOnto (K : Submodule ℝ E)
    {g : E → ℝ≥0∞} (hg : AEMeasurable g) :
    ∫⁻ y : K, ∫⁻ x in K.orthogonalProjectionOnto ⁻¹' {y}, g x ∂μHE[finrank ℝ E - finrank ℝ K] =
      ∫⁻ x, g x := by
  have h := (K.orthogonalProjectionOnto : E →ₗ[ℝ] K).lintegral_setLIntegral_preimage_singleton hg
  rw [ContinuousLinearMap.adjoint_toLinearMap, K.adjoint_orthogonalProjectionOnto] at h
  simpa using h

end Submodule

namespace LinearMap

open Function

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Ambient almost-everywhere equality descends to Hausdorff-almost-everywhere equality
on almost every fibre of a linear map. -/
theorem ae_ae_eq_restrict_preimage_singleton (L : E →ₗ[ℝ] F)
    {G : Type*} {f g : E → G} (hfg : f =ᵐ[volume] g) :
    ∀ᵐ y : F, f =ᵐ[μHE[finrank ℝ E - finrank ℝ F].restrict (L ⁻¹' {y})] g := by
  filter_upwards [ae_euclideanHausdorffMeasure_inter_preimage_singleton_eq_zero L
    (ae_iff.mp hfg)] with y hy
  apply ae_iff.mpr
  simpa only [Measure.restrict_apply'
    ((measurableSet_singleton y).preimage L.continuous_of_finiteDimensional.measurable)] using hy

/-- The fibre integrals of an a.e.-measurable nonnegative weight along any linear map
are a.e.-measurable functions of the fibre. No finiteness assumption is imposed on either
integral. -/
theorem aemeasurable_setLIntegral_preimage_singleton (L : E →ₗ[ℝ] F)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f volume) :
    AEMeasurable fun y : F ↦ ∫⁻ x in L ⁻¹' {y}, f x ∂μHE[finrank ℝ E - finrank ℝ F] := by
  by_cases hL : Surjective L
  · apply (L.measurable_setLIntegral_preimage_singleton hL hf.measurable_mk).aemeasurable.congr
    filter_upwards [ae_ae_eq_restrict_preimage_singleton L hf.ae_eq_mk] with y hy
    exact (lintegral_congr_ae hy).symm
  · exact (aemeasurable_const (b := (0 : ℝ≥0∞))).congr
      ((L.ae_preimage_singleton_eq_empty volume hL).mono fun y hy ↦ by simp [hy])

/-- A Lebesgue-measurable set is Hausdorff measurable on almost every linear fibre.
This permits null modifications of Borel representatives before taking sections. -/
theorem ae_nullMeasurableSet_restrict_preimage_singleton (L : E →ₗ[ℝ] F)
    {s : Set E} (hs : NullMeasurableSet s volume) :
    ∀ᵐ y : F, NullMeasurableSet s (μHE[finrank ℝ E - finrank ℝ F].restrict (L ⁻¹' {y})) := by
  -- The function form applies to the membership predicates of the two sets.
  filter_upwards [ae_ae_eq_restrict_preimage_singleton L (f := (· ∈ toMeasurable volume s))
    (g := (· ∈ s)) (hs.toMeasurable_ae_eq.mono fun _ h ↦ propext h)] with y hy
  exact (measurableSet_toMeasurable volume s).nullMeasurableSet.congr
    (hy.mono fun _ h ↦ Iff.of_eq h)

/-- Every Bochner-integrable function $`g : E \to V` is
$`\mu\mathrm{HE}[\dim E - \dim F]`-integrable on almost every fibre {forward_lean}`L ⁻¹' {y}` of any
linear map {lean}`L : E →ₗ[ℝ] F`. -/
theorem ae_integrableOn_preimage_singleton (L : E →ₗ[ℝ] F) {V : Type*} [NormedAddCommGroup V]
    {g : E → V} (hg : Integrable g) :
    ∀ᵐ y : F, IntegrableOn g (L ⁻¹' {y}) μHE[finrank ℝ E - finrank ℝ F] := by
  by_cases hL : Surjective L
  · obtain ⟨e, hvol, hsec, hdim⟩ := L.exists_orthogonal_ker_equiv hL
    have hmap : ∀ᵐ y : F ∂(volume : Measure (ker L)ᗮ).map e.toHomeomorph.toMeasurableEquiv,
        IntegrableOn g (L ⁻¹' {y}) μHE[finrank ℝ E - finrank ℝ F] := by
      rw [e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
      filter_upwards [((ker L).integrable_comp_orthogonal_prod hg).prod_left_ae] with w hw
      rw [hdim, ← hsec (e.toHomeomorph.toMeasurableEquiv w),
        L.integrableOn_preimage_singleton_iff_integrable_ker]
      simpa only [ContinuousLinearEquiv.coe_toHomeomorph, Homeomorph.toMeasurableEquiv_coe,
        ContinuousLinearEquiv.symm_apply_apply] using hw
    simpa only [← hvol] using ae_smul_measure hmap (ENNReal.ofReal L.adjoint.normDet)
  · filter_upwards [L.ae_preimage_singleton_eq_empty volume hL] with y hy
    simp [hy]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem setIntegral_preimage_singleton_eq_integral_ker_of_section (L : E →ₗ[ℝ] F)
    {e : (ker L)ᗮ ≃L[ℝ] F} (hsec : ∀ y : F, L (e.symm y : E) = y)
    (hdim : finrank ℝ E - finrank ℝ F = finrank ℝ (ker L)) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : E → V) (y : F) :
    ∫ x in L ⁻¹' {y}, g x ∂μHE[finrank ℝ E - finrank ℝ F] =
      ∫ a : ker L, g ((e.symm y : E) + a) := by
  rw [← L.setIntegral_preimage_singleton_eq_integral_ker (e.symm y), hsec y, hdim]

/-- For any linear map {lean}`L : E →ₗ[ℝ] F` and Bochner-integrable $`g : E \to V`, the fibre
integral $`y \mapsto \int_{L^{-1}(\{y\})} g(x)\, d\mu\mathrm{HE}[\dim E - \dim F](x)` is Bochner
integrable on {lean}`F`. -/
theorem integrable_setIntegral_preimage_singleton (L : E →ₗ[ℝ] F) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E → V} (hg : Integrable g) :
    Integrable (fun y : F ↦ ∫ x in L ⁻¹' {y}, g x ∂μHE[finrank ℝ E - finrank ℝ F]) volume := by
  by_cases hL : Surjective L
  · obtain ⟨e, hvol, hsec, hdim⟩ := L.exists_orthogonal_ker_equiv hL
    simp_rw [L.setIntegral_preimage_singleton_eq_integral_ker_of_section hsec hdim g]
    rw [hvol]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_map_equiv]
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_toHomeomorph,
      Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.symm_apply_apply] using
      ((ker L).integrable_comp_orthogonal_prod hg).integral_prod_right
  · refine (integrable_zero _ _ _).congr ?_
    filter_upwards [L.ae_preimage_singleton_eq_empty volume hL] with y hy
    simp [hy]

/-- *Bochner coarea formula for linear maps.* Integrating a Bochner-integrable {lean}`V`-valued
function over the affine fibres {forward_lean}`L ⁻¹' {y}` gives
{lean}`L.adjoint.normDet • ∫ x, g x`. Both sides vanish when {lean}`L` is not surjective. -/
theorem integral_setIntegral_preimage_singleton (L : E →ₗ[ℝ] F) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E → V} (hg : Integrable g) :
    ∫ y : F, ∫ x in L ⁻¹' {y}, g x ∂μHE[finrank ℝ E - finrank ℝ F] =
      L.adjoint.normDet • ∫ x, g x := by
  by_cases hL : Surjective L
  · obtain ⟨e, hvol, hsec, hdim⟩ := L.exists_orthogonal_ker_equiv hL
    have hcalc : ∫ y : F, (∫ a : ker L, g ((e.symm y : E) + a))
          ∂(ENNReal.ofReal L.adjoint.normDet •
            (volume : Measure (ker L)ᗮ).map e.toHomeomorph.toMeasurableEquiv) =
        L.adjoint.normDet • ∫ x, g x := by
      rw [integral_smul_measure, integral_map_equiv,
        ENNReal.toReal_ofReal L.adjoint.normDet_nonneg,
        (ker L).integral_eq_integral_integral_add hg]
      simp
    simpa only [← hvol,
      L.setIntegral_preimage_singleton_eq_integral_ker_of_section hsec hdim g] using hcalc
  · rw [L.normDet_adjoint_eq_zero_iff.2 hL, zero_smul]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [L.ae_preimage_singleton_eq_empty volume hL] with y hy
    simp [hy]

end LinearMap

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every Bochner-integrable function $`g : E \to V` is
$`\mu\mathrm{HE}[\dim E - \dim K]`-integrable on almost every affine fibre
$`\operatorname{orthogonalProjectionOnto}_K^{-1}(\{y\})` parallel to {lean}`Kᗮ`. -/
theorem ae_integrableOn_preimage_orthogonalProjectionOnto (K : Submodule ℝ E) {V : Type*}
    [NormedAddCommGroup V] {g : E → V} (hg : Integrable g) :
    ∀ᵐ y : K, IntegrableOn g (K.orthogonalProjectionOnto ⁻¹' {y})
      μHE[finrank ℝ E - finrank ℝ K] :=
  (K.orthogonalProjectionOnto : E →ₗ[ℝ] K).ae_integrableOn_preimage_singleton hg

/-- For a subspace $`K \le E` and Bochner-integrable $`g : E \to V`, the affine-slice integral
$`y \mapsto \int_{\operatorname{orthogonalProjectionOnto}_K^{-1}(\{y\})} g(x)\, d\mu\mathrm{HE}[\dim E - \dim K](x)`
is Bochner integrable on {lean}`K`. -/
theorem integrable_setIntegral_preimage_orthogonalProjectionOnto (K : Submodule ℝ E) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E → V} (hg : Integrable g) :
    Integrable (fun y : K ↦ ∫ x in K.orthogonalProjectionOnto ⁻¹' {y}, g x
      ∂μHE[finrank ℝ E - finrank ℝ K]) volume :=
  (K.orthogonalProjectionOnto : E →ₗ[ℝ] K).integrable_setIntegral_preimage_singleton hg

/-- *Bochner slicing by orthogonal projections.* Integrating a Bochner-integrable {lean}`V`-valued
function over the affine subspaces $`\operatorname{orthogonalProjectionOnto}_K^{-1}(\{y\})` parallel
to {lean}`Kᗮ` recovers its Lebesgue Bochner integral over {lean}`E`. -/
theorem integral_setIntegral_preimage_orthogonalProjectionOnto (K : Submodule ℝ E) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E → V} (hg : Integrable g) :
    ∫ y : K, ∫ x in K.orthogonalProjectionOnto ⁻¹' {y}, g x ∂μHE[finrank ℝ E - finrank ℝ K] =
      ∫ x, g x := by
  have h := (K.orthogonalProjectionOnto : E →ₗ[ℝ] K).integral_setIntegral_preimage_singleton hg
  rw [ContinuousLinearMap.adjoint_toLinearMap, K.adjoint_orthogonalProjectionOnto] at h
  simpa using h

end Submodule
