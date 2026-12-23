/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Basic
public import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Isometric transport of weighted variation and Gaussian perimeter

A linear isometry equivalence $`e : E \simeq_{\ell i}[\mathbb{R}] E'` carries the weight $`W` on
$`E'` to the weight $`W \circ e` on $`E`. Pulling a function and the weight back along $`e`
preserves the weighted variation when $`e` identifies the source domain $`V` with the target domain
$`\Omega`, as for the canonical pullback $`e^{-1}(\Omega)`
({name}`TopologicalSpace.Opens.comap`); when $`e` only maps $`V` into $`\Omega`, the pulled-back
weighted variation is at most the original one. The same holds for the weighted perimeter
of a preimage or an image. Since the Gaussian weight is invariant under $`e`
({name}`LinearIsometryEquiv.gaussianWeight_comp`), the Gaussian perimeter of a set equals that of
its image, $`P_{\gamma_{E'}}(e(U)) = P_{\gamma_E}(U)`; the companion identity
$`\gamma_{E'}(e(U)) = \gamma_E(U)` for the standard Gaussian measure is
{name (scope := "TauCeti.Probability.Distributions.Gaussian.Symmetry")}`LinearIsometryEquiv.stdGaussian_image`.

## Main declarations

* {forward}`LinearIsometryEquiv.weightedVariation_comp_le`,
  {forward}`LinearIsometryEquiv.weightedVariation_comp` and
  {forward}`LinearIsometryEquiv.weightedVariation_comap`: pulling back into a smaller domain does
  not increase the weighted variation, and exact transport preserves it.
* {forward}`LinearIsometryEquiv.weightedPerimeter_preimage_le`,
  {forward}`LinearIsometryEquiv.weightedPerimeter_preimage`,
  {forward}`LinearIsometryEquiv.weightedPerimeter_comap`,
  {forward}`LinearIsometryEquiv.weightedPerimeter_image`,
  {forward}`LinearIsometryEquiv.weightedPerimeter_image_of_comp_eq` and its whole-space case
  {forward}`LinearIsometryEquiv.weightedPerimeter_top_image_of_comp_eq`: the same for the weighted
  perimeter.
* {forward}`LinearIsometryEquiv.gaussianPerimeter_image` and
  {forward}`LinearIsometryEquiv.gaussianPerimeter_preimage`: invariance of the Gaussian perimeter.

## References

* E. Milman, J. Neeman, _The Gaussian double-bubble and multi-bubble conjectures_, Ann. of Math.
  (2022), Section 2 for the orthogonal invariance of the Gaussian measure and Section 3 for the
  weighted perimeter.
-/

public section

noncomputable section

open MeasureTheory Set TestFunction TopologicalSpace TauCeti
open scoped Distributions

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  {V : Opens E} {Ω : Opens E'} {W : E' → ℝ} {u : E' → ℝ}

namespace LinearIsometryEquiv

/-- Pulling a function and the weight back along a linear isometry equivalence {lean}`e` does not
increase the weighted variation when {lean}`e` maps {lean}`V` into {lean}`Ω`. As for the unweighted
{name (scope := "TauCeti.Analysis.BoundedVariation.Isometry")}`LinearIsometryEquiv.totalVariationOn_comp_le`,
each admissible test field $`X` on {lean}`V` is transported to the field
$`y \mapsto e(X(e^{-1}(y)))` on {lean}`Ω`. -/
theorem weightedVariation_comp_le (e : E ≃ₗᵢ[ℝ] E') (hVO : MapsTo e V Ω) :
    weightedVariation (W ∘ e) V (u ∘ e) ≤ weightedVariation W Ω u := by
  refine weightedVariation_le_iff.mpr fun X hX => ?_
  let e' : E ≃L[ℝ] E' := e.toContinuousLinearEquiv
  have hVO' : MapsTo e' V Ω := by rwa [coe_toContinuousLinearEquiv]
  -- The transported field `y ↦ e (X (e.symm y))`, a test vector field on `Ω`.
  let Y : 𝓓(Ω, E') := postcompCLM (e' : E →L[ℝ] E') (e'.transportTestFunction ℝ hVO' X)
  have hY (x : E) : Y (e x) = e (X x) := by
    simp [Y, e', ContinuousLinearEquiv.transportTestFunction_apply]
  have hdiv (x : E) : divergenceCLM Y (e x) = divergenceCLM X x := by
    simp only [Y, ContinuousLinearEquiv.divergenceCLM_postcompCLM_transportTestFunction,
      ContinuousLinearEquiv.transportTestFunction_apply, e', coe_symm_toContinuousLinearEquiv,
      symm_apply_apply]
  have hW (x : E) : fderiv ℝ (W ∘ e) x (X x) = fderiv ℝ W (e x) (Y (e x)) := by
    have h := e'.comp_right_fderiv (f := W) (x := x)
    rw [coe_toContinuousLinearEquiv] at h
    rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      coe_toContinuousLinearEquiv, hY]
  have hpair : (∫ x, (divergenceCLM X x - fderiv ℝ (W ∘ e) x (X x)) *
        Real.exp (-(W ∘ e) x) * (u ∘ e) x) =
      ∫ y, (divergenceCLM Y y - fderiv ℝ W y (Y y)) * Real.exp (-W y) * u y := by
    rw [← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding]
    simp [hdiv, hW]
  rw [hpair]
  refine ofReal_integral_le_weightedVariation Y fun y => ?_
  rw [← e.apply_symm_apply y, hY, e.norm_map]
  exact hX (e.symm y)

/-- *Isometry invariance of the weighted variation.* If a linear isometry equivalence {lean}`e`
identifies {lean}`V` with {lean}`Ω`, then pulling a function and the weight back along {lean}`e`
does not change the weighted variation. -/
theorem weightedVariation_comp (e : E ≃ₗᵢ[ℝ] E') (hVO : MapsTo e V Ω)
    (hOV : MapsTo e.symm Ω V) :
    weightedVariation (W ∘ e) V (u ∘ e) = weightedVariation W Ω u := by
  refine le_antisymm (weightedVariation_comp_le e hVO) ?_
  simpa [Function.comp_def] using
    weightedVariation_comp_le (W := W ∘ e) (u := u ∘ e) e.symm hOV

/-- The weighted variation is invariant when a function, the weight and the domain are pulled back
along a linear isometry equivalence, with the pulled-back domain written canonically as the
preimage open set. -/
theorem weightedVariation_comap (e : E ≃ₗᵢ[ℝ] E') :
    weightedVariation (W ∘ e) (Opens.comap (ContinuousMap.ofClass e) Ω) (u ∘ e) =
      weightedVariation W Ω u :=
  weightedVariation_comp e (fun _ hx => Opens.mem_comap.mp hx)
    fun y hy => Opens.mem_comap.mpr (by simpa using hy)

omit [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] in
/-- The weighted perimeter of a preimage is the weighted variation of the pulled-back indicator. -/
private theorem weightedPerimeter_preimage_eq_weightedVariation (f : E → E') (s : Set E') :
    weightedPerimeter (W ∘ f) V (f ⁻¹' s) = weightedVariation (W ∘ f) V (s.indicator 1 ∘ f) := by
  rw [weightedPerimeter_def]
  exact congrArg _ (funext fun _ => Set.indicator_comp_right (g := fun _ => (1 : ℝ)) f)

/-- Pulling a set and the weight back along a linear isometry equivalence {lean}`e` does not
increase the weighted perimeter when {lean}`e` maps {lean}`V` into {lean}`Ω`. -/
theorem weightedPerimeter_preimage_le (e : E ≃ₗᵢ[ℝ] E') (hVO : MapsTo e V Ω) (s : Set E') :
    weightedPerimeter (W ∘ e) V (e ⁻¹' s) ≤ weightedPerimeter W Ω s := by
  rw [weightedPerimeter_preimage_eq_weightedVariation, weightedPerimeter_def]
  exact weightedVariation_comp_le e hVO

/-- *Isometry invariance of the weighted perimeter.* If a linear isometry equivalence {lean}`e`
identifies {lean}`V` with {lean}`Ω`, then the weighted perimeter in {lean}`V` of the preimage of
{lean}`s` for the pulled-back weight equals the weighted perimeter of {lean}`s` in {lean}`Ω`. -/
theorem weightedPerimeter_preimage (e : E ≃ₗᵢ[ℝ] E') (hVO : MapsTo e V Ω)
    (hOV : MapsTo e.symm Ω V) (s : Set E') :
    weightedPerimeter (W ∘ e) V (e ⁻¹' s) = weightedPerimeter W Ω s := by
  rw [weightedPerimeter_preimage_eq_weightedVariation, weightedPerimeter_def]
  exact weightedVariation_comp e hVO hOV

/-- The weighted perimeter is invariant when a set, the weight and the domain are pulled back along
a linear isometry equivalence, with the pulled-back domain written canonically as the preimage open
set. -/
theorem weightedPerimeter_comap (e : E ≃ₗᵢ[ℝ] E') (s : Set E') :
    weightedPerimeter (W ∘ e) (Opens.comap (ContinuousMap.ofClass e) Ω) (e ⁻¹' s) =
      weightedPerimeter W Ω s := by
  rw [weightedPerimeter_preimage_eq_weightedVariation, weightedPerimeter_def]
  exact weightedVariation_comap e

/-- The image of a set under a linear isometry equivalence {lean}`e` identifying {lean}`V` with
{lean}`Ω` has, in {lean}`Ω` and for the pushed-forward weight, the weighted perimeter of the
original set in {lean}`V`. -/
theorem weightedPerimeter_image {W : E → ℝ} (e : E ≃ₗᵢ[ℝ] E') (hVO : MapsTo e V Ω)
    (hOV : MapsTo e.symm Ω V) (s : Set E) :
    weightedPerimeter (W ∘ e.symm) Ω (e '' s) = weightedPerimeter W V s := by
  rw [e.image_eq_preimage_symm]
  exact weightedPerimeter_preimage e.symm hOV (by simpa using hVO) s

/-- The image of a set under a linear isometry equivalence {lean}`e` identifying {lean}`V` with
{lean}`Ω` has, in {lean}`Ω` and for a weight {lean}`W'` with $`W' \circ e = W`, the weighted
perimeter of the original set in {lean}`V` for {lean}`W`. -/
theorem weightedPerimeter_image_of_comp_eq {W : E → ℝ} {W' : E' → ℝ} (e : E ≃ₗᵢ[ℝ] E')
    (hW : W' ∘ e = W) (hVO : MapsTo e V Ω) (hOV : MapsTo e.symm Ω V) (s : Set E) :
    weightedPerimeter W' Ω (e '' s) = weightedPerimeter W V s := by
  rw [← e.weightedPerimeter_image hVO hOV s, ← hW, Function.comp_assoc, e.self_comp_symm,
    Function.comp_id]

/-- The image of a set under a linear isometry equivalence {lean}`e` has, on the whole space and for
a weight {lean}`W'` with $`W' \circ e = W`, the weighted perimeter of the original set for
{lean}`W`. -/
theorem weightedPerimeter_top_image_of_comp_eq {W : E → ℝ} {W' : E' → ℝ} (e : E ≃ₗᵢ[ℝ] E')
    (hW : W' ∘ e = W) (s : Set E) : weightedPerimeter W' ⊤ (e '' s) = weightedPerimeter W ⊤ s :=
  e.weightedPerimeter_image_of_comp_eq hW (mapsTo_univ _ _) (mapsTo_univ _ _) s

/-- *Isometry invariance of the Gaussian perimeter.* The Gaussian perimeter of the preimage of a
set under a linear isometry equivalence is the Gaussian perimeter of the set. -/
@[simp]
theorem gaussianPerimeter_preimage (e : E ≃ₗᵢ[ℝ] E') (s : Set E') :
    gaussianPerimeter (e ⁻¹' s) = gaussianPerimeter s := by
  rw [gaussianPerimeter_def, gaussianPerimeter_def, ← gaussianWeight_comp e]
  exact weightedPerimeter_preimage e (mapsTo_univ _ _) (mapsTo_univ _ _) s

/-- *Isometry invariance of the Gaussian perimeter.* For a linear isometry equivalence
{lean}`e : E ≃ₗᵢ[ℝ] E'`, $`P_{\gamma_{E'}}(e(U)) = P_{\gamma_E}(U)`. -/
@[simp]
theorem gaussianPerimeter_image (e : E ≃ₗᵢ[ℝ] E') (s : Set E) :
    gaussianPerimeter (e '' s) = gaussianPerimeter s := by
  rw [e.image_eq_preimage_symm, gaussianPerimeter_preimage]

end LinearIsometryEquiv
