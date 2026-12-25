/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Measure.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^p` of the unit circle as $`L^p` of the interval $`[0, 1]`

The covering map $`\mathbb{R} \to \mathbb{R} / \mathbb{Z}`, restricted to the fundamental domain
$`[0, 1]`, carries Lebesgue measure to the Haar probability measure, and reading a point of the
circle in $`(0, 1]` inverts it ({name}`TauCeti.UnitAddCircle.measurePreserving_coe_Icc`,
{name}`TauCeti.UnitAddCircle.measurePreserving_equivIoc`). Precomposition with these two maps
therefore identifies $`L^p([0, 1], E)` with $`L^p(\mathbb{R} / \mathbb{Z}, E)` for the Haar
probability measure, the measure for which Mathlib defines Fourier coefficients. Through this
identification the Fourier coefficients of a function on $`[0, 1]` are the integrals
$`\int_0^1 e^{-2\pi i n t} g(t) \, dt`.

## Main definitions

* {forward}`TauCeti.UnitAddCircle.intervalLpₗᵢ`: for a scalar field $`\Bbbk`, the linear
  isometric equivalence
  $`L^p([0, 1], E) \simeq_{\ell i[\Bbbk]} L^p(\mathbb{R} / \mathbb{Z}, E)`.

## Main statements

* {forward}`TauCeti.UnitAddCircle.ae_intervalLpₗᵢ_coe`: the image of $`g` takes the value $`g(t)` at
  the point of the circle represented by almost every $`t \in [0, 1]`.
* {forward}`TauCeti.UnitAddCircle.fourierCoeff_intervalLpₗᵢ`: the $`n`-th Fourier coefficient of the
  image of $`g` is $`\int_0^1 e^{-2\pi i n t} g(t) \, dt`.
* {forward}`MeasureTheory.MemLp.exists_periodic_continuous_eLpNorm_sub_le`: continuous functions of
  period one are dense in $`L^p([0, 1), E)` for finite $`p`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti.UnitAddCircle

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- *$`L^p` of the unit circle is $`L^p` of $`[0, 1]`.* The linear isometric equivalence
$`L^p([0, 1], E) \simeq L^p(\mathbb{R} / \mathbb{Z}, E)`, for the Haar probability measure on the
circle, inverse to precomposition with the covering map. -/
def intervalLpₗᵢ :
    Lp E p (volume.restrict (Icc (0 : ℝ) 1)) ≃ₗᵢ[𝕜]
      Lp E p (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
  (Lp.compMeasurePreservingₗᵢEquiv 𝕜 measurePreserving_coe_Icc measurePreserving_equivIoc
    (Eventually.of_forall fun _ ↦ AddCircle.coe_equivIoc)).symm

/-- The image of $`g \in L^p([0, 1], E)` in $`L^p(\mathbb{R} / \mathbb{Z}, E)` takes the value
$`g(t)` at the point of the circle represented by almost every $`t \in [0, 1]`. -/
theorem ae_intervalLpₗᵢ_coe (g : Lp E p (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)),
      intervalLpₗᵢ 𝕜 g (t : UnitAddCircle) = g t := by
  have h := Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 measurePreserving_coe_Icc
    measurePreserving_equivIoc (Eventually.of_forall fun _ ↦ AddCircle.coe_equivIoc)
    (intervalLpₗᵢ 𝕜 g)
  rw [intervalLpₗᵢ, LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h] with t ht
  exact ht.symm

/-- The {lean}`n`-th Fourier coefficient of the image of $`g \in L^p([0, 1], E)` in
$`L^p(\mathbb{R} / \mathbb{Z}, E)` is $`\int_0^1 e^{-2\pi i n t} g(t) \, dt`. -/
theorem fourierCoeff_intervalLpₗᵢ [NormedSpace ℂ E] (g : Lp E p (volume.restrict (Icc (0 : ℝ) 1)))
    (n : ℤ) :
    AddCircle.fourierCoeff (intervalLpₗᵢ 𝕜 g) n =
      ∫ t in (0 : ℝ)..1, AddCircle.fourier (-n) (t : UnitAddCircle) • g t := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, zero_add, div_one, one_smul]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (ae_intervalLpₗᵢ_coe 𝕜 g)] with t ht
  rw [ht]

end TauCeti.UnitAddCircle

namespace MeasureTheory.MemLp

open Function

/-- *Continuous functions of period one are dense in $`L^p([0, 1); E)`* for finite {lean}`p`. -/
theorem exists_periodic_continuous_eLpNorm_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hu : MemLp u p (volume.restrict (Ico (0 : ℝ) 1))) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : ℝ → E, Periodic g 1 ∧ Continuous g ∧
      eLpNorm (u - g) p (volume.restrict (Ico (0 : ℝ) 1)) ≤ ε := by
  -- Transport `u` to the circle through the chart `[0, 1)` and approximate it there.
  set e : UnitAddCircle → ℝ := fun x ↦ (AddCircle.equivIco 1 0 x : ℝ) with he_def
  have he : MeasurePreserving e volume (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable, by
      simpa using AddCircle.map_coe_equivIco_volume (T := 1) 0⟩
  obtain ⟨G, hG, -⟩ := (hu.comp_measurePreserving he).exists_boundedContinuous_eLpNorm_sub_le hp hε
  have hGc : Continuous fun t : ℝ ↦ G t := G.continuous.comp QuotientAddGroup.continuous_mk
  refine ⟨fun t ↦ G t, fun t ↦ by simp, hGc, ?_⟩
  rw [← eLpNorm_comp_measurePreserving (hu.aestronglyMeasurable.sub hGc.aestronglyMeasurable) he]
  convert hG using 2
  ext x
  simp [he_def, AddCircle.coe_equivIco]

end MeasureTheory.MemLp
