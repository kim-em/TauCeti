/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Convolution.Derivative
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Injective
import scripts.DocRoles

set_option doc.verso true

/-!
# Whole-space Sobolev fields in $`L^p(\mu; F)`

For $`\Omega = \top`, the field selected by an element of a weak-derivative graph
{name}`TauCeti.WeakDerivStep` over the open set $`\top` is a class in $`L^p(\mu|_{\top}; F)`. The
measure $`\mu|_{\top}` equals $`\mu`, but the two $`L^p` spaces are different types. Operators on
the whole space, such as translations, convolutions and Fourier multipliers, act on $`L^p(\mu; F)`.
{forward}`TauCeti.WeakDerivStep.topBaseL` is the same field as a class in $`L^p(\mu; F)`, with the
same representative. In the same way, {forward}`TauCeti.WeakDerivStep.topWeakFDerivL` is its weak
derivative as a class in the $`L^p` space over $`\mu` of continuous $`\mathbb{R}`-linear maps from
$`E` to $`F`; it is a weak derivative of the field in $`L^p(\mu; F)`
({forward}`TauCeti.WeakDerivStep.hasWeakFDerivOn_topBaseL`). Conversely,
{forward}`TauCeti.WeakDerivStep.mkTop` builds an element of the graph from a field in $`L^p(\mu; F)`
and a weak derivative of it in the $`L^p` space over $`\mu` of continuous $`\mathbb{R}`-linear maps
from $`E` to $`F`. For separable $`F` and $`p < \infty`,
{forward (full := TauCeti.WeakDerivStep.topBaseL)}`topBaseL` detects the measurability of paths in
the graph ({forward}`TauCeti.WeakDerivStep.aestronglyMeasurable_topBaseL_comp_iff`).

Convolution with a compactly supported $`C^1` kernel maps all of $`L^p(\mu; F)` into the first-order
Sobolev space ({forward}`TauCeti.WeakDerivStep.exists_topBaseL_eq_convolutionLp`).

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.3.1 (mollification in Sobolev spaces).
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped ENNReal Convolution

section Field

variable {E F X : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The field selected by {lean}`base`, for a weak-derivative graph over the whole space, as a class
in $`L^p(\mu; F)` instead of $`L^p(\mu|_{\top}; F)`. -/
def topBaseL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E))) :
    WeakDerivStep μ ⊤ p base →L[ℝ] Lp F p μ :=
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).toLinearIsometry.toContinuousLinearMap
    |>.comp (base.comp (prevL base))

/-- {name}`topBaseL` is the field selected by {lean}`base`, transported along
{lean}`μ.restrict ⊤ = μ`. -/
theorem topBaseL_apply (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) :
    topBaseL base u =
      castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) (base (prev base u)) := by
  rw [← prevL_apply]
  rfl

/-- Passing from {lean}`μ.restrict ⊤` to {lean}`μ` does not change the representative of the field.
-/
@[simp]
theorem coeFn_topBaseL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) : ⇑(topBaseL base u) = base (prev base u) :=
  funext fun x ↦ by rw [topBaseL_apply, coeFn_castLpₗᵢ]

/-- Passing from {lean}`μ.restrict ⊤` to {lean}`μ` does not change the $`L^p` norm of the field. -/
@[simp]
theorem norm_topBaseL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) : ‖topBaseL base u‖ = ‖base (prev base u)‖ := by
  rw [topBaseL_apply, LinearIsometryEquiv.norm_map]

/-- If {lean}`base` is injective, then an element of the graph is determined by its field in
$`L^p(\mu; F)`. -/
theorem topBaseL_injective [FiniteDimensional ℝ E] [BorelSpace E]
    {base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E))} (hbase : Function.Injective base) :
    Function.Injective (topBaseL base) := fun u v h ↦ by
  rw [topBaseL_apply, topBaseL_apply] at h
  exact ext (hbase (LinearIsometryEquiv.injective _ h))

/-- *Measurability of paths in $`W^{1,p}`.* For a separable space {lean}`F` and $`p < \infty`, a
path in the weak-derivative graph over $`L^p(\mu; F)` is almost everywhere strongly measurable if
and only if its path of fields in $`L^p(\mu; F)` is. This holds because the graph is separable and
its fields determine its elements. -/
theorem aestronglyMeasurable_topBaseL_comp_iff [FiniteDimensional ℝ E] [BorelSpace E]
    [SecondCountableTopology F] (hp : p ≠ ∞) {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U : α → WeakDerivStep μ ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))} :
    AEStronglyMeasurable (fun t ↦ topBaseL _ (U t)) ν ↔ AEStronglyMeasurable U ν := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  have : SecondCountableTopology (WeakDerivStepJetLp μ ⊤ p
      (Lp F p (μ.restrict (⊤ : Opens E))) F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toHomeomorph.secondCountableTopology
  exact (topBaseL _).continuous.aestronglyMeasurable_comp_iff_of_injective
    (topBaseL_injective Function.injective_id)

/-- The weak derivative, for a weak-derivative graph over the whole space, as a class in the $`L^p`
space over $`\mu` of continuous $`\mathbb{R}`-linear maps from $`E` to $`F` instead of
{lean}`MeasureTheory.Lp (E →L[ℝ] F) p (μ.restrict (⊤ : Opens E))`. -/
def topWeakFDerivL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E))) :
    WeakDerivStep μ ⊤ p base →L[ℝ] Lp (E →L[ℝ] F) p μ :=
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).toLinearIsometry.toContinuousLinearMap
    |>.comp (weakFDerivL base)

/-- {name}`topWeakFDerivL` is the weak derivative, transported along {lean}`μ.restrict ⊤ = μ`. -/
theorem topWeakFDerivL_apply (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) :
    topWeakFDerivL base u =
      castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) (weakFDeriv base u) := by
  rw [← weakFDerivL_apply]
  rfl

/-- Passing from {lean}`μ.restrict ⊤` to {lean}`μ` does not change the representative of the weak
derivative. -/
@[simp]
theorem coeFn_topWeakFDerivL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) : ⇑(topWeakFDerivL base u) = weakFDeriv base u :=
  funext fun x ↦ by rw [topWeakFDerivL_apply, coeFn_castLpₗᵢ]

/-- Passing from {lean}`μ.restrict ⊤` to {lean}`μ` does not change the $`L^p` norm of the weak
derivative. -/
@[simp]
theorem norm_topWeakFDerivL (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E)))
    (u : WeakDerivStep μ ⊤ p base) : ‖topWeakFDerivL base u‖ = ‖weakFDeriv base u‖ := by
  rw [topWeakFDerivL_apply, LinearIsometryEquiv.norm_map]

/-- For a weak-derivative graph over the whole space, the weak derivative as a class in the $`L^p`
space over $`\mu` of continuous $`\mathbb{R}`-linear maps from $`E` to $`F` is a weak derivative of
the selected field as a class in $`L^p(\mu; F)`. -/
theorem hasWeakFDerivOn_topBaseL [IsLocallyFiniteMeasure μ]
    (base : X →L[ℝ] Lp F p (μ.restrict (⊤ : Opens E))) (u : WeakDerivStep μ ⊤ p base) :
    HasWeakFDerivOn μ ⊤ (topBaseL base u) (topWeakFDerivL base u) := by
  simpa only [coeFn_topBaseL, coeFn_topWeakFDerivL] using hasWeakFDerivOn_base_prev base u

/-- The element of the whole-space graph over $`L^p(\mu; F)` with field $`f \in L^p(\mu; F)` and
weak derivative $`D` in the $`L^p` space over $`\mu` of continuous $`\mathbb{R}`-linear maps from
$`E` to $`F`, transported along {lean}`μ = μ.restrict ⊤`. -/
def mkTop (f : Lp F p μ) (D : Lp (E →L[ℝ] F) p μ) (h : HasWeakFDerivOn μ ⊤ f D) :
    WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))) :=
  mk _ (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm f)
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ).symm D) <| by
    rw [ContinuousLinearMap.id_apply, funext (coeFn_castLpₗᵢ (𝕜 := ℝ) _ f),
      funext (coeFn_castLpₗᵢ (𝕜 := ℝ) _ D)]
    exact h

/-- The field of {lean}`mkTop f D h` in $`L^p(\mu; F)` is {lean}`f`. -/
theorem topBaseL_mkTop (f : Lp F p μ) (D : Lp (E →L[ℝ] F) p μ) (h : HasWeakFDerivOn μ ⊤ f D) :
    topBaseL _ (mkTop f D h) = f := by
  rw [topBaseL_apply, mkTop, prev_mk, ContinuousLinearMap.id_apply,
    ← castLpₗᵢ_symm (Measure.restrict_coe_opens_top μ), LinearIsometryEquiv.apply_symm_apply]

/-- The weak derivative of {lean}`mkTop f D h` in the $`L^p` space over $`\mu` of continuous
$`\mathbb{R}`-linear maps from $`E` to $`F` is {lean}`D`. -/
theorem topWeakFDerivL_mkTop (f : Lp F p μ) (D : Lp (E →L[ℝ] F) p μ)
    (h : HasWeakFDerivOn μ ⊤ f D) : topWeakFDerivL _ (mkTop f D h) = D := by
  rw [topWeakFDerivL_apply, mkTop, weakFDeriv_mk,
    ← castLpₗᵢ_symm (Measure.restrict_coe_opens_top μ), LinearIsometryEquiv.apply_symm_apply]

end Field

section Convolution

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Mollification maps $`L^p` into the first-order Sobolev space.* For $`p < \infty`, the
convolution of a field in $`L^p(\mu; F)` with a compactly supported $`C^1` scalar kernel {lean}`ρ`
has a weak derivative in $`L^p`, namely the convolution of {lean}`f` with the derivative of
{lean}`ρ`. -/
theorem exists_topBaseL_eq_convolutionLp (hp : p ≠ ∞) {ρ : E → ℝ} (hρc : HasCompactSupport ρ)
    (hρ : ContDiff ℝ 1 ρ) (f : Lp F p μ) :
    ∃ w : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))),
      topBaseL _ w = convolutionLp hp ρ μ f ∧
        ⇑(weakFDeriv _ w) =ᵐ[μ]
          fderiv ℝ ρ ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E, μ] (f : E → F) := by
  have hf : LocallyIntegrable f μ := (Lp.memLp f).locallyIntegrable Fact.out
  have hρi : Integrable ρ μ := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hρ'i : Integrable (fderiv ℝ ρ) μ :=
    (hρ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hρc.fderiv ℝ)
  -- The derivative of `ρ ⋆ f` is `Dρ ⋆ f`, which is in `Lᵖ` by Young's inequality.
  have hd (x : E) := hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ hf x
  have hDg := hρc.fderiv_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hρ hf
  obtain ⟨w, hw, hwD⟩ := exists_prev_ae_eq_and_weakFDeriv_ae_eq_of_differentiableOn
    (mu := μ) (Omega := ⊤) (p := p) (g := ρ ⋆[lsmul ℝ ℝ, μ] f)
    (fun x _ ↦ (hd x).differentiableAt)
    (by simpa using hρi.memLp_convolution (lsmul ℝ ℝ) (Lp.memLp f) Fact.out)
    (by simpa [hDg] using
      hρ'i.memLp_convolution ((lsmul ℝ ℝ).precompL E) (Lp.memLp f) Fact.out)
  refine ⟨w, Lp.ext ?_, ?_⟩
  · rw [coeFn_topBaseL]
    exact (hw.filter_mono Measure.ae_le_ae_restrict_coe_opens_top).trans
      (convolutionLp_ae_eq_convolution_coeFn hp hρi f).symm
  · rw [← hDg]
    exact hwD.filter_mono Measure.ae_le_ae_restrict_coe_opens_top

end Convolution

end TauCeti.WeakDerivStep
