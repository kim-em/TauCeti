/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Integration and commutation lemmas for measure convolution

Noncommutative Lebesgue integral, total-mass, set-measure, and commutation lemmas for
multiplicative measure convolution ({name}`MeasureTheory.Measure.mconv`), together with their
{attr}`@[to_additive]` counterparts:

* {forward}`MeasureTheory.Measure.mconv_eq_zero_of_not_sfinite_right` and
  {forward}`MeasureTheory.Measure.mconv_apply_univ`: zero-on-non-s-finite and total-mass formulas.
* {forward}`MeasureTheory.Measure.lintegral_mconv_dirac`,
  {forward}`MeasureTheory.Measure.lintegral_dirac_mconv`,
  {forward}`MeasureTheory.Measure.lintegral_mconv_symm`, and
  {forward}`MeasureTheory.Measure.mconv_apply_eq_lintegral`: noncommutative integration and
  set-measure formulas for $`\mu \ast_m \nu`.
* {forward}`MeasureTheory.Measure.lintegral_addMonoidHom_conv`: under the convolution of two
  probability measures, the lower integrals of a measurable additive observable in $`[0, \infty]`
  add.
* {forward}`MeasureTheory.Measure.mconv_comm_of_ae_dirac_comm`: if $`\operatorname{dirac}(s)`
  commutes with $`\nu` for $`\mu`-a.e. $`s`, then $`\mu \ast_m \nu = \nu \ast_m \mu`.
* {forward}`MeasureTheory.Measure.lintegral_eq_of_dirac_mconv_eq`: in a measurable group,
  $`\operatorname{dirac}(s) \ast_m \mu = \mu \ast_m \operatorname{dirac}(t)` implies invariance of
  $`\int^{-} \cdot \, \partial\mu` under $`x \mapsto s^{-1} \cdot x \cdot t`.

## References

* [https://github.com/lsernau/grh-lean][grhlean]
  ([72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
  Anthropic, PBC), [grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean][FloorMeasures].

[grhlean]: https://github.com/lsernau/grh-lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FloorMeasures]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory

namespace MeasureTheory.Measure

/-- Convolution with a non-s-finite measure on the right is zero. -/
@[to_additive /-- Convolution with a non-s-finite measure on the right is zero. -/]
theorem mconv_eq_zero_of_not_sfinite_right {M : Type*} [Monoid M] [MeasurableSpace M]
    (μ : Measure M) {ν : Measure M} (hν : ¬ SFinite ν) : μ ∗ₘ ν = 0 := by
  rw [mconv, prod_eq_zero_of_not_sfinite hν, Measure.map_zero]

section Convolution
variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M]

/-- The total mass of {lean}`μ ∗ₘ ν` is the product of the total masses of {lean}`μ` and {lean}`ν`.
-/
@[to_additive /-- The total mass of $`\mu * \nu` is the product of the total masses of {lean}`μ` and
{lean}`ν`. -/]
theorem mconv_apply_univ (μ ν : Measure M) [SFinite ν] :
    (μ ∗ₘ ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [mconv, map_apply measurable_mul .univ, Set.preimage_univ, ← Set.univ_prod_univ, prod_prod]

/-- Integrating against {lean}`μ ∗ₘ dirac s` shifts the argument on the right by {lean}`s`. -/
@[to_additive /-- Integrating against {lean}`μ ∗ dirac s` shifts the argument on the right by
{lean}`s`. -/]
theorem lintegral_mconv_dirac {μ : Measure M} {f : M → ℝ≥0∞} (hf : Measurable f) (s : M) :
    ∫⁻ x, f x ∂(μ ∗ₘ dirac s) = ∫⁻ x, f (x * s) ∂μ :=
  (lintegral_mconv hf).trans <|
    lintegral_congr fun x ↦ lintegral_dirac' s (hf.comp (measurable_const_mul x))

/-- Integrating against {lean}`dirac s ∗ₘ μ` shifts the argument on the left by {lean}`s`. -/
@[to_additive /-- Integrating against {lean}`dirac s ∗ μ` shifts the argument on the left by
{lean}`s`. -/]
theorem lintegral_dirac_mconv {μ : Measure M} [SFinite μ] (s : M) {f : M → ℝ≥0∞}
    (hf : AEMeasurable f (dirac s ∗ₘ μ)) : ∫⁻ x, f x ∂(dirac s ∗ₘ μ) = ∫⁻ x, f (s * x) ∂μ := by
  rw [dirac_mconv] at hf ⊢; exact lintegral_map' hf (measurable_const_mul s).aemeasurable

/-- Iterated-integral formula for {lean}`μ ∗ₘ ν` with the right factor outside. -/
@[to_additive /-- Iterated-integral formula for $`\mu * \nu` with the right factor outside. -/]
theorem lintegral_mconv_symm {μ ν : Measure M} [SFinite μ] [SFinite ν] {f : M → ℝ≥0∞}
    (hf : AEMeasurable f (μ ∗ₘ ν)) : ∫⁻ z, f z ∂(μ ∗ₘ ν) = ∫⁻ y, ∫⁻ x, f (x * y) ∂μ ∂ν :=
  (lintegral_map' hf measurable_mul.aemeasurable).trans
    (lintegral_prod_symm _ (hf.comp_measurable measurable_mul))

/-- The mass of a measurable set {lean}`s` under {lean}`μ ∗ₘ ν` is
{lean}`∫⁻ y, μ {x | x * y ∈ s} ∂ν`. -/
@[to_additive /-- The mass of {lean}`s` under $`\mu * \nu` is {lean}`∫⁻ y, μ {x | x + y ∈ s} ∂ν`.
-/]
theorem mconv_apply_eq_lintegral {μ ν : Measure M} [SFinite μ] [SFinite ν] {s : Set M}
    (hs : MeasurableSet s) : (μ ∗ₘ ν) s = ∫⁻ y, μ {x | x * y ∈ s} ∂ν :=
  (map_apply measurable_mul hs).trans (prod_apply_symm (measurable_mul hs))

/-- If $`\operatorname{dirac}(s)` commutes with {lean}`ν` for {lean}`μ`-a.e. $`s`, then
{lean}`μ ∗ₘ ν = ν ∗ₘ μ`. -/
@[to_additive /-- If $`\operatorname{dirac}(s)` commutes with {lean}`ν` for {lean}`μ`-a.e. $`s`,
then $`\mu * \nu = \nu * \mu`. -/]
theorem mconv_comm_of_ae_dirac_comm {μ ν : Measure M} [SFinite μ] [SFinite ν]
    (h : ∀ᵐ s ∂μ, dirac s ∗ₘ ν = ν ∗ₘ dirac s) : μ ∗ₘ ν = ν ∗ₘ μ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  calc ∫⁻ x, f x ∂(μ ∗ₘ ν) = ∫⁻ s, ∫⁻ y, f (s * y) ∂ν ∂μ := lintegral_mconv hf
    _ = ∫⁻ s, ∫⁻ y, f (y * s) ∂ν ∂μ := lintegral_congr_ae <| h.mono fun s hs ↦ by
        dsimp only; rw [← lintegral_dirac_mconv s hf.aemeasurable, hs, lintegral_mconv_dirac hf]
    _ = ∫⁻ x, f x ∂(ν ∗ₘ μ) := (lintegral_mconv_symm hf.aemeasurable).symm
end Convolution

/-- The lower integral of a measurable additive observable with values in $`[0, \infty]` under the
convolution of two probability measures is the sum of its lower integrals under the factors. -/
theorem lintegral_addMonoidHom_conv {α : Type*} [AddMonoid α] [MeasurableSpace α]
    [MeasurableAdd₂ α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α →+ ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂(μ ∗ ν) = ∫⁻ x, f x ∂μ + ∫⁻ x, f x ∂ν := by
  have hx (x : α) : ∫⁻ y, f (x + y) ∂ν = f x + ∫⁻ y, f y ∂ν := by
    simp only [map_add]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  simp only [lintegral_conv hf, hx]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- If {lean}`dirac s ∗ₘ μ = μ ∗ₘ dirac t` in a measurable group,
$`x \mapsto s^{-1} \cdot x \cdot t` fixes $`\int^{-} \cdot \, \partial\mu`. -/
@[to_additive /-- If {lean}`dirac s ∗ μ = μ ∗ dirac t`, $`x \mapsto -s + x + t` fixes
$`\int^{-} \cdot \, \partial\mu`. -/]
theorem lintegral_eq_of_dirac_mconv_eq {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] {μ : Measure G} {f : G → ℝ≥0∞} {s t : G}
    (h : dirac s ∗ₘ μ = μ ∗ₘ dirac t) : ∫⁻ x, f x ∂μ = ∫⁻ x, f (s⁻¹ * x * t) ∂μ := by
  by_cases hμ : SFinite μ
  · have h' := congrArg (fun ρ ↦ ∫⁻ x, f (s⁻¹ * x) ∂ρ) h
    rw [dirac_mconv, mconv_dirac] at h'
    have hL := lintegral_map_equiv (fun x ↦ f (s⁻¹ * x)) (MeasurableEquiv.mulLeft s) (μ := μ)
    have hR := lintegral_map_equiv (fun x ↦ f (s⁻¹ * x)) (MeasurableEquiv.mulRight t) (μ := μ)
    simpa only [MeasurableEquiv.coe_mulLeft, MeasurableEquiv.coe_mulRight, inv_mul_cancel_left,
      mul_assoc] using hL.symm.trans (h'.trans hR)
  · have h1 := congrArg (· Set.univ) h
    rw [mconv_eq_zero_of_not_sfinite_right _ hμ, mconv_apply_univ] at h1
    have hμ0 : μ = 0 := by simpa using h1.symm
    exact (hμ (by rw [hμ0]; infer_instance)).elim

end MeasureTheory.Measure
