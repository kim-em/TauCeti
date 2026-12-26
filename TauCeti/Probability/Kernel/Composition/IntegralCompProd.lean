/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Bochner integrals against the composition-product of a measure and a kernel

This file provides measure-level Bochner integrability for the composition-product
$`\mu \otimes_m \kappa` of an s-finite measure $`\mu`, a {name}`MeasureTheory.Measure` on $`\alpha`
and an s-finite kernel $`\kappa`, a {name}`ProbabilityTheory.Kernel` from $`\alpha` to $`\beta`,
complementing Mathlib's {module}`Mathlib.Probability.Kernel.Composition.IntegralCompProd`, the
change of measure in the first coordinate, and the Cauchy–Schwarz inequality in the fibres of a
kernel whose measures give bounded mass to a set $`V`. The change of measure is for s-finite $`\mu`
and σ-finite $`\nu` with $`\nu \ll \mu` and a Lebesgue decomposition of $`\nu` with respect to
$`\mu` (automatic for σ-finite $`\mu`): for every function $`f`,
$`\int f \, d(\nu \otimes_m \kappa) = \int \frac{d\nu}{d\mu}(x) \bullet f(x, y) \, d(\mu \otimes_m \kappa)`,
with no integrability assumption.

## Main statements

* {forward}`MeasureTheory.Integrable.integral_measure_compProd`: if $`f : \alpha \times \beta \to E`
  is integrable with respect to $`\mu \otimes_m \kappa`, then
  $`a \mapsto \int f(a, b) \, d\kappa(a)(b)` is integrable with respect to $`\mu`.
* {forward}`MeasureTheory.Measure.integral_compProd_eq_integral_rnDeriv_smul`,
  {forward}`MeasureTheory.Measure.integral_compProd_eq_integral_rnDeriv_mul`: the change of measure
  $`\int f \, d(\nu \otimes_m \kappa) = \int \frac{d\nu}{d\mu}(x) \bullet f(x, y) \, d(\mu \otimes_m \kappa)`
  for $`\nu \ll \mu`, for Banach-space-valued and for real-valued $`f`.
* {forward}`MeasureTheory.Measure.lintegral_eNorm_integral_kernel_sq_le`: *Cauchy–Schwarz in the
  fibres*; if $`\|f\|^2` is measurable, $`\kappa a V \le M` and $`f(a, b) = 0` for $`b \notin V`
  almost everywhere, then
  $`\int \left\|\int f(a, b) \, d\kappa_a(b)\right\|^2 \, d\mu(a) \le M \cdot \int \|f\|^2 \, d(\mu \otimes_m \kappa)`.
* {forward}`MeasureTheory.Measure.eNorm_integral_prod_compProd_sq_le`: Cauchy–Schwarz in the first
  of three variables $`(y, a, b)` against $`(\nu \times \mu) \otimes_m \eta`, for $`f` vanishing
  a.e. unless $`y \in S`.

## Provenance

The last two results are adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), folder grh,
file [src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean][FourierKernels] (its Cauchy–Schwarz lemma
in the fibres of a kernel, its Cauchy–Schwarz lemma in the first of three variables), for functions
with values in any real normed space and with almost-everywhere hypotheses; grh-lean's auxiliary
lemma on the integrability of the fiberwise integral is
{forward}`MeasureTheory.Integrable.integral_measure_compProd`.

[FourierKernels]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FourierKernels.lean
-/

public section

noncomputable section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Integrable

/-- If {lean}`f` is integrable with respect to {lean}`μ ⊗ₘ κ`, then the fiberwise integral
$`a \mapsto \int f(a, b) \, d\kappa(a)(b)` is integrable with respect to {lean}`μ`.

This is the measure-level counterpart of Mathlib's
{name}`MeasureTheory.Integrable.integral_compProd`. -/
theorem integral_measure_compProd {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [SFinite μ] {κ : Kernel α β}
    [IsSFiniteKernel κ] {f : α × β → E} (hf : Integrable f (μ ⊗ₘ κ)) :
    Integrable (fun a ↦ ∫ b, f (a, b) ∂κ a) μ := by
  rw [← Kernel.const_compProd_prodMkLeft_apply Unit μ κ ()] at hf
  simpa [Kernel.prodMkLeft_apply, Kernel.const_apply] using hf.integral_compProd

end MeasureTheory.Integrable

namespace MeasureTheory.Measure

/-- *Change of measure in the first coordinate of a composition-product (covariate shift).* If an
s-finite law {lean}`μ` and a σ-finite law {lean}`ν` of the first coordinate share the kernel
{lean}`κ`, {lean}`ν` has a Lebesgue decomposition with respect to {lean}`μ` (as it does when
{lean}`μ` is σ-finite) and $`\nu \ll \mu`, then for every function {lean}`f` with values in a real
Banach space the integral against {lean}`ν ⊗ₘ κ` is the integral against {lean}`μ ⊗ₘ κ` weighted by
the Radon–Nikodym derivative $`d\nu/d\mu` of the first coordinate. No integrability is needed: when
{lean}`f` is not integrable against {lean}`ν ⊗ₘ κ`, both sides are $`0`; when {lean}`κ` is not
s-finite, both composition-products are $`0`. -/
theorem integral_compProd_eq_integral_rnDeriv_smul {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] (μ ν : Measure α)
    [SFinite μ] [SigmaFinite ν] [ν.HaveLebesgueDecomposition μ] (κ : Kernel α β) (hac : ν ≪ μ)
    (f : α × β → E) :
    ∫ z, f z ∂(ν ⊗ₘ κ) = ∫ z, (ν.rnDeriv μ z.1).toReal • f z ∂(μ ⊗ₘ κ) := by
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [compProd_of_not_isSFiniteKernel _ _ hκ]
  have hm : Measurable fun z : α × β ↦ ν.rnDeriv μ z.1 :=
    (measurable_rnDeriv ν μ).comp measurable_fst
  have hlt : ∀ᵐ z ∂(μ ⊗ₘ κ), ν.rnDeriv μ z.1 < ∞ :=
    ae_compProd_of_ae_fst κ (measurableSet_lt (measurable_rnDeriv ν μ) measurable_const)
      (rnDeriv_lt_top ν μ)
  conv_lhs => rw [← withDensity_rnDeriv_eq ν μ hac]
  rw [withDensity_compProd (measurable_rnDeriv ν μ),
    integral_withDensity_eq_integral_toReal_smul hm hlt]

/-- *Change of measure in the first coordinate of a composition-product*, for a real-valued
{lean}`f`: if {lean}`μ` is s-finite, {lean}`ν` is σ-finite with a Lebesgue decomposition with
respect to {lean}`μ` and $`\nu \ll \mu`, then
$`\int f \, d(\nu \otimes_m \kappa) = \int \frac{d\nu}{d\mu}(x) f(x, y) \, d(\mu \otimes_m \kappa)`,
the real case of {name}`MeasureTheory.Measure.integral_compProd_eq_integral_rnDeriv_smul`. -/
theorem integral_compProd_eq_integral_rnDeriv_mul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ ν : Measure α) [SFinite μ] [SigmaFinite ν]
    [ν.HaveLebesgueDecomposition μ] (κ : Kernel α β) (hac : ν ≪ μ) (f : α × β → ℝ) :
    ∫ z, f z ∂(ν ⊗ₘ κ) = ∫ z, (ν.rnDeriv μ z.1).toReal * f z ∂(μ ⊗ₘ κ) :=
  integral_compProd_eq_integral_rnDeriv_smul μ ν κ hac f

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure α} [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ]
  {V : Set β} {M : ℝ≥0∞}

/-- *Cauchy–Schwarz in the fibres* of a kernel. Let $`\|f\|^2` be measurable. If almost every
measure $`\kappa a` gives mass at most {lean}`M` to {lean}`V` and $`f(a, b) = 0` for almost every
$`(a, b)` with $`b \notin V`, then integrating over the fibres multiplies the square norm by at most
{lean}`M`:
$`\int \left\|\int f(a, b) \, d\kappa_a(b)\right\|^2 \, d\mu(a) \le M \cdot \int \|f\|^2 \, d(\mu \otimes_m \kappa)`.
-/
theorem lintegral_eNorm_integral_kernel_sq_le {f : α × β → E}
    (hf : Measurable fun p ↦ ‖f p‖ₑ ^ 2) (hfV : ∀ᵐ p ∂μ ⊗ₘ κ, p.2 ∉ V → f p = 0)
    (hκ : ∀ᵐ a ∂μ, κ a V ≤ M) :
    ∫⁻ a, ‖∫ b, f (a, b) ∂κ a‖ₑ ^ 2 ∂μ ≤ M * ∫⁻ p, ‖f p‖ₑ ^ 2 ∂μ ⊗ₘ κ := by
  rw [Measure.lintegral_compProd hf, ← lintegral_const_mul M hf.lintegral_kernel_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [hκ, Measure.ae_ae_of_ae_compProd hfV] with a hκa hfa
  calc ‖∫ b, f (a, b) ∂κ a‖ₑ ^ 2 ≤ κ a V * ∫⁻ b in V, ‖f (a, b)‖ₑ ^ 2 ∂κ a :=
        TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero hfa
    _ ≤ M * ∫⁻ b, ‖f (a, b)‖ₑ ^ 2 ∂κ a := mul_le_mul' hκa (setLIntegral_le_lintegral _ _)

/-- *Cauchy–Schwarz in the first of three variables* $`(y, a, b)`. If {lean}`f` vanishes almost
everywhere unless $`y \in S`, the square norm of its integral against
$`(\nu \times \mu) \otimes_m \eta` is at most {lean}`ν S` times the integral over $`y` of the square
norm of its integral over $`a` and $`b`. -/
theorem eNorm_integral_prod_compProd_sq_le {γ : Type*} [MeasurableSpace γ] {ν : Measure γ}
    [SFinite ν] {η : Kernel (γ × α) β} [IsSFiniteKernel η] {f : (γ × α) × β → E} {S : Set γ}
    (hfS : ∀ᵐ p ∂(ν.prod μ) ⊗ₘ η, p.1.1 ∉ S → f p = 0) :
    ‖∫ p, f p ∂(ν.prod μ) ⊗ₘ η‖ₑ ^ 2 ≤
      ν S * ∫⁻ y, ‖∫ a, ∫ b, f ((y, a), b) ∂η (y, a) ∂μ‖ₑ ^ 2 ∂ν := by
  by_cases hf : Integrable f ((ν.prod μ) ⊗ₘ η)
  swap
  · simp [integral_undef hf]
  have h_supp : ∀ᵐ y ∂ν, y ∉ S → ∫ a, ∫ b, f ((y, a), b) ∂η (y, a) ∂μ = 0 := by
    filter_upwards [ae_ae_of_ae_prod (Measure.ae_ae_of_ae_compProd hfS)] with y hy hyS
    exact integral_eq_zero_of_ae (hy.mono fun a ha ↦ integral_eq_zero_of_ae
      (ha.mono fun b hb ↦ hb hyS))
  rw [Measure.integral_compProd hf, integral_prod _ hf.integral_measure_compProd]
  grw [TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero h_supp,
    setLIntegral_le_lintegral]

end MeasureTheory.Measure
