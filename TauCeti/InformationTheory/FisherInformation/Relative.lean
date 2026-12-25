/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative Fisher information

For a measure $`\mu` on a real inner product space $`F` and a function $`h : F \to \mathbb{R}`, the
*relative Fisher information* is

$`I(h \mu \parallel \mu) = \int^{-} \|\nabla h(x)\|^2 / h(x) \, \partial\mu`,

valued in $`[0, \infty]`. For a positive differentiable probability density $`h` against $`\mu`, it
is the Fisher information of the law $`h \mu` relative to $`\mu`, the second moment
$`\int \|\nabla \log h\|^2 \, d(h \mu)` of the relative score
({forward}`MeasureTheory.Measure.relativeFisherInformation_eq_lintegral_gradient_log`). For a
probability measure $`\mu`, it is the right side of the logarithmic Sobolev inequality written in
divergence form, $`\operatorname{KL}(h \mu \parallel \mu) \le (C/2) \, I(h \mu \parallel \mu)`. For
$`\mu = e^{-V} dx` it is also, under suitable regularity assumptions, the rate at which the relative
entropy with respect to $`\mu` decays along the Langevin diffusion
$`dX = -\nabla V(X) \, dt + \sqrt{2} \, dB` with unit diffusion coefficient.

With $`\mu = \operatorname{volume}` the definition is the location Fisher information of a Lebesgue
density ({forward}`MeasureTheory.Measure.relativeFisherInformation_volume`), but for a probability
reference it is a different object: the relative information of $`\mu` itself vanishes
({forward}`MeasureTheory.Measure.relativeFisherInformation_const`), whereas the Fisher information
of the Lebesgue density of the one-dimensional standard Gaussian law is $`1` (and $`d` in dimension
$`d`).

As for the location Fisher information, the definition is meant for positive differentiable
densities; at a point where $`h = 0` the integrand is $`0` by the convention $`a / 0 = 0`.

## Main definitions

* {forward_lean}`MeasureTheory.Measure.relativeFisherInformation μ h`: the relative Fisher
  information $`\int^{-} \|\nabla h\|^2 / h \, d\mu`.

## Main results

* {forward}`MeasureTheory.Measure.relativeFisherInformation_eq_lintegral_gradient_log`: for a
  differentiable $`h`, the score form
  $`I(h \mu \parallel \mu) = \int^{-} \|\nabla \log h\|^2 \, d(h \mu)`.
* {forward}`MeasureTheory.Measure.relativeFisherInformation_sq`: for $`f` differentiable and nonzero
  almost everywhere, $`I(f^2 \mu \parallel \mu) = 4 \int^{-} \|\nabla f\|^2 \, d\mu`, the form in
  which the logarithmic Sobolev inequality is usually stated.
* {forward}`TauCeti.locationFisherInformation_eq_lintegral_gradient_log`: the score form of the
  location Fisher information, the case $`\mu = \operatorname{volume}`.

## References

* D. Bakry, I. Gentil, M. Ledoux, _Analysis and Geometry of Markov Diffusion Operators_,
  Grundlehren *348*, Springer, 2014, Chapter 5 (the Fisher information
  $`I_\mu(f) = \int \Gamma(f)/f \, d\mu`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

namespace MeasureTheory.Measure

section Measurable

variable [MeasurableSpace F]

/-- The *relative Fisher information*
$`I(h \mu \parallel \mu) = \int^{-} \|\nabla h(x)\|^2 / h(x) \, d\mu` of a density {lean}`h` against
a measure {lean}`μ`, in $`[0, \infty]`. It is meant for positive differentiable densities, for which
it is the second moment of the relative score $`\nabla \log h` against $`h \mu`
({forward}`MeasureTheory.Measure.relativeFisherInformation_eq_lintegral_gradient_log`); on other
functions the junk values of {name}`gradient` and of division make it meaningless. -/
def relativeFisherInformation (μ : Measure F) (h : F → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖∇ h x‖ ^ 2 / h x) ∂μ

/-- The defining formula of the relative Fisher information. -/
theorem relativeFisherInformation_def (μ : Measure F) (h : F → ℝ) :
    μ.relativeFisherInformation h = ∫⁻ x, ENNReal.ofReal (‖∇ h x‖ ^ 2 / h x) ∂μ :=
  (rfl)

/-- A constant density has relative Fisher information $`0`: a law has no information relative to
itself. -/
@[simp]
theorem relativeFisherInformation_const (μ : Measure F) (c : ℝ) :
    μ.relativeFisherInformation (fun _ ↦ c) = 0 := by
  simp [relativeFisherInformation_def]

/-- *The score form of the relative Fisher information.* For a differentiable {lean}`h`, the
relative Fisher information is the second moment of the relative score $`\nabla \log h` against
$`h \mu`: $`I(h \mu \parallel \mu) = \int^{-} \|\nabla \log h\|^2 \, d(h \mu)`. Where $`h \le 0`
both integrands vanish, so no positivity is needed. -/
theorem relativeFisherInformation_eq_lintegral_gradient_log [OpensMeasurableSpace F]
    (μ : Measure F) {h : F → ℝ} (hh : Differentiable ℝ h) :
    μ.relativeFisherInformation h =
      ∫⁻ x, ‖∇ (fun y ↦ Real.log (h y)) x‖ₑ ^ 2 ∂μ.withDensity fun x ↦ ENNReal.ofReal (h x) := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hh.continuous.measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    relativeFisherInformation_def]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply]
  rcases le_or_gt (h x) 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx, zero_mul,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx)]
  have hlog : HasGradientAt (fun y ↦ Real.log (h y)) ((h x)⁻¹ • ∇ h x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hh x).hasGradientAt.hasFDerivAt.log hx.ne'
  rw [hlog.gradient, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul hx.le, norm_smul, norm_inv, Real.norm_of_nonneg hx.le]
  congr 1
  field_simp

/-- *The relative Fisher information of a square.* If {lean}`f` is differentiable and nonzero
{lean}`μ`-almost everywhere, then $`I(f^2 \mu \parallel \mu) = 4 \int^{-} \|\nabla f\|^2 \, d\mu`.
This is the form in which, for a probability measure {lean}`μ`, the logarithmic Sobolev inequality
$`\operatorname{Ent}_\mu(f^2) \le 2C \int \|\nabla f\|^2 \, d\mu` reads
$`\operatorname{KL}(f^2 \mu \parallel \mu) \le (C/2) \, I(f^2 \mu \parallel \mu)` when
$`\int f^2 \, d\mu = 1`. -/
theorem relativeFisherInformation_sq (μ : Measure F) {f : F → ℝ}
    (hf : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x) (hf0 : ∀ᵐ x ∂μ, f x ≠ 0) :
    μ.relativeFisherInformation (fun x ↦ f x ^ 2) = 4 * ∫⁻ x, ‖∇ f x‖ₑ ^ 2 ∂μ := by
  rw [relativeFisherInformation_def, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hf, hf0] with x hfx hx
  have hg : HasGradientAt (fun x ↦ f x ^ 2) ((2 * f x) • ∇ f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
    convert HasFDerivAt.pow hfx.hasFDerivAt 2 using 2
    simp
  -- Pass to real numbers, then normalise the gradient of the square.
  rw [hg.gradient, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

end Measurable

/-- Against Lebesgue measure (or any reference measure {name}`volume`), the relative Fisher
information is the location Fisher information $`J(p) = \int^{-} \|\nabla p\|^2 / p`. -/
theorem relativeFisherInformation_volume [MeasureSpace F] (p : F → ℝ) :
    (volume : Measure F).relativeFisherInformation p = TauCeti.locationFisherInformation p := by
  rw [relativeFisherInformation_def, TauCeti.locationFisherInformation_def]

end MeasureTheory.Measure

namespace TauCeti

/-- *The score form of the Fisher information.* For a differentiable {lean}`p`, the Fisher
information is the second moment of the score $`\nabla \log p` against the measure with density
{lean}`p`: $`J(p) = \int^{-} \|\nabla \log p\|^2 \, p`. Where $`p \le 0` both integrands vanish, so
no positivity is needed. This is
{name}`MeasureTheory.Measure.relativeFisherInformation_eq_lintegral_gradient_log` for the reference
measure {name}`volume`. -/
theorem locationFisherInformation_eq_lintegral_gradient_log [MeasureSpace F]
    [OpensMeasurableSpace F] {p : F → ℝ} (hp : Differentiable ℝ p) :
    locationFisherInformation p =
      ∫⁻ y, ‖∇ (fun y ↦ Real.log (p y)) y‖ₑ ^ 2
        ∂volume.withDensity fun y ↦ ENNReal.ofReal (p y) := by
  rw [← Measure.relativeFisherInformation_volume]
  exact Measure.relativeFisherInformation_eq_lintegral_gradient_log volume hp

end TauCeti
