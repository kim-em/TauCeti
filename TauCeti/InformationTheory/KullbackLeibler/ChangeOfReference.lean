/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the reference measure of a relative entropy

For measures $`\gamma \ll \pi \ll R`, the Radon–Nikodym chain rule
$`\frac{d\gamma}{dR} = \frac{d\gamma}{d\pi} \cdot \frac{d\pi}{dR}` turns into an additive rule for
log-likelihood ratios,
$`\operatorname{llr}(\gamma, R) = \operatorname{llr}(\gamma, \pi) + \operatorname{llr}(\pi, R)`
almost everywhere with respect to $`\gamma`. Integrating it against $`\gamma` relates the relative
entropies of $`\gamma` against the two references $`R` and $`\pi`, up to the term
$`\int \operatorname{llr}(\pi, R) \, d\gamma`. When this term equals its value
$`\int \operatorname{llr}(\pi, R) \, d\pi` at $`\gamma = \pi`, the relation is *Csiszár's
Pythagorean identity*
$`\operatorname{klDiv}(\gamma, R) = \operatorname{klDiv}(\gamma, \pi) + \operatorname{klDiv}(\pi, R)`.

The typical use is to identify an I-projection: if $`\pi` belongs to a family of measures and
$`\log(d\pi/dR)` integrates to the same value against every member $`\gamma \ll \pi` of the family,
then the identity shows at once that $`\pi` minimises $`\operatorname{klDiv}(\cdot, R)` over the
family. In entropic optimal transport the family is the set of couplings of two fixed marginals and
$`\log(d\pi/dR)` is a sum $`\varphi(x) + \psi(y)` of two potentials, whose integral depends on a
coupling only through its marginals.

## Main statements

* {forward}`TauCeti.llr_withDensity_exp`: the log-likelihood ratio of the measure $`R` with density
  $`\exp \circ f` against $`R` is $`f`.
* {forward}`TauCeti.llr_add_llr`: the chain rule
  $`\operatorname{llr}(\gamma, \pi) + \operatorname{llr}(\pi, R) = \operatorname{llr}(\gamma, R)`,
  $`\gamma`-almost everywhere, for $`\gamma` absolutely continuous with respect to both $`\pi` and
  $`R`.
* {forward}`TauCeti.klDiv_eq_klDiv_add_klDiv`: the Pythagorean identity.

## References

* I. Csiszár, _I-divergence geometry of probability distributions and minimization problems_,
  Ann. Probab. 3 (1975), 146–158.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {γ π R : Measure α}

/-- The log-likelihood ratio of the measure with density $`\exp \circ f` with respect to {lean}`R`
is {lean}`f`, almost everywhere. -/
theorem llr_withDensity_exp [SigmaFinite R] {f : α → ℝ} (hf : AEMeasurable f R) :
    llr (R.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) R =ᵐ[R] f := by
  filter_upwards [Measure.rnDeriv_withDensity₀ R (f := fun x ↦ ENNReal.ofReal (Real.exp (f x)))
    (by fun_prop)] with x hx
  simp [llr_def, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- *Chain rule for log-likelihood ratios.* If $`\gamma \ll \pi` and $`\gamma \ll R`, then
{lean}`llr γ π + llr π R = llr γ R`, {lean}`γ`-almost everywhere. No relation between {lean}`π` and
{lean}`R` is needed. -/
theorem llr_add_llr [SigmaFinite γ] [SigmaFinite π] [SigmaFinite R] (hγπ : γ ≪ π)
    (hγR : γ ≪ R) : llr γ π + llr π R =ᵐ[γ] llr γ R := by
  filter_upwards [hγR.ae_le (Measure.rnDeriv_mul_rnDeriv hγπ), Measure.rnDeriv_pos hγR,
    hγR.ae_le (Measure.rnDeriv_lt_top γ R)] with x hx h₀ h₁
  have h := (ENNReal.toReal_pos h₀.ne' h₁.ne).ne'
  rw [← hx, Pi.mul_apply, ENNReal.toReal_mul] at h
  obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h
  simp [llr_def, ← hx, Real.log_mul h₂ h₃]

/-- *Csiszár's Pythagorean identity.* Let $`\gamma \ll \pi \ll R` be finite measures such that
{lean}`llr π R` is integrable against both {lean}`γ` and {lean}`π`, with the same integral. Then
{lean}`klDiv γ R = klDiv γ π + klDiv π R`. -/
theorem klDiv_eq_klDiv_add_klDiv [IsFiniteMeasure γ] [IsFiniteMeasure π] [IsFiniteMeasure R]
    (hγπ : γ ≪ π) (hπR : π ≪ R) (hγ : Integrable (llr π R) γ) (hπ : Integrable (llr π R) π)
    (h : ∫ x, llr π R x ∂γ = ∫ x, llr π R x ∂π) :
    klDiv γ R = klDiv γ π + klDiv π R := by
  have hγR := hγπ.trans hπR
  have hchain := llr_add_llr hγπ hγR
  by_cases hint : Integrable (llr γ π) γ
  swap
  · have hint' : ¬ Integrable (llr γ R) γ := fun h' ↦
      hint <| (integrable_add_iff_integrable_left' hγ).1 <| (integrable_congr hchain).2 h'
    simp [klDiv_of_not_integrable hint, klDiv_of_not_integrable hint']
  have hint' : Integrable (llr γ R) γ := (integrable_congr hchain).1 (hint.add hγ)
  rw [klDiv_of_ac_of_integrable hγR hint', klDiv_of_ac_of_integrable hγπ hint,
    klDiv_of_ac_of_integrable hπR hπ, ← ENNReal.ofReal_add
      (integral_llr_add_sub_measure_univ_nonneg hγπ hint)
      (integral_llr_add_sub_measure_univ_nonneg hπR hπ),
    ← integral_congr_ae hchain, Pi.add_def, integral_add hint hγ, h]
  congr 1
  ring

end TauCeti
