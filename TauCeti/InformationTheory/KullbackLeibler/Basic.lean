/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic properties of Kullback–Leibler divergence

This file records general-purpose properties of log-likelihood ratios and Kullback–Leibler
divergence.

The quadratic bound for eventwise close measures is adapted from B. Braams, lean-CKSD
({url}`https://github.com/bjbraams/lean-CKSD`), file
[CKSD/Learning/Privacy/Basic.lean](https://github.com/bjbraams/lean-CKSD/blob/main/CKSD/Learning/Privacy/Basic.lean).

## Main results

* {forward}`MeasureTheory.Measure.llr_eq_log_real_div_real_singleton`: on a singleton of
  nonzero finite reference mass, the log-likelihood ratio is the logarithm of the quotient of
  the two real singleton masses.
* {forward}`MeasureTheory.Measure.klDiv_map_measurableEquiv`: relative entropy between σ-finite
  measures is invariant under a measurable equivalence.
* {forward}`MeasureTheory.Measure.toReal_klDiv_withDensity_ofReal`: the relative entropy of the
  measure with an a.e. nonnegative integrable real density $`h` with respect to a finite measure is
  the integral of {forward_lean}`InformationTheory.klFun ∘ h`.
* {forward}`MeasureTheory.Measure.klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le`:
  finite measures with $`|\mu A - \nu A| \le \delta \nu A` for all measurable $`A` have
  $`\operatorname{klDiv}(\mu, \nu) \le \delta^2 \nu(\mathrm{univ})`.
* {forward}`TauCeti.integrable_llr_of_ae_le`: for finite measures $`\mu \ll \nu`, the log-likelihood
  ratio {forward_lean (ns := MeasureTheory.Measure)}`llr μ ν` is $`\mu`-integrable as soon as it is
  bounded above by a $`\mu`-integrable function.
* {forward}`TauCeti.ae_llr_le_log_of_le_smul`, {forward}`TauCeti.klDiv_ne_top_of_le_smul`: for
  $`\mu \le c \cdot \nu`, the log-likelihood ratio is at most $`\log c` $`\mu`-almost everywhere,
  and for finite measures the relative entropy $`\operatorname{klDiv}(\mu, \nu)` is finite.
* {forward}`TauCeti.klDiv_le_ofReal_log_of_le_smul`: for probability measures with
  $`\mu \le c \cdot \nu`, the relative entropy $`\operatorname{klDiv}(\mu, \nu)` is at most
  $`\log c`.
* {forward}`TauCeti.integral_klFun_comp`: under a finite measure,
  $`\int \operatorname{klFun} \circ h` is $`\int h \log h + \mu(\mathrm{univ}) - \int h` when $`h`
  is a.e. strongly measurable and $`h \log h` is integrable.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- On a singleton of nonzero finite reference mass, the log-likelihood ratio is the
logarithm of the quotient of the two real singleton masses. -/
theorem llr_eq_log_real_div_real_singleton (π R : Measure α) [π.HaveLebesgueDecomposition R]
    (x : α)
    (hR : R {x} ≠ 0) (hRtop : R {x} ≠ ∞) :
    llr π R x = Real.log (π.real {x} / R.real {x}) := by
  rw [llr, rnDeriv_eq_measure_singleton_div hR hRtop, ENNReal.toReal_div]
  rw [Measure.real, Measure.real]

/-- Relative entropy between σ-finite measures is invariant under a measurable equivalence:
the Radon–Nikodym derivative is transported along the equivalence. -/
theorem klDiv_map_measurableEquiv (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    (e : α ≃ᵐ β) : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  by_cases hac : μ ≪ ν
  swap
  · refine (klDiv_of_not_ac hac).symm ▸ klDiv_of_not_ac fun h ↦ hac ?_
    simpa [Measure.map_map e.symm.measurable e.measurable] using h.map e.symm.measurable
  have hllr : (fun x ↦ llr (μ.map e) (ν.map e) (e x)) =ᵐ[μ] llr μ ν :=
    hac.ae_le <| by
      filter_upwards [e.measurableEmbedding.rnDeriv_map μ ν] with x hx
      simp [llr, hx]
  have hint : Integrable (llr (μ.map e) (ν.map e)) (μ.map e) ↔ Integrable (llr μ ν) μ := by
    rw [integrable_map_equiv]
    exact integrable_congr hllr
  by_cases hi : Integrable (llr μ ν) μ
  · rw [klDiv_of_ac_of_integrable (hac.map e.measurable) (hint.2 hi),
      klDiv_of_ac_of_integrable hac hi, integral_map_equiv, integral_congr_ae hllr]
    simp [measureReal_def, e.map_apply]
  · rw [klDiv_of_not_integrable hi, klDiv_of_not_integrable (mt hint.1 hi)]

/-- The relative entropy of the measure with an a.e. nonnegative integrable real density {lean}`h`
with respect to a finite measure {lean}`μ` is $`\int (h \log h + 1 - h) \, d\mu`, the integral of
{lean}`InformationTheory.klFun ∘ h`. When this integral diverges, both sides are $`0`. -/
theorem toReal_klDiv_withDensity_ofReal {μ : Measure α} [IsFiniteMeasure μ] {h : α → ℝ}
    (hh : 0 ≤ᵐ[μ] h) (hhi : Integrable h μ) :
    (klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) μ).toReal = ∫ x, klFun (h x) ∂μ := by
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) :=
    isFiniteMeasure_withDensity_ofReal hhi.2
  rw [toReal_klDiv_eq_integral_klFun (withDensity_absolutelyContinuous _ _)]
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_withDensity₀ μ hhi.aemeasurable.ennreal_ofReal, hh] with x hx hx0
  rw [hx, ENNReal.toReal_ofReal hx0]

/-- If finite measures {lean}`μ` and {lean}`ν` satisfy $`|\mu A - \nu A| \le \delta \nu A` for every
measurable set $`A`, then $`\operatorname{klDiv}(\mu, \nu) \le \delta^2 \nu(\mathrm{univ})`. In
particular, the bound is $`\delta^2` when {lean}`ν` is a probability measure. -/
theorem klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ}
    (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ δ * ν.real A) :
    klDiv μ ν ≤ ENNReal.ofReal (δ ^ 2) * ν Set.univ := by
  have h' (A) (hA : MeasurableSet A) : |μ.real A - ν.real A| ≤ |δ| * ν.real A :=
    (h A hA).trans (mul_le_mul_of_nonneg_right (le_abs_self δ) measureReal_nonneg)
  have hle : μ ≤ ENNReal.ofReal (1 + |δ|) • ν := by
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (μ := μ),
      ← ofReal_measureReal (μ := ν), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h' A hA)).2])
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  have hup := Measure.rnDeriv_le_of_le_smul hle
  have hlow : ∀ᵐ x ∂ν, ENNReal.ofReal (1 - |δ|) ≤ μ.rnDeriv ν x :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
      fun A hA _ ↦ by
        rw [Measure.setLIntegral_rnDeriv' hac hA, setLIntegral_const,
          ← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
          ← ENNReal.ofReal_mul' measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h' A hA)).1])
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  refine (lintegral_mono_ae ?_).trans_eq (lintegral_const _)
  filter_upwards [hup, hlow] with x hx1 hx2
  refine ENNReal.ofReal_le_ofReal ?_
  have hne : μ.rnDeriv ν x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx1
  have hu : (μ.rnDeriv ν x).toReal ≤ 1 + |δ| :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hx1
  have hl : 1 - |δ| ≤ (μ.rnDeriv ν x).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne).mp hx2
  refine (TauCeti.klFun_le_sq_sub_one ENNReal.toReal_nonneg).trans ?_
  nlinarith [sq_abs δ]

end MeasureTheory.Measure

namespace TauCeti

open Real

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {g : α → ℝ}

/-- For finite measures $`\mu \ll \nu`, an integrable upper bound on the log-likelihood ratio
{lean}`llr μ ν` makes it integrable. Its negative part needs no hypothesis: $`\log t \ge 1 - t^{-1}`
bounds it below by $`1 - d\nu/d\mu`, which is {lean}`μ`-integrable since {lean}`ν` is finite. -/
theorem integrable_llr_of_ae_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, llr μ ν x ≤ g x) : Integrable (llr μ ν) μ := by
  refine integrable_of_le_of_le (measurable_llr μ ν).aestronglyMeasurable ?_ h
    ((integrable_const 1).sub (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ))) hg
  filter_upwards [Measure.inv_rnDeriv hμν, Measure.rnDeriv_pos hμν,
    hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with x hx hpos hlt
  rw [Pi.sub_apply, ← hx, Pi.inv_apply, ENNReal.toReal_inv]
  exact one_sub_inv_le_log_of_pos (ENNReal.toReal_pos hpos.ne' hlt.ne)

/-- If $`\mu \le c \cdot \nu`, then $`d\mu/d\nu \le c`, so the log-likelihood ratio {lean}`llr μ ν`
is at most {lean}`log c` almost everywhere for {lean}`μ`. For $`c = 0` the measure {lean}`μ` is zero
and the claim is vacuous. -/
theorem ae_llr_le_log_of_le_smul [SigmaFinite ν] {c : ℝ≥0}
    (h : μ ≤ c • ν) : ∀ᵐ x ∂μ, llr μ ν x ≤ log c := by
  have : SigmaFinite μ := Measure.sigmaFinite_of_le (c • ν) h
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  have hrn : ∀ᵐ x ∂μ, μ.rnDeriv ν x ≤ c := hac.ae_le <|
    Measure.rnDeriv_le_of_le_smul (c := (c : ℝ≥0∞)) (by rwa [ENNReal.smul_def] at h)
  filter_upwards [hrn, Measure.rnDeriv_pos hac] with x hx hpos
  rw [llr_def]
  exact log_le_log (ENNReal.toReal_pos hpos.ne' (hx.trans_lt ENNReal.coe_lt_top).ne)
    (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hx)

/-- *Finiteness of the relative entropy of a dominated law.* If the finite measure {lean}`μ` is at
most $`c \cdot \nu` for a finite measure {lean}`ν`, then {lean}`klDiv μ ν` is finite. -/
theorem klDiv_ne_top_of_le_smul [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ≥0}
    (h : μ ≤ c • ν) : klDiv μ ν ≠ ∞ :=
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  klDiv_ne_top hac
    (integrable_llr_of_ae_le hac (integrable_const (log c)) (ae_llr_le_log_of_le_smul h))

/-- *Relative entropy of a dominated law.* If the probability measure {lean}`μ` is at most
$`c \cdot \nu` for a probability measure {lean}`ν`, then $`d\mu/d\nu \le c`, so
$`\operatorname{klDiv}(\mu, \nu) \le \log c`. For instance each component of a uniform mixture of
$`M` laws has divergence at most $`\log M` from the mixture. -/
theorem klDiv_le_ofReal_log_of_le_smul [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0} (h : μ ≤ c • ν) : klDiv μ ν ≤ ENNReal.ofReal (log c) := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul (c := c) h
  have hllr := ae_llr_le_log_of_le_smul h
  have hint := integrable_llr_of_ae_le hac (integrable_const (log c)) hllr
  rw [klDiv_of_ac_of_integrable hac hint]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using integral_mono_ae hint (integrable_const (log c)) hllr

/-- *The integral of {lean}`klFun ∘ h`.* Under a finite measure {lean}`μ`, if {lean}`h` is a.e.
strongly measurable and $`h \log h` is integrable, then
$`\int \operatorname{klFun}(h(x)) \, d\mu = \int h \log h \, d\mu + \mu(\mathrm{univ}) - \int h \, d\mu`;
{lean}`h` is then integrable
({name}`MeasureTheory.AEStronglyMeasurable.integrable_of_integrable_mul_log`). -/
theorem integral_klFun_comp [IsFiniteMeasure μ] {h : α → ℝ} (hm : AEStronglyMeasurable h μ)
    (hlog : Integrable (fun x ↦ h x * log (h x)) μ) :
    ∫ x, klFun (h x) ∂μ = ∫ x, h x * log (h x) ∂μ + μ.real Set.univ - ∫ x, h x ∂μ := by
  have hh := hm.integrable_of_integrable_mul_log hlog
  simp only [klFun_apply]
  rw [integral_sub ?_ hh, integral_add hlog (integrable_const 1), integral_const, smul_eq_mul,
    mul_one]
  exact hlog.add (integrable_const 1)

end TauCeti
