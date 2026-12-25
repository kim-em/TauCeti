/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Quantitative
import scripts.DocRoles

set_option doc.verso true

/-!
# From weak type $`(1, 1)` to strong type $`(p, p)` for the uncentred maximal function

Let $`M_u` be the uncentred maximal function ({name}`TauCeti.uncenteredMaximalFunction`) of a
measure $`\mu` on a pseudometric space with measurable open sets. Let $`\nu` and $`\mu'` be measures
with $`\mu \ll \mu'`. If $`M_u` is of weak type $`(1, 1)` from $`\mu'` to $`\nu` with a positive
finite constant $`A`, then for $`1 < p < \infty`

$`\|M_u f\|_{L^p(\nu)} \le A^{1 / p} p / (p - 1) \|f\|_{L^p(\mu')}`.

We apply the Marcinkiewicz theorem
{name}`TauCeti.lintegral_rpow_le_mul_of_le_eLpNormEssSup_of_memLp` using
$`M_u (g + h) \le M_u g + M_u h` for $`g \in L^1(\mu')` and $`h \in L^{\infty}(\mu')`. The other
endpoint bound $`M_u f \le \|f\|_{L^{\infty}(\mu')}` holds at every point because $`\mu \ll \mu'`.

For $`\nu = \mu' = \mu` this gives the bound for doubling measures with positive doubling constant.
For the Fefferman–Stein weighted bound, take $`\nu = \mu` with density $`w`
({name}`MeasureTheory.Measure.withDensity`) and $`\mu' = \mu` with density $`M_u w`
({name}`MeasureTheory.Measure.withDensity`). If $`\nu = 0` the bound is immediate. Otherwise
$`\mu \ll \mu'` and interpolation applies.

## Main results

* {forward}`TauCeti.eLpNorm_uncenteredMaximalFunction_le_of_weakType`: the strong type bound.

## References

* L. Grafakos, _Modern Fourier Analysis_, 3rd ed., Springer GTM 250, 2014, §1.4.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal NNReal

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [TopologicalSpace F]
  [ContinuousENorm F] {μ ν μ' : Measure X} {A : ℝ≥0}

/-- The strong type bound for {lean}`q`-th powers,
$`\int^{-} (M_u f)^q \, d\nu \le A \left(\frac{q}{q - 1}\right)^q \int^{-} \|f\|_e^q \, d\mu'`, for
$`f \in L^q(\mu')`. -/
private theorem lintegral_rpow_uncenteredMaximalFunction_le_of_weakType (hac : μ ≪ μ')
    (hweak : ∀ g : X → ℝ, MemLp g 1 μ' → ∀ c : ℝ≥0∞,
      c * ν {y | c < uncenteredMaximalFunction μ g y} ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ')
    {f : X → F} {q : ℝ} (hq : 1 < q) (hf : MemLp f (ENNReal.ofReal q) μ') :
    ∫⁻ x, uncenteredMaximalFunction μ f x ^ q ∂ν ≤
      A * ENNReal.ofReal ((q / (q - 1)) ^ q) * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ' := by
  -- The Marcinkiewicz theorem applies to the real-valued `v = ‖f‖ₑ.toReal`, which agrees with `f`
  -- in norm `μ'`-almost everywhere, hence `μ`-almost everywhere.
  set v : X → ℝ := fun x => (‖f x‖ₑ).toReal
  have hfv : ∀ᵐ x ∂μ', ‖v x‖ₑ = ‖f x‖ₑ :=
    (hf.ae_enorm_lt_top (ENNReal.ofReal_pos.2 (zero_lt_one.trans hq)).ne').mono fun x hx => by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  have hv : MemLp v (ENNReal.ofReal q) μ' :=
    hf.congr_eNorm hf.aestronglyMeasurable.eNorm.ennreal_toReal.aestronglyMeasurable
      (hfv.mono fun _ hx => hx.symm)
  have hT : uncenteredMaximalFunction μ v = uncenteredMaximalFunction μ f :=
    funext fun _ => uncenteredMaximalFunction_congr_ae (hac.ae_le hfv)
  have key := lintegral_rpow_le_mul_of_le_eLpNormEssSup_of_memLp
    (T := fun g : X → ℝ => uncenteredMaximalFunction μ g)
    (fun g h hg _ => .of_forall fun y =>
      uncenteredMaximalFunction_add_le (hg.aestronglyMeasurable.mono_ac hac).eNorm y)
    hweak (fun g _ => .of_forall fun y => (uncenteredMaximalFunction_le_eLpNormEssSup μ g y).trans
      (eLpNormEssSup_mono_measure g hac)) hv hq
  rwa [hT, lintegral_congr_ae (hfv.mono fun x hx => by rw [hx])] at key

/-- *The strong type bound of the uncentred maximal function from its weak type bound.* Let $`M_u`
be the uncentred maximal function of {lean}`μ` on a pseudometric space with measurable open sets.
Assume $`\mu \ll \mu'` and suppose that for real-valued $`g`

$`c \, \nu(\{M_u g > c\}) \le A \int \|g\| \, d\mu'` for $`g \in L^1(\mu')`,

with a constant $`A > 0`. Then for $`1 < p < \infty`

$`\|M_u f\|_{L^p(\nu)} \le A^{1 / p} p / (p - 1) \|f\|_{L^p(\mu')}`.

No hypothesis is needed on {lean}`f`. -/
theorem eLpNorm_uncenteredMaximalFunction_le_of_weakType [OpensMeasurableSpace X] (hac : μ ≪ μ')
    (hA : A ≠ 0)
    (hweak : ∀ g : X → ℝ, MemLp g 1 μ' → ∀ c : ℝ≥0∞,
      c * ν {y | c < uncenteredMaximalFunction μ g y} ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ')
    (f : X → F) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (uncenteredMaximalFunction μ f) p ν ≤
      ENNReal.ofReal ((A : ℝ) ^ (1 / p.toReal) * (p.toReal / (p.toReal - 1))) *
        eLpNorm f p μ' := by
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hp₀ : 0 < p.toReal := zero_lt_one.trans hq
  have hr : 0 < p.toReal / (p.toReal - 1) := div_pos hp₀ (sub_pos.2 hq)
  have hA₀ : 0 < (A : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hA)
  -- If `f ∉ Lᵖ(μ')`, the right-hand side is infinite.
  by_cases hfin : eLpNorm f p μ' = ∞
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hf : MemLp f (ENNReal.ofReal p.toReal) μ' := by
    rw [ENNReal.ofReal_toReal hp_top]
    exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2 (lt_top_iff_ne_top.2 hfin)
  have hc : ENNReal.ofReal (((A : ℝ) ^ (1 / p.toReal) * (p.toReal / (p.toReal - 1))) ^ p.toReal) =
      A * ENNReal.ofReal ((p.toReal / (p.toReal - 1)) ^ p.toReal) := by
    rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_mul hA₀.le,
      div_mul_cancel₀ _ hp₀.ne', Real.rpow_one, ENNReal.ofReal_mul hA₀.le,
      ENNReal.ofReal_coe_nnreal]
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le (by positivity) hp_top
    (measurable_uncenteredMaximalFunction μ f).aestronglyMeasurable ?_
  simpa only [eNorm_eq_self, hc] using
    lintegral_rpow_uncenteredMaximalFunction_le_of_weakType hac hweak hq hf

end TauCeti
