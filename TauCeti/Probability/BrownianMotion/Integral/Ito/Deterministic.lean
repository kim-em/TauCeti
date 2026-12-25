/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Deterministic
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Deterministic integrands in the Itô integral

For a pre-Brownian motion relative to an arbitrary filtration and a measurable deterministic
integrand in $`L^2(\operatorname{timeMeasure}(T))` on every finite horizon, any Itô integral agrees
almost surely at each horizon with the Wiener integral
({forward}`TauCeti.Probability.IsFilteredPreBrownianReal.ae_eq_wienerIntegral_of_isItoIntegral`),
and this characterizes {name}`TauCeti.Probability.IsItoIntegral` for deterministic $`L^2` integrands
({forward}`TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_iff_ae_eq_wienerIntegral`).

## References

* I. Karatzas and S. E. Shreve, _Brownian Motion and Stochastic Calculus_, second edition,
  Springer, 1991, §3.2.B.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- *Deterministic L² bridge.* For a measurable deterministic integrand {lean}`h` in $`L^2` on every
finite horizon, any Itô integral agrees almost surely at each horizon {lean}`T` with the Wiener
integral of {lean}`h`. -/
theorem ae_eq_wienerIntegral_of_isItoIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {h : ℝ≥0 → ℝ} {I : ℝ≥0 → Ω → ℝ} (hm : Measurable h)
    (hLp : ∀ T : ℝ≥0, MemLp h 2 (timeMeasure T))
    (hI : IsItoIntegral ℱ P W (fun t _ ↦ h t) I) (T : ℝ≥0) :
    letI := (hW.hasLaw_eval 0).isProbabilityMeasure
    I T =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegral T ((hLp T).toLp h) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hbi := TauCeti.brownianIntegrable_fst (ℱ := ℱ) (P := P) hm hLp
  refine (hI.ae_eq_l2Integral hW hbi T).trans ?_
  rw [hW.l2Integral_uncurry_eq_wienerIntegral T (hLp T)]

/-- *Deterministic L² characterization.* For a measurable deterministic integrand {lean}`h` in
$`L^2` on every finite horizon, an almost surely continuous process {lean}`I` is an Itô integral of
{lean}`h` if and only if {lean}`I` at time $`T` agrees almost surely with the Wiener integral of
{lean}`h` at every horizon $`T`. -/
theorem isItoIntegral_iff_ae_eq_wienerIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {h : ℝ≥0 → ℝ} {I : ℝ≥0 → Ω → ℝ} (hm : Measurable h)
    (hLp : ∀ T : ℝ≥0, MemLp h 2 (timeMeasure T))
    (hIcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) :
    letI := (hW.hasLaw_eval 0).isProbabilityMeasure
    IsItoIntegral ℱ P W (fun t _ ↦ h t) I ↔
      ∀ T : ℝ≥0, I T =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegral T ((hLp T).toLp h) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hbi := TauCeti.brownianIntegrable_fst (ℱ := ℱ) (P := P) hm hLp
  rw [hW.isItoIntegral_iff_ae_eq_l2Integral hbi hIcont]
  refine forall_congr' fun T ↦ ?_
  rw [hW.l2Integral_uncurry_eq_wienerIntegral T (hLp T)]

end TauCeti.Probability.IsFilteredPreBrownianReal
