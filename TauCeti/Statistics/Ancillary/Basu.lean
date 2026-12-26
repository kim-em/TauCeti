/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Statistics.Ancillary.Basic
public import TauCeti.Statistics.Completeness.Bounded
public import TauCeti.Statistics.Sufficiency.Basic

import TauCeti.Probability.Kernel.Disintegration.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Basu's theorem

A boundedly complete sufficient statistic is independent of every ancillary statistic, under
every law of the family. The sufficient statistic carries all the information about the parameter
and the ancillary statistic none. Basu's theorem says that, when the sufficient statistic is also
boundedly complete, the two are independent. A typical use is to prove independence: for a
Gaussian sample with known variance, the sample mean is complete and sufficient and the vector of
residuals is ancillary, so the two are independent.

## Main results

* {forward}`TauCeti.indepFun_of_isSufficientStatistic_of_isBoundedlyCompleteStatistic`: *Basu's
  theorem*. For a family of probability measures, a boundedly complete sufficient statistic is
  independent of every ancillary statistic under every law of the family.
* {forward}`TauCeti.indepFun_of_isSufficientStatistic_of_isCompleteStatistic`: the same for a
  complete sufficient statistic.

## Implementation notes

Sufficiency is stated through one Markov kernel $`K` that disintegrates every joint law of
$`(T, \operatorname{id})`, so the family need not be dominated. For a measurable set $`t`,
ancillarity makes the probability of {forward_lean}`A ⁻¹' t` the same number $`\alpha` under every
law of the family. Bounded completeness then forces the conditional probability
$`K(T(x))(A^{-1}(t))` to equal $`\alpha` almost everywhere
({name}`TauCeti.IsBoundedlyCompleteStatistic.ae_integral_kernel_eq`). Integrating it over
{forward_lean}`T ⁻¹' s` gives the product formula for {forward_lean}`T ⁻¹' s ∩ A ⁻¹' t`.

## References

* D. Basu, On statistics independent of a complete sufficient statistic, _Sankhyā_ 15 (1955),
  377–380.
* J. Pfanzagl, _Parametric Statistical Theory_, de Gruyter (1994), Theorem 1.8.2(ii), p. 45.
* M. J. Schervish, _Theory of Statistics_, Springer (1995), Theorem 2.48, p. 99.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Θ X S S' : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace S']
  {P : Θ → Measure X} {T : X → S} {A : X → S'}

/-- *Basu's theorem.* For a family of probability measures {lean}`P`, a boundedly complete
sufficient statistic {lean}`T` is independent of every ancillary statistic {lean}`A` under every law
{lean}`P θ` of the family. -/
theorem indepFun_of_isSufficientStatistic_of_isBoundedlyCompleteStatistic
    [∀ θ, IsProbabilityMeasure (P θ)] (hsuff : IsSufficientStatistic P T)
    (hbc : IsBoundedlyCompleteStatistic P T) (hA : IsAncillaryStatistic P A) (θ : Θ) :
    T ⟂ᵢ[P θ] A := by
  have hT := hsuff.measurable
  obtain ⟨K, hK, hdis⟩ := hsuff.exists_kernel
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hAt : MeasurableSet (A ⁻¹' t) := hA.measurable ht
  -- By ancillarity, the indicator of `A ⁻¹' t` has the same mean under every law of the family.
  have hmean (θ' : Θ) : ∫ x, (A ⁻¹' t).indicator 1 x ∂P θ' = (P θ).real (A ⁻¹' t) := by
    rw [integral_indicator_one hAt, ← map_measureReal_apply hA.measurable ht,
      ← map_measureReal_apply hA.measurable ht, hA.map_eq θ' θ]
  -- By bounded completeness, its conditional mean given `T` is that constant.
  have hcond := hbc.ae_integral_kernel_eq hT hdis (measurable_one.indicator hAt)
    ⟨1, fun x ↦ by by_cases hx : x ∈ A ⁻¹' t <;> simp [hx]⟩ hmean θ
  have hK_eq : ∀ᵐ x ∂P θ, x ∈ T ⁻¹' s → K (T x) (A ⁻¹' t) = P θ (A ⁻¹' t) := by
    filter_upwards [hcond] with x hx _
    rwa [integral_indicator_one hAt, measureReal_eq_measureReal_iff] at hx
  -- Integrating the conditional probability over `T ⁻¹' s` gives the product formula.
  rw [← (map_prodMk_eq_compProd_iff hT).mp (hdis θ) hs hAt,
    setLIntegral_congr_fun_ae (hT hs) hK_eq, setLIntegral_const, mul_comm]

/-- *Basu's theorem for complete statistics.* For a family of probability measures {lean}`P`, a
complete sufficient statistic {lean}`T` is independent of every ancillary statistic {lean}`A` under
every law {lean}`P θ` of the family. -/
theorem indepFun_of_isSufficientStatistic_of_isCompleteStatistic
    [∀ θ, IsProbabilityMeasure (P θ)] (hsuff : IsSufficientStatistic P T)
    (hc : IsCompleteStatistic P T) (hA : IsAncillaryStatistic P A) (θ : Θ) :
    T ⟂ᵢ[P θ] A :=
  indepFun_of_isSufficientStatistic_of_isBoundedlyCompleteStatistic hsuff
    (hc.isBoundedlyCompleteStatistic hsuff.measurable) hA θ

end TauCeti
