/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Hypoexponential.PDF
public import TauCeti.Probability.Cdf
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import scripts.DocRoles

set_option doc.verso true

/-!
# The cdf of hypoexponential laws

For a nonempty family of positive rates, the hypoexponential cdf is continuous, vanishes on
$`(-\infty, 0]`, increases strictly on $`[0, \infty)`, and stays below one at every finite point.
These properties follow from absolute continuity and the exact support $`[0, \infty)`, so they hold
for arbitrary repeated rates. They make the quantile the unique positive root of the cdf.

The cdf also has a closed form. Integrating the density of
{name}`TauCeti.Probability.hypoexponentialPDFReal_eq_sum_gammaPDFReal` term by term writes it as the
combination $`\sum_{\rho} \sum_{k} \frac{A \rho k}{\rho^k} P(k, \rho x)` of Erlang cdfs, where
$`\rho` runs over the distinct rates, $`1 \le k` is at most the multiplicity of $`\rho`, and
$`A \rho k` are the partial-fraction coefficients
{name}`TauCeti.Probability.hypoexponentialCoeff` of the rates $`r`, $`\rho` and $`k`.
For integer shape $`k`, $`P(k, y) = 1 - \exp(-y) \sum_{j < k} \frac{y^j}{j!}`, and the weights
$`A \rho k / \rho^k` sum to one, so for $`x \ge 0`

$`F(x) = 1 - \sum_{\rho} \sum_{k} \frac{A \rho k}{\rho^k} \exp(-(\rho x)) \sum_{j < k} \frac{(\rho x)^j}{j!}`.

## Main results

* {forward}`TauCeti.Probability.strictMonoOn_cdf_hypoexponentialMeasure`: the cdf increases strictly
  on $`[0, \infty)`.
* {forward}`TauCeti.Probability.cdf_hypoexponentialMeasure_eq_integral`: the cdf as the integral of
  the density.
* {forward}`TauCeti.Probability.cdf_hypoexponentialMeasure_eq_sum_regularizedGamma`: the cdf as a
  combination of Erlang cdfs.
* {forward}`TauCeti.Probability.cdf_hypoexponentialMeasure_eq`: the closed-form cdf.
* {forward}`TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective`: the closed form for
  pairwise distinct rates, $`1 - \sum_{i} \exp(-(r(i) x)) \prod_{j \ne i} \frac{r(j)}{r(j) - r(i)}`.

## References

* S. M. Ross, _Introduction to Probability Models_, 12th ed., Academic Press (2019), Chapter 5.
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ} {x : ℝ}

/-- A nonempty hypoexponential cdf with positive rates is continuous. -/
theorem continuous_cdf_hypoexponentialMeasure (hr : ∀ i, 0 < r i) :
    Continuous (cdf (hypoexponentialMeasure r)) := by
  let _ := isProbabilityMeasure_hypoexponentialMeasure hr
  exact Measure.continuous_cdf_of_noAtoms _

/-- A nonempty hypoexponential cdf with positive rates increases strictly on $`[0, \infty)`. -/
theorem strictMonoOn_cdf_hypoexponentialMeasure (hr : ∀ i, 0 < r i) :
    StrictMonoOn (cdf (hypoexponentialMeasure r)) (Ici 0) := by
  let _ := isProbabilityMeasure_hypoexponentialMeasure hr
  exact Measure.strictMonoOn_cdf_of_subset_support _ ordConnected_Ici
    (support_hypoexponentialMeasure hr).symm.subset

/-- A nonempty hypoexponential cdf vanishes at and below zero. -/
@[simp]
theorem cdf_hypoexponentialMeasure_of_nonpos (hr : ∀ i, 0 < r i) (hx : x ≤ 0) :
    cdf (hypoexponentialMeasure r) x = 0 := by
  let _ := isProbabilityMeasure_hypoexponentialMeasure hr
  rw [cdf_eq_real, measureReal_def, measure_mono_null
    (fun y hy ↦ not_lt.2 ((mem_Iic.1 hy).trans hx)) (ae_iff.1 (ae_pos_hypoexponentialMeasure r)),
    ENNReal.toReal_zero]

/-- A nonempty hypoexponential cdf with positive rates is positive exactly above zero. -/
@[simp]
theorem cdf_hypoexponentialMeasure_pos_iff (hr : ∀ i, 0 < r i) :
    0 < cdf (hypoexponentialMeasure r) x ↔ 0 < x := by
  refine ⟨fun h ↦ not_le.1 fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simp [cdf_hypoexponentialMeasure_of_nonpos hr hx] at h
  · rw [← cdf_hypoexponentialMeasure_of_nonpos hr le_rfl]
    exact strictMonoOn_cdf_hypoexponentialMeasure hr self_mem_Ici hx.le hx

/-- A nonempty hypoexponential cdf with positive rates is below one at every finite point. -/
theorem cdf_hypoexponentialMeasure_lt_one (hr : ∀ i, 0 < r i) (x : ℝ) :
    cdf (hypoexponentialMeasure r) x < 1 :=
  Measure.cdf_lt_one_of_strictMonoOn_Ici _ (strictMonoOn_cdf_hypoexponentialMeasure hr) x

/-! ### The closed form -/

section ClosedForm

open scoped Finset Nat

/-- For positive rates, the hypoexponential cdf at {lean}`x` is the integral of the density over
$`(-\infty, x]`. -/
theorem cdf_hypoexponentialMeasure_eq_integral (hr : ∀ i, 0 < r i) (x : ℝ) :
    cdf (hypoexponentialMeasure r) x = ∫ t in Iic x, hypoexponentialPDFReal r t := by
  let _ := isProbabilityMeasure_hypoexponentialMeasure hr
  rw [cdf_eq_real, hypoexponentialMeasure_eq_withDensity, measureReal_def,
    withDensity_apply _ measurableSet_Iic]
  simp only [hypoexponentialPDF_eq_ofReal]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hypoexponentialPDFReal_nonneg r))
    (by fun_prop)]

/-- *The hypoexponential cdf as a signed Erlang combination.* For positive rates, the
hypoexponential cdf is the signed linear combination of the Erlang cdfs $`P(k, \rho \cdot x)` with
the partial-fraction weights $`A \rho k / \rho^k` of
{name}`TauCeti.Probability.hypoexponentialPDFReal_eq_sum_gammaPDFReal`. No sign hypothesis on
{lean}`x` is needed, since both sides vanish on $`(-\infty, 0]`. -/
theorem cdf_hypoexponentialMeasure_eq_sum_regularizedGamma (hr : ∀ i, 0 < r i) (x : ℝ) :
    cdf (hypoexponentialMeasure r) x = ∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
      hypoexponentialCoeff r ρ k / ρ ^ k * regularizedGamma k (ρ * x) := by
  have hρ : ∀ ρ ∈ Finset.univ.image r, 0 < ρ := fun ρ hρ ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hρ
    exact hr i
  have hk : ∀ ρ, ∀ k ∈ Finset.Icc 1 #{i | r i = ρ}, (0 : ℝ) < k := fun _ k hk ↦
    Nat.cast_pos.2 (Nat.zero_lt_one.trans_le (Finset.mem_Icc.1 hk).1)
  have hint : ∀ ρ ∈ Finset.univ.image r, ∀ k ∈ Finset.Icc 1 #{i | r i = ρ},
      IntegrableOn (fun t ↦ hypoexponentialCoeff r ρ k / ρ ^ k * gammaPDFReal k ρ t) (Iic x) :=
    fun ρ hρ' k hk' ↦ ((integrable_gammaPDFReal (hk ρ k hk') (hρ ρ hρ')).const_mul _).integrableOn
  rw [cdf_hypoexponentialMeasure_eq_integral hr,
    integral_congr_ae (ae_restrict_of_ae (hypoexponentialPDFReal_ae_eq_sum_gammaPDFReal hr)),
    integral_finsetSum _ fun ρ hρ' ↦ integrable_finsetSum _ (hint ρ hρ')]
  refine Finset.sum_congr rfl fun ρ hρ' ↦ ?_
  rw [integral_finsetSum _ (hint ρ hρ')]
  refine Finset.sum_congr rfl fun k hk' ↦ ?_
  rw [integral_const_mul, ← cdf_gammaMeasure_eq_integral (hk ρ k hk') (hρ ρ hρ'),
    cdf_gammaMeasure_eq (hk ρ k hk') (hρ ρ hρ')]

/-- *The closed-form hypoexponential cdf.* For a nonempty family of positive rates and
$`x \ge 0`,

$`F(x) = 1 - \sum_{\rho} \sum_{k \in [1, m(\rho)]} \frac{A \rho k}{\rho^k} \exp(-(\rho x)) \sum_{j < k} \frac{(\rho x)^j}{j!}`,

where $`\rho` runs over the distinct rates, $`m \rho` is the multiplicity of $`\rho` and
$`A(\rho, k) = \operatorname{hypoexponentialCoeff}(r, \rho, k)`. Below zero the cdf vanishes by
{name}`TauCeti.Probability.cdf_hypoexponentialMeasure_of_nonpos`. -/
theorem cdf_hypoexponentialMeasure_eq (hr : ∀ i, 0 < r i) (hx : 0 ≤ x) :
    cdf (hypoexponentialMeasure r) x =
      1 - ∑ ρ ∈ Finset.univ.image r, ∑ k ∈ Finset.Icc 1 #{i | r i = ρ},
        hypoexponentialCoeff r ρ k / ρ ^ k * exp (-(ρ * x)) *
          ∑ j ∈ Finset.range k, (ρ * x) ^ j / j ! := by
  rw [cdf_hypoexponentialMeasure_eq_sum_regularizedGamma hr, eq_sub_iff_add_eq,
    ← Finset.sum_add_distrib, ← sum_hypoexponentialCoeff_div_pow fun i ↦ (hr i).ne']
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hρ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [regularizedGamma_natCast (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hk).1)
    (mul_nonneg (hr i).le hx)]
  ring

/-- *Distinct rates.* For pairwise distinct positive rates and $`x \ge 0`, the cdf is
{lean}`1 - ∑ i, exp (-(r i * x)) * ∏ j ≠ i, r j / (r j - r i)`. -/
theorem cdf_hypoexponentialMeasure_of_injective [DecidableEq ι]
    (hr : ∀ i, 0 < r i) (hinj : Function.Injective r) (hx : 0 ≤ x) :
    cdf (hypoexponentialMeasure r) x =
      1 - ∑ i, exp (-(r i * x)) * ∏ j ∈ Finset.univ.erase i, r j / (r j - r i) := by
  rw [cdf_hypoexponentialMeasure_eq hr hx, Finset.sum_image fun i _ j _ h ↦ hinj h]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_assoc (_ / _)]
  rw [sum_hypoexponentialCoeff_div_pow_mul_of_injective hinj (hr i).ne' fun k ↦
    exp (-(r i * x)) * ∑ j ∈ Finset.range k, (r i * x) ^ j / j !]
  simp [mul_comm]

end ClosedForm

end TauCeti.Probability
