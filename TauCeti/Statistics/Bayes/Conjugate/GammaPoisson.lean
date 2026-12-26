/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gamma.Poisson
public import TauCeti.Probability.Kernel.Posterior
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gamma–Poisson conjugate update

Let the rate $`r` of a Poisson law have the Gamma prior of shape $`\alpha > 0` and rate
$`\beta > 0`, and observe independent Poisson counts $`k(i)` of rate $`r`, for $`i` in a finite type
$`\iota` (the usual choice is {forward_lean}`ι = Fin n`). Then the posterior law of the rate, in the
sense of Mathlib's posterior kernel $`\kappa^{\dagger}\pi`, is the Gamma law of shape
$`\alpha + \sum_{i} k(i)` and rate $`\beta + \operatorname{card} \iota`, at every count vector $`k`.
The count space is countable and every count vector has positive marginal mass, so the identity
holds pointwise rather than almost everywhere.

The proof evaluates the posterior at an atom of the observation as the prior weighted by the
likelihood of that observation, normalized by its marginal mass
({name}`ProbabilityTheory.posterior_apply_of_ne_zero`), and computes the weighted prior with
{name}`TauCeti.Probability.withDensity_pi_poissonMeasure_singleton_gammaMeasure`.

Combined with the Gamma mixture of Poisson laws,
{name}`TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal`, the update identifies the
posterior predictive law of a further count as negative binomial.

## Main results

* {forward}`TauCeti.posterior_poisson_gammaMeasure`: the posterior of a Gamma prior after
  independent Poisson counts $`k` is
  $`\operatorname{gammaMeasure}(\alpha + \sum_{i} k(i), \beta + \operatorname{card} \iota)`.
* {forward}`TauCeti.bind_posterior_poisson_gammaMeasure`: the posterior predictive law of a further
  count is negative binomial with shape $`\alpha + \sum_{i} k(i)` and success probability
  $`(\beta + \operatorname{card} \iota) / (\beta + \operatorname{card} \iota + 1)`.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin, *Bayesian Data
  Analysis*, 3rd ed., CRC Press, 2013, §2.6, p. 44.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] {α β : ℝ} {π : Measure ℝ} [IsFiniteMeasure π]
  {κ : Kernel ℝ (ι → ℕ)} [IsFiniteKernel κ]

/-- *The Gamma–Poisson conjugate update.* Under the Gamma prior of shape {lean}`α` and rate
{lean}`β`, and independent Poisson counts of the common rate indexed by {lean}`ι`, the posterior
after the counts {lean}`k` is the Gamma law of shape {lean}`α + ∑ i, k i` and rate
$`\beta + \operatorname{card} \iota`. It holds at every {lean}`k`, since every count vector has
positive marginal mass. -/
theorem posterior_poisson_gammaMeasure (hα : 0 < α) (hβ : 0 < β) (hπ : π = gammaMeasure α β)
    (hκ : ∀ r, κ r = Measure.pi fun _ : ι ↦ poissonMeasure r.toNNReal) (k : ι → ℕ) :
    (κ†π) k = gammaMeasure (α + ∑ i, (k i : ℝ)) (β + Fintype.card ι) := by
  set c : ℝ := β ^ α * Real.Gamma (α + ∑ i, (k i : ℝ)) /
    (Real.Gamma α * (β + Fintype.card ι) ^ (α + ∑ i, (k i : ℝ)) * ∏ i, ((k i).factorial : ℝ))
  have hS : 0 < α + ∑ i, (k i : ℝ) := by positivity
  have hN : 0 < β + Fintype.card ι := by positivity
  have hc : 0 < c := by
    have := Real.Gamma_pos_of_pos hα
    have := Real.Gamma_pos_of_pos hS
    have := Real.rpow_pos_of_pos hβ α
    have := Real.rpow_pos_of_pos hN (α + ∑ i, (k i : ℝ))
    positivity
  -- The prior weighted by the likelihood of `k` is `c` times the updated Gamma law.
  have hw : π.withDensity (fun r ↦ κ r {k}) =
      ENNReal.ofReal c • gammaMeasure (α + ∑ i, (k i : ℝ)) (β + Fintype.card ι) := by
    simp_rw [hκ, hπ]
    exact Probability.withDensity_pi_poissonMeasure_singleton_gammaMeasure k hS hN
  -- Its total mass, the marginal mass of `k`, is therefore `c`.
  have hm : (κ ∘ₘ π) {k} = ENNReal.ofReal c := by
    have := isProbabilityMeasure_gammaMeasure hS hN
    rw [Measure.bind_apply (measurableSet_singleton k) κ.aemeasurable, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, hw]
    simp
  rw [posterior_apply_of_ne_zero (hm ▸ ENNReal.ofReal_pos.2 hc).ne', hw, hm,
    smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top,
    one_smul]

/-- *The Gamma–Poisson posterior predictive law.* Under the Gamma prior of shape {lean}`α` and rate
{lean}`β`, after independent Poisson counts {lean}`k` indexed by {lean}`ι`, a further Poisson count
drawn at a rate from the posterior is negative binomial with shape {lean}`α + ∑ i, k i` and success
probability $`(\beta + \operatorname{card} \iota) / (\beta + \operatorname{card} \iota + 1)`. -/
theorem bind_posterior_poisson_gammaMeasure (hα : 0 < α) (hβ : 0 < β)
    (hπ : π = gammaMeasure α β)
    (hκ : ∀ r, κ r = Measure.pi fun _ : ι ↦ poissonMeasure r.toNNReal) (k : ι → ℕ) :
    ((κ†π) k).bind (fun r ↦ poissonMeasure r.toNNReal) =
      Probability.negativeBinomialMeasure (α + ∑ i, (k i : ℝ))
        ((β + Fintype.card ι) / (β + Fintype.card ι + 1)) := by
  rw [posterior_poisson_gammaMeasure hα hβ hπ hκ k]
  simpa only [one_mul, NNReal.coe_one] using
    Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal
      (r := α + ∑ i, (k i : ℝ)) (c := β + Fintype.card ι) (by positivity) (by positivity) 1

end TauCeti
