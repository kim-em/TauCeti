/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.MarkovChain.Returns
import scripts.DocRoles

set_option doc.verso true

/-!
# The return criterion for random walks

Let the steps $`\xi i : \Omega \to \alpha` be independent under $`P` with a common law $`\mu`, in an
additive commutative monoid $`\alpha` whose singletons are measurable, and let
$`S_n = \operatorname{partialSum}(\xi, n)` be the walk started at $`0`. By
{name}`TauCeti.Probability.hasLaw_markovChainLaw_partialSums`, the path
$`\omega \mapsto (S_n \omega)_n` has the law of the Markov chain started at $`0` with the
translation kernel $`\operatorname{additiveWalk}(\mu)`, so the Green-function identity and the
recurrence criterion for Markov chains apply to it. With $`\rho = P(\exists n \ge 1, S_n = 0)` the
return probability,

```
∑ₙ P(Sₙ = 0) = (1 - ρ)⁻¹
```

in $`\mathbb{R}\ge0\infty`, the term $`n = 0` counting the visit at time $`0`. Hence the walk
returns to $`0` almost surely exactly when $`\sum_n P(S_n = 0) = \infty`, and in that case it is at
$`0` at infinitely many times almost surely. Through this criterion, Pólya's theorem on the simple
random walk on $`\mathbb{Z}^d` (with {forward_lean}`α = Fin d → ℤ`) reduces to estimates of the
return probabilities $`P(S_{2n} = 0)`.

The steps need only be almost everywhere measurable, as {name}`ProbabilityTheory.HasLaw` provides,
and no countability of $`\alpha` is assumed.

## Main results

* {forward}`TauCeti.Probability.tsum_measure_partialSum_eq_zero_eq_inv`: the Green-function identity
  $`\sum_n P(S_n = 0) = (1 - P(\exists n \ge 1, S_n = 0))^{-1}`.
* {forward}`TauCeti.Probability.measure_exists_partialSum_eq_zero_eq_one_iff`: the walk returns to
  $`0` almost surely exactly when $`\sum_n P(S_n = 0) = \infty`.
* {forward}`TauCeti.Probability.ae_infinite_setOf_partialSum_eq_zero_iff`: the walk is at $`0` at
  infinitely many times almost surely exactly when $`\sum_n P(S_n = 0) = \infty`.

## References

* R. Durrett, _Probability: Theory and Examples_, fifth edition, Cambridge University Press
  (2019), Theorem 5.4.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {α Ω : Type*} [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α]
  [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure α} {ξ : ℕ → Ω → α}

/-- The case $`a = 0` of {name}`TauCeti.Probability.hasLaw_markovChainLaw_partialSums`, written with
{name}`partialSum`. -/
private theorem hasLaw_markovChainLaw_partialSum [IsProbabilityMeasure μ] (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) μ P) :
    HasLaw (fun ω n ↦ partialSum ξ n ω) (markovChainLaw (Measure.dirac 0) μ.additiveWalk) P := by
  simpa only [zero_add, ← partialSum_apply] using hasLaw_markovChainLaw_partialSums hindep hlaw 0

variable [MeasurableSingletonClass α]

/-- The return probability of the walk is the return probability of its path law. -/
private theorem measure_exists_partialSum_eq_zero_eq_markovChainLaw [IsProbabilityMeasure μ]
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) μ P) :
    P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} =
      markovChainLaw (Measure.dirac 0) μ.additiveWalk
        {x | Function.hittingAfter x {0} 1 ≠ ⊤} := by
  -- A finite first return time after time `1` is a return at some positive time.
  have hset : {x : ℕ → α | Function.hittingAfter x {0} 1 ≠ ⊤} = {x | ∃ n ≥ 1, x n = 0} := by
    ext x
    simp [Function.hittingAfter_eq_top_iff]
  rw [hset]
  exact (hasLaw_markovChainLaw_partialSum hindep hlaw).measure_eq
    (measurableSet_setOfPred.2 <| Measurable.exists fun n ↦ measurable_const.and <|
      measurableSet_setOfPred.1 <| measurable_pi_apply n (measurableSet_singleton 0))

/-- The walk is at $`0` at time {lean}`n` with the {lean}`n`-step transition probability of its path
law. -/
private theorem measure_partialSum_eq_zero_eq_pow [IsProbabilityMeasure μ]
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) μ P) (n : ℕ) :
    P {ω | partialSum ξ n ω = 0} = (μ.additiveWalk ^ n) 0 {0} := by
  rw [(hasLaw_markovChainLaw_partialSum hindep hlaw).measure_eq (p := fun x ↦ x n = 0)
      (measurable_pi_apply n (measurableSet_singleton 0)),
    Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]

/-- *The Green function of a random walk.* If the steps $`\xi i` are independent with common law
{lean}`μ`, the mean number $`\sum_n P(S_n = 0)` of visits to $`0` of the walk
$`S_n = \operatorname{partialSum}(\xi, n)` started at $`0`, counting the visit at time $`0`, is
$`(1 - \rho)^{-1}` for the return probability $`\rho = P(\exists n \ge 1, S_n = 0)`. -/
theorem tsum_measure_partialSum_eq_zero_eq_inv (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) μ P) :
    ∑' n, P {ω | partialSum ξ n ω = 0} = (1 - P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0})⁻¹ := by
  have := (hlaw 0).isProbabilityMeasure_iff.1 hindep.isProbabilityMeasure
  simp_rw [measure_partialSum_eq_zero_eq_pow hindep hlaw,
    measure_exists_partialSum_eq_zero_eq_markovChainLaw hindep hlaw]
  exact μ.additiveWalk.tsum_pow_apply_singleton_self 0

/-- *The return criterion for random walks* (Durrett, Theorem 5.4.3). If the steps $`\xi i` are
independent with common law {lean}`μ`, the walk $`S_n = \operatorname{partialSum}(\xi, n)` started
at $`0` returns to $`0` at a positive time almost surely exactly when the mean number of visits
$`\sum_n P(S_n = 0)` is infinite. -/
theorem measure_exists_partialSum_eq_zero_eq_one_iff (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) μ P) :
    P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} = 1 ↔ ∑' n, P {ω | partialSum ξ n ω = 0} = ∞ := by
  have := (hlaw 0).isProbabilityMeasure_iff.1 hindep.isProbabilityMeasure
  simp_rw [measure_partialSum_eq_zero_eq_pow hindep hlaw,
    measure_exists_partialSum_eq_zero_eq_markovChainLaw hindep hlaw]
  exact (μ.additiveWalk.tsum_pow_apply_singleton_self_eq_top_iff 0).symm

/-- *Infinitely many returns.* If the steps $`\xi i` are independent with common law {lean}`μ`, the
walk $`S_n = \operatorname{partialSum}(\xi, n)` started at $`0` is at $`0` at infinitely many times
almost surely exactly when the mean number of visits $`\sum_n P(S_n = 0)` is infinite. -/
theorem ae_infinite_setOf_partialSum_eq_zero_iff (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) μ P) :
    (∀ᵐ ω ∂P, {n | partialSum ξ n ω = 0}.Infinite) ↔
      ∑' n, P {ω | partialSum ξ n ω = 0} = ∞ := by
  have := (hlaw 0).isProbabilityMeasure_iff.1 hindep.isProbabilityMeasure
  -- Transport the recurrence dichotomy of the path law `markovChainLaw (dirac 0) μ.additiveWalk`.
  rw [← measure_exists_partialSum_eq_zero_eq_one_iff hindep hlaw,
    measure_exists_partialSum_eq_zero_eq_markovChainLaw hindep hlaw,
    ← μ.additiveWalk.ae_infinite_setOf_eq_markovChainLaw_dirac_iff 0]
  exact (hasLaw_markovChainLaw_partialSum hindep hlaw).ae_iff (p := fun x ↦ {n | x n = 0}.Infinite)
    (measurableSet_setOfPred.1 <|
      measurableSet_setOf_infinite_setOf_eq (fun n ↦ measurable_pi_apply n)
        (measurableSet_singleton 0))

end TauCeti.Probability
