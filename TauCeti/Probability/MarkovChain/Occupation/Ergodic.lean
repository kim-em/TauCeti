/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.Occupation
import scripts.DocRoles

set_option doc.verso true

/-!
# The ergodic theorem for irreducible Markov chains

Let $`\kappa` be an irreducible Markov kernel (for the counting measure) with an invariant
probability measure $`\pi`. Started from any initial measure $`\nu`, almost every path of the chain
spends a fraction of its time at each state $`y` that converges to $`\pi(\{y\})`; on a finite state
space, for every observable $`f`, the time averages $`n^{-1} \sum_{k < n} f(\omega(k))` therefore
converge almost surely to the space average $`\int f(x) \, d\pi(x)`. The chain need not be aperiodic
or reversible, and need not start from $`\pi`: the law at time $`n` may fail to converge while its
time averages do.

The occupation limit combines three facts about irreducible chains with an invariant probability
measure: every state is positive recurrent, hence hit almost surely from every initial law
({name}`ProbabilityTheory.Kernel.IsRecurrent.ae_hittingAfter_ne_top_of_isIrreducible`); once hit,
the frequency of the visits to $`y` converges to the reciprocal mean return time
({name}`MeasureTheory.Measure.ae_tendsto_visitCount_div_markovChainLaw`); and that reciprocal is
$`\pi(\{y\})` by Kac's formula
({name}`ProbabilityTheory.Kernel.Invariant.apply_singleton_eq_inv_meanReturnTime`). On a finite
state space the time average is the finite sum $`\sum_{y} \frac{V_y(n)}{n} f(y)` over the occupation
counts $`V_y(n)` ({name}`TauCeti.sum_range_eq_sum_visitCount_smul`), and the ergodic theorem follows
termwise.

## Main results

* {forward}`ProbabilityTheory.Kernel.Invariant.ae_tendsto_visitCount_div_markovChainLaw`: almost
  surely, for every state $`y`, the fraction of the times $`0, \ldots, n - 1` spent at $`y` tends to
  $`\pi(\{y\})`.
* {forward}`ProbabilityTheory.Kernel.Invariant.ae_tendsto_inv_smul_sum_range_markovChainLaw`: the
  *ergodic theorem*: on a finite state space, for every $`f` with values in a real Banach space,
  almost surely $`n^{-1} \sum_{k \in \{0, \ldots, n - 1\}} f(\omega(k)) \to \int f(x) \, d\pi(x)`.

## References

* D. A. Levin and Y. Peres, _Markov chains and mixing times_, second edition, American
  Mathematical Society, 2017, Theorem C.1.
* J. R. Norris, _Markov Chains_, Cambridge University Press, 1997, §1.10, Theorem 1.10.2.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open TauCeti TauCeti.Probability

namespace ProbabilityTheory.Kernel.Invariant

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {κ : Kernel α α} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
  {π : Measure α} [IsProbabilityMeasure π]

/-- *Occupation frequencies of an irreducible chain.* If {lean}`π` is an invariant probability
measure of an irreducible chain, then from any initial measure, almost surely, the fraction of the
times $`0, \ldots, n - 1` spent at each state $`y` converges to $`\pi(\{y\})`. -/
theorem ae_tendsto_visitCount_div_markovChainLaw (hπ : κ.Invariant π) (ν : Measure α) :
    ∀ᵐ ω ∂markovChainLaw ν κ, ∀ y,
      Tendsto (fun n : ℕ => (visitCount ω y n : ℝ) / n) atTop (𝓝 (π.real {y})) := by
  have := countable_of_isIrreducible_count (κ := κ)
  refine ae_all_iff.mpr fun y => ?_
  filter_upwards [Measure.ae_tendsto_visitCount_div_markovChainLaw ν κ y,
    (hπ.isPositiveRecurrent y).isRecurrent.ae_hittingAfter_ne_top_of_isIrreducible ν y]
    with ω hω hhit
  simp only [ne_eq, hhit, not_false_eq_true, ↓reduceIte] at hω
  rw [← hπ.apply_singleton_eq_inv_meanReturnTime y, ← measureReal_def,
    ← funext (shift_apply ω), ← Function.iterate_one (shift α)] at hω
  exact (tendsto_visitCount_shift_iterate_div_iff ω y 1 _).mp hω

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- *The ergodic theorem for finite Markov chains.* If {lean}`π` is an invariant probability measure
of an irreducible chain on a finite state space, then from any initial measure and for every
observable {lean}`f`, almost surely, the time averages $`n^{-1} \sum_{k < n} f(\omega(k))` converge
to the mean {lean}`∫ x, f x ∂π`. -/
theorem ae_tendsto_inv_smul_sum_range_markovChainLaw [Finite α] (hπ : κ.Invariant π)
    (ν : Measure α) (f : α → E) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (ω k)) atTop
        (𝓝 (∫ x, f x ∂π)) := by
  have := Fintype.ofFinite α
  filter_upwards [hπ.ae_tendsto_visitCount_div_markovChainLaw ν] with ω hω
  -- The time average is the occupation-weighted sum `∑ y, (V_y(n) / n) • f y`.
  rw [integral_fintype Integrable.of_finite]
  simp_rw [sum_range_eq_sum_visitCount_smul, Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_eq_div]
  exact tendsto_finsetSum _ fun y _ => (hω y).smul_const (f y)

end ProbabilityTheory.Kernel.Invariant
