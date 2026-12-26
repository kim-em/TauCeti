/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Visits
public import TauCeti.Probability.Process.Excursion.MarkovChain
import scripts.DocRoles

set_option doc.verso true

/-!
# Returns of a homogeneous chain to a state

Let $`X` be the coordinate process on path space $`\mathbb{N} \to \alpha` under the path law
$`\operatorname{markovChainLaw}(\nu, \kappa)`, and write
$`\mathbb{P}_x = \operatorname{markovChainLaw}(\operatorname{dirac}(x), \kappa)`. For a state $`y`,
the first entrance $`H_y = \operatorname{hittingAfter}(X, \{y\}, 0)` may occur at time zero, while
the first return $`T_y^+ = \operatorname{hittingAfter}(X, \{y\}, 1)` only looks at positive times;
both are infinite when the visit does not occur. The _return probability_ of $`y` is
$`\rho_y = \mathbb{P}_y(T_y^+ < \infty)`.

The visits to $`y` are enumerated by the stopping times $`\operatorname{successiveVisit}(X, y, k)`,
with visit zero the first entrance. By the strong Markov property at the visit indexed by $`k`, the
chain then starts afresh from $`y`, so the next visit exists with probability $`\rho_y`,
independently of the past. Iterating gives

$`\mathbb{P}(\text{the visit indexed by } k \text{ exists}) = \mathbb{P}(H_y < \infty) \cdot \rho_y^k`

for every initial law ({name}`MeasureTheory.Measure.markovChainLaw_setOf_successiveVisit_ne_top`, in
{module}`TauCeti.Probability.MarkovChain.Visits`), and in particular
$`\mathbb{P}_y(\text{the visit indexed by } k \text{ exists}) = \rho_y^k`
({name}`ProbabilityTheory.Kernel.markovChainLaw_dirac_setOf_successiveVisit_ne_top`).

This yields the dichotomy between recurrent and transient states.

* If $`\rho_y = 1`, then almost surely a chain that visits $`y` at all visits it infinitely often,
  whatever its initial law
  ({forward}`MeasureTheory.Measure.ae_infinite_setOf_eq_of_exists_eq_markovChainLaw`).
* If $`\rho_y < 1`, then almost surely the chain visits $`y` only finitely often, whatever its
  initial law ({forward}`MeasureTheory.Measure.ae_finite_setOf_eq_markovChainLaw`).
* Started at $`y`, the chain visits $`y` infinitely often almost surely exactly when $`\rho_y = 1`
  ({forward}`ProbabilityTheory.Kernel.ae_infinite_setOf_eq_markovChainLaw_dirac_iff`). This supplies
  the hypothesis of the excursion decomposition
  {name}`TauCeti.Probability.iIndepFun_excursionProcess` and
  {name}`TauCeti.Probability.markovChainLaw_eq_map_pathOfExcursions` at a state with $`\rho_y = 1`.

No countability of the state space is needed: measurable singletons suffice.

## References

* J. R. Norris, _Markov Chains_, Cambridge University Press, 1997, §1.5, Lemma 1.5.1 and
  Theorem 1.5.3.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  (ν : Measure α) (κ : Kernel α α) [IsMarkovKernel κ]

/-- *Return with probability one gives infinitely many visits.* If the chain started at {lean}`y`
returns to {lean}`y` almost surely, then under every initial law, almost surely the chain visits
{lean}`y` infinitely often as soon as it visits {lean}`y` at all. -/
theorem ae_infinite_setOf_eq_of_exists_eq_markovChainLaw {y : α}
    (h : markovChainLaw (dirac y) κ
      {x | Function.hittingAfter x {y} 1 ≠ ⊤} = 1) :
    ∀ᵐ x ∂markovChainLaw ν κ, (∃ n, x n = y) → {n | x n = y}.Infinite := by
  filter_upwards [ae_infinite_setOf_eq_of_hittingAfter_ne_top ν κ h] with x hx ⟨n, hn⟩
  exact hx fun htop => Function.hittingAfter_eq_top_iff.1 htop n (Nat.zero_le n) hn

/-- *Return with probability less than one gives finitely many visits.* If the chain started at
{lean}`y` fails to return to {lean}`y` with positive probability, then under every initial law the
chain almost surely visits {lean}`y` only finitely often. -/
theorem ae_finite_setOf_eq_markovChainLaw {y : α}
    (h : markovChainLaw (dirac y) κ
      {x | Function.hittingAfter x {y} 1 ≠ ⊤} < 1) :
    ∀ᵐ x ∂markovChainLaw ν κ, {n | x n = y}.Finite := by
  rw [ae_iff]
  exact markovChainLaw_setOf_infinite_setOf_eq_eq_zero ν κ h

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  (κ : Kernel α α) [IsMarkovKernel κ]

/-- *Recurrence dichotomy at a state.* The chain started at {lean}`y` almost surely visits {lean}`y`
infinitely often exactly when it returns to {lean}`y` almost surely; otherwise it almost surely
visits {lean}`y` only finitely often
({name}`MeasureTheory.Measure.ae_finite_setOf_eq_markovChainLaw`). -/
theorem ae_infinite_setOf_eq_markovChainLaw_dirac_iff (y : α) :
    (∀ᵐ x ∂markovChainLaw (Measure.dirac y) κ, {n | x n = y}.Infinite) ↔
      markovChainLaw (Measure.dirac y) κ
        {x | Function.hittingAfter x {y} 1 ≠ ⊤} = 1 := by
  refine ⟨fun hinf => ?_, fun h => ?_⟩
  · by_contra hne
    have hfin := Measure.ae_finite_setOf_eq_markovChainLaw (Measure.dirac y) κ
      (lt_of_le_of_ne prob_le_one hne)
    obtain ⟨x, h₁, h₂⟩ := (hinf.and hfin).exists
    exact h₁ h₂
  · filter_upwards [Measure.ae_infinite_setOf_eq_of_exists_eq_markovChainLaw (Measure.dirac y) κ h,
      markovChainLaw_dirac_ae_apply_zero κ y] with x hx h₀
    exact hx ⟨0, h₀⟩

end ProbabilityTheory.Kernel
