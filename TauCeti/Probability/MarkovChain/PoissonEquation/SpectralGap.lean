/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
import TauCeti.Probability.Moments.Variance
import scripts.DocRoles

set_option doc.verso true

/-!
# Solutions of the Poisson equation and the spectral gap

Let $`\kappa` be a Markov kernel on a finite state space with an invariant finite measure $`\pi`,
and let $`P` be its transition matrix. A *solution of the Poisson equation* for $`f` is a function
$`g` with $`g - P g = f - E_{\pi} f`, where $`E_{\pi} f = \int f \, d\pi`. For every such solution
the spectral gap $`\gamma` bounds the spread of $`g`:

$`\gamma^2 \operatorname{Var}_{\pi} g \le \operatorname{Var}_{\pi} f`, and
$`\pi\{x\} (g(x) - E_{\pi} g)^2 \gamma^2 \le \operatorname{Var}_{\pi} f` for every state $`x`.

Neither irreducibility, aperiodicity nor reversibility is assumed, and $`g` is any solution. The
proof writes the Dirichlet form as $`E(g) = \langle g - E_{\pi} g, f - E_{\pi} f\rangle_{\pi}`,
bounds it by Cauchy–Schwarz by
$`\sqrt{\operatorname{Var}_{\pi} g \cdot \operatorname{Var}_{\pi} f}`, and compares with the
Poincaré inequality $`\gamma \operatorname{Var}_{\pi} g \le E(g)`.

## Main results

* {forward}`ProbabilityTheory.Kernel.Invariant.variance_le_of_poisson`:
  $`\gamma^2 \operatorname{Var}_{\pi} g \le \operatorname{Var}_{\pi} f`, and the pointwise form
  $`\pi\{x\} (g(x) - E_{\pi} g)^2 \gamma^2 \le \operatorname{Var}_{\pi} f`.

## References

* D. A. Levin, Y. Peres, _Markov Chains and Mixing Times_, 2nd ed., American Mathematical Society,
  2017, §13.2 (Lemma 13.6), for background on the Dirichlet form and the variational spectral gap.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsFiniteMeasure π]

/-- *The Poisson solution and the spectral gap.* Let {lean}`π` be an invariant finite measure of a
Markov kernel on a finite state space, with spectral gap $`\gamma`, and let {lean}`g` solve the
Poisson equation $`g - P g = f - E_{\pi} f`. Then
$`\gamma^2 \operatorname{Var}_{\pi} g \le \operatorname{Var}_{\pi} f`, and
$`\pi\{x\} (g(x) - E_{\pi} g)^2 \gamma^2 \le \operatorname{Var}_{\pi} f` for every state $`x`.
Neither irreducibility nor reversibility is assumed. -/
theorem Invariant.variance_le_of_poisson (hπ : κ.Invariant π) (f g : S → ℝ)
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - ∫ y, f y ∂π) :
    κ.spectralGap π ^ 2 * Var[g; π] ≤ Var[f; π] ∧
      ∀ x, π.real {x} * (g x - ∫ y, g y ∂π) ^ 2 * κ.spectralGap π ^ 2 ≤ Var[f; π] := by
  have hCS := hπ.dirichletForm_sq_le_variance_mul_variance_of_poisson hg
  have hP := spectralGap_mul_variance_le_dirichletForm (κ := κ) (π := π) g
  have hγ : 0 ≤ κ.spectralGap π := spectralGap_nonneg
  have hVg := variance_nonneg g π
  have hVf := variance_nonneg f π
  have hmain : κ.spectralGap π ^ 2 * Var[g; π] ≤ Var[f; π] := by
    rcases hVg.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact hVf
    -- `(γ Var_π g) ^ 2 ≤ E(g) ^ 2 ≤ Var_π g · Var_π f`; divide by `Var_π g > 0`.
    have hsq : (κ.spectralGap π * Var[g; π]) ^ 2 ≤ Var[g; π] * Var[f; π] :=
      (pow_le_pow_left₀ (mul_nonneg hγ hVg) hP 2).trans hCS
    refine le_of_mul_le_mul_right ?_ hpos
    calc κ.spectralGap π ^ 2 * Var[g; π] * Var[g; π] = (κ.spectralGap π * Var[g; π]) ^ 2 := by
          ring
      _ ≤ Var[g; π] * Var[f; π] := hsq
      _ = Var[f; π] * Var[g; π] := mul_comm _ _
  refine ⟨hmain, fun x ↦ ?_⟩
  have hx : π.real {x} * (g x - ∫ y, g y ∂π) ^ 2 ≤ Var[g; π] := by
    rw [TauCeti.variance_fintype]
    exact single_le_sum (f := fun y ↦ π.real {y} * (g y - ∫ z, g z ∂π) ^ 2)
      (fun y _ ↦ by positivity) (mem_univ x)
  calc π.real {x} * (g x - ∫ y, g y ∂π) ^ 2 * κ.spectralGap π ^ 2
      ≤ Var[g; π] * κ.spectralGap π ^ 2 := by gcongr
    _ ≤ Var[f; π] := by rw [mul_comm]; exact hmain

end ProbabilityTheory.Kernel
