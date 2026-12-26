/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Posterior

set_option doc.verso true

/-!
# Reversibility and posterior kernels

On a nonempty standard Borel space, a Markov kernel is reversible for a finite measure $`\pi`
exactly when it preserves $`\pi` and its posterior under $`\pi` agrees with it almost everywhere.
The almost-everywhere qualification allows arbitrary posterior values at states of zero mass.

This posterior characterization builds on the two-time law symmetry criterion
{name}`ProbabilityTheory.Kernel.isReversible_iff_map_swap_compProd_eq` in
{module}`TauCeti.Probability.Kernel.Invariance`. It uses
{name}`ProbabilityTheory.Kernel.Invariant.compProd_posterior_eq_map_swap` and Mathlib's
{name (full := ProbabilityTheory.ae_eq_posterior_of_compProd_eq)}`ae_eq_posterior_of_compProd_eq` to
connect setwise detailed balance to time reversal without a countability assumption on the state
space.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {E : Type*} [MeasurableSpace E] {κ : Kernel E E} {π : Measure E}
  [IsFiniteMeasure π]

/-- A Markov kernel is reversible for a finite measure exactly when the measure is invariant
and the posterior kernel agrees with the original kernel almost everywhere for that measure. -/
theorem isReversible_iff_invariant_and_ae_eq_posterior [StandardBorelSpace E] [Nonempty E]
    [IsMarkovKernel κ] :
    κ.IsReversible π ↔ κ.Invariant π ∧ κ†π =ᵐ[π] κ := by
  constructor
  · intro h
    have hi := h.invariant
    refine ⟨hi, ?_⟩
    have hp : κ =ᵐ[κ ∘ₘ π] κ†π := ae_eq_posterior_of_compProd_eq (by
      rw [hi.def, (isReversible_iff_map_swap_compProd_eq.mp h)])
    rw [hi.def] at hp
    exact hp.symm
  · rintro ⟨hi, hp⟩
    apply isReversible_iff_map_swap_compProd_eq.mpr
    calc
      (π ⊗ₘ κ).map Prod.swap = π ⊗ₘ κ†π :=
        hi.compProd_posterior_eq_map_swap.symm
      _ = π ⊗ₘ κ := Measure.compProd_congr hp

end ProbabilityTheory.Kernel
