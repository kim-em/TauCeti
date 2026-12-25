/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.CondExp
import scripts.DocRoles

set_option doc.verso true

/-!
# Indicator form of the conditional law of a contractable coordinate

{module}`TauCeti.Probability.Exchangeability.CondExp` shows that for a contractable process $`X` the
conditional expectations of $`f \circ X j` and $`f \circ X k` given the future — or given the
process tail — agree, for an arbitrary measurable real observable $`f`. This file records the
indicator specializations
{forward (full := TauCeti.Probability.Contractable.condExp_indicator_future_eq)}`Contractable.condExp_indicator_future_eq`
and
{forward (full := TauCeti.Probability.Contractable.condExp_indicator_tailProcess_eq)}`Contractable.condExp_indicator_tailProcess_eq`,
which are the shape the de Finetti directing-measure construction and the finite-block
factorizations consume.

Adapted from [cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability)
([DeFinetti/ViaMartingale/CondExpConvergence.lean](https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/DeFinetti/ViaMartingale/CondExpConvergence.lean),
the source's conditional-expectation convergence lemma and the source's lemma that the extreme
members agree on the tail via the tower property, pin
[e0532e59ceff23edab44dda9ab0655debbc9cc22](https://github.com/cameronfreer/exchangeability/commit/e0532e59ceff23edab44dda9ab0655debbc9cc22)).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Indicator form of {name}`Contractable.condExp_comp_future_ae_eq`, the shape the finite-block
factorizations use. -/
theorem Contractable.condExp_indicator_future_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} (hX : Contractable μ X) (hX_meas : ∀ n, Measurable (X n)) {r j k : ℕ}
    (hj : j < r) (hk : k < r) {B : Set α} (hB : MeasurableSet B) :
    μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ X j | tailFamily X r]
      =ᵐ[μ] μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ X k | tailFamily X r] :=
  hX.condExp_comp_future_ae_eq hX_meas hj hk (measurable_const.indicator hB)

/-- Indicator form of {name}`Contractable.condExp_comp_tailProcess_ae_eq`, the shape the
directing-measure construction uses. -/
theorem Contractable.condExp_indicator_tailProcess_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} (hX : Contractable μ X) (hX_meas : ∀ n, Measurable (X n)) {j k : ℕ}
    {B : Set α} (hB : MeasurableSet B) :
    μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ X j | tailProcess X]
      =ᵐ[μ] μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ X k | tailProcess X] :=
  hX.condExp_comp_tailProcess_ae_eq hX_meas (measurable_const.indicator hB)

end Probability

end TauCeti
