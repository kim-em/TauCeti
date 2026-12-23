/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Extend
import scripts.DocRoles

set_option doc.verso true

/-!
# One-sided derivatives from one-sided derivative limits

A function continuous at $`t_0` from one side, whose derivative tends to a non-zero $`L` from that
side, has one-sided derivative $`L` at $`t_0`. Mathlib's
{name}`hasDerivWithinAt_Ici_of_tendsto_deriv` states this over a set containing a right
neighbourhood on which the function is differentiable; here that differentiability comes for free,
since $`\operatorname{deriv}(\gamma, t) = 0` wherever $`\gamma` is not differentiable and the
non-zero limit makes $`\operatorname{deriv}(\gamma)` eventually non-zero. This is the form in which
the one-sided tangents of a piecewise-$`C^1` immersion arrive.

## Main results

* {forward}`TauCeti.hasDerivWithinAt_Ioi_of_tendsto_deriv_of_ne_zero` — the right-sided derivative
  from a non-zero right derivative limit and right continuity.
* {forward}`TauCeti.hasDerivWithinAt_Iio_of_tendsto_deriv_of_ne_zero` — the left counterpart.

## Provenance

Adapted from the right- and left-sided derivative-limit lemmas of the file
FlatnessConditions.lean in the AINTLIB LeanModularForms development. The crossing analysis of
contour integrals (for instance {module -checked}`TauCeti.Analysis.Contour.Crossing.Monotonicity`)
uses these lemmas to recover the one-sided tangents of a piecewise-$`C^1` curve from derivative
limits.
-/

public section

namespace TauCeti

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function continuous from the right at {lean}`t₀` whose derivative tends to a non-zero
{lean}`L` from the right has right derivative {lean}`L` at {lean}`t₀`. No differentiability
hypothesis is needed: since $`\operatorname{deriv}(\gamma, t) = 0` wherever {lean}`γ` is not
differentiable, the non-zero limit makes {lean}`γ` differentiable on a punctured right neighbourhood
of {lean}`t₀`. -/
theorem hasDerivWithinAt_Ioi_of_tendsto_deriv_of_ne_zero {γ : ℝ → E} {t₀ : ℝ} {L : E}
    (hγ_cont : ContinuousWithinAt γ (Ici t₀) t₀) (hL_ne : L ≠ 0)
    (hL : Tendsto (deriv γ) (𝓝[>] t₀) (𝓝 L)) :
    HasDerivWithinAt γ L (Ioi t₀) t₀ :=
  hasDerivWithinAt_Ioi_iff_Ici.mpr <|
    hasDerivWithinAt_Ici_of_tendsto_deriv (s := {t | deriv γ t ≠ 0} ∩ Ioi t₀)
      (fun _ ht => (differentiableAt_of_deriv_ne_zero ht.1).differentiableWithinAt)
      (hγ_cont.mono (inter_subset_right.trans Ioi_subset_Ici_self))
      (inter_mem (hL.eventually_ne hL_ne) self_mem_nhdsWithin) hL

/-- A function continuous from the left at {lean}`t₀` whose derivative tends to a non-zero {lean}`L`
from the left has left derivative {lean}`L` at {lean}`t₀`; the left counterpart of
{name}`hasDerivWithinAt_Ioi_of_tendsto_deriv_of_ne_zero`. -/
theorem hasDerivWithinAt_Iio_of_tendsto_deriv_of_ne_zero {γ : ℝ → E} {t₀ : ℝ} {L : E}
    (hγ_cont : ContinuousWithinAt γ (Iic t₀) t₀) (hL_ne : L ≠ 0)
    (hL : Tendsto (deriv γ) (𝓝[<] t₀) (𝓝 L)) :
    HasDerivWithinAt γ L (Iio t₀) t₀ :=
  hasDerivWithinAt_Iio_iff_Iic.mpr <|
    hasDerivWithinAt_Iic_of_tendsto_deriv (s := {t | deriv γ t ≠ 0} ∩ Iio t₀)
      (fun _ ht => (differentiableAt_of_deriv_ne_zero ht.1).differentiableWithinAt)
      (hγ_cont.mono (inter_subset_right.trans Iio_subset_Iic_self))
      (inter_mem (hL.eventually_ne hL_ne) self_mem_nhdsWithin) hL

end TauCeti
