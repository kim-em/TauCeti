/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PlaneSeparation.CantorCircle
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The speed of a circle traversed along the Cantor function

Let $`\varphi(t) = (t + C(t)) / 2` be {name}`TauCeti.cantorReparam`, with $`C` the Cantor–Lebesgue
function. It is not absolutely continuous
({name}`TauCeti.not_absolutelyContinuousOnInterval_cantorReparam`): $`\varphi' = 1/2` at almost
every point ({name}`TauCeti.ae_hasDerivAt_cantorReparam`), so $`\int_0^1 \varphi' = 1/2`
({name}`TauCeti.integral_deriv_cantorReparam`), while $`\varphi(1) - \varphi(0) = 1`.

The curve $`\gamma(t) = \exp(2\pi i \varphi(t))` ({name}`TauCeti.cantorCircle`) is closed, injective
on $`[0, 1)` and has length $`2\pi` ({name}`TauCeti.eVariationOn_cantorCircle`). Almost everywhere
$`\|\gamma'(t)\| = 2\pi \varphi'(t) = \pi` ({name}`TauCeti.ae_norm_deriv_cantorCircle`), so
$`\int_0^1 \|\gamma'\| = \pi \ne 2\pi`
({forward (full := TauCeti.Examples.CantorCircle.integral_norm_deriv_cantorCircle)}`integral_norm_deriv_cantorCircle`):
the length formula $`\operatorname{length} = \int \|\gamma'\|` needs absolute continuity. For this
curve of bounded variation the metric derivative still equals $`\|\gamma'\|` almost everywhere: it
is $`\pi` at almost every time of $`[0, 1]`
({forward (full := TauCeti.Examples.CantorCircle.ae_metricDerivative_cantorCircle)}`ae_metricDerivative_cantorCircle`).
-/

@[expose] public section

open Real MeasureTheory Set

namespace TauCeti.Examples.CantorCircle

/-- *The length formula fails.* $`\int_0^1 \|\gamma'\| = \pi`, half the length $`2\pi` of $`\gamma`
({name}`TauCeti.eVariationOn_cantorCircle`). -/
theorem integral_norm_deriv_cantorCircle : ∫ t in (0 : ℝ)..1, ‖deriv cantorCircle t‖ = π := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ π)
    (ae_norm_deriv_cantorCircle.mono fun _ ht _ ↦ ht)]
  simp

/-- *The metric speed is $`\pi`.* The metric derivative of $`\gamma` equals $`\|\gamma'\|_e = \pi`
at almost every time of $`[0, 1]`. -/
theorem ae_metricDerivative_cantorCircle :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → metricDerivative cantorCircle t = ENNReal.ofReal π := by
  have hγ : BoundedVariationOn cantorCircle (uIcc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using boundedVariationOn_cantorCircle
  filter_upwards [hγ.ae_metricDerivative_eq_enorm_deriv, ae_norm_deriv_cantorCircle]
    with t ht hnorm hmem
  rw [ht (by simpa [uIcc_of_le zero_le_one] using hmem), ← ofReal_norm, hnorm]

end TauCeti.Examples.CantorCircle
