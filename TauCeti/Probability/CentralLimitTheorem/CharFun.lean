/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CentralLimitTheorem
import scripts.DocRoles

set_option doc.verso true

/-!
# The central limit theorem for characteristic functions, rescaled

Mathlib's {name}`ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow` states that the characteristic
function $`\psi` of a real random variable with mean $`0` and second moment $`1` satisfies
$`\psi(t / \sqrt{n})^n \to \exp (-t^2 / 2)`. Applied at $`\sigma u`, this says that
$`\psi(\sigma u / \sqrt{n})^n` tends to the characteristic function of the centred normal law of
variance $`\sigma^2` at $`u`; this is the form in which the limit enters the Fourier-analytic proofs
of local limit theorems, after the summands $`X - m` are written as $`\sigma Z` for a standardized
$`Z`.

## Main results

* {forward}`TauCeti.Probability.tendsto_charFun_mul_div_sqrt_pow`: $`\psi(\sigma u / \sqrt{n})^n`
  tends to $`\operatorname{charFun}(\operatorname{gaussianReal}(0, \sigma^2), u)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The central limit theorem for characteristic functions, rescaled: if {lean}`Z` has mean $`0` and
second moment $`1` and $`\psi` is the characteristic function of its law, then
$`\psi(\sigma u / \sqrt{n})^n` tends to the characteristic function $`\exp(-\sigma^2(u^2) / 2)` of
the centred normal law of variance $`\sigma^2`. -/
theorem tendsto_charFun_mul_div_sqrt_pow {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (h0 : P[Z] = 0)
    (h1 : P[Z ^ 2] = 1) (σ u : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map Z) (σ * (u / √n)) ^ n) atTop
      (𝓝 (charFun (gaussianReal 0 (σ ^ 2).toNNReal) u)) := by
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
  convert tendsto_charFun_inv_sqrt_mul_pow hZ h0 h1 (σ * u) using 3 with n
  · ring_nf
  · push_cast
    ring_nf

end TauCeti.Probability
