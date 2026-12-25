/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
public import TauCeti.Probability.Copula.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The comonotone law of two laws is the monotone quantile coupling

In two coordinates the comonotone law {forward_lean}`TauCeti.comonotoneLaw ![μ, ν]` on
{lean}`Fin 2 → ℝ` and the monotone coupling
{forward_lean}`MeasureTheory.Measure.quantileCoupling μ ν` on $`\mathbb{R} \times \mathbb{R}` are
the same law, read through the identification of {lean}`Fin 2 → ℝ` with
$`\mathbb{R} \times \mathbb{R}`.

## Main statements

* {forward}`MeasureTheory.Measure.map_comonotoneLaw_fin_two`: the image of
  $`\operatorname{comonotoneLaw}(\mu, \nu)` under $`y \mapsto (y 0, y 1)` is
  $`\operatorname{quantileCoupling}(\mu, \nu)`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-- The image of the comonotone law of {lean}`μ` and {lean}`ν` under $`y \mapsto (y 0, y 1)` is the
monotone quantile coupling of {lean}`μ` and {lean}`ν`. -/
theorem _root_.MeasureTheory.Measure.map_comonotoneLaw_fin_two (μ ν : Measure ℝ) :
    (comonotoneLaw ![μ, ν]).map (fun y ↦ (y 0, y 1)) = μ.quantileCoupling ν := by
  rw [comonotoneLaw_def, Measure.map_map (by fun_prop)
    (Measurable.of_eval fun i ↦ (![μ, ν] i).measurable_quantile), Measure.quantileCoupling_def]
  simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one]

end TauCeti
