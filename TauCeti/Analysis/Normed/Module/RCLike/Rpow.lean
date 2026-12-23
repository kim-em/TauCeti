/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option doc.verso true

/-!
# Rescaling a vector by a real root

For $`a \ge 0` and $`q \ne 0`, scaling a vector $`v` in a seminormed space over
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` by the real scalar $`a^{1 / q}` multiplies $`\|v\|^q` by
$`a`. This is how weights are absorbed into the points of a finite family when estimating
$`\mathcal{l}^p` sums. The extremal vector $`\|x\|^{r - 2} \cdot x` of the $`L^r` norm has norm at
most $`\|x\|^{r - 1}`.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Scaling {lean}`v` by the real scalar {lean}`a ^ q⁻¹`, for $`a \ge 0` and $`q \ne 0`, multiplies
$`\|v\|^q` by {lean}`a`. -/
theorem norm_ofReal_rpow_inv_smul_rpow {a q : ℝ} (ha : 0 ≤ a) (hq : q ≠ 0) (v : E) :
    ‖((a ^ q⁻¹ : ℝ) : 𝕜) • v‖ ^ q = a * ‖v‖ ^ q := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg ha _),
    Real.mul_rpow (Real.rpow_nonneg ha _) (norm_nonneg _), Real.rpow_inv_rpow ha hq]

/-- The extremal vector $`\|x\|^{r - 2} \cdot x` of the $`L^r` norm has norm at most
$`\|x\|^{r - 1}`. -/
theorem norm_ofReal_rpow_sub_two_smul_le (r : ℝ) (x : E) :
    ‖((‖x‖ ^ (r - 2) : ℝ) : 𝕜) • x‖ ≤ ‖x‖ ^ (r - 1) := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  -- `x ^ y * x ^ z ≤ x ^ (y + z)` holds for every `x ≥ 0`, including `‖x‖ = 0`.
  have h := Real.le_rpow_add (norm_nonneg x) (r - 2) 1
  rwa [Real.rpow_one, show r - 2 + 1 = r - 1 by ring] at h

end TauCeti
