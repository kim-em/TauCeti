/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The open unit ball of $`\mathbb{R}` or $`\mathbb{C}`

For a scalar $`\gamma` of norm less than one in $`\mathbb{R}` or $`\mathbb{C}`, the factor
$`1 - \operatorname{conj}(\gamma) \cdot \gamma = 1 - \|\gamma\|^2`, which appears in Möbius maps of
the unit disc and in the Schur algorithm, is nonzero. The complex counterpart for two points,
$`1 - \operatorname{conj}(w) \cdot z \ne 0`, is
{name (scope := "TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic")}`TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one`.

## Main results

* {forward}`RCLike.one_sub_conj_mul_self_ne_zero_of_norm_lt_one`:
  $`1 - \operatorname{conj}(\gamma) \cdot \gamma \ne 0` for $`\|\gamma\| < 1`.
-/

public section

namespace RCLike

variable {K : Type*} [RCLike K]

/-- For $`\|\gamma\| < 1`, the factor
$`1 - \operatorname{conj}(\gamma) \cdot \gamma = 1 - \|\gamma\|^2` is nonzero. -/
theorem one_sub_conj_mul_self_ne_zero_of_norm_lt_one {γ : K} (hγ : ‖γ‖ < 1) :
    1 - starRingEnd K γ * γ ≠ 0 := by
  rw [RCLike.conj_mul]
  exact_mod_cast (sub_pos.mpr (pow_lt_one₀ (norm_nonneg γ) hγ two_ne_zero)).ne'

end RCLike
