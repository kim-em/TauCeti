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
# Norms of nonnegative real multiples in an {name}`RCLike` normed space

For a nonnegative real $`\tau` and a vector $`x` in a normed space over $`K = \mathbb{R}` or
$`\mathbb{C}`:

* {forward}`RCLike.norm_ofReal_smul_of_nonneg`: $`\|(\tau : K) \cdot x\| = \tau \cdot \|x\|`, the
  {name}`RCLike` counterpart of
  {name (scope := "Mathlib.Analysis.Normed.Module.RCLike.Real")}`norm_smul_of_nonneg`;
* {forward}`RCLike.norm_sub_mul_le_norm_add_ofReal_smul`: the reverse triangle inequality
  $`\|x\| - \tau \cdot \|y\| \le \|x + (\tau : K) \cdot y\|`.
-/

public section

namespace RCLike

variable {K E : Type*} [RCLike K] [SeminormedAddCommGroup E] [NormedSpace K E] {τ : ℝ}

/-- The norm of a nonnegative real multiple, with the real scalar cast to {lean}`K`:
$`\|(\tau : K) \cdot x\| = \tau \cdot \|x\|`. -/
theorem norm_ofReal_smul_of_nonneg (hτ : 0 ≤ τ) (x : E) : ‖(τ : K) • x‖ = τ * ‖x‖ := by
  rw [norm_smul, norm_ofReal, abs_of_nonneg hτ]

/-- Reverse triangle inequality for a nonnegative real multiple:
$`\|x\| - \tau \cdot \|y\| \le \|x + (\tau : K) \cdot y\|`. -/
theorem norm_sub_mul_le_norm_add_ofReal_smul (hτ : 0 ≤ τ) (x y : E) :
    ‖x‖ - τ * ‖y‖ ≤ ‖x + (τ : K) • y‖ := by
  have h := norm_sub_norm_le x (-((τ : K) • y))
  rwa [norm_neg, norm_ofReal_smul_of_nonneg hτ, sub_neg_eq_add] at h

end RCLike
