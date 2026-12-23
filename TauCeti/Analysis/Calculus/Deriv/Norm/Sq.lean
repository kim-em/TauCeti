/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivative of the squared norm of a curve in an {name}`RCLike` inner product space

Mathlib's {name}`HasDerivWithinAt.norm_sq` differentiates $`t \mapsto \|f(t)\|^2` for a curve $`f`
in a real inner product space. This file gives the same statement for a curve in an inner product
space over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, where the derivative is
$`2 \operatorname{Re} \langle f(t), f' \rangle`.

## Main statements

* {forward}`HasDerivWithinAt.norm_sq_re_inner`: if $`f` has derivative $`f'` within $`s` at $`x`,
  then $`t \mapsto \|f(t)\|^2` has derivative $`2 \operatorname{Re} \langle f(x), f' \rangle` within
  $`s` at $`x`.
-/

public section

open RCLike
open scoped InnerProductSpace

variable (𝕜 : Type*) {F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedSpace ℝ F]

/-- *The derivative of the squared norm.* If a curve {lean}`f` in an inner product space over
{lean}`𝕜` has derivative {lean}`f'` within {lean}`s` at {lean}`x`, then $`t \mapsto \|f(t)\|^2` has
derivative $`2 \operatorname{Re} \langle f(x), f' \rangle` within {lean}`s` at {lean}`x`. -/
theorem HasDerivWithinAt.norm_sq_re_inner {f : ℝ → F} {f' : F} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (‖f ·‖ ^ 2) (2 * re ⟪f x, f'⟫_𝕜) s x := by
  convert (reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivWithinAt x (hf.inner 𝕜 hf) using 1
  · exact funext fun t ↦ (inner_self_eq_norm_sq (𝕜 := 𝕜) (f t)).symm
  · rw [reCLM_apply, map_add, ← inner_conj_symm f' (f x), conj_re]
    ring
