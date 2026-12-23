/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Section.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

set_option doc.verso true

/-!
# Sections of the half squared norm

For $`u(y) = \|y\|^2 / 2` and the supporting slope $`\ell(y) = \langle x, y \rangle`, the section on
$`\Omega` at $`x` of height $`h` is exactly $`\Omega \cap \operatorname{ball}(x, \sqrt{2h})`. The
identity includes nonpositive heights: both sides are empty. It verifies the strict boundary and the
factor of two in the section convention, even in a seminormed inner product space. No
finite-dimensionality or completeness assumption is needed.

## References

* C. E. Gutiérrez, _The Monge–Ampère Equation_, 2nd ed., Birkhäuser, 2016, §1.8.
-/

public section

open Set InnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sections of the half squared norm with its supporting slope are balls intersected with
the domain. The formula also holds for zero and negative heights, when the section is empty. -/
theorem convexSection_norm_sq_div_two (Ω : Set E) (x : E) (h : ℝ) :
    convexSection Ω (fun y : E ↦ ‖y‖ ^ 2 / 2) x (innerₗ E x) h =
      Ω ∩ Metric.ball x (Real.sqrt (2 * h)) := by
  ext y
  simp only [mem_convexSection_iff, mem_inter_iff, innerₗ_apply_apply,
    inner_sub_right, Metric.mem_ball, dist_eq_norm]
  apply and_congr_right
  intro _
  rw [Real.lt_sqrt (norm_nonneg _)]
  have hnorm := norm_sub_sq_real y x
  rw [real_inner_comm] at hnorm
  have hself := real_inner_self_eq_norm_sq x
  constructor <;> intro hy <;> nlinarith

end TauCeti
