/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The sup norm of an integer vector

In a seminormed ring $`\alpha` with $`\|n \cdot a\| = \|n\| \cdot \|a\|` for $`n : \mathbb{Z}`, the
norm of an integer cast is $`\|(n : \alpha)\| = |n| \cdot \|1\|`
({name}`norm_intCast_eq_abs_mul_norm_one`). Coordinatewise, the sup norm of the cast of an integer
vector $`z : \iota \to \mathbb{Z}` to a vector over $`\alpha` is $`\|z\| \cdot \|1\|`
({forward}`TauCeti.pi_norm_intCast_eq_mul_norm_one`), hence $`\|z\|` when $`\|1\| = 1`, as over
$`\mathbb{R}` or $`\mathbb{C}` ({forward}`TauCeti.pi_norm_intCast`). An integer vector has sup norm
at least $`1` exactly when it is nonzero ({forward}`TauCeti.one_le_pi_norm_iff_ne_zero`).
-/

public section

namespace TauCeti

/-- The sup norm of the cast of an integer vector to a vector over a seminormed ring {lean}`α` in
which integer scalars multiply norms is its own sup norm times $`\|1\|`. -/
@[simp]
theorem pi_norm_intCast_eq_mul_norm_one {ι α : Type*} [Fintype ι] [SeminormedRing α]
    [NormSMulClass ℤ α] (z : ι → ℤ) : ‖fun i ↦ (z i : α)‖ = ‖z‖ * ‖(1 : α)‖ := by
  have h (n : ℤ) : ‖(n : α)‖₊ = ‖n‖₊ * ‖(1 : α)‖₊ := by
    ext
    simp [norm_intCast_eq_abs_mul_norm_one, Int.norm_eq_abs]
  simp only [Pi.norm_def, h, ← NNReal.finset_sup_mul, NNReal.coe_mul, coe_nnNorm]

/-- The sup norm of an integer vector is the sup norm of its cast to a vector over any seminormed
ring in which the norm of an integer cast is its absolute value, such as $`\mathbb{R}`,
$`\mathbb{C}`, or $`\mathbb{Z}` itself. -/
theorem pi_norm_intCast {ι α : Type*} [Fintype ι] [SeminormedRing α] [NormOneClass α]
    [NormSMulClass ℤ α] (z : ι → ℤ) : ‖fun i ↦ (z i : α)‖ = ‖z‖ := by
  simp

/-- An integer vector has sup norm at least $`1` if and only if it is nonzero. -/
@[simp]
theorem one_le_pi_norm_iff_ne_zero {ι : Type*} [Fintype ι] {z : ι → ℤ} :
    1 ≤ ‖z‖ ↔ z ≠ 0 := by
  refine ⟨fun h hz ↦ by norm_num [hz] at h, fun hz ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  refine le_trans ?_ (norm_le_pi_norm z i)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

end TauCeti
