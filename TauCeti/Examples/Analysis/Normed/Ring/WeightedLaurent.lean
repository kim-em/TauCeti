/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.WeightedLaurent

set_option doc.verso true

/-!
# Checks for the ring $`\mathbb{C}((T))_{1/2}`

Concrete instances of {module}`TauCeti.Analysis.Normed.Ring.WeightedLaurent` at the radius
$`r = 1/2` over $`\mathbb{C}`:

* $`\|T\| = 1/2` and $`\|T^{-1}\| = 2`, and $`T` is topologically nilpotent;
* evaluation at the unit $`1/2`, which satisfies both bounds $`\|u\| \le 1/2` and
  $`\|u^{-1}\| \le 2`, is a contractive ring map $`\mathbb{C}((T))_{1/2} \to \mathbb{C}` sending
  $`T` to $`1/2`;
* no contractive ring map sends $`T` to $`1/3`: although $`\|1/3\| \le 1/2`, the inverse has norm
  $`3 > 2`, so both bounds of the universal property are needed.
-/

public section

namespace TauCeti.WeightedLaurentCompletion.Examples

/-- The radius $`1/2` is positive. -/
instance fact_zero_lt_half : Fact (0 < (1 / 2 : ℝ)) :=
  ⟨by norm_num⟩

/-- In `ℂ((T))_{1/2}` the unit `T` has norm `1/2`. -/
example : ‖((T ℂ (1 / 2) : (WeightedLaurentCompletion ℂ (1 / 2))ˣ) :
    WeightedLaurentCompletion ℂ (1 / 2))‖ = 1 / 2 :=
  norm_T

/-- In `ℂ((T))_{1/2}` the inverse of `T` has norm `2`. -/
example : ‖(((T ℂ (1 / 2))⁻¹ : (WeightedLaurentCompletion ℂ (1 / 2))ˣ) :
    WeightedLaurentCompletion ℂ (1 / 2))‖ = 2 := by
  rw [norm_T_inv]
  norm_num

/-- The unit `T` of `ℂ((T))_{1/2}` is topologically nilpotent. -/
example : IsTopologicallyNilpotent ((T ℂ (1 / 2) : (WeightedLaurentCompletion ℂ (1 / 2))ˣ) :
    WeightedLaurentCompletion ℂ (1 / 2)) :=
  isTopologicallyNilpotent_T (by norm_num)

/-- The unit $`1/2` of $`\mathbb{C}`. -/
noncomputable def half : ℂˣ :=
  Units.mk0 (1 / 2) (by norm_num)

/-- Evaluation of $`\mathbb{C}((T))_{1/2}` at $`T = 1/2`, a contractive ring map to $`\mathbb{C}`.
-/
noncomputable def evalHalf : WeightedLaurentCompletion ℂ (1 / 2) →+* ℂ :=
  lift (RingHom.id ℂ) half (fun _ ↦ le_rfl) (by simp [half])
    (by simp [half])

/-- Evaluation at `1/2` sends `T` to `1/2`. -/
example : evalHalf ((T ℂ (1 / 2) : (WeightedLaurentCompletion ℂ (1 / 2))ˣ) :
    WeightedLaurentCompletion ℂ (1 / 2)) = 1 / 2 := by
  simp [evalHalf, half]

/-- Evaluation at `1/2` sends `T⁻¹` to `2`. -/
example : evalHalf (((T ℂ (1 / 2))⁻¹ : (WeightedLaurentCompletion ℂ (1 / 2))ˣ) :
    WeightedLaurentCompletion ℂ (1 / 2)) = 2 := by
  simp [evalHalf, half]

/-- Evaluation at `1/2` is contractive. -/
example (x : WeightedLaurentCompletion ℂ (1 / 2)) : ‖evalHalf x‖ ≤ ‖x‖ :=
  norm_lift_le _ _ _ _ _ x

/-- No contractive ring map `ℂ((T))_{1/2} → ℂ` sends `T` to `1/3`: it would send `T⁻¹`, of norm
`2`, to `3`. -/
example (φ : WeightedLaurentCompletion ℂ (1 / 2) →+* ℂ) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) :
    φ ((T ℂ (1 / 2) : (WeightedLaurentCompletion ℂ (1 / 2))ˣ) :
      WeightedLaurentCompletion ℂ (1 / 2)) ≠ 1 / 3 := by
  intro h
  have hle := norm_apply_T_inv_le φ hφ (by simp)
  have hinv := map_units_inv (φ : WeightedLaurentCompletion ℂ (1 / 2) →* ℂ) (T ℂ (1 / 2))
  rw [MonoidHom.coe_ofClass, h] at hinv
  rw [hinv] at hle
  norm_num at hle

end TauCeti.WeightedLaurentCompletion.Examples
