/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

set_option doc.verso true

/-!
# Positive integer solutions of $`\alpha\beta + \gamma\delta = 4`

The equation $`\alpha\beta + \gamma\delta = 4` has exactly eight solutions in positive integers: one
of the products is $`1` and the other $`3`, or both products are $`2`. Every factor is then at most
$`3`, so the solutions are found by a finite search.
-/

public section

namespace Int

/-- The positive integer solutions of $`\alpha\beta + \gamma\delta = 4` are exactly those with
$`\alpha\beta = 1` and $`\gamma\delta = 3`, or $`\alpha\beta = 3` and $`\gamma\delta = 1`, or
$`\alpha\beta = \gamma\delta = 2`. -/
theorem mul_add_mul_eq_four_iff {α β γ δ : ℤ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) :
    α * β + γ * δ = 4 ↔
      α = 1 ∧ β = 1 ∧ (γ = 1 ∧ δ = 3 ∨ γ = 3 ∧ δ = 1) ∨
        (α = 1 ∧ β = 3 ∨ α = 3 ∧ β = 1) ∧ γ = 1 ∧ δ = 1 ∨
        (α = 1 ∧ β = 2 ∨ α = 2 ∧ β = 1) ∧ (γ = 1 ∧ δ = 2 ∨ γ = 2 ∧ δ = 1) := by
  refine ⟨fun hsum => ?_, fun h => by grind⟩
  have hα₃ : α ≤ 3 := by nlinarith
  have hβ₃ : β ≤ 3 := by nlinarith
  have hγ₃ : γ ≤ 3 := by nlinarith
  have hδ₃ : δ ≤ 3 := by nlinarith
  interval_cases α <;> interval_cases β <;> interval_cases γ <;> interval_cases δ <;> omega

end Int
