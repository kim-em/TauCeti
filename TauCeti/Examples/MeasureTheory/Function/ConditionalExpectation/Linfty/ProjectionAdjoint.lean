/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.MeasureTheory.Function.ConditionalExpectation.Linfty.TwoPoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoints of other projections onto the constants

On $`\{0, 1\}` with masses $`1` and $`3` and the trivial σ-algebra, the conditional expectation on
$`L^\infty` is the adjoint of the $`L^1` conditional expectation, and its values are constants, the
measurable classes. This is a property of the conditional expectation, not of adjoints of
projections onto the constants: the projection $`P g = g 0 \cdot 1` of $`L^1` onto the constants
has, for the pairing $`\int \varphi g`, the adjoint
$`P^\star \varphi = (\varphi(0) + 3 \varphi(1)) \cdot 1_{\{0\}}`
({forward}`TauCeti.Examples.integral_mul_projectionZero`), which sends $`1` to $`(4, 0)`, not a
constant ({forward}`TauCeti.Examples.projectionZeroAdjoint_one`), while the conditional expectation
of $`1` is $`1` ({forward}`TauCeti.Examples.condExpLinftyCLM_one_three_bot_one`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Examples

/-- The projection $`g \mapsto g 0 \cdot 1` onto the constants. -/
def projectionZero (g : Fin 2 → ℝ) : Fin 2 → ℝ := fun _ ↦ g 0

/-- Its adjoint for the pairing $`\int \varphi g` against the masses $`1`, $`3`:
$`\varphi \mapsto (\varphi(0) + 3 \varphi(1)) \cdot 1_{\{0\}}`. -/
def projectionZeroAdjoint (φ : Fin 2 → ℝ) : Fin 2 → ℝ := ![φ 0 + 3 * φ 1, 0]

/-- *The adjoint identity* $`\int \varphi (P g) = \int (P^\star \varphi) g` for the masses $`1`,
$`3`. -/
theorem integral_mul_projectionZero (φ g : Fin 2 → ℝ) :
    ∫ x, φ x * projectionZero g x ∂twoPointMeasure 1 3 =
      ∫ x, projectionZeroAdjoint φ x * g x ∂twoPointMeasure 1 3 := by
  simp only [integral_twoPointMeasure, projectionZero, projectionZeroAdjoint]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- The adjoint of the projection sends $`1` to $`(4, 0)`. -/
theorem projectionZeroAdjoint_one : projectionZeroAdjoint (fun _ ↦ 1) = ![4, 0] := by
  ext i
  fin_cases i <;> norm_num [projectionZeroAdjoint]

/-- $`P^\star 1` is not a constant, so it is not measurable for the trivial σ-algebra. -/
theorem projectionZeroAdjoint_one_ne_const (c : ℝ) :
    projectionZeroAdjoint (fun _ ↦ 1) ≠ fun _ ↦ c := by
  intro h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  rw [projectionZeroAdjoint_one] at h₀ h₁
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  linarith

/-- The conditional expectation of $`1` for the masses $`1`, $`3` and the trivial σ-algebra is $`1`.
-/
theorem condExpLinftyCLM_one_three_bot_one :
    (condExpLinftyCLM ℝ ℝ bot_le (twoPointMeasure 1 3)
        ((MemLp.of_discrete (f := ![1, 1])).toLp _) : Fin 2 → ℝ)
      =ᵐ[twoPointMeasure 1 3] fun _ ↦ 1 := by
  refine (condExpLinftyCLM_one_three_bot 1 1).mono fun _ h ↦ ?_
  rw [h]
  norm_num

end TauCeti.Examples
