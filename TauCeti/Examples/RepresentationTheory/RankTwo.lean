/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.RepresentationTheory.RankTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option doc.verso true

/-!
# Checks for the rank-two trace identity

For a rank-two representation with trace $`T` and determinant $`\delta`, the identity
$`\delta(g) \cdot T(g^{-1}(h)) - T(g) \cdot T(h) + T(g(h)) = 0`
({name}`Representation.det_mul_trace_inv_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two`)
needs $`T(g^{-1} h)`, not $`T(g h^{-1})`.

* For $`g = \operatorname{diag}(2, 3)` and $`h = 1` over $`\mathbb{Q}`, the identity reads
  $`6 \cdot (1/2 + 1/3) - 5 \cdot 2 + 5 = 0`, while with $`T(g h^{-1})` in its place the expression
  is $`6 \cdot 5 - 5 \cdot 2 + 5 = 25`.
* For the trivial representation on $`A^2`, $`T = 2` and $`\delta = 1`.

The counterexample at $`\operatorname{diag}(2, 3)` is the one of G. Chenevier, arXiv:0809.0415v2,
Lemma 1.9, p. 11.
-/

public section

namespace TauCeti.Examples.RankTwo

open Matrix

/-- The diagonal matrix $`\operatorname{diag}(2, 3)` over $`\mathbb{Q}`. -/
abbrev diagTwoThree : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 3]

theorem inv_diagTwoThree : diagTwoThree⁻¹ = !![1 / 2, 0; 0, 1 / 3] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

/-- The rank-two trace identity at `g = diag(2, 3)`, `h = 1`:
`6 * (1/2 + 1/3) - 5 * 2 + 5 = 0`. -/
example : diagTwoThree.det * (diagTwoThree⁻¹ * 1).trace -
    diagTwoThree.trace * (1 : Matrix (Fin 2) (Fin 2) ℚ).trace + (diagTwoThree * 1).trace = 0 := by
  rw [inv_diagTwoThree]
  norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- With `T (g h⁻¹)` in place of `T (g⁻¹ h)` the expression at `g = diag(2, 3)`, `h = 1` is
`6 * 5 - 5 * 2 + 5 = 25`, not `0`. -/
example : diagTwoThree.det * (diagTwoThree * 1⁻¹).trace -
    diagTwoThree.trace * (1 : Matrix (Fin 2) (Fin 2) ℚ).trace + (diagTwoThree * 1).trace = 25 := by
  norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]

variable {A Γ : Type*} [CommRing A] [Nontrivial A] [Group Γ]

/-- The trivial representation on `A²` has trace `2` and determinant `1`. -/
example (g : Γ) :
    LinearMap.trace A (Fin 2 → A) (Representation.trivial A Γ (Fin 2 → A) g) = 2 ∧
      LinearMap.det (Representation.trivial A Γ (Fin 2 → A) g) = 1 := by
  simp [Representation.trivial]

end TauCeti.Examples.RankTwo
