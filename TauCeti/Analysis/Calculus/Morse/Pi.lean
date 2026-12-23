/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.DiagonalQuadratic
public import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
public import TauCeti.Analysis.Calculus.Morse.Index
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Nondegenerate critical points of separated sums of functions of one variable

For a finite family of functions $`\varphi i : \mathbb{R} \to \mathbb{R}`, the _separated sum_
$`y \mapsto \sum_i \varphi_i(y_i)` on $`\iota \to \mathbb{R}` has diagonal second derivative: its
Hessian quadratic form at $`y` is the diagonal form $`\sum_i \varphi_i''(y_i) \cdot (v_i)^2`,
Mathlib's {name}`QuadraticMap.weightedSumSquares` with weights the second derivatives of the
summands. Consequently $`y` is a critical point of the sum exactly when each $`y_i` is a critical
point of $`\varphi i`; it is a nondegenerate critical point exactly when, moreover, each second
derivative $`\varphi_i''(y_i)` is nonzero; and its Morse index is the number of $`i` with
$`\varphi_i''(y_i) < 0`, by Sylvester's count {name}`QuadraticForm.sigNeg_weightedSumSquares`. For
the diagonal quadratic function $`\operatorname{diagonalQuadratic}(a) = \sum_i a_i x_i^2 / 2`, the
normal form of the Morse lemma, the origin is a nondegenerate critical point exactly when every
$`a_i` is nonzero, and the Morse index is the number of negative $`a_i`.

This is the calculus behind the standard Morse function $`\sum_i \cos(2\pi x_i / p_i)` on a torus
$`\prod_i \operatorname{AddCircle}(p_i)`, whose charts have the real coordinates of the factors as
coordinates. The binary analogue for two arbitrary summands is
{module -checked}`TauCeti.Analysis.Calculus.Morse.Prod`.

The first-derivative calculus of separated sums, including their critical points
{name}`TauCeti.fderiv_sum_comp_eval_eq_zero_iff`, is in
{module -checked}`TauCeti.Analysis.Calculus.FDeriv.Pi`; the diagonal second derivative
{name}`TauCeti.fderiv_fderiv_sum_comp_eval_apply` is in
{module}`TauCeti.Analysis.Calculus.SecondDerivative`.

## Main declarations

* {forward}`TauCeti.hessianQuadraticForm_sum_comp_eval`: its Hessian quadratic form is a weighted
  sum of squares.
* {forward}`TauCeti.isNondegenerateCriticalPoint_sum_comp_eval_iff`: its nondegenerate critical
  points.
* {forward}`TauCeti.morseIndex_sum_comp_eval`: its Morse index counts the negative second
  derivatives.
* {forward}`TauCeti.isNondegenerateCriticalPoint_diagonalQuadratic_zero_iff`,
  {forward}`TauCeti.morseIndex_diagonalQuadratic`: the origin is a nondegenerate critical point of
  $`\sum_i a_i x_i^2 / 2` exactly when every $`a_i` is nonzero, of Morse index the number of
  negative $`a_i`.

## References

* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 1.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι] {φ : ι → ℝ → ℝ} {y : ι → ℝ}

/-- *The Hessian of a separated sum is a weighted sum of squares*, with weights the second
derivatives of the summands. -/
@[simp]
theorem hessianQuadraticForm_sum_comp_eval (hφ : ∀ i, ContDiffAt ℝ 2 (φ i) (y i)) :
    hessianQuadraticForm (fun z : ι → ℝ ↦ ∑ i, φ i (z i)) y =
      QuadraticMap.weightedSumSquares ℝ fun i ↦ deriv (deriv (φ i)) (y i) := by
  ext v
  simp [fderiv_fderiv_sum_comp_eval_apply hφ, mul_assoc]

/-- *Nondegenerate critical points of a separated sum.* For summands twice continuously
differentiable at the coordinates of {lean}`y`, the separated sum
{lean}`fun z : ι → ℝ ↦ ∑ i, φ i (z i)` has a nondegenerate critical point at {lean}`y` exactly when
every $`y_i` is a critical point of $`\varphi i` at which the second derivative of $`\varphi i` does
not vanish. -/
@[simp]
theorem isNondegenerateCriticalPoint_sum_comp_eval_iff
    (hφ : ∀ i, ContDiffAt ℝ 2 (φ i) (y i)) :
    IsNondegenerateCriticalPoint (fun z : ι → ℝ ↦ ∑ i, φ i (z i)) y ↔
      ∀ i, deriv (φ i) (y i) = 0 ∧ deriv (deriv (φ i)) (y i) ≠ 0 := by
  have hcont : ContDiffAt ℝ 2 (fun z : ι → ℝ ↦ ∑ i, φ i (z i)) y :=
    ContDiffAt.sum fun i _ ↦ (hφ i).comp y (contDiffAt_apply ℝ (fun _ ↦ ℝ) i y)
  -- The Hessian quadratic form is a weighted sum of squares, which is nondegenerate exactly when
  -- its weights are nonzero.
  rw [isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate,
    fderiv_sum_comp_eval_eq_zero_iff fun i ↦ (hφ i).differentiableAt (by simp),
    hessianQuadraticForm_sum_comp_eval hφ, QuadraticMap.nondegenerate_weightedSumSquares_iff]
  simp only [hcont, true_and, forall_and, isRegular_iff_ne_zero]

/-- *The Morse index of a separated sum* at a point at which every summand is twice continuously
differentiable is the number of summands whose second derivative is negative there. -/
@[simp]
theorem morseIndex_sum_comp_eval (hφ : ∀ i, ContDiffAt ℝ 2 (φ i) (y i)) :
    morseIndex (fun z : ι → ℝ ↦ ∑ i, φ i (z i)) y =
      {i | deriv (deriv (φ i)) (y i) < 0}.ncard := by
  rw [morseIndex_def, hessianQuadraticForm_sum_comp_eval hφ,
    QuadraticForm.sigNeg_weightedSumSquares]

/-- The origin is a nondegenerate critical point of $`\sum_i a_i x_i^2 / 2` exactly when every
$`a_i` is nonzero. -/
theorem isNondegenerateCriticalPoint_diagonalQuadratic_zero_iff (a : ι → ℝ) :
    IsNondegenerateCriticalPoint (diagonalQuadratic a) 0 ↔ ∀ i, a i ≠ 0 := by
  rw [funext (diagonalQuadratic_apply a),
    isNondegenerateCriticalPoint_sum_comp_eval_iff (φ := fun i y ↦ a i * y ^ 2 / 2)
      fun i ↦ by fun_prop]
  simp only [funext (deriv_mul_sq_div_two _)]
  simp

/-- The Morse index of $`\sum_i a_i x_i^2 / 2` is the number of negative $`a_i`. -/
@[simp]
theorem morseIndex_diagonalQuadratic (a x : ι → ℝ) :
    morseIndex (diagonalQuadratic a) x = (Finset.univ.filter fun i ↦ a i < 0).card := by
  have h : hessianQuadraticForm (diagonalQuadratic a) x = QuadraticMap.weightedSumSquares ℝ a := by
    ext v
    simp [mul_assoc]
  rw [morseIndex_def, h, QuadraticForm.sigNeg_weightedSumSquares, ← Set.ncard_coe_finset]
  simp

end TauCeti

end
