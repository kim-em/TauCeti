/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by the square root of the point masses

Let $`\pi` be a measure that gives every point positive real mass. Multiplication by $`\sqrt{\pi}`,
$`f \mapsto (x \mapsto \sqrt{\pi(\{x\})} \cdot f(x))`, is a linear equivalence
{forward}`MeasureTheory.Measure.sqrtWeight` from the real functions on the points to the Euclidean
space on them. On a finite type it carries the weighted squared norm $`\sum_x f(x)^2 \pi(\{x\})` of
$`L^2(\pi)` to the squared Euclidean norm ({forward}`MeasureTheory.Measure.norm_sqrtWeight_sq`), so
it transports weighted-$`L^2` questions, such as the variational description of the eigenvalues of
an operator self-adjoint for $`\pi`, to the Euclidean setting.
-/

public section

noncomputable section

namespace MeasureTheory.Measure

variable {S : Type*} [MeasurableSpace S]

/-- Multiplication by $`\sqrt{\pi}`, from the real functions on the points to the Euclidean space on
them, for a measure {lean}`π` that gives every point positive real mass. It carries the weighted
squared norm $`\sum_x f(x)^2 \pi(\{x\})` to the squared Euclidean norm
({forward}`MeasureTheory.Measure.norm_sqrtWeight_sq`). -/
def sqrtWeight (π : Measure S) (hpos : ∀ x, 0 < π.real {x}) :
    (S → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ S where
  toFun f := WithLp.toLp 2 fun x => √(π.real {x}) * f x
  invFun g := fun x => g x / √(π.real {x})
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]
  left_inv f := by funext x; simp [(Real.sqrt_pos.2 (hpos x)).ne']
  right_inv g := by
    ext x
    have := (Real.sqrt_pos.2 (hpos x)).ne'
    field_simp

/-- Multiplication by $`\sqrt{\pi}` multiplies each value {lean}`fun x => f x` by
$`\sqrt{\pi(\{x\})}`. -/
@[simp]
theorem sqrtWeight_apply (π : Measure S) (hpos : ∀ x, 0 < π.real {x}) (f : S → ℝ) :
    π.sqrtWeight hpos f = WithLp.toLp 2 fun x => √(π.real {x}) * f x := (rfl)

/-- The inverse of multiplication by $`\sqrt{\pi}` divides each value {lean}`fun x => g x` by
$`\sqrt{\pi(\{x\})}`. -/
@[simp]
theorem sqrtWeight_symm_apply (π : Measure S) (hpos : ∀ x, 0 < π.real {x})
    (g : EuclideanSpace ℝ S) : (π.sqrtWeight hpos).symm g = fun x => g x / √(π.real {x}) := (rfl)

/-- Multiplication by $`\sqrt{\pi}` carries the weighted squared norm $`\sum_x f(x)^2 \pi(\{x\})` to
the squared Euclidean norm. -/
theorem norm_sqrtWeight_sq [Fintype S] (π : Measure S) (hpos : ∀ x, 0 < π.real {x})
    (f : S → ℝ) : ‖π.sqrtWeight hpos f‖ ^ 2 = ∑ x, f x ^ 2 * π.real {x} := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_pow, Real.sq_sqrt (hpos x).le, mul_comm]

end MeasureTheory.Measure
