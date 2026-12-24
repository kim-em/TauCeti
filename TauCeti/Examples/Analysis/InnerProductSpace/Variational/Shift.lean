/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Shift
import TauCeti.Examples.Analysis.InnerProductSpace.Variational.DiagForm

set_option doc.verso true

/-!
# Examples: semibounded shifts of diagonal forms on $`\mathbb{R}^2`

On $`V = H = \mathbb{R}^2` with $`j = \operatorname{id}`, the diagonal form
$`a = \operatorname{diag}(1, -3)`, $`a(u, v) = u_1 v_1 - 3 u_2 v_2`, satisfies the semibounded bound
$`c \|u\|^2 \le a(u, u) + \omega \|j(u)\|^2` with $`c = 1` and $`\omega = 4`, and its shift by $`4`
is $`a_4 = \operatorname{diag}(5, 1)`. The bound also allows negative $`\omega`:
$`a = \operatorname{diag}(2, 3)` satisfies it with $`c = 1` and $`\omega = -1`. The corresponding
examples on $`\mathbb{R}` are in {module}`TauCeti.Analysis.InnerProductSpace.Variational.Shift`.
-/

open RCLike ContinuousLinearMap

namespace TauCeti.ShiftExamples

open VariationalExamples

/-- `diag(1, -3)` on `ℝ²` satisfies the semibounded bound with `c = 1` and `ω = 4`, for
`j = id`. -/
example (u : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖u‖ ^ 2 ≤ re (diagForm ![1, -3] u u) + 4 * ‖ContinuousLinearMap.id ℝ _ u‖ ^ 2 := by
  simp only [re_diagForm_self, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ContinuousLinearMap.id_apply]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

/-- The shift by `4` of `diag(1, -3)` is `diag(5, 1)`. -/
example :
    shiftedForm (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (diagForm ![1, -3]) 4 =
      diagForm ![5, 1] := by
  ext u v
  simp only [shiftedForm_apply, diagForm_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Negative `ω` is allowed: `diag(2, 3)` on `ℝ²` satisfies the semibounded bound with `c = 1`
and `ω = -1`, for `j = id`. -/
example (u : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖u‖ ^ 2 ≤ re (diagForm ![2, 3] u u) + (-1) * ‖ContinuousLinearMap.id ℝ _ u‖ ^ 2 := by
  simp only [re_diagForm_self, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ContinuousLinearMap.id_apply]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

end TauCeti.ShiftExamples
