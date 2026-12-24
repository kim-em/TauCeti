/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Operator
public import TauCeti.Examples.Analysis.InnerProductSpace.LaxMilgram
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the operator of a shifted coercive form

On $`V = H = \mathbb{R}` with $`J = \operatorname{id}`, the form $`Q(u, v) = q u v` represents
multiplication by $`q`. These checks compute the solution operator $`S` of a shift
$`B = Q + c \langle J\cdot, J\cdot \rangle` and the form operator $`A = S^{-1} - c` in two scalar
models, which pin down the conventions:

* $`Q(u, v) = 2 u v`, $`c = 0`: the solution map sends $`h` to $`h / 2`, so
  $`S = \tfrac{1}{2} \operatorname{Id}` and $`A = 2 \operatorname{Id}`, the multiplication $`Q`
  represents. Exchanging the two entries of the graph would give $`\tfrac{1}{2} \operatorname{Id}`
  instead.
* $`Q(u, v) = -u v`: the shift $`c = 1` gives $`B = 0`, which is not coercive; $`c = 2` gives
  $`B(u, v) = u v`, {forward_lean}`S = Id` and $`A = S^{-1} - 2 = -\operatorname{Id}`; $`c = 3`
  gives $`S = \tfrac{1}{2} \operatorname{Id}` and the same $`A = 2 - 3 = -\operatorname{Id}`. The
  sign error $`S^{-1} + c` would give $`3 \operatorname{Id}` for $`c = 2` and $`5 \operatorname{Id}`
  for $`c = 3`.
-/

public section

noncomputable section

open LinearPMap
open scoped InnerProductSpace

namespace IsCoercive

/-- The scalar model identifies the entire partial operator, including its domain. -/
private theorem formOperator_eq_of_mul {B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ} (hB : IsCoercive B) {q c : ℝ}
    (hBQ : ∀ u v, B u v = q • ContinuousLinearMap.mul ℝ ℝ u v + c * ⟪u, v⟫_ℝ) :
    hB.formOperator (ContinuousLinearMap.id ℝ ℝ) c =
      (q • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toPMap ⊤ := by
  refine (hB.eq_formOperator_of_mem_graph_iff (Q := q • ContinuousLinearMap.mul ℝ ℝ)
    denseRange_id (fun u v ↦ by simpa using hBQ u v) fun x ↦ ?_).symm
  suffices q * x.1 = x.2 ↔ ∀ v : ℝ, q * (x.1 * v) = v * x.2 by
    simpa [mem_graph_iff, RCLike.inner_apply] using this
  constructor
  · intro h v
    rw [← h]
    ring
  · intro h
    simpa using h 1

end IsCoercive

namespace TauCeti.Examples.FormOperatorChecks

open LaxMilgram

/-! ## $`Q(u, v) = 2 u v`, $`c = 0` -/

/-- For `Q(u, v) = 2 u v` and `c = 0`, the solution operator is `S = ½ Id`. -/
example (h : ℝ) :
    isCoercive_twoMul.formSolutionOperator (ContinuousLinearMap.id ℝ ℝ) h = h / 2 := by
  simpa [smul_eq_mul, inv_mul_eq_div] using
    isCoercive_twoMul.formSolutionOperator_apply_eq_inv_smul
      (J := ContinuousLinearMap.id ℝ ℝ) (u := h) (κ := 2) (by norm_num)
      (fun v ↦ by simp [twoMul, RCLike.inner_apply]; ring)

/-- For $`Q(u, v) = 2 u v` and $`c = 0`, the form operator is $`A = 2 \operatorname{Id}` on all of
$`\mathbb{R}`. -/
theorem formOperator_twoMul_zero :
    isCoercive_twoMul.formOperator (ContinuousLinearMap.id ℝ ℝ) 0 =
      ((2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toPMap ⊤ :=
  IsCoercive.formOperator_eq_of_mul _ (fun u v ↦ by simp [twoMul])

/-! ### $`Q(u, v) = -u v`, $`c = 1, 2, 3` -/

/-- The shift `c = 1` of `Q(u, v) = -u v` is not coercive. -/
example {B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ}
    (hBQ : ∀ u v, B u v = -(u * v) + 1 * ⟪u, v⟫_ℝ) : ¬ IsCoercive B := by
  rintro ⟨C, hC, h⟩
  have h1 := h 1
  rw [hBQ] at h1
  simp only [norm_one, mul_one, real_inner_self_eq_norm_sq, one_pow] at h1
  linarith

/-- For `Q(u, v) = -u v` and `c = 2`, the solution operator is `S = Id`. -/
example (h : ℝ) :
    (isCoercive_innerSL (V := ℝ)).formSolutionOperator (ContinuousLinearMap.id ℝ ℝ) h = h := by
  simpa using (isCoercive_innerSL (V := ℝ)).formSolutionOperator_apply_eq_inv_smul
    (J := ContinuousLinearMap.id ℝ ℝ) (u := h) (κ := 1) one_ne_zero
    (fun v ↦ by rw [innerSL_apply_apply]; simp)

/-- For `Q(u, v) = -u v` and `c = 2`, the form operator is `A = -Id` on all of `ℝ`. -/
example :
    (isCoercive_innerSL (V := ℝ)).formOperator (ContinuousLinearMap.id ℝ ℝ) 2 =
      ((-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toPMap ⊤ :=
  IsCoercive.formOperator_eq_of_mul (isCoercive_innerSL (V := ℝ)) (q := -1)
    (c := 2) (fun u v ↦ by rw [innerSL_apply_apply]; simp [RCLike.inner_apply]; ring)

/-- For `Q(u, v) = -u v` and `c = 3`, the form operator is again `A = -Id` on all of `ℝ`:
it does not depend on the shift. -/
example :
    isCoercive_twoMul.formOperator (ContinuousLinearMap.id ℝ ℝ) 3 =
      ((-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toPMap ⊤ :=
  IsCoercive.formOperator_eq_of_mul isCoercive_twoMul (q := -1)
    (c := 3) (fun u v ↦ by simp [twoMul, RCLike.inner_apply]; ring)

end TauCeti.Examples.FormOperatorChecks
