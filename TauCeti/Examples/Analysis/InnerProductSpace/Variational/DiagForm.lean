/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix

set_option doc.verso true

/-!
# Diagonal forms on $`\mathbb{k}^2`

The diagonal sesquilinear form
$`a(u, v) = \langle u, \operatorname{diag}(d_1, d_2) v \rangle = d_1 \operatorname{conj}(u_1) v_1 + d_2 \operatorname{conj}(u_2) v_2`
on $`\mathbb{k}^2`, for real $`d_1, d_2`, shared by the examples of the variational layer
({module -checked}`TauCeti.Examples.Analysis.InnerProductSpace.Variational.Shift`,
{module -checked}`TauCeti.Examples.Analysis.InnerProductSpace.Variational.Forcing`,
{module -checked}`TauCeti.Examples.Analysis.InnerProductSpace.Variational.Form.Kernel` and
{module -checked}`TauCeti.Examples.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic`).
-/

public section

noncomputable section

open RCLike ComplexConjugate

namespace TauCeti.VariationalExamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The diagonal form
$`a(u, v) = \langle u, \operatorname{diag}(d_1, d_2) v \rangle = d_1 \operatorname{conj}(u_1) v_1 + d_2 \operatorname{conj}(u_2) v_2`
on $`\mathbb{k}^2`, for real $`d_1, d_2`. -/
def diagForm (d : Fin 2 → ℝ) :
    EuclideanSpace 𝕜 (Fin 2) →L⋆[𝕜] EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜 :=
  ContinuousLinearMap.toSesqForm
    (Matrix.toEuclideanCLM (𝕜 := 𝕜) (Matrix.diagonal fun i ↦ (d i : 𝕜)))

/-- The values of the diagonal form $`\operatorname{diag}(d_1, d_2)`. -/
@[simp]
theorem diagForm_apply (d : Fin 2 → ℝ) (u v : EuclideanSpace 𝕜 (Fin 2)) :
    diagForm d u v = d 0 * (conj (u 0) * v 0) + d 1 * (conj (u 1) * v 1) := by
  simp [diagForm, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec_diagonal, mul_comm]
  ring

/-- The diagonal form $`\operatorname{diag}(d_1, d_2)` with real entries is Hermitian. -/
theorem diagForm_hermitian (d : Fin 2 → ℝ) (u v : EuclideanSpace 𝕜 (Fin 2)) :
    diagForm d u v = star (diagForm d v u) := by
  simp only [diagForm_apply]
  simp [mul_comm]

/-- The quadratic form of $`\operatorname{diag}(d_1, d_2)` is $`d_1 |u_1|^2 + d_2 |u_2|^2`. -/
theorem re_diagForm_self (d : Fin 2 → ℝ) (u : EuclideanSpace 𝕜 (Fin 2)) :
    re (diagForm d u u) = d 0 * ‖u 0‖ ^ 2 + d 1 * ‖u 1‖ ^ 2 := by
  simp only [diagForm_apply, RCLike.conj_mul]
  norm_cast

end TauCeti.VariationalExamples
