/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Matrix.OfReal
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of $`1 + f^2` over the reals is nonnegative

For a real square matrix $`A`, viewed as a complex matrix $`B`, the factorization
$`1 + B^2 = (1 + i B) (1 - i B)` and the fact that $`1 - i B` is the entrywise conjugate of
$`1 + i B` give

$`\det (1 + A^2) = |\det (1 + i A)|^2`

({forward}`Matrix.det_one_add_mul_self_eq_normSq`), so $`\det (1 + A^2) \ge 0`
({forward}`Matrix.det_one_add_mul_self_nonneg`). The same holds for every endomorphism $`f` of a
real vector space, $`\det (1 + f \circ f) \ge 0`
({forward}`LinearMap.det_one_add_comp_self_nonneg`): in finite dimension through the matrix of $`f`
in a basis, and in infinite dimension because the determinant is then $`1`.

With the factorization $`\det (1 - f \circ f) = \det (1 - f) \det (1 + f)`
({name (scope := "TauCeti.LinearAlgebra.Determinant.IdSub")}`LinearMap.det_one_sub_comp_self`),
applied to $`f \circ f`, this says that the fourth iterate of a nondegenerate fixed point has the
sign of the second: if $`\det (1 - f^4) \ne 0`, then
$`\operatorname{sign} \det (1 - f^4) = \operatorname{sign} \det (1 - f^2)`. This is how the
fixed-point index of the fourth iterate of a map reads the signs of its points of period two.

## Main results

* {forward}`Matrix.det_one_add_mul_self_eq_normSq`: $`\det (1 + A^2) = |\det (1 + i A)|^2` for a
  real matrix $`A`.
* {forward}`Matrix.det_one_add_mul_self_nonneg`: $`0 \le \det (1 + A^2)` for a real matrix $`A`.
* {forward}`LinearMap.det_one_add_comp_self_nonneg`: $`0 \le \det (1 + f \circ f)` for a real-linear
  endomorphism $`f`.
-/

public section

open Complex

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- *$`\det (1 + A^2) = |\det (1 + i A)|^2`* for a real square matrix {lean}`A`, viewed as a complex
matrix: $`1 + A^2 = (1 + i A) (1 - i A)`, and $`1 - i A` is the entrywise conjugate of $`1 + i A`.
-/
theorem det_one_add_mul_self_eq_normSq (A : Matrix n n ℝ) :
    (1 + A * A).det = normSq (1 + I • A.map ((↑) : ℝ → ℂ)).det := by
  set B := A.map ((↑) : ℝ → ℂ)
  -- The entrywise conjugate of `1 + i B` is `1 - i B`, since `B` is real.
  have hconj : (1 + I • B).map (starRingEnd ℂ) = 1 - I • B := by
    ext i j
    by_cases h : i = j <;> simp [B, h, sub_eq_add_neg]
  -- `1 + B² = (1 + i B) (1 - i B)`, since `i² = -1`.
  have hfac : (1 + A * A).map ((↑) : ℝ → ℂ) = (1 + I • B) * (1 - I • B) := by
    simp [B, Matrix.map_add, add_mul, mul_sub, smul_smul]
    abel
  -- The determinant of the entrywise conjugate is the conjugate of the determinant.
  have hdet : ((1 + I • B).map (starRingEnd ℂ)).det = starRingEnd ℂ (1 + I • B).det :=
    ((starRingEnd ℂ).map_det _).symm
  apply ofReal_injective
  rw [← det_map_ofReal, hfac, det_mul, ← hconj, hdet, mul_conj]

/-- *$`\det (1 + A^2) \ge 0`* for a real square matrix {lean}`A`: it is $`|\det (1 + i A)|^2`. -/
theorem det_one_add_mul_self_nonneg (A : Matrix n n ℝ) : 0 ≤ (1 + A * A).det := by
  rw [det_one_add_mul_self_eq_normSq]
  exact normSq_nonneg _

end Matrix

namespace LinearMap

/-- *$`\det (1 + f^2) \ge 0`* for every endomorphism {lean}`f` of a real vector space: in finite
dimension this is {name}`Matrix.det_one_add_mul_self_nonneg` for the matrix of {lean}`f` in a basis,
and otherwise the determinant is $`1`. -/
theorem det_one_add_comp_self_nonneg {M : Type*} [AddCommGroup M] [Module ℝ M] (f : M →ₗ[ℝ] M) :
    0 ≤ (1 + f ∘ₗ f).det := by
  by_cases hM : Module.Finite ℝ M
  · let b := Module.finBasis ℝ M
    rw [← det_toMatrix b, map_add, toMatrix_comp b b b, Module.End.one_eq_id, toMatrix_id]
    exact Matrix.det_one_add_mul_self_nonneg _
  · rw [det_eq_one_of_not_module_finite hM]
    exact zero_le_one

end LinearMap
