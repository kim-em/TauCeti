/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# The transpose on $`M_2(\mathbb{C})` is positive but not $`2`-positive

The transpose on complex square matrices {forward_lean}`CStarMatrix m m ℂ` is $`1`-positive, that
is, positive
({forward (full := TauCeti.CompletelyPositiveMapExample.isNPositive_one_transpose)}`isNPositive_one_transpose`).
On $`M_2(\mathbb{C})` = {lean}`CStarMatrix (Fin 2) (Fin 2) ℂ` it is unital, but it is not
$`2`-positive
({forward (full := TauCeti.CompletelyPositiveMapExample.not_isNPositive_two_transpose)}`not_isNPositive_two_transpose`):
it violates the Kadison–Schwarz inequality $`\varphi(a)^\star \varphi(a) \le \varphi(a^\star a)` at
the matrix unit $`E_{12}`. So $`1`-positivity does not imply $`2`-positivity, and
{name}`TauCeti.IsNPositive.star_map_mul_map_le_of_map_one` cannot assume positivity in place of
$`2`-positivity.
-/

public section

open scoped ComplexOrder

namespace TauCeti.CompletelyPositiveMapExample

/-- The transpose on complex square matrices is $`1`-positive. -/
theorem isNPositive_one_transpose {m : Type*} [Fintype m] :
    IsNPositive 1 (CStarMatrix.transposeₗ ℂ : CStarMatrix m m ℂ →ₗ[ℂ] _) := by
  refine isNPositive_one_iff.mpr fun M hM =>
    CStarMatrix.nonneg_iff_forall_sum_nonneg.mpr fun x => ?_
  -- The quadratic form of the transpose at `x` is that of `M` at `star x`.
  convert CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (star x) using 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- The transpose on $`M_2(\mathbb{C})` is not $`2`-positive. -/
theorem not_isNPositive_two_transpose :
    ¬ IsNPositive 2 (CStarMatrix.transposeₗ ℂ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) := by
  set T : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.transposeₗ ℂ
  have hT (M : CStarMatrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : T M i j = M j i := by
    simp [T]
  intro h
  have h1 : T 1 = 1 := by
    ext i j
    simp [hT, CStarMatrix.one_apply, eq_comm]
  let a : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix !![0, 1; 0, 0]
  have hle := sub_nonneg.mpr (h.star_map_mul_map_le_of_map_one h1 a)
  have := CStarMatrix.diag_nonneg_of_nonneg hle 0
  norm_num [a, hT, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
    Fin.sum_univ_two] at this

end TauCeti.CompletelyPositiveMapExample
