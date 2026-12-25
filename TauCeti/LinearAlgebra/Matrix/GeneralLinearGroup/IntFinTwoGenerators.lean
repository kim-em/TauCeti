/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
-- `TauCeti.transvectionUnit`, `Matrix.GeneralLinearGroup.diagonal` and `TauCeti.permutationGL` give
-- the generators.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import scripts.DocRoles

set_option doc.verso true

/-!
# Three generators of $`\operatorname{GL}_2(\mathbb{Z})`

The matrices $`W = [[0, 1], [1, 0]]`, $`D = \operatorname{diag}(-1, 1)` and $`U = [[1, 0], [1, 1]]`
generate $`\operatorname{GL}_2(\mathbb{Z})`
({forward}`TauCeti.closure_permutationGL_swap_diagGL_transvectionUnit_eq_top`). They are the images
on the abelianization $`\mathbb{Z}^2` of the Nielsen generators of $`\operatorname{Aut}(F_2)`: the
cyclic shift and the transposition of the two basis elements both give $`W`, the inversion of the
first basis element gives $`D`, and the transvection $`x_1 \mapsto x_1 x_2` gives $`U`. So this is
the check that the map $`\operatorname{Aut}(F_2) \to \operatorname{GL}_2(\mathbb{Z})` is surjective
on these generators.

The three matrices are written with the existing constructions: $`W` is the permutation matrix
{lean}`(TauCeti.permutationGL (Equiv.swap (0 : Fin 2) 1) : GL (Fin 2) ℤ)`,
$`D` is the diagonal matrix
$`\operatorname{diag}(-1, 1)`, and
$`U` is the transvection {name}`TauCeti.transvectionUnit` adding the first coordinate to the second.

The proof writes Mathlib's generators of $`\operatorname{SL}_2(\mathbb{Z})` in terms of these:
$`S = D W` and $`T = W U W` ({name}`ModularGroup.S`, {name}`ModularGroup.T`,
{name}`SpecialLinearGroup.SL2Z_generators`), and $`D` has determinant $`-1`.

## Main results

* {forward}`TauCeti.toGL_modularGroup_S_eq_diagGL_mul_permutationGL` and
  {forward}`TauCeti.toGL_modularGroup_T_eq_permutationGL_mul_transvectionUnit_mul_permutationGL`:
  $`S = D W` and $`T = W U W`.
* {forward}`TauCeti.closure_permutationGL_swap_diagGL_transvectionUnit_eq_top`: $`W`, $`D` and $`U`
  generate $`\operatorname{GL}_2(\mathbb{Z})`.
-/

public section

open Matrix MatrixGroups

namespace TauCeti

/-- $`S = D W`: Mathlib's generator $`S = [[0, -1], [1, 0]]` of $`\operatorname{SL}_2(\mathbb{Z})`
is $`\operatorname{diag}(-1, 1)` times the swap matrix. -/
theorem toGL_modularGroup_S_eq_diagGL_mul_permutationGL :
    SpecialLinearGroup.toGL ModularGroup.S =
      GeneralLinearGroup.diagonal ![-1, 1] * permutationGL (Equiv.swap (0 : Fin 2) 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S]

/-- $`T = W U W`: Mathlib's generator $`T = [[1, 1], [0, 1]]` of $`\operatorname{SL}_2(\mathbb{Z})`
is the lower unipotent matrix $`[[1, 0], [1, 1]]` conjugated by the swap matrix. -/
theorem toGL_modularGroup_T_eq_permutationGL_mul_transvectionUnit_mul_permutationGL :
    SpecialLinearGroup.toGL ModularGroup.T =
      permutationGL (Equiv.swap (0 : Fin 2) 1) *
        transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (1 : ℤ) *
          permutationGL (Equiv.swap (0 : Fin 2) 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T, Matrix.mul_apply, transvection]

/-- *$`W`, $`D` and $`U` generate $`\operatorname{GL}_2(\mathbb{Z})`*: the swap matrix,
$`\operatorname{diag}(-1, 1)` and the lower unipotent matrix $`[[1, 0], [1, 1]]`, which are the
images of the Nielsen generators of $`\operatorname{Aut}(F_2)` on the abelianization, generate
$`\operatorname{GL}_2(\mathbb{Z})`. -/
theorem closure_permutationGL_swap_diagGL_transvectionUnit_eq_top :
    Subgroup.closure {permutationGL (Equiv.swap (0 : Fin 2) 1),
        GeneralLinearGroup.diagonal ![-1, 1],
      transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (1 : ℤ)} = ⊤ := by
  set H := Subgroup.closure {permutationGL (Equiv.swap (0 : Fin 2) 1),
      GeneralLinearGroup.diagonal ![-1, 1],
    transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (1 : ℤ)}
  have hW : permutationGL (Equiv.swap (0 : Fin 2) 1) ∈ H := Subgroup.subset_closure (by simp)
  have hD : GeneralLinearGroup.diagonal ![-1, 1] ∈ H := Subgroup.subset_closure (by simp)
  have hU : transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (1 : ℤ) ∈ H :=
    Subgroup.subset_closure (by simp)
  have hSL : (SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).range ≤ H := by
    rw [MonoidHom.range_eq_map, ← SpecialLinearGroup.SL2Z_generators, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨A, hA, rfl⟩
    rcases hA with rfl | rfl
    · rw [toGL_modularGroup_S_eq_diagGL_mul_permutationGL]
      exact H.mul_mem hD hW
    · rw [toGL_modularGroup_T_eq_permutationGL_mul_transvectionUnit_mul_permutationGL]
      exact H.mul_mem (H.mul_mem hW hU) hW
  rw [SpecialLinearGroup.range_toGL_eq_ker_det] at hSL
  refine eq_top_iff.mpr fun g _ ↦ ?_
  rcases Int.units_eq_one_or (GeneralLinearGroup.det g) with h | h
  · exact hSL (MonoidHom.mem_ker.mpr h)
  · have hDg : GeneralLinearGroup.diagonal ![-1, 1] * g ∈ H :=
      hSL (MonoidHom.mem_ker.mpr (by simp [Fin.prod_univ_two, h]))
    simpa using H.mul_mem (H.inv_mem hD) hDg

end TauCeti
