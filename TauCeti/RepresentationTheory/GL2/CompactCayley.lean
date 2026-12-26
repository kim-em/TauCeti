/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.CompactCartan
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cayley change from the split to the compact Cartan basis of $`\mathfrak{gl}_2(\mathbb{C})`

The compact Cartan basis $`H_c = -iJ`, $`X_c = (A + iB) / 2`, $`Y_c = (A - iB) / 2` of
$`\mathfrak{sl}_2(\mathbb{C})` ({name}`TauCeti.compactCartanH` and its siblings), with
$`J = E_{12} - E_{21}`, $`A = \operatorname{diag}(1, -1)` and $`B = E_{12} + E_{21}`, is conjugate
to the split triple $`(\operatorname{diag}(1, -1), E_{12}, E_{21})` by the explicit Cayley matrix
$`C = [[1, 1], [i, -i]]` ({forward}`TauCeti.compactCayley`), whose columns $`(1, i)` and $`(1, -i)`
are eigenvectors of $`H_c` for the eigenvalues $`1` and $`-1`:

$`C \operatorname{diag}(1, -1) C^{-1} = H_c`, $`C E_{12} C^{-1} = X_c`, $`C E_{21} C^{-1} = Y_c`.

The compact-basis symbol $`H_c` is therefore a different matrix from $`\operatorname{diag}(1, -1)`,
conjugate to it over $`\mathbb{C}` but not over $`\mathbb{R}`.

## Main results

* {forward}`TauCeti.compactCayley`: the matrix $`C`, with $`\det C = -2i`
  ({forward}`TauCeti.det_compactCayley`) and $`C^{-1} = (1 / 2) [[1, -i], [1, i]]`
  ({forward}`TauCeti.compactCayley_inv`).
* {forward}`TauCeti.gl2Cayley`: the matrix $`C` as an element of $`\operatorname{GL}_2(\mathbb{C})`.
* {forward}`TauCeti.compactCayley_mul_compactCartanReflection`,
  {forward}`TauCeti.compactCayley_mul_single_zero_one`,
  {forward}`TauCeti.compactCayley_mul_single_one_zero`: the intertwining relations $`C M = M_c C`.
* {forward}`TauCeti.compactCayley_conj_compactCartanReflection`,
  {forward}`TauCeti.compactCayley_conj_single_zero_one`,
  {forward}`TauCeti.compactCayley_conj_single_one_zero`: the conjugation relations
  $`C M C^{-1} = M_c`.

## References

* A. W. Knapp, _Local Langlands correspondence: the Archimedean case_, in _Motives_, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

noncomputable section

open Complex Matrix

namespace TauCeti

/-- The *Cayley matrix* $`C = [[1, 1], [i, -i]]`, whose columns are eigenvectors of $`H_c` for the
eigenvalues $`1` and $`-1`. -/
def compactCayley : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; I, -I]

theorem compactCayley_def : compactCayley = !![1, 1; I, -I] :=
  (rfl)

/-- $`\det C = -2i`. -/
@[simp]
theorem det_compactCayley : compactCayley.det = -2 * I := by
  rw [compactCayley_def, det_fin_two_of]
  ring

theorem isUnit_det_compactCayley : IsUnit compactCayley.det := by
  rw [det_compactCayley]
  exact (mul_ne_zero (by norm_num) I_ne_zero).isUnit

/-- $`C^{-1} = (1 / 2) [[1, -i], [1, i]]`. -/
theorem compactCayley_inv : compactCayley⁻¹ = (1 / 2 : ℂ) • !![1, -I; 1, I] := by
  refine inv_eq_left_inv ?_
  rw [compactCayley_def]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff, mul_apply, Fin.sum_univ_two]

/-- $`C \operatorname{diag}(1, -1) = H_c C`. -/
theorem compactCayley_mul_compactCartanReflection :
    compactCayley * compactCartanReflection = compactCartanH * compactCayley := by
  rw [compactCayley_def, compactCartanReflection_def, compactCartanH_def]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff, mul_apply, Fin.sum_univ_two]

/-- $`C E_{12} = X_c C`. -/
theorem compactCayley_mul_single_zero_one :
    compactCayley * single 0 1 1 = compactCartanX * compactCayley := by
  rw [compactCayley_def, compactCartanX_def]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff, mul_apply, Fin.sum_univ_two]

/-- $`C E_{21} = Y_c C`. -/
theorem compactCayley_mul_single_one_zero :
    compactCayley * single 1 0 1 = compactCartanY * compactCayley := by
  rw [compactCayley_def, compactCartanY_def]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff, mul_apply, Fin.sum_univ_two]

private theorem conj_of_mul_eq {M M' : Matrix (Fin 2) (Fin 2) ℂ}
    (h : compactCayley * M = M' * compactCayley) : compactCayley * M * compactCayley⁻¹ = M' := by
  rw [h, mul_nonsing_inv_cancel_right _ _ isUnit_det_compactCayley]

/-- $`C \operatorname{diag}(1, -1) C^{-1} = H_c`. -/
theorem compactCayley_conj_compactCartanReflection :
    compactCayley * compactCartanReflection * compactCayley⁻¹ = compactCartanH :=
  conj_of_mul_eq compactCayley_mul_compactCartanReflection

/-- $`C E_{12} C^{-1} = X_c`. -/
theorem compactCayley_conj_single_zero_one :
    compactCayley * single 0 1 1 * compactCayley⁻¹ = compactCartanX :=
  conj_of_mul_eq compactCayley_mul_single_zero_one

/-- $`C E_{21} C^{-1} = Y_c`. -/
theorem compactCayley_conj_single_one_zero :
    compactCayley * single 1 0 1 * compactCayley⁻¹ = compactCartanY :=
  conj_of_mul_eq compactCayley_mul_single_one_zero

/-- The Cayley matrix $`C = [[1, 1], [i, -i]]` ({name}`TauCeti.compactCayley`) as an element of
$`\operatorname{GL}_2(\mathbb{C})`. -/
def gl2Cayley : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero compactCayley (by simp [I_ne_zero])

/-- The matrix of {name}`gl2Cayley`. -/
@[simp]
theorem coe_gl2Cayley : (gl2Cayley : Matrix (Fin 2) (Fin 2) ℂ) = compactCayley := by
  simp [gl2Cayley, GeneralLinearGroup.mkOfDetNeZero]

end TauCeti
