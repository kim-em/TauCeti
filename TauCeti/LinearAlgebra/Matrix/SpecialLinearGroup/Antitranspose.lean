/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.Antitranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# The antitranspose on the special linear group

The antitranspose
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix} \mapsto \begin{pmatrix} d & b \\ c & a \end{pmatrix}`,
the reflection of a matrix in its antidiagonal, preserves determinants and reverses products, so it
restricts to an anti-involution of $`\operatorname{SL}(m, R)`. On
$`\operatorname{SL}(2, \mathbb{Z})` it fixes the translation $`T`.

## Main declarations

* {forward}`Matrix.SpecialLinearGroup.antitranspose`: the antitranspose on
  $`\operatorname{SL}(m, R)`.
* {forward}`Matrix.SpecialLinearGroup.antitranspose_mul`: it reverses products.
* {forward}`Matrix.SpecialLinearGroup.antitranspose_inv`: it commutes with inversion.
* {forward}`Matrix.SpecialLinearGroup.antitranspose_antitranspose`: it is an involution.
* {forward}`Matrix.SpecialLinearGroup.antitranspose_T`: it fixes {name}`ModularGroup.T`.
-/

public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The antitranspose of a matrix of determinant one, its reflection in the antidiagonal. -/
def antitranspose (g : SL(m, R)) : SL(m, R) :=
  ⟨(g : Matrix (Fin m) (Fin m) R).antitranspose, by rw [det_antitranspose, g.det_coe]⟩

@[simp]
theorem coe_antitranspose (g : SL(m, R)) :
    (antitranspose g : Matrix (Fin m) (Fin m) R) = (g : Matrix (Fin m) (Fin m) R).antitranspose :=
  (rfl)

/-- The antitranspose reverses products. -/
theorem antitranspose_mul (g h : SL(m, R)) :
    antitranspose (g * h) = antitranspose h * antitranspose g :=
  Subtype.ext (Matrix.antitranspose_mul _ _)

@[simp]
theorem antitranspose_one : antitranspose (1 : SL(m, R)) = 1 :=
  Subtype.ext Matrix.antitranspose_one

/-- The antitranspose commutes with inversion. -/
@[simp]
theorem antitranspose_inv (g : SL(m, R)) : antitranspose g⁻¹ = (antitranspose g)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| by rw [← antitranspose_mul, inv_mul_cancel, antitranspose_one]

@[simp]
theorem antitranspose_antitranspose (g : SL(m, R)) : antitranspose (antitranspose g) = g :=
  Subtype.ext (Matrix.antitranspose_antitranspose _)

/-- The antitranspose fixes the translation {name}`ModularGroup.T`
$`= \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}`. -/
@[simp]
theorem antitranspose_T : antitranspose ModularGroup.T = ModularGroup.T := by
  ext i j
  rw [coe_antitranspose, Matrix.antitranspose_fin_two, ModularGroup.coe_T]
  fin_cases i <;> fin_cases j <;> rfl

end Matrix.SpecialLinearGroup
