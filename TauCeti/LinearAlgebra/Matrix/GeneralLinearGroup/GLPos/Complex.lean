/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
import Mathlib.RingTheory.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of $`\operatorname{GL}^+(2, \mathbb{R})` on $`\mathbb{C}`

A matrix $`T \in \operatorname{GL}^+(2, \mathbb{R})` acts on $`\mathbb{C}` by the real-linear map
whose matrix in the real basis $`1, i` ({name}`Complex.basisOneI`) is $`T`. The action has the
determinant of $`T` and is faithful, and every real-linear map of $`\mathbb{C}` of positive
determinant is the action of exactly one $`T`. A nonzero complex number $`z` acts by multiplication
through the matrix {forward_lean (ns := Matrix.GLPos)}`ofComplexUnits z`.

## Main definitions

* {forward}`Matrix.GLPos.toComplexEnd`: $`\operatorname{GL}^+(2, \mathbb{R})` acting on
  $`\mathbb{C}` by real-linear maps.
* {forward}`Matrix.GLPos.ofComplexUnits`: multiplication by a nonzero complex number, as an element
  of $`\operatorname{GL}^+(2, \mathbb{R})`.
* {forward}`Matrix.GLPos.ofComplexEnd`: a real-linear map of $`\mathbb{C}` of positive determinant,
  as an element of $`\operatorname{GL}^+(2, \mathbb{R})`.

## Main statements

* {forward}`Matrix.GLPos.det_toComplexEnd`: the action of $`T` on $`\mathbb{C}` has the determinant
  of $`T`.
* {forward}`Matrix.GLPos.toComplexEnd_injective`: the action is faithful.
* {forward}`Matrix.GLPos.toComplexEnd_ofComplexEnd`,
  {forward}`Matrix.GLPos.ofComplexEnd_toComplexEnd`:
  {forward (full := Matrix.GLPos.ofComplexEnd)}`ofComplexEnd` inverts the action on the maps of
  positive determinant.
* {forward}`Matrix.GLPos.toComplexEnd_ofComplexUnits`:
  {forward_lean (ns := Matrix.GLPos)}`ofComplexUnits z` acts by multiplication by $`z`.
-/

public section

noncomputable section

open Complex

namespace Matrix.GLPos

/-- $`\operatorname{GL}^+(2, \mathbb{R})` acting on $`\mathbb{C}`: $`T` acts by the real-linear map
whose matrix in the basis {name}`Complex.basisOneI` ($`1`, $`i`) is $`T`. -/
def toComplexEnd : GLPos (Fin 2) ℝ →* Module.End ℝ ℂ :=
  (toLinAlgEquiv Complex.basisOneI : Matrix (Fin 2) (Fin 2) ℝ →* Module.End ℝ ℂ).comp
    ((Units.coeHom _).comp (GLPos (Fin 2) ℝ).subtype)

theorem toComplexEnd_def (T : GLPos (Fin 2) ℝ) :
    toComplexEnd T = toLin Complex.basisOneI Complex.basisOneI (T : GL (Fin 2) ℝ) :=
  (rfl)

/-- The determinant of the action of {lean}`T` on $`\mathbb{C}` is the determinant of {lean}`T`. -/
@[simp]
theorem det_toComplexEnd (T : GLPos (Fin 2) ℝ) :
    LinearMap.det (toComplexEnd T) = ((T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [toComplexEnd_def, LinearMap.det_toLin]

theorem det_toComplexEnd_pos (T : GLPos (Fin 2) ℝ) : 0 < LinearMap.det (toComplexEnd T) := by
  rw [det_toComplexEnd, ← GeneralLinearGroup.val_det_apply]
  exact (mem_glpos _).1 T.property

/-- A nonzero complex number $`z`, as the matrix of multiplication by $`z` in the basis
{name}`Complex.basisOneI`; its determinant is $`|z|^2 > 0`. -/
def ofComplexUnits : ℂˣ →* GLPos (Fin 2) ℝ :=
  (TauCeti.unitsLeftMulMatrix Complex.basisOneI).codRestrict (GLPos (Fin 2) ℝ) fun z ↦ by
    rw [mem_glpos, TauCeti.val_det_unitsLeftMulMatrix, Algebra.norm_complex_apply]
    exact normSq_pos.2 z.ne_zero

theorem ofComplexUnits_def (z : ℂˣ) :
    (ofComplexUnits z : GL (Fin 2) ℝ) = TauCeti.unitsLeftMulMatrix Complex.basisOneI z :=
  (rfl)

@[simp]
theorem coe_ofComplexUnits (z : ℂˣ) :
    ((ofComplexUnits z : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Algebra.leftMulMatrix Complex.basisOneI (z : ℂ) := by
  rw [ofComplexUnits_def, TauCeti.coe_unitsLeftMulMatrix]

/-- {lean}`ofComplexUnits z` acts on $`\mathbb{C}` by multiplication by {lean}`z`. -/
@[simp]
theorem toComplexEnd_ofComplexUnits (z : ℂˣ) :
    toComplexEnd (ofComplexUnits z) = LinearMap.mul ℝ ℂ z := by
  rw [toComplexEnd_def, coe_ofComplexUnits, Algebra.leftMulMatrix_apply, toLin_toMatrix,
    Algebra.coe_lmul_eq_mul]

/-- $`\operatorname{GL}^+(2, \mathbb{R})` acts faithfully on $`\mathbb{C}`. -/
theorem toComplexEnd_injective : Function.Injective toComplexEnd := fun T T' h ↦
  Subtype.ext (Units.ext ((toLin Complex.basisOneI Complex.basisOneI).injective
    (by rwa [toComplexEnd_def, toComplexEnd_def] at h)))

/-- A real-linear map {lean}`L` of $`\mathbb{C}` of positive determinant, as the element of
$`\operatorname{GL}^+(2, \mathbb{R})` whose matrix in the basis {name}`Complex.basisOneI` is that of
{lean}`L`. -/
def ofComplexEnd (L : Module.End ℝ ℂ) (hL : 0 < L.det) : GLPos (Fin 2) ℝ :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L)
      (by rw [LinearMap.det_toMatrix]; exact hL.ne'),
    by rw [mem_glpos]; simpa [LinearMap.det_toMatrix] using hL⟩

theorem ofComplexEnd_def (L : Module.End ℝ ℂ) (hL : 0 < L.det) :
    ((ofComplexEnd L hL : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L :=
  (rfl)

/-- {lean}`ofComplexEnd L hL` acts on $`\mathbb{C}` by {lean}`L`. -/
@[simp]
theorem toComplexEnd_ofComplexEnd (L : Module.End ℝ ℂ) (hL : 0 < L.det) :
    toComplexEnd (ofComplexEnd L hL) = L := by
  rw [toComplexEnd_def, ofComplexEnd_def, toLin_toMatrix]

/-- The action of {lean}`T` on $`\mathbb{C}`, as an element of
$`\operatorname{GL}^+(2, \mathbb{R})`, is {lean}`T`. -/
@[simp]
theorem ofComplexEnd_toComplexEnd (T : GLPos (Fin 2) ℝ) (h : 0 < (toComplexEnd T).det) :
    ofComplexEnd (toComplexEnd T) h = T :=
  toComplexEnd_injective (toComplexEnd_ofComplexEnd _ _)

end Matrix.GLPos
