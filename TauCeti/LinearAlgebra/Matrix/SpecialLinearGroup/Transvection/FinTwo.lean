/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`2 \times 2` transvections as matrix literals

Mathlib's {name}`Matrix.SpecialLinearGroup.transvection` applied to $`hij` and $`b` has underlying
matrix {forward_lean (ns := Matrix)}`(1 : Matrix (Fin 2) (Fin 2) ℤ) + single i j b`
({name}`Matrix.SpecialLinearGroup.transvection_coe`). In size two there are exactly two
transvections, the lower one {forward_lean}`!![1, 0; c, 1]` and the upper one
{forward_lean}`!![1, b; 0, 1]`; this file states them as matrix literals, so that {tactic}`simp`
reads their entries directly.

## Main results

* {forward}`Matrix.SpecialLinearGroup.coe_transvection_one_zero`: the lower transvection is
  {forward_lean}`!![1, 0; c, 1]`.
* {forward}`Matrix.SpecialLinearGroup.coe_transvection_zero_one`: the upper transvection is
  {forward_lean}`!![1, b; 0, 1]`.
* {forward}`Matrix.SpecialLinearGroup.mapGL_transvection_zero_one`: the image in
  $`\operatorname{GL}(2, S)` of the upper transvection is Mathlib's translation
  {name}`Matrix.GeneralLinearGroup.upperRightHom`.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

@[simp]
theorem coe_transvection_one_zero (h : (1 : Fin 2) ≠ 0) (c : R) :
    (transvection h c : Matrix (Fin 2) (Fin 2) R) = !![1, 0; c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection_coe]

@[simp]
theorem coe_transvection_zero_one (h : (0 : Fin 2) ≠ 1) (b : R) :
    (transvection h b : Matrix (Fin 2) (Fin 2) R) = !![1, b; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection_coe]

/-- For an {lean}`R`-algebra {lean}`S`, the image in $`\operatorname{GL}(2, S)` of the transvection
{lean}`!![1, b; 0, 1]` is Mathlib's translation {name}`Matrix.GeneralLinearGroup.upperRightHom` by
the image of {lean}`b` in {lean}`S`. -/
theorem mapGL_transvection_zero_one {S : Type*} [CommRing S] [Algebra R S] (b : R) :
    mapGL S (transvection (zero_ne_one' (Fin 2)) b) =
      GeneralLinearGroup.upperRightHom (algebraMap R S b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Matrix.SpecialLinearGroup
