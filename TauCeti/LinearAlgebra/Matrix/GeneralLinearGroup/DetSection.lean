/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.GroupExtension.Splitting
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{GL}_n(R)` as a semidirect product of $`\operatorname{SL}_n(R)` and $`R^x`

The determinant gives a short exact sequence
$`1 \to \operatorname{SL}_n(R) \to \operatorname{GL}_n(R) \to R^x \to 1`. The map
$`t \mapsto \operatorname{diag}(1, \ldots, t, \ldots, 1)` with $`t` in position $`i` is a
homomorphic section of the determinant. So $`\operatorname{GL}_n(R)` is the semidirect product of
$`\operatorname{SL}_n(R)` by $`R^x`, where $`t` acts on $`\operatorname{SL}_n(R)` by conjugation
with this diagonal matrix. For $`n = 2` and $`i = 1` the action is
{name}`Matrix.SpecialLinearGroup.conjDiagonal`. The scalar map $`t \mapsto t \cdot 1` is not a
section, since its determinant is $`t^n` ({name}`Matrix.GeneralLinearGroup.det_scalar`).

## Main results

* {forward}`Matrix.SpecialLinearGroup.toGLExtension`: the extension
  $`1 \to \operatorname{SL}_n(R) \to \operatorname{GL}_n(R) \to R^x \to 1`.
* {forward}`Matrix.GeneralLinearGroup.detSection`: this diagonal matrix as a splitting of the
  extension.
* {forward}`Matrix.GeneralLinearGroup.toGL_conjAct_detSection`: the induced action is conjugation by
  the diagonal matrix.
* {forward}`Matrix.GeneralLinearGroup.detSection_semidirectProductMulEquiv_apply`: the isomorphism
  $`\operatorname{SL}_n(R) \rtimes R^x \simeq_* \operatorname{GL}_n(R)` given by
  {name}`GroupExtension.Splitting.semidirectProductMulEquiv` for the splitting
  {forward}`Matrix.GeneralLinearGroup.detSection`, with lemmas for its determinant and for the
  components of its inverse.
* {forward}`Matrix.GeneralLinearGroup.conjAct_detSection_one_fin_two`: for $`n = 2` the action is
  {name}`Matrix.SpecialLinearGroup.conjDiagonal`.

## References

None. The decomposition is elementary.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

variable [Nonempty ι]

namespace SpecialLinearGroup

variable (ι R) in
/-- The short exact sequence
$`1 \to \operatorname{SL}_n(R) \to \operatorname{GL}_n(R) \to R^x \to 1` given by {name}`toGL` and
the determinant. -/
def toGLExtension :
    GroupExtension (Matrix.SpecialLinearGroup ι R) (Matrix.GeneralLinearGroup ι R) Rˣ where
  inl := Matrix.SpecialLinearGroup.toGL
  rightHom := Matrix.GeneralLinearGroup.det
  inl_injective := Matrix.SpecialLinearGroup.toGL_injective
  range_inl_eq_ker_rightHom := Matrix.SpecialLinearGroup.range_toGL_eq_ker_det
  rightHom_surjective := Matrix.GeneralLinearGroup.det_surjective

/-- The inclusion of {name}`toGLExtension` is {name}`toGL`. -/
@[simp]
theorem toGLExtension_inl :
    (toGLExtension ι R).inl =
      (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup ι R →* _) :=
  (rfl)

/-- The projection of {name}`toGLExtension` is the determinant. -/
@[simp]
theorem toGLExtension_rightHom :
    (toGLExtension ι R).rightHom =
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup ι R →* Rˣ) :=
  (rfl)

end SpecialLinearGroup

namespace GeneralLinearGroup

variable (R) in
/-- The determinant section $`t \mapsto \operatorname{diag}(1, \ldots, t, \ldots, 1)`, with $`t` in
position {lean}`i`, as a splitting of
$`1 \to \operatorname{SL}_n(R) \to \operatorname{GL}_n(R) \to R^x \to 1`. -/
def detSection (i : ι) : (Matrix.SpecialLinearGroup.toGLExtension ι R).Splitting where
  __ := Matrix.GeneralLinearGroup.diagonal.comp (MonoidHom.mulSingle _ i)
  rightInverse_rightHom t := TauCeti.det_diagGL_mulSingle i t

/-- The value of {name}`detSection` is the diagonal matrix with {lean}`t` in position {lean}`i`. -/
@[simp]
theorem detSection_apply (i : ι) (t : Rˣ) :
    detSection R i t = Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i t) :=
  (rfl)

variable (R) in
/-- For $`n = 2`, the determinant section in position $`1` is
$`t \mapsto \operatorname{diag}(1, t)`. -/
theorem detSection_one_fin_two (t : Rˣ) :
    detSection R (1 : Fin 2) t = Matrix.GeneralLinearGroup.diagonal ![1, t] := by
  rw [detSection_apply]
  congr 1
  ext j
  fin_cases j <;> simp

/-- The action of $`R^x` on $`\operatorname{SL}_n(R)` induced by {name}`detSection` is conjugation
by the diagonal matrix, read in $`\operatorname{GL}_n(R)`. -/
theorem toGL_conjAct_detSection (i : ι) (t : Rˣ) (g : Matrix.SpecialLinearGroup ι R) :
    Matrix.SpecialLinearGroup.toGL ((detSection R i).conjAct t g) =
      detSection R i t * Matrix.SpecialLinearGroup.toGL g * (detSection R i t)⁻¹ :=
  GroupExtension.inl_conjAct_comm (Matrix.SpecialLinearGroup.toGLExtension ι R)
    (e := detSection R i t) (n := g)

variable (R) in
/-- For $`n = 2`, the action induced by {name}`detSection` in position $`1` is
{name}`Matrix.SpecialLinearGroup.conjDiagonal`. -/
theorem conjAct_detSection_one_fin_two (t : Rˣ) (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (detSection R (1 : Fin 2)).conjAct t g = Matrix.SpecialLinearGroup.conjDiagonal t g := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [toGL_conjAct_detSection, Matrix.SpecialLinearGroup.toGL_conjDiagonal,
    detSection_one_fin_two]

/-- The isomorphism {lean}`(detSection R i).semidirectProductMulEquiv` sends $`(g, t)` to
$`g \cdot \operatorname{diag}(1, \ldots, t, \ldots, 1)`. -/
theorem detSection_semidirectProductMulEquiv_apply (i : ι)
    (x : SemidirectProduct (Matrix.SpecialLinearGroup ι R) Rˣ (detSection R i).conjAct) :
    (detSection R i).semidirectProductMulEquiv x =
      Matrix.SpecialLinearGroup.toGL x.left *
        Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i x.right) :=
  (rfl)

/-- The isomorphism restricts to {name (full := Matrix.SpecialLinearGroup.toGL)}`toGL` on
$`\operatorname{SL}_n(R)`. -/
theorem detSection_semidirectProductMulEquiv_inl (i : ι) (g : Matrix.SpecialLinearGroup ι R) :
    (detSection R i).semidirectProductMulEquiv (SemidirectProduct.inl g) =
      Matrix.SpecialLinearGroup.toGL g := by
  simp

/-- The isomorphism restricts to the diagonal section on $`R^x`. -/
theorem detSection_semidirectProductMulEquiv_inr (i : ι) (t : Rˣ) :
    (detSection R i).semidirectProductMulEquiv (SemidirectProduct.inr t) =
      Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i t) := by
  simp

/-- The determinant of the image of $`(g, t)` is $`t`. -/
theorem det_detSection_semidirectProductMulEquiv (i : ι)
    (x : SemidirectProduct (Matrix.SpecialLinearGroup ι R) Rˣ (detSection R i).conjAct) :
    Matrix.GeneralLinearGroup.det ((detSection R i).semidirectProductMulEquiv x) = x.right := by
  rw [detSection_semidirectProductMulEquiv_apply, map_mul,
    Matrix.SpecialLinearGroup.coeToGL_det, one_mul, TauCeti.det_diagGL_mulSingle]

/-- The $`R^x` component of the preimage of {lean}`g` is its determinant. -/
theorem detSection_semidirectProductMulEquiv_symm_apply_right (i : ι)
    (g : Matrix.GeneralLinearGroup ι R) :
    ((detSection R i).semidirectProductMulEquiv.symm g).right =
      Matrix.GeneralLinearGroup.det g := by
  rw [← det_detSection_semidirectProductMulEquiv i, MulEquiv.apply_symm_apply]

/-- The $`\operatorname{SL}_n(R)` component of the preimage of {lean}`g` is {lean}`g` divided by the
diagonal matrix of its determinant. -/
@[simp]
theorem toGL_detSection_semidirectProductMulEquiv_symm_apply_left (i : ι)
    (g : Matrix.GeneralLinearGroup ι R) :
    Matrix.SpecialLinearGroup.toGL ((detSection R i).semidirectProductMulEquiv.symm g).left =
      g * (detSection R i (Matrix.GeneralLinearGroup.det g))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, detSection_apply,
    ← detSection_semidirectProductMulEquiv_symm_apply_right,
    ← detSection_semidirectProductMulEquiv_apply, MulEquiv.apply_symm_apply]

end GeneralLinearGroup

end Matrix
