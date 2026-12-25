/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.LinearAlgebra.Determinant.SMul.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant after base change of the scalar action on a tensor product

Let $`E` and $`k` be commutative algebras over a commutative ring $`F`, with $`k` free of finite
rank over $`F`, and let $`E` act on $`k \otimes_F E` through the right factor
({name}`Algebra.TensorProduct.rightAlgebra`) and $`k` through the left factor. For a commutative
$`F`-algebra $`R`, the determinant over $`E \otimes_F R` of $`a \in k \otimes_F R` acting on
$`(E \otimes_F R) \otimes_E (k \otimes_F E)` ({name}`TauCeti.smulDetBaseChange`) is the norm of $`a`
over $`R`, written in $`R \otimes_F k` through {name}`Algebra.TensorProduct.comm` and mapped to
$`E \otimes_F R` by $`r \mapsto 1 \otimes r` ({forward}`TauCeti.smulDetBaseChange_tensorProduct`).
On $`R = F` this is
{name (scope := "TauCeti.LinearAlgebra.Determinant.SMul.TensorProduct")}`TauCeti.smulDet_tensorProduct`,
$`\det_E(a \mid k \otimes_F E) = \operatorname{Nm}_{k/F}(a)`.

## Main results

* {forward}`TauCeti.toMatrix_lsmul_tensorProduct`: in the basis $`\kappa_i \otimes 1` of
  $`k \otimes_F E` over $`E`, the matrix of $`x \in k` is the matrix of multiplication by $`x` in
  the basis $`\kappa` of $`k`.
* {forward}`TauCeti.smulDetBaseChange_tensorProduct`: the determinant after base change is the norm.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [Algebra F E]
  {k : Type*} [CommRing k] [Algebra F k] {R : Type*} [CommRing R] [Algebra F R]

-- `E` acts on `k ⊗_F E` through the right factor, commuting with the action of `k`.
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- In the basis $`\kappa_i \otimes 1` of $`k \otimes_F E` over {lean}`E`, the matrix of $`x \in k`
acting through the left factor is the matrix of multiplication by {lean}`x` in the basis {lean}`κ`
of {lean}`k`, mapped to {lean}`E`. -/
theorem toMatrix_lsmul_tensorProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Module.Basis ι F k) (x : k) :
    LinearMap.toMatrix ((Algebra.TensorProduct.basis E κ).map
        (Algebra.TensorProduct.commRight F E k).toLinearEquiv)
      ((Algebra.TensorProduct.basis E κ).map
        (Algebra.TensorProduct.commRight F E k).toLinearEquiv) (Algebra.lsmul F E (k ⊗[F] E) x) =
      (Algebra.leftMulMatrix κ x).map (algebraMap F E) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, Module.Basis.map_apply, Module.Basis.map_repr]
  simp [Algebra.leftMulMatrix_eq_repr_mul, TensorProduct.smul_tmul']

/-- *The determinant after base change on $`k \otimes_F E` is the norm.* For {lean}`k` free of
finite rank over {lean}`F` and a commutative {lean}`F`-algebra {lean}`R`, the determinant over
$`E \otimes_F R` of $`a \in k \otimes_F R` acting on $`(E \otimes_F R) \otimes_E (k \otimes_F E)` is
$`1 \otimes \operatorname{Nm}_{R \otimes_F k / R}(a)`. -/
theorem smulDetBaseChange_tensorProduct [Module.Free F k] [Module.Finite F k]
    (a : k ⊗[F] R) :
    smulDetBaseChange F E k (k ⊗[F] E) R a =
      (1 : E) ⊗ₜ Algebra.norm R (Algebra.TensorProduct.comm F k R a) := by
  classical
  -- Both sides are determinants of matrices indexed by a basis `κ` of `k` over `F`: on the left
  -- in the basis `1 ⊗ (κ_i ⊗ 1)`, on the right in the basis `1 ⊗ κ_i` of `R ⊗_F k` over `R`.
  let κ := Module.Free.chooseBasis F k
  let b := (Algebra.TensorProduct.basis E κ).map
    (Algebra.TensorProduct.commRight F E k).toLinearEquiv
  let bR := Algebra.TensorProduct.basis (E ⊗[F] R) b
  rw [smulDetBaseChange_apply, ← LinearMap.det_toMatrix bR,
    Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis R κ),
    ← Algebra.TensorProduct.includeRight_apply, AlgHom.map_det]
  congr 1
  induction a with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x r =>
    -- Entry `(i, j)` of both sides is `c = κ.repr (x * κ j) i ∈ F`, read in `E ⊗_F R` as
    -- `c ⊗ r` on the left and `1 ⊗ r c` on the right.
    have h (c : F) : algebraMap F E c ⊗ₜ[F] r = (1 : E) ⊗ₜ (r * algebraMap F R c) := by
      rw [Algebra.algebraMap_eq_smul_one (A := E), TensorProduct.smul_tmul, Algebra.smul_def,
        Algebra.commutes]
    rw [toMatrix_baseChangeSMulAlgHom_tmul, toMatrix_lsmul_tensorProduct]
    ext i j
    simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Algebra.leftMulMatrix_eq_repr_mul, h]

end TauCeti
