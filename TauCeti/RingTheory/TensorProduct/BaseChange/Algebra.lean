/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of an algebra tower

Let $`F` be a commutative semiring, $`C \to k` a map of commutative $`F`-algebras and $`R` a
commutative $`F`-algebra. Then $`k \otimes_F R` is a $`C \otimes_F R`-algebra through
$`\operatorname{algebraMap}(C, k) \otimes \operatorname{id}`
({forward}`TauCeti.baseChangeTensorAlgebra`), and as such it is the base change
$`(C \otimes_F R) \otimes_C k` of $`k` along $`C \to C \otimes_F R`
({forward}`TauCeti.isPushout_baseChangeTensorAlgebra`). So a basis $`\kappa` of $`k` over $`C`
gives, through Mathlib's {name}`IsBaseChange.basis`, the basis $`\kappa_i \otimes 1` of
$`k \otimes_F R` over $`C \otimes_F R`, in which multiplication by $`x \otimes r` has the matrix of
multiplication by $`x` in $`\kappa`, with entries tensored with $`r`.

## Main definitions

* {forward}`TauCeti.baseChangeTensorAlgebra` $`F` $`C` $`k` $`R`: the $`C \otimes_F R`-algebra
  structure on $`k \otimes_F R` given by
  $`\operatorname{algebraMap}(C, k) \otimes \operatorname{id}`.

## Main results

* {forward}`TauCeti.isPushout_baseChangeTensorAlgebra`: $`k \otimes_F R` is the pushout of
  $`C \otimes_F R` and $`k` over $`C`.
* {forward}`TauCeti.leftMulMatrix_baseChangeTensorAlgebra_basis_tmul`: the matrix of multiplication
  by $`x \otimes r` in $`\kappa_i \otimes 1`.
-/

public section

open scoped TensorProduct

namespace TauCeti

section CommSemiring

variable (F C k R : Type*) [CommSemiring F] [CommSemiring C] [CommSemiring k] [CommSemiring R]
  [Algebra F C] [Algebra F k] [Algebra C k] [IsScalarTower F C k] [Algebra F R]

/-- The $`C \otimes_F R`-algebra structure on $`k \otimes_F R` given by
$`\operatorname{algebraMap}(C, k) \otimes \operatorname{id}`. -/
@[instance_reducible]
noncomputable def baseChangeTensorAlgebra : Algebra (C ⊗[F] R) (k ⊗[F] R) :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F C k) (AlgHom.id F R)).toRingHom.toAlgebra

attribute [local instance] baseChangeTensorAlgebra

variable {F C k R}

/-- The algebra map of {name}`TauCeti.baseChangeTensorAlgebra` is
$`\operatorname{algebraMap}(C, k) \otimes \operatorname{id}`. -/
theorem algebraMap_baseChangeTensorAlgebra :
    algebraMap (C ⊗[F] R) (k ⊗[F] R) =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F C k) (AlgHom.id F R)).toRingHom :=
  (rfl)

@[simp]
theorem algebraMap_baseChangeTensorAlgebra_tmul (c : C) (r : R) :
    algebraMap (C ⊗[F] R) (k ⊗[F] R) (c ⊗ₜ r) = algebraMap C k c ⊗ₜ r :=
  (rfl)

/-- $`C \to C \otimes_F R \to k \otimes_F R` is $`C \to k \to k \otimes_F R`. -/
theorem isScalarTower_baseChangeTensorAlgebra : IsScalarTower C (C ⊗[F] R) (k ⊗[F] R) :=
  .of_algebraMap_eq fun c ↦ by simp [Algebra.TensorProduct.algebraMap_apply]

attribute [local instance] isScalarTower_baseChangeTensorAlgebra

/-- $`k \otimes_F R` is the base change $`(C \otimes_F R) \otimes_C k` of {lean}`k` along
$`C \to C \otimes_F R`. -/
theorem isPushout_baseChangeTensorAlgebra : Algebra.IsPushout C (C ⊗[F] R) k (k ⊗[F] R) :=
  (Algebra.IsPushout.tensorProduct_tensorProduct F R C k (by ext; simp)).symm

/-- In the basis $`\kappa_i \otimes 1` of $`k \otimes_F R` over $`C \otimes_F R` obtained by base
change of a basis {lean}`κ` of {lean}`k` over {lean}`C`, multiplication by $`x \otimes r` has the
matrix of multiplication by {lean}`x` in {lean}`κ`, with entries tensored with {lean}`r`. -/
theorem leftMulMatrix_baseChangeTensorAlgebra_basis_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Module.Basis ι C k) (x : k) (r : R) (i j : ι) :
    Algebra.leftMulMatrix ((isPushout_baseChangeTensorAlgebra (F := F) (R := R)).out.basis κ)
      (x ⊗ₜ r) i j = Algebra.leftMulMatrix κ x i j ⊗ₜ r := by
  have h := (isPushout_baseChangeTensorAlgebra (F := F) (C := C) (k := k) (R := R)).out
  -- `y ⊗ r = (1 ⊗ r) • (y ⊗ 1)`, and `y ⊗ 1` has coordinates `κ.repr y i ⊗ 1`.
  have hrepr (y : k) : (h.basis κ).repr (y ⊗ₜ r) i = κ.repr y i ⊗ₜ r := by
    have := h.basis_repr_comp_apply κ y i
    simp only [AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [show y ⊗ₜ[F] r = (1 ⊗ₜ[F] r : C ⊗[F] R) • (y ⊗ₜ[F] (1 : R)) by
      simp [Algebra.smul_def], map_smul, smul_apply, this, smul_eq_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  simp [Algebra.leftMulMatrix_eq_repr_mul, IsBaseChange.basis_apply, hrepr]

end CommSemiring

end TauCeti
