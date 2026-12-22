/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.Bialgebra.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonalizable group of a product

This file records the functor-of-points consequence of
{name}`TauCeti.MonoidAlgebra.prodTensorBialgEquiv`: for commutative monoids $`G` and $`H`, points of
$`\operatorname{Spec} R[G \times H]` split as pairs of points of $`\operatorname{Spec} R[G]` and
$`\operatorname{Spec} R[H]`. For commutative groups, this specializes to the diagonalizable group
statement $`D(G \times H)(A) \simeq_{*} D(G)(A) \times D(H)(A)`.

On points this composes with {name}`TauCeti.AffineGroup.Product.pointsMulEquiv`, the tensor-product
points calculation, through the equiv-version {name}`BialgEquiv.mapDomainMulEquiv` of the
contravariant functoriality {name}`BialgHom.mapDomain`. When $`G` and $`H` are commutative groups
the group algebras are Hopf algebras and these convolution monoids are the convolution groups of
points ({name}`AlgHom.convGroupOfSemiring`), so the points equivalence is automatically an
isomorphism of groups: $`D(G \times H)(A) \cong D(G)(A) \times D(H)(A)`.

## Main definitions

* {forward}`TauCeti.MonoidAlgebra.prodPointsMulEquiv`: on convolution points,
  $`\operatorname{Spec} R[G \times H](A) \simeq_{*} \operatorname{Spec} R[G](A) \times \operatorname{Spec} R[H](A)`.
* {forward}`TauCeti.DiagonalizableGroup.pointsMulEquiv_prodPointsMulEquiv`: for commutative groups,
  the character of a point of $`D(G \times H)` is the coproduct of the characters of its two
  restrictions.

## References

The tensor-product points calculation {name}`TauCeti.AffineGroup.Product.pointsMulEquiv`, the
generic monoid-algebra bialgebra product {name}`TauCeti.MonoidAlgebra.prodTensorBialgEquiv`, and the
contravariant functoriality {name}`BialgHom.mapDomain` are Tau Ceti's existing functor-of-points
infrastructure, built on Mathlib's tensor-product and monoid-algebra bialgebra structures and the
Mathlib convolution monoid of Yaël Dillies, Michał Mrugała and Yunzhou Xie.
-/

public section

open TensorProduct WithConv MonoidAlgebra

namespace TauCeti

universe u v w w'

variable {R : Type u} [CommSemiring R]
variable {G : Type v} {H : Type w} [CommMonoid G] [CommMonoid H]
variable {A : Type w'} [CommSemiring A] [Algebra R A]

namespace MonoidAlgebra

/-- *The monoid algebra of a product gives the product functor on convolution points.* For
commutative monoids {lean}`G` and {lean}`H` and every commutative {lean}`R`-algebra {lean}`A`, the
convolution monoid of {lean}`A`-points of $`\operatorname{Spec} R[G \times H]` is the product of the
convolution monoids of {lean}`A`-points of $`\operatorname{Spec} R[G]` and
$`\operatorname{Spec} R[H]`. -/
noncomputable def prodPointsMulEquiv :
    WithConv (MonoidAlgebra R (G × H) →ₐ[R] A) ≃*
      WithConv (MonoidAlgebra R G →ₐ[R] A) × WithConv (MonoidAlgebra R H →ₐ[R] A) :=
  (BialgEquiv.mapDomainMulEquiv (A := A) (MonoidAlgebra.prodTensorBialgEquiv R)).symm.trans
    AffineGroup.Product.pointsMulEquiv

/-- The first component of {name}`prodPointsMulEquiv` restricts an {lean}`A`-point of
$`\operatorname{Spec} R[G \times H]` to the factor $`\operatorname{Spec} R[G]`: on the generator
{lean}`single g 1` it evaluates the original point at {lean}`single (g, 1) 1`, the image of
{lean}`g` under $`G \to G \times H`. -/
@[simp]
theorem prodPointsMulEquiv_fst_ofConv_single
    (f : WithConv (MonoidAlgebra R (G × H) →ₐ[R] A)) (g : G) :
    (prodPointsMulEquiv f).1.ofConv (single g (1 : R)) =
      f.ofConv (single (g, (1 : H)) 1) := by
  rw [prodPointsMulEquiv, MulEquiv.trans_apply, AffineGroup.Product.pointsMulEquiv_apply,
    BialgEquiv.mapDomainMulEquiv_symm_apply]
  simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom, Bialgebra.TensorProduct.includeLeft_apply, BialgEquiv.coe_toBialgHom]
  rw [MonoidAlgebra.one_def, MonoidAlgebra.prodTensorBialgEquiv_symm_single_tmul_single,
    mul_one]

/-- The second component of {name}`prodPointsMulEquiv` restricts an {lean}`A`-point of
$`\operatorname{Spec} R[G \times H]` to the factor $`\operatorname{Spec} R[H]`: on the generator
{lean}`single h 1` it evaluates the original point at {lean}`single (1, h) 1`, the image of
{lean}`h` under $`H \to G \times H`. -/
@[simp]
theorem prodPointsMulEquiv_snd_ofConv_single
    (f : WithConv (MonoidAlgebra R (G × H) →ₐ[R] A)) (h : H) :
    (prodPointsMulEquiv f).2.ofConv (single h (1 : R)) =
      f.ofConv (single ((1 : G), h) 1) := by
  rw [prodPointsMulEquiv, MulEquiv.trans_apply, AffineGroup.Product.pointsMulEquiv_apply,
    BialgEquiv.mapDomainMulEquiv_symm_apply]
  simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom, Bialgebra.TensorProduct.includeRight_apply, BialgEquiv.coe_toBialgHom]
  rw [MonoidAlgebra.one_def, MonoidAlgebra.prodTensorBialgEquiv_symm_single_tmul_single,
    mul_one]

/-- The inverse of {name}`prodPointsMulEquiv` assembles an {lean}`A`-point of
$`\operatorname{Spec} R[G \times H]` from a pair of points of $`\operatorname{Spec} R[G]` and
$`\operatorname{Spec} R[H]`: on the generator {lean}`single (g, h) 1` it multiplies the value of the
first point at {lean}`single g 1` and the value of the second at {lean}`single h 1`. -/
@[simp]
theorem prodPointsMulEquiv_symm_ofConv_single
    (f₁ : WithConv (MonoidAlgebra R G →ₐ[R] A)) (f₂ : WithConv (MonoidAlgebra R H →ₐ[R] A))
    (g : G) (h : H) :
    (prodPointsMulEquiv.symm (f₁, f₂)).ofConv (single (g, h) (1 : R)) =
      f₁.ofConv (single g 1) * f₂.ofConv (single h 1) := by
  rw [prodPointsMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    BialgEquiv.mapDomainMulEquiv_apply]
  simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
    BialgEquiv.coe_toBialgHom, MonoidAlgebra.prodTensorBialgEquiv_single,
    AffineGroup.Product.pointsMulEquiv_symm_apply, Algebra.TensorProduct.productMap_apply_tmul]

variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- The product-points equivalence is natural in the value algebra. -/
theorem prodPointsMulEquiv_mapValue (φ : A →ₐ[R] B)
    (f : WithConv (MonoidAlgebra R (G × H) →ₐ[R] A)) :
    prodPointsMulEquiv (A := B) (AlgHom.mapValue (H := MonoidAlgebra R (G × H)) φ f) =
      (AlgHom.mapValue (H := MonoidAlgebra R G) φ (prodPointsMulEquiv f).1,
        AlgHom.mapValue (H := MonoidAlgebra R H) φ (prodPointsMulEquiv f).2) := by
  apply Prod.ext
  · apply WithConv.ofConv_injective
    apply MonoidAlgebra.algHom_ext
    · intro g
      simp
    · ext
  · apply WithConv.ofConv_injective
    apply MonoidAlgebra.algHom_ext
    · intro h
      simp
    · ext

end MonoidAlgebra

namespace DiagonalizableGroup

variable {G' : Type v} {H' : Type w} [CommGroup G'] [CommGroup H']

/-- *The diagonalizable group of a product is the product of diagonalizable groups, on
points.* For commutative groups $`G` and $`H`, the points equivalence
{name}`TauCeti.MonoidAlgebra.prodPointsMulEquiv`, a multiplicative equivalence
$`D(G \times H)(A) \simeq_{*} D(G)(A) \times D(H)(A)`, agrees with the character description
of diagonalizable-group points: the character of a product point is the coproduct
of the characters of its two restrictions. -/
theorem pointsMulEquiv_prodPointsMulEquiv
    (f : WithConv (MonoidAlgebra R (G' × H') →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := A) (G := G' × H') f =
      (pointsMulEquiv (R := R) (A := A) (G := G') (MonoidAlgebra.prodPointsMulEquiv f).1).coprod
        (pointsMulEquiv (R := R) (A := A) (G := H') (MonoidAlgebra.prodPointsMulEquiv f).2) := by
  ext p
  simp only [pointsMulEquiv_apply, MonoidHom.coprod_apply, Units.val_mul]
  rw [charOfPoint_apply_coe, charOfPoint_apply_coe, charOfPoint_apply_coe,
    MonoidAlgebra.prodPointsMulEquiv_fst_ofConv_single,
    MonoidAlgebra.prodPointsMulEquiv_snd_ofConv_single]
  rw [← map_mul, single_mul_single, Prod.mk_mul_mk, mul_one, one_mul]
  simp

end DiagonalizableGroup

end TauCeti
