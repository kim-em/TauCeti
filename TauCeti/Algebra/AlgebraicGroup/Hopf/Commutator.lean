/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.Coalgebra.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The commutator morphism in Hopf-algebra coordinates

For a commutative Hopf algebra $`H` over a commutative semiring $`R`, this file constructs the
algebra morphism

```
H ⟶ H ⊗[R] H
```

representing the group commutator $`(g, h) \mapsto g \cdot h \cdot g^{-1} \cdot h^{-1}`. If $`i_1`
and $`i_2` are the two universal points with values in $`H \otimes_{R} H`, the morphism is the
algebra map underlying the convolution point $`i_1 \cdot i_2 \cdot i_1^{-1} \cdot i_2^{-1}`.

The commutator is not generally a group homomorphism from the product, so this construction is an
algebra morphism rather than a bialgebra morphism. Its kernel nevertheless determines the smallest
closed subgroup scheme containing the image, constructed in
{module -checked}`TauCeti.Algebra.AlgebraicGroup.Derived.Basic`.

## Main declarations

* {forward}`TauCeti.HopfAlgebra.commutatorAlgHom`: the coordinate algebra morphism of the
  commutator.
* {forward}`TauCeti.HopfAlgebra.map_comp_commutatorAlgHom`: commutators commute with a Hopf-algebra
  morphism.
* {forward}`TauCeti.HopfAlgebra.productMap_comp_commutatorAlgHom`: evaluation at two algebra-valued
  points.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §6d.
* W. C. Waterhouse, _Introduction to Affine Group Schemes_, Chapter 10.

This is the coordinate prerequisite for the derived group $`G_{\mathrm{der}}`.
-/

public section

open TensorProduct WithConv
open scoped commutatorElement

namespace TauCeti.HopfAlgebra

universe u v w

variable {R : Type u} {H : Type v} [CommSemiring R] [CommSemiring H]
variable [_root_.HopfAlgebra R H]

/-- The coordinate algebra morphism of the group commutator
$`(g, h) \mapsto g \cdot h \cdot g^{-1} \cdot h^{-1}`.

The two tensor factors are the two commutator variables, in that order. -/
noncomputable def commutatorAlgHom : H →ₐ[R] H ⊗[R] H :=
  (toConv (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H) (H₂ := H)).toAlgHom *
      toConv (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H) (H₂ := H)).toAlgHom *
      (toConv
        (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H) (H₂ := H)).toAlgHom)⁻¹ *
      (toConv
        (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H) (H₂ := H)).toAlgHom)⁻¹).ofConv

/-- The commutator coordinate morphism is the convolution commutator of the two universal
tensor-factor points. -/
theorem toConv_commutatorAlgHom :
    toConv (commutatorAlgHom (R := R) (H := H)) =
      toConv (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H) (H₂ := H)).toAlgHom *
        toConv (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H) (H₂ := H)).toAlgHom *
        (toConv
          (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H) (H₂ := H)).toAlgHom)⁻¹ *
        (toConv
          (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H) (H₂ := H)).toAlgHom)⁻¹ := by
  rw [commutatorAlgHom, toConv_ofConv]

variable {K : Type w} [CommSemiring K] [_root_.HopfAlgebra R K]

/-- The coordinate morphism of the commutator is natural under morphisms of commutative Hopf
algebras. This is the coordinate form of $`f([g, h]) = [f(g), f(h)]`. -/
theorem map_comp_commutatorAlgHom (f : H →ₐc[R] K) :
    (Bialgebra.TensorProduct.map f f).toAlgHom.comp
        (commutatorAlgHom (R := R) (H := H)) =
      (commutatorAlgHom (R := R) (H := K)).comp f.toAlgHom := by
  apply AlgHom.ext
  intro x
  have hleft :
      AlgHom.mapValue (H := H) (Bialgebra.TensorProduct.map f f).toAlgHom
          (toConv (commutatorAlgHom (R := R) (H := H))) =
        BialgHom.mapDomain (A := K ⊗[R] K) f
          (toConv (commutatorAlgHom (R := R) (H := K))) := by
    have hinclLeft :
        (Bialgebra.TensorProduct.map f f).toAlgHom.comp
            (Bialgebra.TensorProduct.includeLeft
              (R := R) (H₁ := H) (H₂ := H)).toAlgHom =
          (Bialgebra.TensorProduct.includeLeft
            (R := R) (H₁ := K) (H₂ := K)).toAlgHom.comp f.toAlgHom := by
      simpa only [Bialgebra.TensorProduct.map_toAlgHom,
        Bialgebra.TensorProduct.includeLeft_toAlgHom] using
          Algebra.TensorProduct.map_comp_includeLeft f.toAlgHom f.toAlgHom
    have hinclRight :
        (Bialgebra.TensorProduct.map f f).toAlgHom.comp
            (Bialgebra.TensorProduct.includeRight
              (R := R) (H₁ := H) (H₂ := H)).toAlgHom =
          (Bialgebra.TensorProduct.includeRight
            (R := R) (H₁ := K) (H₂ := K)).toAlgHom.comp f.toAlgHom := by
      simpa only [Bialgebra.TensorProduct.map_toAlgHom,
        Bialgebra.TensorProduct.includeRight_toAlgHom] using
          Algebra.TensorProduct.map_comp_includeRight f.toAlgHom f.toAlgHom
    rw [toConv_commutatorAlgHom, toConv_commutatorAlgHom]
    apply WithConv.ofConv_injective
    simp only [map_mul, map_inv, AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
    rw [hinclLeft, hinclRight]
  have h := congrArg WithConv.ofConv hleft
  rw [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, ofConv_toConv, ofConv_toConv,
    ofConv_toConv, ofConv_toConv] at h
  exact congrFun (congrArg DFunLike.coe h) x

/-- Evaluating the commutator coordinate morphism at two algebra-valued points gives their
group-theoretic commutator. -/
@[simp]
theorem productMap_comp_commutatorAlgHom
    {A : Type w} [CommSemiring A] [Algebra R A]
    (g h : WithConv (H →ₐ[R] A)) :
    (Algebra.TensorProduct.productMap g.ofConv h.ofConv).comp
      (commutatorAlgHom (R := R) (H := H)) =
      (⁅g, h⁆).ofConv := by
  have hmap :
      AlgHom.mapValue (H := H) (Algebra.TensorProduct.productMap g.ofConv h.ofConv)
          (toConv (commutatorAlgHom (R := R) (H := H))) = ⁅g, h⁆ := by
    rw [toConv_commutatorAlgHom, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp only [AlgHom.mapValue_apply,
      Bialgebra.TensorProduct.includeLeft_toAlgHom,
      Bialgebra.TensorProduct.includeRight_toAlgHom,
      Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right,
      commutatorElement_def]
  rw [AlgHom.mapValue_apply] at hmap
  simpa only [ofConv_toConv] using congrArg WithConv.ofConv hmap

end TauCeti.HopfAlgebra
