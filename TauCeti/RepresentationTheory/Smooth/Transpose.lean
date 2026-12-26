/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Res
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth right representations of a general linear group by transpose

A right action of a group $`G` on a module is a representation of the opposite group $`G^{mop}`:
writing $`v \cdot g` for $`\rho (\operatorname{op} g) v`, the law
$`(v \cdot g) \cdot h = v \cdot (g \cdot h)` is {name}`map_mul` together with
$`\operatorname{op} (g \cdot h) = \operatorname{op} h \cdot \operatorname{op} g`. So smooth right
representations of $`G` form the category {name}`TauCeti.SmoothRep` $`A` $`G^{mop}`.

Let $`R` be a commutative topological ring. Matrix transpose reverses products, so it is an
isomorphism of topological groups
$`\operatorname{GL}(n, R) \simeq_{t*} \operatorname{GL}(n, R)^{mop}`
({name}`Matrix.GeneralLinearGroup.transposeContinuousMulEquiv`). Restricting along its inverse turns
a smooth left representation $`\rho` of $`\operatorname{GL}(n, R)` into the smooth right
representation on the same module with $`v \cdot g = \rho (g^T) v`, and leaves every intertwining
map unchanged. The inverse conversion uses transpose again, so a smooth right representation
$`\sigma` becomes the left representation $`g \mapsto \sigma (\operatorname{op} g^T)`. Together they
form an equivalence of categories {forward}`TauCeti.SmoothRep.transposeEquiv` $`A` $`n` $`R`. It is
neither the contragredient nor a twist by inverse transpose: a diagonal matrix acts on the right
exactly as it acts on the left, and an upper unipotent matrix acts on the right as the corresponding
lower unipotent matrix acts on the left.

This is how a left representation is made into a right module, to be balanced against a module
with a left action in a tensor product over $`\operatorname{GL}(n, R)`.

## Main definitions

* {forward}`TauCeti.SmoothRep.transposeEquiv` $`A` $`n` $`R`: the equivalence between smooth left
  and smooth right representations of $`\operatorname{GL}(n, R)` given by
  $`v \cdot g = \rho (g^T) v`.

## Main results

* {forward}`TauCeti.SmoothRep.transposeEquiv_functor_obj_ρ_op`: the right action is
  $`v \cdot g = \rho (g^T) v`.
* {forward}`TauCeti.SmoothRep.transposeEquiv_inverse_obj_ρ`: the inverse conversion is
  $`g \mapsto \sigma (\operatorname{op} g^T)`.
* {forward}`TauCeti.SmoothRep.transposeEquiv_functor_map_hom_apply`,
  {forward}`TauCeti.SmoothRep.transposeEquiv_inverse_map_hom_apply`: both conversions keep the
  underlying linear maps of morphisms.
* {forward}`TauCeti.SmoothRep.transposeEquiv_unitIso_hom_app_hom_hom_apply`,
  {forward}`TauCeti.SmoothRep.transposeEquiv_counitIso_hom_app_hom_hom_apply`: converting twice
  gives back the original representation through the identity of the underlying module.

## References

* G. Dor, _Exotic monoidal structures and abstractly automorphic representations for GL(2)_,
  arXiv:2303.03583, 2023, equation (3.2) and Definition 3.2, p. 19.
-/

@[expose] public section

open CategoryTheory MulOpposite Matrix.GeneralLinearGroup

universe w u

namespace TauCeti

namespace SmoothRep

variable (A : Type u) [Semiring A] (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]
  [TopologicalSpace R]

/-- *Smooth left and right representations of {lean}`GL n R` by transpose.* The functor turns a
smooth representation $`\rho` of {lean}`GL n R` into the smooth right representation on the same
module with $`v \cdot g = \rho (g^T) v`, that is, a smooth representation of {lean}`(GL n R)ᵐᵒᵖ`;
its inverse turns a smooth right representation $`\sigma` into the left representation
$`g \mapsto \sigma (\operatorname{op} g^T)`. Both keep the underlying linear maps of morphisms. It
is restriction along the inverse of the transpose isomorphism {lean}`GL n R ≃ₜ* (GL n R)ᵐᵒᵖ`. -/
def transposeEquiv : SmoothRep.{w} A (GL n R) ≌ SmoothRep.{w} A (GL n R)ᵐᵒᵖ :=
  resEquiv A (transposeContinuousMulEquiv n).symm

variable {A n R}

/-- *The transpose right action*: in the right representation attached to a smooth
representation $`\rho` of {lean}`GL n R`, the matrix {lean}`g` acts by $`\rho (g^T)`. -/
@[simp]
theorem transposeEquiv_functor_obj_ρ_op (V : SmoothRep.{w} A (GL n R)) (g : GL n R) :
    ((transposeEquiv A n R).functor.obj V).obj.ρ (op g) = V.obj.ρ (transposeMulEquiv n g).unop :=
  -- The functor is restriction along the inverse transpose (`resEquiv_functor`), and the inverse
  -- of transpose sends `op g` to `gᵀ`.
  (resFunctor_obj_obj_ρ_apply _ V (op g)).trans <| congrArg V.obj.ρ <|
    (transposeContinuousMulEquiv_symm_apply n (op g)).trans (transposeMulEquiv_symm_apply_op n g)

/-- The inverse conversion uses transpose again: in the left representation attached to a smooth
right representation $`\sigma` of {lean}`GL n R`, the matrix {lean}`g` acts by $`\sigma(op g^T)`. -/
@[simp]
theorem transposeEquiv_inverse_obj_ρ (W : SmoothRep.{w} A (GL n R)ᵐᵒᵖ) (g : GL n R) :
    ((transposeEquiv A n R).inverse.obj W).obj.ρ g = W.obj.ρ (transposeMulEquiv n g) :=
  -- The inverse is restriction along the inverse of the inverse transpose (`resEquiv_inverse`),
  -- which is transpose itself.
  (resFunctor_obj_obj_ρ_apply _ W g).trans <| congrArg W.obj.ρ <|
    transposeContinuousMulEquiv_apply n g

/-- The right representation attached to a morphism {lean}`f` of smooth representations has the same
underlying linear map as {lean}`f`. -/
@[simp]
theorem transposeEquiv_functor_map_hom_apply {V W : SmoothRep.{w} A (GL n R)} (f : V ⟶ W)
    (v : V.obj.V) : ((transposeEquiv A n R).functor.map f).hom.hom v = f.hom.hom v :=
  rfl

/-- The left representation attached to a morphism {lean}`f` of smooth right representations has the
same underlying linear map as {lean}`f`. -/
@[simp]
theorem transposeEquiv_inverse_map_hom_apply {V W : SmoothRep.{w} A (GL n R)ᵐᵒᵖ} (f : V ⟶ W)
    (v : V.obj.V) : ((transposeEquiv A n R).inverse.map f).hom.hom v = f.hom.hom v :=
  rfl

/-- Converting a smooth left representation to a right one and back gives back the original
representation, through the identity of the underlying module. -/
theorem transposeEquiv_unitIso_hom_app_hom_hom_apply (V : SmoothRep.{w} A (GL n R))
    (v : V.obj.V) : ((transposeEquiv A n R).unitIso.hom.app V).hom.hom v = v :=
  rfl

/-- Converting a smooth right representation to a left one and back gives back the original
representation, through the identity of the underlying module. -/
theorem transposeEquiv_counitIso_hom_app_hom_hom_apply (W : SmoothRep.{w} A (GL n R)ᵐᵒᵖ)
    (v : W.obj.V) : ((transposeEquiv A n R).counitIso.hom.app W).hom.hom v = v :=
  rfl

end SmoothRep

end TauCeti
