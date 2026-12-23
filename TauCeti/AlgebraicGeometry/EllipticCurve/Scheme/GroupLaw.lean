/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Grp
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.MonObj
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Points
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Neg
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The group law of the projective Weierstrass model

Let $`W` be an elliptic Weierstrass curve over a commutative ring $`R`, let
$`E = \operatorname{projModel}(W)` be its projective model over $`S = \operatorname{Spec} R`, and
regard $`E` as the object {name (full := CategoryTheory.Over.mk)}`Over.mk` applied to
{name}`WeierstrassCurve.projModelOver` of $`W`, an object of the cartesian monoidal category
{name (full := CategoryTheory.Over)}`Over` $`S`, whose tensor product is the fibre product over
$`S`. This file makes $`E` a commutative group object of {name (full := CategoryTheory.Over)}`Over`
$`S`: a commutative group scheme over $`S`. The unit is the zero section $`[0 : 1 : 0]`
({name}`WeierstrassCurve.projModelZero`), the multiplication is the Bosma–Lenstra addition morphism
$`E \times_S E \longrightarrow E` ({name}`WeierstrassCurve.additionMorphism`), and the inverse is
the negation morphism $`[X : Y : Z] \mapsto [X : -Y - a_1X - a_3Z : Z]`
({name}`WeierstrassCurve.projModelNeg`).

The underlying commutative monoid object is {name}`WeierstrassCurve.monObjProjModelOver`, whose
axioms are the unit laws, associativity and commutativity of the addition morphism. The inverse laws
are the right inverse law {name}`WeierstrassCurve.additionMorphism_right_inv` and the left inverse
law, which follows from it by commutativity {name}`WeierstrassCurve.additionMorphism_comm`.

Over a field $`K`, the points of this group scheme with values in $`\operatorname{Spec} K` form the
group {name (full := WeierstrassCurve.Affine.Point)}`Affine.Point` of $`W` (via
{name}`WeierstrassCurve.toAffine`) of Mathlib: the dictionary
{name}`WeierstrassCurve.projModelPointsEquiv` between the sections of
$`\operatorname{projModel}(W) \longrightarrow \operatorname{Spec} K` and
{name (full := WeierstrassCurve.Affine.Point)}`Affine.Point` of $`W` carries the addition morphism
to the addition of points
({name}`WeierstrassCurve.projModelPointsEquiv_lift_additionMorphism`).

## Main definitions

* {forward}`WeierstrassCurve.grpObjProjModel`: the group-object structure on
  {name (full := CategoryTheory.Over.mk)}`Over.mk` applied to {name}`WeierstrassCurve.projModelOver`
  of $`W`.
* {forward}`WeierstrassCurve.projModelPointsMulEquiv`: over a field $`K`, the isomorphism between
  the group of points of $`\operatorname{projModel}(W)` with values in $`\operatorname{Spec} K` and
  the group {name (full := WeierstrassCurve.Affine.Point)}`Affine.Point` of $`W`.

## Main results

* {forward}`WeierstrassCurve.inv_projModelOver_left`: the inverse is the negation morphism. The unit
  and multiplication are described by {name}`WeierstrassCurve.one_projModelOver_left` and
  {name}`WeierstrassCurve.mul_projModelOver_left`, and their commutativity is
  {name}`WeierstrassCurve.isCommMonObj_projModelOver`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, §2.1.
* W. Bosma and H. W. Lenstra, Jr., _Complete systems of two addition laws for elliptic curves_,
  J. Number Theory 53 (1995), 229–240.
* AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0), file
  [projects/ModularCurves/ModularCurves/EllipticCurve/GroupLawConstruction.lean][GLC]
  at commit [c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], which states the group laws
  of the same projective model as equations of morphisms of
  {name (full := CategoryTheory.Over)}`Over` $`(\operatorname{Spec} R)` for its multiplication
  morphism (named mulOver there).

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[GLC]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/GroupLawConstruction.lean
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace WeierstrassCurve

section CommRing

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

-- Adding the negation on the left is the zero section.
private theorem additionMorphism_left_inv :
    pullback.lift (f := W.projModelOver) (g := W.projModelOver) W.projModelNeg (𝟙 W.projModel)
      (by simp) ≫ W.additionMorphism = W.projModelOver ≫ W.projModelZero := by
  have h : pullback.lift (f := W.projModelOver) (g := W.projModelOver) W.projModelNeg
      (𝟙 W.projModel) (by simp) =
        pullback.lift (𝟙 W.projModel) W.projModelNeg (by simp) ≫
          (pullbackSymmetry W.projModelOver W.projModelOver).hom := by
    apply pullback.hom_ext <;> simp
  rw [h, Category.assoc, additionMorphism_comm, additionMorphism_right_inv]

/-- *The group law of the projective Weierstrass model.* For an elliptic Weierstrass curve {lean}`W`
over a commutative ring {lean}`R`, the projective model
$`\operatorname{projModel}(W) \longrightarrow \operatorname{Spec} R`, as an object of the cartesian
monoidal category {forward_lean}`Over (Spec R)`, is a group object: its unit is the zero section
{name}`projModelZero`, its multiplication is the Bosma–Lenstra addition morphism
{name}`additionMorphism`, and its inverse is the negation morphism {name}`projModelNeg`. -/
noncomputable instance grpObjProjModel : GrpObj (Over.mk W.projModelOver) where
  toMonObj := W.monObjProjModelOver
  inv := Over.homMk W.projModelNeg (by simp)
  left_inv := by
    ext1
    simp [additionMorphism_left_inv]
  right_inv := by
    ext1
    simp

/-- The inverse of the group law of the projective Weierstrass model is the negation morphism. -/
@[simp]
theorem inv_projModelOver_left : ι[Over.mk W.projModelOver].left = W.projModelNeg :=
  (rfl)

end CommRing

/-! ### The group of points over a field -/

section Field

variable {K : Type u} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- *The group of points of the projective model over a field.* For an elliptic Weierstrass curve
{lean}`W` over a field {lean}`K`, the points of the group scheme {lean}`projModel W` with values in
the base $`\operatorname{Spec} K`, with the group law of {name}`grpObjProjModel`, form a group
isomorphic to the group {lean}`W.toAffine.Point` of Mathlib. The isomorphism is the dictionary
{name}`projModelPointsEquiv` between sections of
$`\operatorname{projModel}(W) \longrightarrow \operatorname{Spec} K` and {lean}`W.toAffine.Point`,
which is additive by {name}`projModelPointsEquiv_lift_additionMorphism`. -/
noncomputable def projModelPointsMulEquiv :
    (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.projModelOver) ≃* Multiplicative W.toAffine.Point where
  toFun x := .ofAdd (W.projModelPointsEquiv ⟨x.left, by simpa using x.w⟩)
  invFun P := Over.homMk (W.projModelPointsEquiv.symm P.toAdd).val
    (by simpa using (W.projModelPointsEquiv.symm P.toAdd).property)
  left_inv x := by
    ext1
    simp
  right_inv P := by
    simp
  map_mul' x y := by
    rw [← ofAdd_add, ← projModelPointsEquiv_lift_additionMorphism]
    simp [Hom.mul_def]

/-- The point of {lean}`W` corresponding to a point {lean}`x` of the projective model over
$`\operatorname{Spec} K` is the point corresponding to the section {lean}`x.left` of
$`\operatorname{projModel}(W) \longrightarrow \operatorname{Spec} K` under
{name}`projModelPointsEquiv`. -/
@[simp]
theorem toAdd_projModelPointsMulEquiv (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.projModelOver) :
    (W.projModelPointsMulEquiv x).toAdd =
      W.projModelPointsEquiv ⟨x.left, by simpa using x.w⟩ :=
  (rfl)

/-- The point of the projective model over $`\operatorname{Spec} K` corresponding to a point
{lean}`P` of {lean}`W` is the section of
$`\operatorname{projModel}(W) \longrightarrow \operatorname{Spec} K` corresponding to {lean}`P`
under {name}`projModelPointsEquiv`. -/
@[simp]
theorem projModelPointsMulEquiv_symm_apply_left (P : Multiplicative W.toAffine.Point) :
    (W.projModelPointsMulEquiv.symm P).left = (W.projModelPointsEquiv.symm P.toAdd).val :=
  (rfl)

end Field

end WeierstrassCurve
