/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Congr
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Representing schemes along an isomorphism of affine groups

Let $`e : H' \cong H` be the coordinate map of an isomorphism $`\varphi : G \cong G'` of affine
groups over a commutative ring $`R` carrying a closed subgroup $`N` of $`G` onto a closed subgroup
$`N'` of $`G'`. If $`X` and $`Y` are schemes over $`\operatorname{Spec} R` representing the fppf
homogeneous quotients $`G/N` and $`G'/N'`, the isomorphism $`G/N \cong G'/N'` of
{name}`CommHopfAlgCat.fppfHomogeneousQuotientCongr` is induced by a unique isomorphism $`X \cong Y`
over $`\operatorname{Spec} R`, because schemes are determined by their fppf sheaves of affine
points. On $`A`-valued points it sends the image of $`g \in G(A)` in $`X` to the image of
$`\varphi(g)` in $`Y`.

The isomorphism need not be equivariant: it intertwines left translation by $`g` on $`X` with left
translation by $`\varphi(g)` on $`Y`. It is the tool for exhibiting isomorphisms of homogeneous
varieties that are not isomorphisms of homogeneous spaces, such as the two projective planes of
$`\operatorname{GL}_3`.

## Main declarations

* {forward}`CommHopfAlgCat.representedQuotientCongr`: the isomorphism $`X \cong Y`.
* {forward}`CommHopfAlgCat.comp_representedQuotientCongr_hom` and
  {forward}`CommHopfAlgCat.comp_representedQuotientCongr_inv`: its value and that of its inverse on
  points.
* {forward}`CommHopfAlgCat.representedQuotientTranslation_hom_comp_representedQuotientCongr_hom`: it
  turns translation by $`g` into translation by $`\varphi(g)`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Proposition 5.22 (the quotient universal property).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] {H H' : _root_.CommHopfAlgCat.{u} R}
  (e : H' ≅ H) (I : HopfIdeal R H) (I' : HopfIdeal R H')
  (h : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = I')
  {X Y : Over (Spec (CommRingCat.of R))}
  (eX : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
  (eY : fppfHomogeneousQuotient H' I' ≅ CommAlgCat.pointsSheaf Y)

/-- *Representing schemes along an isomorphism of groups.* If {lean}`X` represents $`G/N`, {lean}`Y`
represents $`G'/N'`, and the coordinate isomorphism {lean}`e` carries $`N` onto $`N'`, this is the
isomorphism $`X \cong Y` over $`\operatorname{Spec} R` inducing $`gN \mapsto \varphi(g)N'` on
points. Through {name}`CommHopfAlgCat.fppfHomogeneousQuotientCongr`, {lean}`X` also represents
$`G'/N'`, so this is the canonical isomorphism {name}`CommHopfAlgCat.representedQuotientIso` of two
schemes representing $`G'/N'`. -/
def representedQuotientCongr : X ≅ Y :=
  representedQuotientIso H' I' ((fppfHomogeneousQuotientCongr e I I' h).symm ≪≫ eX) eY

/-- *The isomorphism of representing schemes on points.* For every value algebra {lean}`A` and every
$`g \in G(A)`, it sends the {lean}`A`-point of {lean}`X` representing $`gN` to the {lean}`A`-point
of {lean}`Y` representing $`\varphi(g)N'`, where $`\varphi(g) = g \circ e`. -/
@[reassoc (attr := simp)]
theorem comp_representedQuotientCongr_hom (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (eX.hom.hom.app A ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g))).down ≫
        (representedQuotientCongr e I I' h eX eY).hom =
      (eY.hom.hom.app A ((fppfHomogeneousQuotientProjection H' I').app A
        (ULift.up (WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)))))).down := by
  have hg : WithConv.toConv (((g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)).comp
      (e.inv.hom : H →ₐ[R] H'))) = g := by
    ext x
    simp
  rw [representedQuotientCongr, representedQuotientIso_hom,
    ← comp_fppfHomogeneousQuotientSchemeMap H' le_rfl
      ((fppfHomogeneousQuotientCongr e I I' h).symm ≪≫ eX) eY]
  simp [hg]

/-- *The inverse isomorphism of representing schemes on points.* For every value algebra {lean}`A`
and every $`g' \in G'(A)`, it sends the {lean}`A`-point of {lean}`Y` representing $`g'N'` to the
{lean}`A`-point of {lean}`X` representing $`\varphi^{-1}(g')N`, where
$`\varphi^{-1}(g') = g' \circ e^{-1}`. -/
@[reassoc (attr := simp)]
theorem comp_representedQuotientCongr_inv (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H') A.unop.unop) :
    dsimp% (eY.hom.hom.app A ((fppfHomogeneousQuotientProjection H' I').app A (ULift.up g))).down ≫
        (representedQuotientCongr e I I' h eX eY).inv =
      (eX.hom.hom.app A ((fppfHomogeneousQuotientProjection H I).app A
        (ULift.up (WithConv.toConv (g.ofConv.comp (e.inv.hom : H →ₐ[R] H')))))).down := by
  rw [representedQuotientCongr, representedQuotientIso_inv,
    comp_fppfHomogeneousQuotientSchemeMap H' le_rfl eY
      ((fppfHomogeneousQuotientCongr e I I' h).symm ≪≫ eX)]
  simp

/-- *Translation along an isomorphism of groups.* The isomorphism $`X \cong Y` turns left
translation by an {lean}`R`-point {lean}`g` of $`G` on {lean}`X` into left translation by
$`\varphi(g) = g \circ e` on {lean}`Y`. -/
@[reassoc]
theorem representedQuotientTranslation_hom_comp_representedQuotientCongr_hom
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (representedQuotientTranslation H I eX g).hom ≫ (representedQuotientCongr e I I' h eX eY).hom =
      (representedQuotientCongr e I I' h eX eY).hom ≫
        (representedQuotientTranslation H' I' eY
          (WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)))).hom := by
  apply (CommAlgCat.pointsSheafFunctor R).map_injective
  simp [representedQuotientCongr, pointsSheafFunctor_map_fppfHomogeneousQuotientSchemeMap,
    fppfHomogeneousQuotientTranslation_hom_comp_congr_hom_assoc]

end

end CommHopfAlgCat
