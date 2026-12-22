/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of Hopf ideals of finite-type Hopf algebras

A closed subgroup of an affine group of finite type over $`k` is cut out by a Hopf ideal $`I` of its
coordinate Hopf algebra $`H`, and its coordinate Hopf algebra $`H / I` is again of finite type. This
file restates, in the full subcategory
{forward_lean (ns := TauCeti.FiniteTypeCommHopfAlgCat)}`FiniteTypeCommHopfAlgCat` of finite-type
commutative Hopf algebras, the base-change comparisons of
{module}`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange` that are used for closed subgroups
defined by a universal property, such as the radicals: there the Hopf ideal over the extension field
is known only up to an equality with the base change of the Hopf ideal over the ground field.

## Main declarations

* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.quotientBaseChangeIsoOfEq`: if the base change of a
  Hopf ideal $`I` of $`H` equals a Hopf ideal $`J` of $`K \otimes_{k} H`, then
  $`K \otimes_{k} (H / I) \cong (K \otimes_{k} H) / J`, compatibly with the quotient morphisms.
* {forward}`TauCeti.FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal` and
  {forward}`TauCeti.FiniteTypeCommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso`:
  base change of Hopf ideals in stages, and transport along an equivalence of extension rings, as
  pullbacks along the finite-type tower comparison
  {name}`TauCeti.FiniteTypeCommHopfAlgCat.baseChangeTowerIso`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §§1.d, 2.a.
* W. C. Waterhouse, _Introduction to Affine Group Schemes_, §16.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u v w

noncomputable section

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]

section Quotient

variable {H : FiniteTypeCommHopfAlgCat.{u, v} k}

/-- *Base change of a closed subgroup with a prescribed Hopf ideal.* If the base change of the Hopf
ideal {lean}`I` of {lean}`H` is the Hopf ideal {lean}`J` of $`K \otimes_{k} H`, then the scalar
extension of the quotient $`H / I` is canonically isomorphic to $`(K \otimes_{k} H) / J`.

Geometrically, the base change of the closed subgroup cut out by {lean}`I` is the closed subgroup
cut out by {lean}`J`. This is {name}`CommHopfAlgCat.quotientBaseChangeIsoOfMapEq` for the identity
of $`K \otimes_{k} H`, in the finite-type full subcategory. -/
def quotientBaseChangeIsoOfEq (I : HopfIdeal k H) (J : HopfIdeal K (baseChange (K := K) H))
    (h : CommHopfAlgCat.baseChangeHopfIdeal (K := K) I = J) :
    baseChange (K := K) (quotient H I) ≅ quotient (baseChange (K := K) H) J :=
  ObjectProperty.isoMk _ <|
    CommHopfAlgCat.quotientBaseChangeIsoOfMapEq I J
      (Iso.refl (CommHopfAlgCat.baseChange (K := K) H.obj))
      (by rw [Iso.refl_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id, HopfIdeal.map_id, h])

/-- The comparison {name}`quotientBaseChangeIsoOfEq` commutes with the quotient morphisms. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfEq_hom (I : HopfIdeal k H)
    (J : HopfIdeal K (baseChange (K := K) H))
    (h : CommHopfAlgCat.baseChangeHopfIdeal (K := K) I = J) :
    baseChangeMap (K := K) (mkQuotient H I) ≫ (quotientBaseChangeIsoOfEq I J h).hom =
      mkQuotient (baseChange (K := K) H) J := by
  apply ObjectProperty.hom_ext
  simp only [quotientBaseChangeIsoOfEq, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom,
    Iso.refl_hom, Category.id_comp]

/-- The inverse of the comparison {name}`quotientBaseChangeIsoOfEq` commutes with the quotient
morphisms. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_quotientBaseChangeIsoOfEq_inv (I : HopfIdeal k H)
    (J : HopfIdeal K (baseChange (K := K) H))
    (h : CommHopfAlgCat.baseChangeHopfIdeal (K := K) I = J) :
    mkQuotient (baseChange (K := K) H) J ≫ (quotientBaseChangeIsoOfEq I J h).inv =
      baseChangeMap (K := K) (mkQuotient H I) := by
  rw [← baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfEq_hom I J h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end Quotient

section Tower

variable (k K) {E : Type v} [CommRing E] [Algebra k E] [Algebra E K] [IsScalarTower k E K]

/-- *Base change of Hopf ideals composes in stages.* This is
{name}`CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal` with the pullback taken along the
finite-type tower comparison {name}`baseChangeTowerIso`, the form that applies to statements about
isomorphisms in {name}`FiniteTypeCommHopfAlgCat`. -/
theorem baseChangeHopfIdeal_baseChangeHopfIdeal (H : FiniteTypeCommHopfAlgCat.{u, v} k)
    (J : HopfIdeal k H) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (CommHopfAlgCat.baseChangeHopfIdeal (K := E) J) =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) J).comapOfSurjective
        (toBialgHom (baseChangeTowerIso (E := E) k K H).hom)
        (ConcreteCategory.bijective_of_isIso (baseChangeTowerIso (E := E) k K H).hom).2 := by
  rw [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal k K (E := E)]
  simp only [toBialgHom, baseChangeTowerIso_hom_hom]

end Tower

/-- When {lean}`K₂` carries a {lean}`K₁`-algebra structure agreeing with {lean}`e : K₁ ≃ₐ[k] K₂`,
transport of a Hopf ideal along {lean}`e` is the pullback of its base change along the inverse
finite-type tower comparison. This is
{name}`CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso` with the
pullback taken along {name}`baseChangeTowerIso` in {name}`FiniteTypeCommHopfAlgCat`. -/
theorem mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso
    {K₁ : Type v} {K₂ : Type w} [CommRing K₁] [CommRing K₂]
    [Algebra k K₁] [Algebra k K₂] [Algebra K₁ K₂] [IsScalarTower k K₁ K₂]
    {H : FiniteTypeCommHopfAlgCat.{u, v} k}
    (e : K₁ ≃ₐ[k] K₂) (he : ∀ s : K₁, algebraMap K₁ K₂ s = e s)
    (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    CommHopfAlgCat.mapBaseChangeHopfIdeal e I =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K₂) I).comapOfSurjective
        (toBialgHom (baseChangeTowerIso (E := K₁) k K₂ H).inv)
        (ConcreteCategory.bijective_of_isIso (baseChangeTowerIso (E := K₁) k K₂ H).inv).2 := by
  rw [CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso e he]
  simp only [toBialgHom, baseChangeTowerIso_inv_hom]

end

end TauCeti.FiniteTypeCommHopfAlgCat
