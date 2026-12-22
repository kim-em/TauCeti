/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# Dynamic unipotent subgroups of closed subgroups

Let $`\lambda : \mathbb{G}_m \to G` be a cocharacter of an affine group
$`G = \operatorname{Spec} H`, and let $`Z \subseteq G` be a closed subgroup, cut out by a Hopf ideal
$`I`, through which $`\lambda` factors. In coordinates, $`\lambda` kills $`I` and so descends to a
cocharacter $`\lambda_Z` of $`Z` on $`H / I`. The dynamic unipotent subgroup $`U_Z(\lambda_Z)` of
$`Z` is then the scheme-theoretic intersection $`Z \cap U_G(\lambda)`, cut out by $`I \sqcup J`
where $`J` cuts out $`U_G(\lambda)`. This file records that identification as an isomorphism of
coordinate Hopf algebras.

Properties of dynamic unipotent subgroups therefore pass to such intersections. If $`Z` is smooth of
finite type over a Noetherian ring then $`Z \cap U_G(\lambda)` is smooth, whatever $`G` is. If $`Z`
is of finite type over a field then $`Z \cap U_G(\lambda)` is geometrically connected, with no
smoothness assumption on $`Z` or $`G`. A typical $`Z` is the centralizer of a subgroup of a torus
containing the image of $`\lambda`.

## Main declarations

* {forward}`BialgHom.comapOfSurjective_unipotentDefiningHopfIdeal_liftBialgHom`: the image of
  $`U_Z(\lambda_Z)` under $`Z \hookrightarrow G` is $`Z \cap U_G(\lambda)`.
* {forward}`BialgHom.quotientSupUnipotentDefiningHopfIdealIso`: the corresponding isomorphism of
  coordinate Hopf algebras.
* {forward}`BialgHom.smoothCommHopfAlgProperty_quotient_sup_unipotentDefiningHopfIdeal`:
  $`Z \cap U_G(\lambda)` is smooth when $`Z` is.
* {forward}`BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_sup_unipotentDefiningHopfIdeal`:
  if $`Z` is of finite type over a field, $`Z \cap U_G(\lambda)` is geometrically connected.

## References

* B. Conrad, O. Gabber, G. Prasad, _Pseudo-reductive Groups_, §2.1.
* J. S. Milne, _Algebraic Groups_ (2017), Chapter 13.
-/

public section

open CategoryTheory TauCeti

namespace BialgHom

universe u v

section CommRing

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{v} R}

/-- *The dynamic unipotent subgroup of a closed subgroup $`Z` through which $`\lambda` factors is
$`Z \cap U_G(\lambda)`.* Pulling back the defining ideal of the dynamic unipotent subgroup of the
descended cocharacter of $`Z = \operatorname{Spec} (H / I)` along $`H \to H / I` gives
$`I \sqcup J`, where $`J` cuts out $`U_G(\lambda)`: the image of that subgroup under
$`Z \hookrightarrow G` is $`Z \cap U_G(\lambda)`. -/
theorem comapOfSurjective_unipotentDefiningHopfIdeal_liftBialgHom (I : HopfIdeal R H)
    (l : H →ₐc[R] LaurentPolynomial R) (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) :
    (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI).unipotentDefiningHopfIdeal.comapOfSurjective
        (Bialgebra.Quotient.mkBialgHom I.toIdeal)
        (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal) =
      I ⊔ l.unipotentDefiningHopfIdeal := by
  rw [comapOfSurjective_unipotentDefiningHopfIdeal,
    Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom, HopfIdeal.kerOfSurjective_mkBialgHom,
    sup_comm]

/-- *$`Z \cap U_G(\lambda)` is the dynamic unipotent subgroup of $`Z`*, as an isomorphism between
the coordinate Hopf algebra of $`Z \cap U_G(\lambda)` and that of the dynamic unipotent subgroup of
the cocharacter of $`Z = \operatorname{Spec} (H / I)` descended from $`\lambda`. -/
noncomputable def quotientSupUnipotentDefiningHopfIdealIso (I : HopfIdeal R H)
    (l : H →ₐc[R] LaurentPolynomial R) (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) :
    CommHopfAlgCat.quotient H (I ⊔ l.unipotentDefiningHopfIdeal) ≅
      CommHopfAlgCat.quotient (CommHopfAlgCat.quotient H I)
        (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI).unipotentDefiningHopfIdeal :=
  eqToIso (congrArg (CommHopfAlgCat.quotient H)
      (comapOfSurjective_unipotentDefiningHopfIdeal_liftBialgHom I l hI).symm) ≪≫
    CommHopfAlgCat.Hom.quotientIsoOfSurjective (CommHopfAlgCat.mkQuotient H I)
      (CommHopfAlgCat.mkQuotient_surjective H I) _

/-- The identification of $`Z \cap U_G(\lambda)` with the dynamic unipotent subgroup of $`Z` is
compatible with the restriction maps from $`G`: restricting to $`Z \cap U_G(\lambda)` is restricting
to $`Z` and then to its dynamic unipotent subgroup. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_quotientSupUnipotentDefiningHopfIdealIso_hom (I : HopfIdeal R H)
    (l : H →ₐc[R] LaurentPolynomial R) (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) :
    CommHopfAlgCat.mkQuotient H (I ⊔ l.unipotentDefiningHopfIdeal) ≫
        (quotientSupUnipotentDefiningHopfIdealIso I l hI).hom =
      CommHopfAlgCat.mkQuotient H I ≫ CommHopfAlgCat.mkQuotient (CommHopfAlgCat.quotient H I)
        (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI).unipotentDefiningHopfIdeal := by
  rw [quotientSupUnipotentDefiningHopfIdealIso, Iso.trans_hom, eqToIso.hom, ← Category.assoc,
    CommHopfAlgCat.mkQuotient_comp_eqToHom
      (comapOfSurjective_unipotentDefiningHopfIdeal_liftBialgHom I l hI)]
  exact CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoOfSurjective_hom
    (CommHopfAlgCat.mkQuotient H I) (CommHopfAlgCat.mkQuotient_surjective H I)
    (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI).unipotentDefiningHopfIdeal

/-- The inverse identification of the dynamic unipotent subgroup of $`Z` with $`Z \cap U_G(\lambda)`
is compatible with the restriction maps from $`G`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_mkQuotient_comp_quotientSupUnipotentDefiningHopfIdealIso_inv
    (I : HopfIdeal R H) (l : H →ₐc[R] LaurentPolynomial R)
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) :
    CommHopfAlgCat.mkQuotient H I ≫ CommHopfAlgCat.mkQuotient (CommHopfAlgCat.quotient H I)
        (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI).unipotentDefiningHopfIdeal ≫
          (quotientSupUnipotentDefiningHopfIdealIso I l hI).inv =
      CommHopfAlgCat.mkQuotient H (I ⊔ l.unipotentDefiningHopfIdeal) := by
  rw [← Category.assoc, ← mkQuotient_comp_quotientSupUnipotentDefiningHopfIdealIso_hom,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- *$`Z \cap U_G(\lambda)` is smooth when $`Z` is.* If $`\lambda` factors through a closed subgroup
$`Z` which is smooth of finite type over a Noetherian ring, then so is $`Z \cap U_G(\lambda)`. No
smoothness of $`G` is needed. -/
theorem smoothCommHopfAlgProperty_quotient_sup_unipotentDefiningHopfIdeal [IsNoetherianRing R]
    {I : HopfIdeal R H} {l : H →ₐc[R] LaurentPolynomial R}
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    (hZ : smoothCommHopfAlgProperty R (CommHopfAlgCat.quotient H I)) :
    smoothCommHopfAlgProperty R (CommHopfAlgCat.quotient H (I ⊔ l.unipotentDefiningHopfIdeal)) := by
  have : Algebra.Smooth R (H ⧸ I.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hZ
  exact (smoothCommHopfAlgProperty R).prop_of_iso
    (quotientSupUnipotentDefiningHopfIdealIso I l hI).symm
    (smoothCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal
      (H := FiniteTypeCommHopfAlgCat.of R (H ⧸ I.toIdeal)) _)

end CommRing

/-- *$`Z \cap U_G(\lambda)` is geometrically connected.* Over a field, the intersection of the
dynamic unipotent subgroup of an affine group with a closed subgroup of finite type through which
the cocharacter factors is geometrically connected. No smoothness or reducedness is needed. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_sup_unipotentDefiningHopfIdeal
    {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} {I : HopfIdeal k H}
    [Algebra.FiniteType k (H ⧸ I.toIdeal)] {l : H →ₐc[k] LaurentPolynomial k}
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient H (I ⊔ l.unipotentDefiningHopfIdeal)) :=
  (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
    (quotientSupUnipotentDefiningHopfIdealIso I l hI).symm
    (Cocharacter.geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal
      (H := H ⧸ I.toIdeal) _)

end BialgHom
