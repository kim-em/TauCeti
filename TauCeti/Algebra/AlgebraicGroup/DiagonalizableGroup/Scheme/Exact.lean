/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.FaithfullyFlat
import TauCeti.CategoryTheory.Comma.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# Exactness of diagonalizable group schemes over an affine base

For finitely generated commutative groups and a commutative ring $`R`, the diagonalizable group
scheme $`D(G) = \operatorname{Spec} R[G]` of {name}`TauCeti.DiagonalizableGroup.groupScheme` turns
exact sequences of character groups into exact sequences of group schemes over
$`\operatorname{Spec} R`:

* if $`p : G \to H` is injective, the morphism $`D(H) \longrightarrow D(G)` is flat and surjective,
  so faithfully flat, because $`R[G] \to R[H]` is faithfully flat;
* if $`G \to H \to K \to 1` is exact, then $`D(K) \longrightarrow D(H)` is the kernel of
  $`D(H) \longrightarrow D(G)`: the square formed with the unit section of $`D(G)` is a pullback of
  group schemes.

No hypothesis is put on $`R` or on the characteristic: for $`n \ne 0` and the $`n`-th power map of
$`\mathbb{Z}`, the kernel of $`t \mapsto t^n` on $`\mathbb{G}_m = D(\mathbb{Z})` is
$`D(\mathbb{Z}/n) = \operatorname{Spec} R[\mathbb{Z}/n]` (which is
$`\mu_n = \operatorname{Spec} R[t]/(t^n - 1)` for $`n \ge 1`), also when $`n` is not invertible in
$`R`.

## Main declarations

* {forward}`TauCeti.DiagonalizableGroup.flat_groupSchemeMap_of_injective` and
  {forward}`TauCeti.DiagonalizableGroup.surjective_groupSchemeMap_of_injective`: an injective
  character map induces a faithfully flat morphism.
* {forward}`TauCeti.DiagonalizableGroup.flat_and_surjective_groupSchemeMap_iff`: over a nonzero ring
  the converse holds.
* {forward}`TauCeti.DiagonalizableGroup.isPullback_groupSchemeMap_of_exact`: the kernel square of an
  exact sequence of character groups.

## References

* M. Demazure, A. Grothendieck et al., _Schémas en groupes_ (SGA 3), Exp. VIII, 3.1 and 3.2.
* J. S. Milne, _Algebraic Groups_ (2017), Theorem 12.9.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.DiagonalizableGroup

universe u

variable (R : Type u) [CommRing R] {G H K : FGCommGrpCat.{u}}

/-- The morphism of diagonalizable group schemes induced by {lean}`φ` is flat and surjective exactly
when the group-algebra map $`R[G] \to R[H]` is faithfully flat. -/
private theorem flat_and_surjective_groupSchemeMap_iff_faithfullyFlat (φ : G ⟶ H) :
    Flat (groupSchemeMap R φ).hom.hom.left ∧ Surjective (groupSchemeMap R φ).hom.hom.left ↔
      (MonoidAlgebra.mapDomainRingHom R φ.hom.hom).FaithfullyFlat := by
  rw [groupSchemeMap_def]
  simp only [Grp.comp', Mon.comp_hom', Over.comp_left]
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @Flat),
    MorphismProperty.cancel_right_of_respectsIso (P := @Flat),
    MorphismProperty.cancel_left_of_respectsIso (P := @Surjective),
    MorphismProperty.cancel_right_of_respectsIso (P := @Surjective),
    hopfSpec_map_hom_hom_left]
  -- `rw` cannot match `flat_and_surjective_SpecMap_iff` here: the source and target are
  -- `hopfSpec` objects, which are `Spec` of the coordinate rings only by definition.
  refine (flat_and_surjective_SpecMap_iff _).trans ?_
  -- `toBialgHom_coordinateMap` is stated through the `toBialgHom` abbreviation.
  rw [CommRingCat.hom_ofHom,
    show (coordinateMap R φ).hom.hom = _ from toBialgHom_coordinateMap R φ,
    AlgHom.toRingHom_eq_coe, MonoidAlgebra.mapDomainBialgHom_toRingHom]

/-- An injective homomorphism $`\varphi : G \to H` of character groups induces a flat morphism
$`D(H) \longrightarrow D(G)`. -/
theorem flat_groupSchemeMap_of_injective (φ : G ⟶ H) (hφ : Function.Injective φ.hom.hom) :
    Flat (groupSchemeMap R φ).hom.hom.left :=
  ((flat_and_surjective_groupSchemeMap_iff_faithfullyFlat R φ).2
    (MonoidAlgebra.faithfullyFlat_mapDomainRingHom_of_injective R _ hφ)).1

/-- An injective homomorphism $`\varphi : G \to H` of character groups induces a surjective morphism
$`D(H) \longrightarrow D(G)`. -/
theorem surjective_groupSchemeMap_of_injective (φ : G ⟶ H) (hφ : Function.Injective φ.hom.hom) :
    Surjective (groupSchemeMap R φ).hom.hom.left :=
  ((flat_and_surjective_groupSchemeMap_iff_faithfullyFlat R φ).2
    (MonoidAlgebra.faithfullyFlat_mapDomainRingHom_of_injective R _ hφ)).2

/-- Over a nonzero ring, $`D(H) \longrightarrow D(G)` is faithfully flat exactly when the character
map $`G \to H` is injective. -/
theorem flat_and_surjective_groupSchemeMap_iff [Nontrivial R] (φ : G ⟶ H) :
    Flat (groupSchemeMap R φ).hom.hom.left ∧ Surjective (groupSchemeMap R φ).hom.hom.left ↔
      Function.Injective φ.hom.hom := by
  rw [flat_and_surjective_groupSchemeMap_iff_faithfullyFlat,
    MonoidAlgebra.faithfullyFlat_mapDomainRingHom_iff]

/-- The kernel square of an exact sequence $`G \to H \to K \to 1` of character groups: $`D(K)` is
the fibre of $`D(H) \longrightarrow D(G)` over the unit section, embedded by
$`D(K) \longrightarrow D(H)`. -/
theorem isPullback_groupSchemeMap_of_exact (p : G ⟶ H) (q : H ⟶ K)
    (hq : Function.Surjective q.hom.hom) (hpq : p.hom.hom.range = q.hom.hom.ker) :
    IsPullback (groupSchemeMap R q) (0 : groupScheme R K ⟶ Grp.trivial _) (groupSchemeMap R p)
      (0 : Grp.trivial _ ⟶ groupScheme R G) := by
  let e := CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq (coordinateMap R q).hom
    (coordinateMap_surjective_of_surjective R q hq)
    (kernelHopfIdeal_mapDomainBialgHom_of_range_eq_ker R p.hom.hom q.hom.hom hq hpq).symm
  refine (CommHopfAlgCat.isPullback_kernelSpec (coordinateMap R p).hom).of_iso
    (((hopfSpec (CommRingCat.of R)).mapIso e.op).symm ≪≫ eqToIso (groupScheme_def R K).symm)
    (eqToIso (groupScheme_def R H).symm) (Iso.refl _) (eqToIso (groupScheme_def R G).symm)
    ?_ ((Grp.isZero_trivial _).eq_of_tgt _ _) ?_ ((Grp.isZero_trivial _).eq_of_src _ _)
  · rw [CommHopfAlgCat.kernelSpecι_def, CommHopfAlgCat.quotientSpecι_def, groupSchemeMap_def]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv, eqToIso.hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Functor.map_comp_assoc, ← op_comp,
      CommHopfAlgCat.Hom.comp_quotientIsoOfKerOfSurjectiveEq_inv]
  · rw [groupSchemeMap_def]
    simp only [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end TauCeti.DiagonalizableGroup
