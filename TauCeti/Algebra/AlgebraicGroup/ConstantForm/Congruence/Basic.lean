/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruent constant forms give conjugate subgroup schemes

Let $`C` and $`C'` be constant $`n \times n` matrices over a commutative ring $`R` that are
congruent by an invertible matrix $`P`, that is $`P C P^T = C'`. If $`M C M^T = C`, then

```
(P M P⁻¹) C' (P M P⁻¹)ᵀ = P M C Mᵀ Pᵀ = P C Pᵀ = C',
```

so conjugation by $`P` carries the subgroup scheme
{name (full := TauCeti.ConstantForm.groupScheme)}`ConstantForm.groupScheme` of
$`\operatorname{GL}_n` over $`R` preserving $`C` isomorphically onto the one preserving $`C'`. In
coordinates,
the coordinate automorphism $`\operatorname{conjCoordinateIso}(Q)` of conjugation by $`Q` pulls the
defining Hopf ideal of $`C'` back to the defining Hopf ideal of $`Q C' Q^T`: the pullback is the
conjugate Hopf ideal ({name}`TauCeti.HopfIdeal.conjugate`), recognized on points by
{name}`TauCeti.HopfIdeal.eq_conjugate_of_forall_mem_iff`. The isomorphism of the quotients is the
induced one
({name (full := TauCeti.CommHopfAlgCat.quotientIsoOfComapEq)}`CommHopfAlgCat.quotientIsoOfComapEq`).
Conjugation also preserves determinants, so the same holds for the joins with the determinant kernel
{name (full := TauCeti.SpecialLinear.definingHopfIdeal)}`SpecialLinear.definingHopfIdeal` of $`R`
and $`n`, which define the determinant-one subgroup schemes preserving $`C` and $`C'`.

## Main declarations

* {forward}`TauCeti.ConstantForm.definingHopfIdeal_comapOfSurjective_conjCoordinateIso`: conjugation
  by $`Q` pulls the defining Hopf ideal of $`C'` back to that of $`Q C' Q^T`.
* {forward}`TauCeti.ConstantForm.sup_specialLinear_comapOfSurjective_conjCoordinateIso`: the same
  for the join with the determinant kernel.
* {forward}`TauCeti.ConstantForm.coordinateHopfAlgebraCongr`: for $`P C P^T = C'`, the coordinate
  Hopf algebras of the two subgroup schemes are isomorphic.
* {forward}`TauCeti.ConstantForm.groupSchemeCongr`: the corresponding isomorphism of group schemes.
* {forward}`TauCeti.ConstantForm.coordinateMap_comp_coordinateHopfAlgebraCongr_hom`: the isomorphism
  is induced by conjugation by $`P` on $`\operatorname{GL}_n`.
* {forward}`TauCeti.ConstantForm.pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr`: on
  points, the isomorphism sends a matrix $`M` preserving $`C'` to $`P^{-1} M P`.
* {forward}`TauCeti.ConstantForm.groupSchemeCongr_hom_comp_inclusion`: inside
  $`\operatorname{GL}_n`, the isomorphism of subgroup schemes is conjugation by $`P`.
* {forward}`TauCeti.ConstantForm.smooth_of_congr`: smoothness of the coordinate algebra transfers
  along the isomorphism.

## References

* J. S. Milne, _Algebraic Groups_ (2017), 2.10 and §3.5.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.ConstantForm

universe u v

variable {R : Type u} [CommRing R] {n : ℕ}

/-- *Conjugation pulls a constant-form Hopf ideal back to the congruent one.* The coordinate
automorphism of conjugation by {lean}`Q` on $`\operatorname{GL}_n` pulls the defining Hopf ideal of
{lean}`C` back to the defining Hopf ideal of $`Q C Q^T`: a point $`M` satisfies
$`M (Q C Q^T) M^T = Q C Q^T` exactly when $`Q^{-1} M Q` preserves {lean}`C`. -/
theorem definingHopfIdeal_comapOfSurjective_conjCoordinateIso
    (Q : GL (Fin n) R) (C : Matrix (Fin n) (Fin n) R) :
    (definingHopfIdeal R n C).comapOfSurjective (GeneralLinear.conjCoordinateIso Q).hom.hom
        (ConcreteCategory.bijective_of_isIso (GeneralLinear.conjCoordinateIso Q).hom).2 =
      definingHopfIdeal R n
        ((Q : Matrix (Fin n) (Fin n) R) * C * (Q : Matrix (Fin n) (Fin n) R)ᵀ) := by
  rw [GeneralLinear.comapOfSurjective_conjCoordinateIso_eq_conjugate]
  refine (HopfIdeal.eq_conjugate_of_forall_mem_iff _ fun A x => ?_).symm
  obtain ⟨A⟩ := A
  refine (mem_definingPointsSubgroup_iff R n _ _).trans
    (Iff.trans ?_ (mem_definingPointsSubgroup_iff R n C x).symm)
  rw [map_mul, map_mul, map_inv, GeneralLinear.pointsMulEquiv_mapValue,
    MulEquiv.apply_symm_apply, Algebra.toRingHom_ofId]
  set q := GeneralLinearGroup.map (algebraMap R A) Q
  have hq : (q : Matrix _ _ A) = (Q : Matrix (Fin n) (Fin n) R).map (algebraMap R A) := by
    ext i j
    rw [GeneralLinearGroup.map_apply, Matrix.map_apply]
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map, ← hq,
    GeneralLinearGroup.conj_congruence_congruence]
  exact (GeneralLinearGroup.congruence_injective q).eq_iff

/-- Conjugation by $`P^{-1}` pulls the defining Hopf ideal of $`C' = P C P^T` back to the defining
Hopf ideal of {lean}`C`. -/
theorem definingHopfIdeal_comapOfSurjective_conjCoordinateIso_inv (P : GL (Fin n) R)
    {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C') :
    (definingHopfIdeal R n C').comapOfSurjective (GeneralLinear.conjCoordinateIso P⁻¹).hom.hom
        (ConcreteCategory.bijective_of_isIso (GeneralLinear.conjCoordinateIso P⁻¹).hom).2 =
      definingHopfIdeal R n C := by
  rw [definingHopfIdeal_comapOfSurjective_conjCoordinateIso, ← hP,
    GeneralLinearGroup.inv_congruence_congruence]

/-- *Conjugation pulls a determinant-one constant-form Hopf ideal back to the congruent one.* The
coordinate automorphism of conjugation by {lean}`Q` on $`\operatorname{GL}_n` pulls the join of the
constant-form Hopf ideal of {lean}`C` and the determinant kernel back to the corresponding join for
$`Q C Q^T`. -/
theorem sup_specialLinear_comapOfSurjective_conjCoordinateIso (Q : GL (Fin n) R)
    (C : Matrix (Fin n) (Fin n) R) :
    (definingHopfIdeal R n C ⊔ SpecialLinear.definingHopfIdeal R n).comapOfSurjective
        (GeneralLinear.conjCoordinateIso Q).hom.hom
        (ConcreteCategory.bijective_of_isIso (GeneralLinear.conjCoordinateIso Q).hom).2 =
      definingHopfIdeal R n
          ((Q : Matrix (Fin n) (Fin n) R) * C * (Q : Matrix (Fin n) (Fin n) R)ᵀ) ⊔
        SpecialLinear.definingHopfIdeal R n := by
  have hC := definingHopfIdeal_comapOfSurjective_conjCoordinateIso Q C
  rw [GeneralLinear.comapOfSurjective_conjCoordinateIso_eq_conjugate] at hC ⊢
  refine (HopfIdeal.eq_conjugate_of_forall_mem_iff _ fun A x => ?_).symm
  simp only [CommHopfAlgCat.quotientPointsSubgroup_sup, Subgroup.mem_inf]
  refine and_congr ?_ ?_
  · rw [← hC]
    exact CommHopfAlgCat.pointConjugation_mem_conjugate_iff _ _ A x
  · obtain ⟨A⟩ := A
    refine (SpecialLinear.mem_definingPointsSubgroup_iff_det_eq_one R n _).trans
      (Iff.trans ?_ (SpecialLinear.mem_definingPointsSubgroup_iff_det_eq_one R n x).symm)
    rw [map_mul, map_mul, map_inv, GeneralLinear.pointsMulEquiv_mapValue,
      MulEquiv.apply_symm_apply, Units.val_mul, Units.val_mul, det_units_conj]

/-- Conjugation by $`P^{-1}` pulls the determinant-one constant-form Hopf ideal of $`C' = P C P^T`
back to that of {lean}`C`. -/
theorem sup_specialLinear_comapOfSurjective_conjCoordinateIso_inv (P : GL (Fin n) R)
    {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C') :
    (definingHopfIdeal R n C' ⊔ SpecialLinear.definingHopfIdeal R n).comapOfSurjective
        (GeneralLinear.conjCoordinateIso P⁻¹).hom.hom
        (ConcreteCategory.bijective_of_isIso (GeneralLinear.conjCoordinateIso P⁻¹).hom).2 =
      definingHopfIdeal R n C ⊔ SpecialLinear.definingHopfIdeal R n := by
  rw [sup_specialLinear_comapOfSurjective_conjCoordinateIso, ← hP,
    GeneralLinearGroup.inv_congruence_congruence]

/-- *Congruent constant forms have isomorphic coordinate Hopf algebras.* If $`P C P^T = C'`, the
coordinate Hopf algebra of the subgroup scheme preserving {lean}`C` is isomorphic to that of the
subgroup scheme preserving {lean}`C'`, through conjugation by $`P^{-1}` on $`\operatorname{GL}_n`.
-/
noncomputable def coordinateHopfAlgebraCongr (P : GL (Fin n) R) {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C') :
    coordinateHopfAlgebra R n C ≅ coordinateHopfAlgebra R n C' :=
  CommHopfAlgCat.quotientIsoOfComapEq (GeneralLinear.conjCoordinateIso P⁻¹)
    (definingHopfIdeal R n C')
    (definingHopfIdeal_comapOfSurjective_conjCoordinateIso_inv P hP)

/-- The coordinate isomorphism of congruent forms is the quotient isomorphism induced by
conjugation by $`P^{-1}` on $`\operatorname{GL}_n`. -/
theorem coordinateHopfAlgebraCongr_def (P : GL (Fin n) R) {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C') :
    coordinateHopfAlgebraCongr P hP =
      CommHopfAlgCat.quotientIsoOfComapEq (GeneralLinear.conjCoordinateIso P⁻¹)
        (definingHopfIdeal R n C')
        (definingHopfIdeal_comapOfSurjective_conjCoordinateIso_inv P hP) :=
  (rfl)

/-- The coordinate isomorphism of congruent forms is induced by conjugation by $`P^{-1}` on the
coordinates of $`\operatorname{GL}_n`: on points, it sends a matrix $`M` preserving {lean}`C'` to
$`P^{-1} M P`. -/
theorem coordinateMap_comp_coordinateHopfAlgebraCongr_hom (P : GL (Fin n) R)
    {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C') :
    coordinateMap R n C ≫ (coordinateHopfAlgebraCongr P hP).hom =
      (GeneralLinear.conjCoordinateIso P⁻¹).hom ≫ coordinateMap R n C' := by
  rw [coordinateMap_def, coordinateMap_def, coordinateHopfAlgebraCongr,
    CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom]

/-- The inverse coordinate isomorphism of congruent forms is induced by conjugation by {lean}`P` on
the coordinates of $`\operatorname{GL}_n`. -/
theorem coordinateMap_comp_coordinateHopfAlgebraCongr_inv (P : GL (Fin n) R)
    {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C') :
    coordinateMap R n C' ≫ (coordinateHopfAlgebraCongr P hP).inv =
      (GeneralLinear.conjCoordinateIso P).hom ≫ coordinateMap R n C := by
  rw [Iso.comp_inv_eq, Category.assoc, coordinateMap_comp_coordinateHopfAlgebraCongr_hom,
    GeneralLinear.conjCoordinateIso_inv, Iso.symm_hom, Iso.hom_inv_id_assoc]

/-- *On points, the coordinate isomorphism of congruent forms is conjugation by $`P^{-1}`.*
Precomposing with {lean}`coordinateHopfAlgebraCongr P hP` sends an {lean}`A`-valued point of the
subgroup scheme preserving {lean}`C'`, with ambient matrix $`M`, to the point of the subgroup scheme
preserving {lean}`C` with ambient matrix $`P^{-1} M P`. -/
theorem pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraCongr (P : GL (Fin n) R)
    {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C')
    (A : CommAlgCat.{v} R)
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C') A) :
    GeneralLinear.pointsMulEquiv n
        ((CommHopfAlgCat.Hom.mapPointsFunctor (coordinateMap R n C)).app A
          ((CommHopfAlgCat.Hom.mapPointsFunctor (coordinateHopfAlgebraCongr P hP).hom).app A f)) =
      GeneralLinearGroup.map (algebraMap R A) P⁻¹ *
          GeneralLinear.pointsMulEquiv n
            ((CommHopfAlgCat.Hom.mapPointsFunctor (coordinateMap R n C')).app A f) *
        (GeneralLinearGroup.map (algebraMap R A) P⁻¹)⁻¹ := by
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
    coordinateMap_comp_coordinateHopfAlgebraCongr_hom,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply]
  exact GeneralLinear.pointsMulEquiv_mapPointsFunctor_conjCoordinateIso P⁻¹ A _

/-- *Smoothness transfers along congruence.* If $`P C P^T = C'` and the coordinate algebra of the
subgroup scheme preserving {lean}`C'` is smooth, so is that of the subgroup scheme preserving
{lean}`C`. -/
theorem smooth_of_congr (P : GL (Fin n) R) {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C')
    [Algebra.Smooth R (coordinateHopfAlgebra R n C')] :
    Algebra.Smooth R (coordinateHopfAlgebra R n C) :=
  Algebra.Smooth.of_equiv (CommHopfAlgCat.ofIso (coordinateHopfAlgebraCongr P hP).symm).toAlgEquiv

/-- *Congruent constant forms have isomorphic subgroup schemes.* If $`P C P^T = C'`, conjugation by
{lean}`P` is an isomorphism from the subgroup scheme of $`\operatorname{GL}_n` preserving {lean}`C`
onto the subgroup scheme preserving {lean}`C'`. -/
noncomputable def groupSchemeCongr (P : GL (Fin n) R) {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C') :
    groupScheme R n C ≅ groupScheme R n C' :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (coordinateHopfAlgebraCongr P hP).op.symm

/-- The isomorphism of subgroup schemes is the spectrum of the coordinate isomorphism. -/
theorem groupSchemeCongr_def (P : GL (Fin n) R) {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C') :
    groupSchemeCongr P hP = (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso
      (coordinateHopfAlgebraCongr P hP).op.symm :=
  (rfl)

/-- *The isomorphism of subgroup schemes is conjugation by {lean}`P` on $`\operatorname{GL}_n`.*
Followed by the inclusion into $`\operatorname{GL}_n`, the isomorphism {lean}`groupSchemeCongr P hP`
is the inclusion of the subgroup scheme preserving {lean}`C` followed by the automorphism of
$`\operatorname{GL}_n` induced by {lean}`GeneralLinear.conjCoordinateIso P`. -/
theorem groupSchemeCongr_hom_comp_inclusion (P : GL (Fin n) R) {C C' : Matrix (Fin n) (Fin n) R}
    (hP : (P : Matrix (Fin n) (Fin n) R) * C * (P : Matrix (Fin n) (Fin n) R)ᵀ = C') :
    (groupSchemeCongr P hP).hom ≫ inclusion R n C' =
      inclusion R n C ≫ eqToHom (GeneralLinear.groupScheme_def R n) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (GeneralLinear.conjCoordinateIso P).hom.op ≫
        eqToHom (GeneralLinear.groupScheme_def R n).symm := by
  rw [groupSchemeCongr_def, inclusion_eq_eqToHom_comp_hopfSpec_map,
    inclusion_eq_eqToHom_comp_hopfSpec_map]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, Functor.mapIso_hom, Iso.symm_hom,
    Iso.op_inv, ← Functor.map_comp_assoc, ← op_comp,
    coordinateMap_comp_coordinateHopfAlgebraCongr_inv]
  simp only [op_comp, Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

end TauCeti.ConstantForm
