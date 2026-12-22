/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Congruence.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.BaseChange
public import TauCeti.Algebra.Ring.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of $`O(\operatorname{SO}_l^J) \cong O(\operatorname{SO}_l)` in the base ring

Over a ring $`R` containing $`1/2` and a square root $`i` of $`-1`, conjugation by the congruence
matrix $`P = (1 - i)/2 \cdot 1 + (1 + i)/2 \cdot J_l` identifies the coordinate Hopf algebras of
$`\operatorname{SO}_l^J` and of the special orthogonal group $`\operatorname{SO}_l` of the identity
form ({name}`TauCeti.AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraIsoSpecialOrthogonal`). For
an $`R`-algebra $`K` containing $`1/2`, the congruence matrix maps to the congruence matrix of the
image of $`i` ({forward}`TauCeti.AntidiagonalSpecialOrthogonal.map_congrUnit`), so along the
base-change isomorphisms of $`\operatorname{SO}_l^J` and $`\operatorname{SO}_l` the scalar extension
of the identification over $`R` is the identification over $`K`
({forward (full := TauCeti.AntidiagonalSpecialOrthogonal.baseChangeMap_coordinateHopfAlgebraIsoSpecialOrthogonal_hom_comp)}`baseChangeMap_coordinateHopfAlgebraIsoSpecialOrthogonal_hom_comp`).
The same holds for the group-scheme isomorphism
{name}`TauCeti.AntidiagonalSpecialOrthogonal.groupSchemeIsoSpecialOrthogonal` along the base-change
isomorphisms {name}`TauCeti.AntidiagonalSpecialOrthogonal.groupSchemeBaseChangeIso` and
{name}`TauCeti.SpecialOrthogonal.groupSchemeBaseChangeIso`, for $`K` in the universe of $`R`
({forward (full := TauCeti.AntidiagonalSpecialOrthogonal.map_groupSchemeIsoSpecialOrthogonal_hom_comp_groupSchemeBaseChangeIso_hom)}`map_groupSchemeIsoSpecialOrthogonal_hom_comp_groupSchemeBaseChangeIso_hom`),
obtained from the coordinate form by
{name}`TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality`. The proof
specializes the naturality of quotient isomorphisms under base change
({name}`TauCeti.CommHopfAlgCat.baseChangeMap_quotientIsoOfComapEq_hom_comp`) to the naturality of
conjugation on $`\operatorname{GL}_l`
({name}`TauCeti.GeneralLinear.baseChangeMap_conjCoordinateIso_hom_comp`).
-/

public section

open CategoryTheory Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u v

variable {R : Type u} [CommRing R] [Invertible (2 : R)] (l : ℕ) {i : R}

section Coordinate

variable (K : Type max u v) [CommRing K] [Algebra R K] [Invertible (2 : K)]

/-- *The congruence matrix is natural in the base ring.* -/
theorem map_congrUnit (hi : i * i = -1) :
    GeneralLinearGroup.map (algebraMap R K) (congrUnit l hi) =
      congrUnit l (mul_self_map_of_mul_self_eq_neg_one (algebraMap R K) hi) := by
  have h2 : algebraMap R K ⅟2 = ⅟2 :=
    (invOf_eq_right_inv (by rw [← map_ofNat (algebraMap R K) 2, ← map_mul, mul_invOf_self,
      map_one])).symm
  apply Units.ext
  ext p q
  rw [GeneralLinearGroup.map_apply, coe_congrUnit, coe_congrUnit, congrMatrix_apply,
    congrMatrix_apply]
  simp only [map_add, apply_ite (algebraMap R K), map_mul, map_sub, map_one, map_zero, h2]

/-- *The identification $`O(\operatorname{SO}_l^J) \cong O(\operatorname{SO}_l)` is natural in the
base ring.* Along the base-change isomorphisms of $`\operatorname{SO}_l^J` and
$`\operatorname{SO}_l`, the scalar extension of the identification over {lean}`R` is the
identification over {lean}`K`, for the image of {lean}`i`. -/
@[reassoc]
theorem baseChangeMap_coordinateHopfAlgebraIsoSpecialOrthogonal_hom_comp (hi : i * i = -1) :
    CommHopfAlgCat.baseChangeMap (K := K) (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).hom ≫
        (SpecialOrthogonal.coordinateHopfAlgebraBaseChangeIso R K l).hom =
      (coordinateHopfAlgebraBaseChangeIso R l K).hom ≫
        (coordinateHopfAlgebraIsoSpecialOrthogonal l
          (mul_self_map_of_mul_self_eq_neg_one (algebraMap R K) hi)).hom := by
  rw [coordinateHopfAlgebraIsoSpecialOrthogonal_def, coordinateHopfAlgebraIsoSpecialOrthogonal_def]
  have h₁ := baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom R l K
  have h₂ :=
    SpecialOrthogonal.baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom R K l
  rw [coordinateMap_def, coordinateMap_def] at h₁
  rw [SpecialOrthogonal.coordinateMap_def, SpecialOrthogonal.coordinateMap_def] at h₂
  refine CommHopfAlgCat.baseChangeMap_quotientIsoOfComapEq_hom_comp _ _ _ _ _ _ h₁ h₂ ?_
  rw [← map_congrUnit, ← map_inv]
  exact GeneralLinear.baseChangeMap_conjCoordinateIso_hom_comp K (congrUnit l hi)⁻¹

end Coordinate

/-! ## Naturality of the group-scheme isomorphism -/

section GroupScheme

open _root_.AlgebraicGeometry

variable (K : Type u) [CommRing K] [Algebra R K] [Invertible (2 : K)]

/-- *The isomorphism $`\operatorname{SO}_l^J \cong \operatorname{SO}_l` of group schemes is natural
in the base ring.* Along the base-change isomorphisms of $`\operatorname{SO}_l^J` and
$`\operatorname{SO}_l`, the base change of the isomorphism over {lean}`R` is the isomorphism over
{lean}`K`, for the image of {lean}`i`. -/
@[reassoc]
theorem map_groupSchemeIsoSpecialOrthogonal_hom_comp_groupSchemeBaseChangeIso_hom
    (hi : i * i = -1) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.map
          (groupSchemeIsoSpecialOrthogonal l hi).hom ≫
        (SpecialOrthogonal.groupSchemeBaseChangeIso R K l).hom =
      (groupSchemeBaseChangeIso R l K).hom ≫
        (groupSchemeIsoSpecialOrthogonal l
          (mul_self_map_of_mul_self_eq_neg_one (algebraMap R K) hi)).hom := by
  have hS := baseChangeMap_coordinateHopfAlgebraIsoSpecialOrthogonal_hom_comp l K hi
  rw [← cancel_mono (eqToHom (SpecialOrthogonal.groupScheme_def K l)), Category.assoc,
    Category.assoc, SpecialOrthogonal.groupSchemeBaseChangeIso_hom_comp_eqToHom,
    groupSchemeIsoSpecialOrthogonal_hom_comp_eqToHom, ← Functor.map_comp_assoc,
    groupSchemeIsoSpecialOrthogonal_hom_comp_eqToHom, groupSchemeBaseChangeIso_def,
    GeneralLinear.hopfIdealBaseChangeIso_def, GeneralLinear.hopfIdealBaseChangeIso_def]
  refine AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality
    (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).inv
    (coordinateHopfAlgebraIsoSpecialOrthogonal l
      (mul_self_map_of_mul_self_eq_neg_one (algebraMap R K) hi)).inv
    (coordinateHopfAlgebraBaseChangeIso R l K)
    (SpecialOrthogonal.coordinateHopfAlgebraBaseChangeIso R K l) ?_
  rw [← CommHopfAlgCat.baseChangeFunctor_map, ← Functor.mapIso_hom] at hS
  rw [← CommHopfAlgCat.baseChangeFunctor_map, ← Functor.mapIso_inv]
  exact (CommSq.horiz_inv ⟨hS⟩).w

end GroupScheme

end TauCeti.AntidiagonalSpecialOrthogonal
