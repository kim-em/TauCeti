/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Congr
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Equivariant
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality of partial flag varieties of $`\operatorname{GL}_{n+1}`

Let $`w_0` be the permutation matrix of the order-reversing permutation $`i \mapsto n - i` of the
coordinates of $`R^{n+1}`. The automorphism

```
θ(g) = w₀ (g⁻¹)ᵀ w₀⁻¹
```

of $`\operatorname{GL}_{n+1}` preserves the upper-triangular subgroup and reverses the order of the
simple roots: it carries the standard block parabolic $`P_J` onto $`P_{J^*}`, where
$`J^* = \{n - 1 - j \mid j \in J\}` is the reversed label. Over any commutative ring $`R`, $`\theta`
therefore induces an isomorphism of fppf homogeneous quotients
$`\operatorname{GL}_{n+1}/P_J \cong \operatorname{GL}_{n+1}/P_{J^*}`, and of any schemes
representing them. Classically this is the duality of partial flag varieties sending a flag of
subspaces of $`R^{n+1}` to the flag of their annihilators in the dual space.

More generally, $`\theta` carries the weight parabolic $`P_w` onto $`P_{w'}` whenever $`w'` compares
at $`i` and $`j` as $`w` compares at $`n - j` and $`n - i`.

The duality isomorphism intertwines left translation by $`g` with left translation by $`\theta(g)`.
Over an algebraically closed field, schemes representing $`\operatorname{GL}_{n+1}/P_J` and
$`\operatorname{GL}_{n+1}/P_{J^*}` are $`\operatorname{GL}_{n+1}`-equivariantly isomorphic only when
$`J^* = J` ({name}`TauCeti.GeneralLinear.exists_iso_isModHom_iff_eq_standardWeight`). For $`n = 2`
the labels {lean}`({0} : Finset (Fin 2))` and {lean}`({1} : Finset (Fin 2))` give the projective
plane of planes and the projective plane of lines in $`k^3`: they are isomorphic schemes, but no
$`\operatorname{GL}_3`-equivariant isomorphism relates them
({forward}`TauCeti.GeneralLinear.nonempty_iso_and_not_exists_isModHom_iso_projectivePlanes`).

## Main declarations

All declarations below are in the TauCeti.GeneralLinear namespace.

* {forward (full := TauCeti.GeneralLinear.reverseInverseTransposeCoordinateIso)}`reverseInverseTransposeCoordinateIso`:
  the coordinate automorphism of $`\theta`.
* {forward (full := TauCeti.GeneralLinear.pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso)}`pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso`:
  $`\theta` on matrices.
* {forward (full := TauCeti.GeneralLinear.comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal)}`comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal`:
  $`\theta` carries $`P_w` onto $`P_{w'}` for weights compared in reverse order.
* {forward (full := TauCeti.GeneralLinear.comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight)}`comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight`:
  $`\theta` carries $`P_J` onto $`P_{J^*}`.
* {forward (full := TauCeti.GeneralLinear.fppfHomogeneousQuotientWeightRevIso)}`fppfHomogeneousQuotientWeightRevIso`:
  the isomorphism $`\operatorname{GL}_{n+1}/P_w \cong \operatorname{GL}_{n+1}/P_{w'}`, in particular
  $`\operatorname{GL}_{n+1}/P_J \cong \operatorname{GL}_{n+1}/P_{J^*}`.
* {forward (full := TauCeti.GeneralLinear.nonempty_iso_of_forall_lt_iff_rev)}`nonempty_iso_of_forall_lt_iff_rev`:
  schemes representing $`\operatorname{GL}_{n+1}/P_w` and $`\operatorname{GL}_{n+1}/P_{w'}` are
  isomorphic over $`\operatorname{Spec} R`.
* {forward (full := TauCeti.GeneralLinear.nonempty_iso_of_standardWeight_map_revPerm)}`nonempty_iso_of_standardWeight_map_revPerm`:
  schemes representing $`\operatorname{GL}_{n+1}/P_J` and $`\operatorname{GL}_{n+1}/P_{J^*}` are
  isomorphic over $`\operatorname{Spec} R`.
* {forward (full := TauCeti.GeneralLinear.nonempty_iso_and_not_exists_isModHom_iso_projectivePlanes)}`nonempty_iso_and_not_exists_isModHom_iso_projectivePlanes`:
  the two projective planes of $`\operatorname{GL}_3` are isomorphic, but not
  $`\operatorname{GL}_3`-equivariantly.

## References

* J. E. Humphreys, _Linear Algebraic Groups_, GTM 21, §30.1 (standard parabolic subgroups).
-/

public section

open CategoryTheory AlgebraicGeometry WithConv CommHopfAlgCat

namespace TauCeti.GeneralLinear

universe u v

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The coordinate Hopf-algebra automorphism of $`\operatorname{GL}_{n+1}` over {lean}`R` of the
group automorphism $`g \mapsto w_0 (g^{-1})^T w_0^{-1}`, where $`w_0` is the permutation matrix
reversing the coordinates. -/
noncomputable def reverseInverseTransposeCoordinateIso :
    coordinateHopfAlgebra R (n + 1) ≅ coordinateHopfAlgebra R (n + 1) :=
  conjCoordinateIso (permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin (n + 1)))) ≪≫
    inverseTransposeCoordinateIso R (n + 1)

variable {R n}

/-- *The reversed inverse transpose on matrices.* Precomposing a point of $`\operatorname{GL}_{n+1}`
with {name}`reverseInverseTransposeCoordinateIso` applies inverse transpose to its matrix and
reverses the order of the rows and of the columns. -/
theorem pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso (A : Type v)
    [CommRing A] [Algebra R A] (f : WithConv (coordinateHopfAlgebra R (n + 1) →ₐ[R] A)) :
    pointsMulEquiv (n + 1)
        (toConv (f.ofConv.comp ((reverseInverseTransposeCoordinateIso R n).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1)))) =
      Fin.revPerm.reindexGL A
        (Matrix.GeneralLinearGroup.inverseTranspose (pointsMulEquiv (n + 1) f)) := by
  have hcomp : ((reverseInverseTransposeCoordinateIso R n).hom.hom :
        coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1)) =
      ((inverseTransposeCoordinateIso R (n + 1)).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1)).comp
        ((conjCoordinateIso
            (permutationGL (k := R) (Fin.revPerm : Equiv.Perm (Fin (n + 1))))).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1)) := by
    rw [reverseInverseTransposeCoordinateIso, Iso.trans_hom, _root_.CommHopfAlgCat.hom_comp,
      BialgHom.comp_toAlgHom]
  rw [hcomp, ← AlgHom.comp_assoc, ← ofConv_toConv (f.ofConv.comp _),
    pointsMulEquiv_toConv_comp_conjCoordinateIso,
    pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso,
    map_permutationGL, permutationGL_mul_mul_inv]

/-- The entries of the reversed inverse transpose: its $`(i, j)` entry is the $`(n - j, n - i)`
entry of the inverse matrix. -/
theorem coe_pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso_apply (A : Type v)
    [CommRing A] [Algebra R A] (f : WithConv (coordinateHopfAlgebra R (n + 1) →ₐ[R] A))
    (i j : Fin (n + 1)) :
    (pointsMulEquiv (n + 1)
        (toConv (f.ofConv.comp ((reverseInverseTransposeCoordinateIso R n).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1)))) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) A) i j =
      (((pointsMulEquiv (n + 1) f)⁻¹ : GL (Fin (n + 1)) A) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) A) j.rev i.rev := by
  rw [pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso]
  simp

variable (R) in
/-- *The reversed inverse transpose on weight parabolics.* Let {lean}`w` and {lean}`w'` be weights
on the coordinates of $`R^{n+1}` such that {lean}`w'` compares at $`i` and $`j` as {lean}`w`
compares at $`n - j` and $`n - i`, for example $`w'(i) = -w(n - i)`. The inverse image of the weight
parabolic of {lean}`w` under the coordinate automorphism of $`g \mapsto w_0 (g^{-1})^T w_0^{-1}` is
the weight parabolic of {lean}`w'`. -/
theorem comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal
    {w w' : Fin (n + 1) → ℤ} (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) :
    (weightParabolicDefiningHopfIdeal R w).comapOfSurjective
        (reverseInverseTransposeCoordinateIso R n).hom.hom
        (ConcreteCategory.bijective_of_isIso (reverseInverseTransposeCoordinateIso R n).hom).2 =
      weightParabolicDefiningHopfIdeal R w' := by
  rw [HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup]
  intro A g
  rw [← pointsMulEquiv_mem_weightParabolicPoints_iff,
    ← pointsMulEquiv_mem_weightParabolicPoints_iff, mem_weightParabolicPoints_iff,
    ← inv_mem_iff, mem_weightParabolicPoints_iff]
  simp only [coe_pointsMulEquiv_toConv_comp_reverseInverseTransposeCoordinateIso_apply, hw]
  -- Both conditions say that the inverse matrix is block triangular; reindex along `Fin.rev`.
  constructor
  · intro h a b hab
    simpa only [Fin.rev_rev] using h b.rev a.rev (by simpa only [Fin.rev_rev] using hab)
  · intro h i j hij
    exact h _ _ hij

variable (R) in
/-- *The reversed inverse transpose carries $`P_J` onto $`P_{J^*}`.* The inverse image of the
standard block parabolic of {lean}`J` under the coordinate automorphism of
$`g \mapsto w_0 (g^{-1})^T w_0^{-1}` is the standard block parabolic of the reversed label
$`J^* = \{n - 1 - j \mid j \in J\}`. -/
theorem comapOfSurjective_reverseInverseTransposeCoordinateIso_standardWeight
    (J : Finset (Fin n)) :
    (weightParabolicDefiningHopfIdeal R (standardWeight J)).comapOfSurjective
        (reverseInverseTransposeCoordinateIso R n).hom.hom
        (ConcreteCategory.bijective_of_isIso (reverseInverseTransposeCoordinateIso R n).hom).2 =
      weightParabolicDefiningHopfIdeal R (standardWeight (J.map Fin.revPerm.toEmbedding)) :=
  comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R
    (standardWeight_map_revPerm_lt_iff J)

variable (R) in
/-- *Duality of weight parabolic quotients.* For weights {lean}`w` and {lean}`w'` with {lean}`w'`
comparing at $`i` and $`j` as {lean}`w` compares at $`n - j` and $`n - i`, the automorphism
$`g \mapsto w_0 (g^{-1})^T w_0^{-1}` of $`\operatorname{GL}_{n+1}` induces an isomorphism of fppf
homogeneous quotients $`\operatorname{GL}_{n+1}/P_w \cong \operatorname{GL}_{n+1}/P_{w'}`. It sends
the class of $`g` to the class of $`w_0 (g^{-1})^T w_0^{-1}`. For standard weights, with
{lean}`hw` given by {name}`standardWeight_map_revPerm_lt_iff` applied to $`J`, this is the duality
$`\operatorname{GL}_{n+1}/P_J \cong \operatorname{GL}_{n+1}/P_{J^*}` of partial flag varieties. -/
noncomputable def fppfHomogeneousQuotientWeightRevIso {w w' : Fin (n + 1) → ℤ}
    (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) :
    fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
        (weightParabolicDefiningHopfIdeal R w) ≅
      fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
        (weightParabolicDefiningHopfIdeal R w') :=
  fppfHomogeneousQuotientCongr (reverseInverseTransposeCoordinateIso R n) _ _
    (comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R hw)

/-- The duality isomorphism is the isomorphism of homogeneous quotients induced by the reversed
inverse transpose. -/
theorem fppfHomogeneousQuotientWeightRevIso_def {w w' : Fin (n + 1) → ℤ}
    (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) :
    fppfHomogeneousQuotientWeightRevIso R hw =
      fppfHomogeneousQuotientCongr (reverseInverseTransposeCoordinateIso R n) _ _
        (comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R
          hw) :=
  (rfl)

/-- The duality isomorphism sends the class of an {lean}`A`-point {lean}`g` of
$`\operatorname{GL}_{n+1}` to the class of $`w_0 (g^{-1})^T w_0^{-1}`. -/
@[simp]
theorem fppfHomogeneousQuotientWeightRevIso_hom_app_projection {w w' : Fin (n + 1) → ℤ}
    (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (n + 1)) A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientWeightRevIso R hw).hom.hom.app A
        ((fppfHomogeneousQuotientProjection _ _).app A (ULift.up g)) =
      (fppfHomogeneousQuotientProjection _ _).app A
        (ULift.up (toConv (g.ofConv.comp ((reverseInverseTransposeCoordinateIso R n).hom.hom :
          coordinateHopfAlgebra R (n + 1) →ₐ[R] coordinateHopfAlgebra R (n + 1))))) :=
  fppfHomogeneousQuotientCongr_hom_app_projection _ _ _ _ A g

/-- *Duality of schemes representing weight parabolic quotients.* For weights {lean}`w` and
{lean}`w'` with {lean}`w'` comparing at $`i` and $`j` as {lean}`w` compares at $`n - j` and
$`n - i`, schemes over $`\operatorname{Spec} R` representing $`\operatorname{GL}_{n+1}/P_w` and
$`\operatorname{GL}_{n+1}/P_{w'}` are isomorphic over $`\operatorname{Spec} R`. -/
theorem nonempty_iso_of_forall_lt_iff_rev {w w' : Fin (n + 1) → ℤ}
    (hw : ∀ i j, w' i < w' j ↔ w j.rev < w i.rev) {X Y : Over (Spec (CommRingCat.of R))}
    (eX : fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
      (weightParabolicDefiningHopfIdeal R w) ≅ CommAlgCat.pointsSheaf X)
    (eY : fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
      (weightParabolicDefiningHopfIdeal R w') ≅ CommAlgCat.pointsSheaf Y) :
    Nonempty (X ≅ Y) :=
  ⟨representedQuotientCongr (reverseInverseTransposeCoordinateIso R n) _ _
    (comapOfSurjective_reverseInverseTransposeCoordinateIso_weightParabolicDefiningHopfIdeal R hw)
    eX eY⟩

/-- *Dual partial flag varieties are isomorphic.* Schemes over $`\operatorname{Spec} R` representing
$`\operatorname{GL}_{n+1}/P_J` and $`\operatorname{GL}_{n+1}/P_{J^*}`, with
$`J^* = \{n - 1 - j \mid j \in J\}`, are isomorphic over $`\operatorname{Spec} R`. -/
theorem nonempty_iso_of_standardWeight_map_revPerm {J : Finset (Fin n)}
    {X Y : Over (Spec (CommRingCat.of R))}
    (eJ : fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
      (weightParabolicDefiningHopfIdeal R (standardWeight J)) ≅ CommAlgCat.pointsSheaf X)
    (eK : fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
      (weightParabolicDefiningHopfIdeal R (standardWeight (J.map Fin.revPerm.toEmbedding))) ≅
        CommAlgCat.pointsSheaf Y) :
    Nonempty (X ≅ Y) :=
  nonempty_iso_of_forall_lt_iff_rev (standardWeight_map_revPerm_lt_iff J) eJ eK

attribute [local instance] ModObj.regular

/-- *The two projective planes of $`\operatorname{GL}_3`.* Over an algebraically closed field
{lean}`k`, let {lean}`X` represent $`\operatorname{GL}_3/P_0`, the projective plane of planes in
$`k^3`, and {lean}`Y` represent $`\operatorname{GL}_3/P_1`, the projective plane of lines, each with
an action of $`\operatorname{GL}_3` for which the projection from $`\operatorname{GL}_3` is
equivariant. Then {lean}`X` and {lean}`Y` are isomorphic over $`\operatorname{Spec} k`, but no
isomorphism between them is $`\operatorname{GL}_3`-equivariant. -/
theorem nonempty_iso_and_not_exists_isModHom_iso_projectivePlanes {k : Type u} [Field k]
    [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
    (eJ : fppfHomogeneousQuotient (coordinateHopfAlgebra k 3)
      (weightParabolicDefiningHopfIdeal k (standardWeight ({0} : Finset (Fin 2)))) ≅
        CommAlgCat.pointsSheaf X)
    (eK : fppfHomogeneousQuotient (coordinateHopfAlgebra k 3)
      (weightParabolicDefiningHopfIdeal k (standardWeight ({1} : Finset (Fin 2)))) ≅
        CommAlgCat.pointsSheaf Y)
    [ModObj ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
      (Spec (CommRingCat.of k))) X]
    [ModObj ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
      (Spec (CommRingCat.of k))) Y]
    [IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
      (Spec (CommRingCat.of k))) (representedQuotientProjection _ _ eJ)]
    [IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
      (Spec (CommRingCat.of k))) (representedQuotientProjection _ _ eK)] :
    Nonempty (X ≅ Y) ∧
      ¬ ∃ e : X ≅ Y, IsModHom ((Spec (CommRingCat.of (coordinateHopfAlgebra k 3))).asOver
        (Spec (CommRingCat.of k))) e.hom := by
  have hrev : ({0} : Finset (Fin 2)).map Fin.revPerm.toEmbedding = {1} := by decide
  refine ⟨nonempty_iso_of_standardWeight_map_revPerm eJ (hrev ▸ eK), ?_⟩
  rw [exists_iso_isModHom_iff_eq_standardWeight eJ eK]
  decide

end TauCeti.GeneralLinear
