/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Transitive
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.ProjectiveLine.Basic
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import scripts.DocRoles

set_option doc.verso true

/-!
# The flag variety of $`\operatorname{SL}_2` is the projective line

Let $`B` be the upper-triangular closed subgroup scheme of $`\operatorname{SL}_2` over a field $`k`,
cut out by
{name (full := TauCeti.SpecialLinear.Borel.definingHopfIdeal)}`SpecialLinear.Borel.definingHopfIdeal`
applied to $`k`. In the standard representation $`k^2`, the subgroup $`B` is the scheme-theoretic
stabilizer of the line $`k e_0` spanned by the first standard basis vector, and the rational points
of $`\operatorname{SL}_2` carry this line onto every line of $`k^2`: a nonzero vector $`v` is the
first column of a determinant-one matrix.

Over an algebraically closed field the projective orbit scheme of $`[e_0]` therefore represents the
homogeneous quotient $`\operatorname{SL}_2/B` and is the whole projective line
$`\mathbb{P}^1 = P(k^2)`
({forward (full := TauCeti.SpecialLinear.Borel.isIso_projectiveOrbitι_single)}`SpecialLinear.Borel.isIso_projectiveOrbitι_single`),
so $`\operatorname{SL}_2/B` is isomorphic, as an fppf sheaf, to the sheaf of points of
$`\mathbb{P}^1`
({forward (full := TauCeti.SpecialLinear.Borel.fppfHomogeneousQuotientIsoProjectiveLine)}`SpecialLinear.Borel.fppfHomogeneousQuotientIsoProjectiveLine`).
In particular $`\operatorname{SL}_2/B` is proper over $`k`. The general properness criteria apply to
$`\operatorname{SL}_2`: a closed subgroup $`H` has proper homogeneous quotient
$`\operatorname{SL}_2/H` exactly when $`H` contains a Borel subgroup
({name (full := TauCeti.HopfIdeal.isProper_projectiveOrbitToSpec_iff_exists_le_isBorelOverAlgClosed)}`HopfIdeal.isProper_projectiveOrbitToSpec_iff_exists_le_isBorelOverAlgClosed`),
and a smooth $`H` has proper homogeneous quotient exactly when it is parabolic
({name (full := TauCeti.HopfIdeal.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed)}`HopfIdeal.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed`).
In characteristic zero the smoothness hypothesis is not needed
({forward (full := TauCeti.SpecialLinear.Borel.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero)}`SpecialLinear.Borel.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero`).

## Main declarations

All declarations below are in the TauCeti.SpecialLinear.Borel namespace.

* {forward (full := TauCeti.SpecialLinear.Borel.stabilizerHopfIdeal_span_single_eq_definingHopfIdeal)}`stabilizerHopfIdeal_span_single_eq_definingHopfIdeal`:
  $`B` is the stabilizer of the line $`k e_0`.
* {forward (full := TauCeti.SpecialLinear.Borel.exists_span_basePointsRepresentation_single_eq)}`exists_span_basePointsRepresentation_single_eq`:
  the rational points of $`\operatorname{SL}_2` act transitively on the lines of $`k^2`.
* {forward (full := TauCeti.SpecialLinear.Borel.fppfHomogeneousQuotientIsoProjectiveOrbitPoints)}`fppfHomogeneousQuotientIsoProjectiveOrbitPoints`:
  $`\operatorname{SL}_2/B` is represented by the orbit scheme of $`[e_0]`.
* {forward (full := TauCeti.SpecialLinear.Borel.isIso_projectiveOrbitι_single)}`isIso_projectiveOrbitι_single`:
  that orbit scheme is the whole projective line.
* {forward (full := TauCeti.SpecialLinear.Borel.fppfHomogeneousQuotientIsoProjectiveLine)}`fppfHomogeneousQuotientIsoProjectiveLine`:
  $`\operatorname{SL}_2/B` is the projective line $`\mathbb{P}(k^2)`, with
  {forward (full := TauCeti.SpecialLinear.Borel.fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveLine_hom)}`fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveLine_hom`
  describing it on cosets.
* {forward (full := TauCeti.SpecialLinear.Borel.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero)}`isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero`:
  in characteristic zero, a closed subgroup $`H` of $`\operatorname{SL}_2` has proper homogeneous
  quotient exactly when it is parabolic.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Theorem 17.16 and Example 17.19.
* J. E. Humphreys, _Linear Algebraic Groups_, GTM 21, §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry Module
open scoped Matrix

namespace TauCeti.SpecialLinear.Borel

universe u

attribute [local instance] SpecialLinear.standardComodule

section Field

variable (k : Type u) [Field k]

/-- *The standard Borel subgroup of $`\operatorname{SL}_2` is the stabilizer of a line.* The
upper-triangular subgroup $`B` of $`\operatorname{SL}_2` is the scheme-theoretic stabilizer of the
line $`k e_0` of the standard representation $`k^2`. -/
theorem stabilizerHopfIdeal_span_single_eq_definingHopfIdeal :
    (k ∙ (Pi.single 0 1 : Fin 2 → k)).stabilizerHopfIdeal
        (SpecialLinear.coordinateHopfAlgebra k 2) = definingHopfIdeal k := by
  have hspan : (k ∙ (Pi.single 0 1 : Fin 2 → k)) =
      Submodule.span k (Pi.basisFun k (Fin 2) '' {0}) := by
    rw [Set.image_singleton, Pi.basisFun_apply]
  -- The only coefficient joining the complement of `{0}` to `{0}` is the lower-left coordinate.
  have hcoeff : Comodule.coefficientMatrix (C := SpecialLinear.coordinateHopfAlgebra k 2)
      (Pi.basisFun k (Fin 2)) 1 0 = lowerLeftCoordinate k := by
    rw [SpecialLinear.coefficientMatrix_basisFun, Matrix.map_apply,
      GeneralLinear.genericMatrix_apply, lowerLeftCoordinate_def,
      GeneralLinear.Borel.lowerLeftCoordinate_def]
  have hiff := (Pi.basisFun k (Fin 2)).stabilizerHopfIdeal_span_image_le_iff
    (H := SpecialLinear.coordinateHopfAlgebra k 2) {0}
  apply le_antisymm
  · rw [hspan, hiff]
    intro i hi j hj
    obtain rfl : i = 1 := by fin_cases i <;> simp_all
    obtain rfl : j = 0 := hj
    rw [hcoeff, ← HopfIdeal.mem_toIdeal, definingHopfIdeal_toIdeal]
    exact Ideal.mem_span_singleton_self _
  · rw [← HopfIdeal.toIdeal_le_toIdeal, definingHopfIdeal_toIdeal, Ideal.span_le,
      Set.singleton_subset_iff, SetLike.mem_coe, HopfIdeal.mem_toIdeal, ← hcoeff, hspan]
    exact (hiff _).mp le_rfl 1 (by simp) 0 rfl

/-- *$`\operatorname{SL}_2` acts transitively on the lines of $`k^2`.* Every nonzero vector
{lean}`v` spans the image of the line $`k e_0` under some rational point of $`\operatorname{SL}_2`:
indeed {lean}`v` is the first column of a determinant-one matrix. -/
theorem exists_span_basePointsRepresentation_single_eq (v : Fin 2 → k) (hv : v ≠ 0) :
    ∃ g : WithConv (SpecialLinear.coordinateHopfAlgebra k 2 →ₐ[k] k),
      k ∙ Comodule.basePointsRepresentation (Fin 2 → k) g (Pi.single 0 1) = k ∙ v := by
  obtain ⟨M, hM⟩ := TauCeti.exists_specialLinearGroup_smul_eq_of_ne_zero (by simp)
    (Pi.single_ne_zero_iff.mpr one_ne_zero) hv
  refine ⟨(SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm M, ?_⟩
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec] at hM
  rw [SpecialLinear.basePointsRepresentation_eq_mulVec, MulEquiv.apply_symm_apply, hM]

end Field

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k]

variable (k) in
/-- *$`\operatorname{SL}_2/B` is represented by the orbit of the line $`k e_0`.* Over an
algebraically closed field, the fppf homogeneous quotient of $`\operatorname{SL}_2` by its
upper-triangular subgroup is isomorphic to the sheaf of points of the projective orbit scheme of
$`[e_0]` in $`P(k^2)`. -/
noncomputable def fppfHomogeneousQuotientIsoProjectiveOrbitPoints :
    CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≅
      Comodule.projectiveOrbitPointsSheaf (H := SpecialLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0) :=
  eqToIso (by rw [stabilizerHopfIdeal_span_single_eq_definingHopfIdeal]) ≪≫
    Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints _
      (MultiplicativeGroup.isUnimodular_single k 0)

variable (k) in
/-- The representing isomorphism of $`\operatorname{SL}_2/B` restricts to the orbit map of $`[e_0]`
along the projection $`\operatorname{SL}_2 \longrightarrow \operatorname{SL}_2/B`. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≫ (fppfHomogeneousQuotientIsoProjectiveOrbitPoints k).hom.hom =
      Comodule.toProjectiveOrbitPoints (H := SpecialLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0) := by
  rw [fppfHomogeneousQuotientIsoProjectiveOrbitPoints,
    CommHopfAlgCat.fppfHomogeneousQuotientProjection_comp_eqToIso_trans_hom _
      (stabilizerHopfIdeal_span_single_eq_definingHopfIdeal k).symm,
    Comodule.fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoLineOrbitPoints_hom]

variable (k) in
/-- *The flag variety of $`\operatorname{SL}_2` is the projective line.* Over an algebraically
closed field, the projective orbit scheme of $`[e_0]`, which represents $`\operatorname{SL}_2/B`, is
all of $`\mathbb{P}^1 = P(k^2)`: its inclusion into projective space is an isomorphism. -/
theorem isIso_projectiveOrbitι_single :
    IsIso (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2)
      (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0)) :=
  Comodule.isIso_projectiveOrbitι_of_forall_exists_span_eq _ _
    (exists_span_basePointsRepresentation_single_eq k)

variable (k) in
/-- The orbit scheme of $`[e_0]`, which represents $`\operatorname{SL}_2/B`, is proper over
{lean}`k`. -/
theorem isProper_projectiveOrbitToSpec_single :
    IsProper (Comodule.projectiveOrbitToSpec (H := SpecialLinear.coordinateHopfAlgebra k 2)
      (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0)) :=
  Comodule.isProper_projectiveOrbitToSpec_of_forall_exists_span_eq _ _
    (exists_span_basePointsRepresentation_single_eq k)

variable (k) in
/-- *$`\operatorname{SL}_2/B` is the projective line.* Over an algebraically closed field, the
homogeneous quotient of $`\operatorname{SL}_2` by its upper-triangular subgroup is isomorphic, as an
fppf sheaf, to the sheaf of points of the projective line
$`\mathbb{P}(k^2) = \operatorname{Proj}(\operatorname{Sym}((k^2)^\vee))` of lines in $`k^2`. The
isomorphism sends the coset of a point $`g` to the line through its first column $`g e_0`. -/
noncomputable def fppfHomogeneousQuotientIsoProjectiveLine :
    CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≅
      CommAlgCat.pointsSheaf
        (Over.mk (SymmetricAlgebra.projToSpec k (Module.Dual k (Fin 2 → k)))) :=
  haveI := isIso_projectiveOrbitι_single k
  fppfHomogeneousQuotientIsoProjectiveOrbitPoints k ≪≫
    (CommAlgCat.pointsSheafFunctor k).mapIso
      (Over.isoMk (asIso (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2)
        (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0)))
        (Comodule.projectiveOrbitToSpec_def _ _).symm)

variable (k) in
/-- The isomorphism $`\operatorname{SL}_2/B \cong \mathbb{P}(k^2)` restricts along the projection
$`\operatorname{SL}_2 \longrightarrow \operatorname{SL}_2/B` to the orbit map of $`[e_0]` followed
by the inclusion of its orbit scheme: an $`A`-point $`g` of $`\operatorname{SL}_2` goes to the
$`A`-point
$`\operatorname{Spec} A \longrightarrow \operatorname{SL}_2 \longrightarrow \mathbb{P}(k^2)` of the
projective line given by the line through $`g e_0`. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveLine_hom :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (SpecialLinear.coordinateHopfAlgebra k 2)
        (definingHopfIdeal k) ≫ (fppfHomogeneousQuotientIsoProjectiveLine k).hom.hom =
      Comodule.toProjectiveOrbitPoints (H := SpecialLinear.coordinateHopfAlgebra k 2)
          (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0) ≫
        ((CommAlgCat.pointsSheafFunctor k).map
          (Over.homMk (Comodule.projectiveOrbitι (H := SpecialLinear.coordinateHopfAlgebra k 2)
            (Pi.single 0 1 : Fin 2 → k) (MultiplicativeGroup.isUnimodular_single k 0))
            (Comodule.projectiveOrbitToSpec_def _ _).symm)).hom := by
  rw [fppfHomogeneousQuotientIsoProjectiveLine, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc,
    fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom,
    Functor.mapIso_hom]
  -- The forward morphism of `Over.isoMk e w` is `Over.homMk e.hom w` by construction.
  rfl

variable {M : Type u} [AddCommGroup M] [Module k M]
  [Comodule k (SpecialLinear.coordinateHopfAlgebra k 2) M] [Module.Finite k M]

/-- *Proper is parabolic for $`\operatorname{SL}_2` in characteristic zero.* Over an algebraically
closed field of characteristic zero, a closed subgroup $`H` of $`\operatorname{SL}_2` has a proper
homogeneous quotient $`\operatorname{SL}_2/H` exactly when it is parabolic. Cartier's theorem
supplies the smoothness of $`H`. -/
theorem isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed_of_charZero [CharZero k]
    (I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k 2))
    {m : M} {hm : IsUnimodular k m}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient (SpecialLinear.coordinateHopfAlgebra k 2) I ≅
      Comodule.projectiveOrbitPointsSheaf (H := SpecialLinear.coordinateHopfAlgebra k 2) m hm) :
    IsProper (Comodule.projectiveOrbitToSpec (H := SpecialLinear.coordinateHopfAlgebra k 2)
        m hm) ↔
      HopfIdeal.IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2)) I :=
  HopfIdeal.isProper_projectiveOrbitToSpec_iff_isParabolicOverAlgClosed
    (G := FiniteTypeCommHopfAlgCat.of k (SpecialLinear.coordinateHopfAlgebra k 2))
    I (smoothCommHopfAlgProperty_of_charZero k _) e

end AlgClosed

end TauCeti.SpecialLinear.Borel
