/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Congruence.Basic
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import scripts.DocRoles

set_option doc.verso true

/-!
# The Borel subgroup of $`\operatorname{SO}_l` transported from $`\operatorname{SO}_l^J`

Let $`R` be a commutative ring in which $`2` is invertible and which contains a square root $`i` of
$`-1`. The congruence isomorphism $`O(\operatorname{SO}_l^J) \cong O(\operatorname{SO}_l)`
({name}`TauCeti.AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraIsoSpecialOrthogonal`) identifies
the antidiagonal model $`\operatorname{SO}_l^J` with the special orthogonal group
$`\operatorname{SO}_l` of the identity form (the namespace TauCeti.SpecialOrthogonal); inside
$`\operatorname{GL}_l` it is conjugation by the congruence matrix $`P`. This file transports the
Borel statements for the upper triangular subgroup of $`\operatorname{SO}_l^J`
({name}`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.orthogonalHopfIdeal`) along it, giving
a Borel subgroup of $`\operatorname{SO}_l` over $`R`: the subgroup of points $`M` with $`P^{-1} M P`
upper triangular.

## Main declarations

In the namespace TauCeti.AntidiagonalSpecialOrthogonal:

* {forward (full := TauCeti.AntidiagonalSpecialOrthogonal.specialOrthogonalBorelHopfIdeal)}`specialOrthogonalBorelHopfIdeal`:
  the Hopf ideal of $`O(\operatorname{SO}_l)` cutting out the image of the upper triangular subgroup
  of $`\operatorname{SO}_l^J`.
* {forward (full := TauCeti.AntidiagonalSpecialOrthogonal.mem_quotientPointsSubgroup_specialOrthogonalBorelHopfIdeal_iff)}`mem_quotientPointsSubgroup_specialOrthogonalBorelHopfIdeal_iff`:
  a point of $`\operatorname{SO}_l` with matrix $`M` lies in it exactly when $`P^{-1} M P` is upper
  triangular.
* {forward (full := TauCeti.AntidiagonalSpecialOrthogonal.isBorelOver_specialOrthogonalBorelHopfIdeal)}`isBorelOver_specialOrthogonalBorelHopfIdeal`:
  it is a Borel subgroup of $`\operatorname{SO}_l` over every commutative ring containing $`1/2` and
  a square root of $`-1`.
* {forward (full := TauCeti.AntidiagonalSpecialOrthogonal.isBorel_specialOrthogonalBorelHopfIdeal)}`isBorel_specialOrthogonalBorelHopfIdeal`:
  the same over fields.
* {forward (full := TauCeti.AntidiagonalSpecialOrthogonal.isBorelOverAlgClosed_specialOrthogonal_iff_exists_eq_conjugate)}`isBorelOverAlgClosed_specialOrthogonal_iff_exists_eq_conjugate`:
  over an algebraically closed field of characteristic not two, the Borel subgroups of
  $`\operatorname{SO}_l` are exactly its conjugates.

That any two Borel subgroups of $`\operatorname{SO}_l` are conjugate is the general
{name}`TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_conjugate_eq`; the conjugate characterization
specializes
{name}`TauCeti.HopfIdeal.IsBorelOverAlgClosed.isBorelOverAlgClosed_iff_exists_eq_conjugate`.

## References

* A. Borel, _Linear Algebraic Groups_, 2nd ed. (1991), Theorem 11.1.
* J. S. Milne, _Algebraic Groups_ (2017), 2.10, for groups preserving a constant bilinear form.
* The argument follows the symplectic case in
  {module -checked}`TauCeti.Algebra.AlgebraicGroup.Symplectic.Pinning.Congruence`.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u v

section Ring

variable {R : Type u} [CommRing R] [Invertible (2 : R)] (l : ℕ) {i : R}

/-- *The transported Borel subgroup of $`\operatorname{SO}_l`.* Over a ring containing $`1/2` and a
square root {lean}`i` of $`-1`, the Hopf ideal of $`O(\operatorname{SO}_l)` obtained by pulling the
upper triangular Hopf ideal of $`O(\operatorname{SO}_l^J)` back along the inverse of the congruence
isomorphism $`O(\operatorname{SO}_l^J) \cong O(\operatorname{SO}_l)`. -/
noncomputable def specialOrthogonalBorelHopfIdeal (hi : i * i = -1) :
    HopfIdeal R (SpecialOrthogonal.coordinateHopfAlgebra R l) :=
  (UpperTriangular.orthogonalHopfIdeal R l).comapOfSurjective
    (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).inv.hom
    (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).inv).2

/-- The transported Borel subgroup is the pullback of the upper triangular subgroup of
$`\operatorname{SO}_l^J` along the inverse of the congruence isomorphism. -/
theorem specialOrthogonalBorelHopfIdeal_def (hi : i * i = -1) :
    specialOrthogonalBorelHopfIdeal l hi =
      (UpperTriangular.orthogonalHopfIdeal R l).comapOfSurjective
        (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).inv.hom
        (ConcreteCategory.bijective_of_isIso
          (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).inv).2 :=
  (rfl)

/-- Pulling the transported Borel subgroup of $`\operatorname{SO}_l` back along the congruence
isomorphism recovers the upper triangular subgroup of $`\operatorname{SO}_l^J`. -/
@[simp]
theorem comapOfSurjective_specialOrthogonalBorelHopfIdeal (hi : i * i = -1) :
    (specialOrthogonalBorelHopfIdeal l hi).comapOfSurjective
        (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).hom.hom
        (ConcreteCategory.bijective_of_isIso
          (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).hom).2 =
      UpperTriangular.orthogonalHopfIdeal R l :=
  CommHopfAlgCat.comapOfSurjective_inv_hom _ _

/-- *The transported Borel subgroup on points.* A point of $`\operatorname{SO}_l` with matrix $`M`
lies in the transported Borel subgroup exactly when $`P^{-1} M P`, with the congruence matrix $`P`
read in {lean}`A`, is upper triangular. -/
theorem mem_quotientPointsSubgroup_specialOrthogonalBorelHopfIdeal_iff (hi : i * i = -1)
    (A : Type v) [CommRing A] [Algebra R A]
    (f : HopfAlgebra.points (R := R) (H := SpecialOrthogonal.coordinateHopfAlgebra R l)
      (CommAlgCat.of R A)) :
    f ∈ CommHopfAlgCat.quotientPointsSubgroup (SpecialOrthogonal.coordinateHopfAlgebra R l)
        (specialOrthogonalBorelHopfIdeal l hi) (CommAlgCat.of R A) ↔
      GeneralLinearGroup.map (algebraMap R A) (congrUnit l hi)⁻¹ *
          GeneralLinear.pointsMulEquiv l
            ((CommHopfAlgCat.Hom.mapPointsFunctor (SpecialOrthogonal.coordinateMap R l)).app
              (CommAlgCat.of R A) f) *
          (GeneralLinearGroup.map (algebraMap R A) (congrUnit l hi)⁻¹)⁻¹ ∈
        upperTriangularGroup (Fin l) A := by
  set e := coordinateHopfAlgebraIsoSpecialOrthogonal l hi
  -- Every point of `SO_l` is the image of a point of `SO_l^J` along the congruence isomorphism.
  obtain ⟨g, rfl⟩ : ∃ g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R l)
      (CommAlgCat.of R A),
      (CommHopfAlgCat.Hom.mapPointsFunctor e.inv).app (CommAlgCat.of R A) g = f :=
    (CommHopfAlgCat.mapPointsFunctor_app_bijective_of_isIso e.inv (CommAlgCat.of R A)).2 f
  refine (BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff e.inv.hom _ _ _
    g).trans ?_
  have h := pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraIsoSpecialOrthogonal_hom l hi
    (CommAlgCat.of R A) ((CommHopfAlgCat.Hom.mapPointsFunctor e.inv).app (CommAlgCat.of R A) g)
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, e.hom_inv_id,
    ← CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply (coordinateMap R l),
    Category.comp_id] at h
  rw [UpperTriangular.mem_quotientPointsSubgroup_orthogonalHopfIdeal_iff, ← h,
    mapPointsFunctor_coordinateMap_app, pointsMulEquiv_coe]

variable (R) in
/-- *$`\operatorname{SO}_l` has a Borel subgroup over every commutative ring containing $`1/2` and a
square root of $`-1`*: the image of the upper triangular subgroup of $`\operatorname{SO}_l^J` under
the congruence isomorphism. -/
theorem isBorelOver_specialOrthogonalBorelHopfIdeal (hi : i * i = -1) :
    HopfIdeal.IsBorelOver R (SpecialOrthogonal.coordinateHopfAlgebra R l)
      (specialOrthogonalBorelHopfIdeal l hi) :=
  (UpperTriangular.isBorelOver_orthogonalHopfIdeal R l).comapOfIso
    (coordinateHopfAlgebraIsoSpecialOrthogonal l hi).symm

end Ring

section Field

variable {k : Type u} [Field k] [Invertible (2 : k)] (l : ℕ) {i : k}

/-- The congruence isomorphism $`O(\operatorname{SO}_l^J) \cong O(\operatorname{SO}_l)` as an
isomorphism of finite-type commutative Hopf algebras. -/
private noncomputable def isoSpecialOrthogonal (hi : i * i = -1) :
    FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k l) ≅
      FiniteTypeCommHopfAlgCat.of k (SpecialOrthogonal.coordinateHopfAlgebra k l) :=
  ObjectProperty.isoMk _ (coordinateHopfAlgebraIsoSpecialOrthogonal l hi)

/-- *$`\operatorname{SO}_l` has a Borel subgroup over every field of characteristic not two
containing a square root of $`-1`*: the image of the upper triangular subgroup of
$`\operatorname{SO}_l^J`. -/
theorem isBorel_specialOrthogonalBorelHopfIdeal (hi : i * i = -1) :
    HopfIdeal.IsBorel k (SpecialOrthogonal.coordinateHopfAlgebra k l)
      (specialOrthogonalBorelHopfIdeal l hi) :=
  (isBorelOver_specialOrthogonalBorelHopfIdeal k l hi).isBorel

/-- *The transported Borel subgroup of $`\operatorname{SO}_l` is a Borel subgroup over an
algebraically closed field of characteristic not two.* -/
theorem isBorelOverAlgClosed_specialOrthogonalBorelHopfIdeal [IsAlgClosed k] (hi : i * i = -1) :
    HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (SpecialOrthogonal.coordinateHopfAlgebra k l))
      (specialOrthogonalBorelHopfIdeal l hi) :=
  (UpperTriangular.isBorelOverAlgClosed_orthogonalHopfIdeal k l).comapOfIso
    (isoSpecialOrthogonal l hi).symm

/-- *The Borel subgroups of $`\operatorname{SO}_l` over an algebraically closed field of
characteristic not two are exactly the conjugates of the transported upper triangular subgroup* by
rational points of $`\operatorname{SO}_l`. -/
theorem isBorelOverAlgClosed_specialOrthogonal_iff_exists_eq_conjugate [IsAlgClosed k]
    (hi : i * i = -1) (I : HopfIdeal k (SpecialOrthogonal.coordinateHopfAlgebra k l)) :
    HopfIdeal.IsBorelOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.of k (SpecialOrthogonal.coordinateHopfAlgebra k l)) I ↔
      ∃ g : WithConv (SpecialOrthogonal.coordinateHopfAlgebra k l →ₐ[k] k),
        I = (specialOrthogonalBorelHopfIdeal l hi).conjugate g :=
  HopfIdeal.IsBorelOverAlgClosed.isBorelOverAlgClosed_iff_exists_eq_conjugate
    (isBorelOverAlgClosed_specialOrthogonalBorelHopfIdeal l hi) I

end Field

end TauCeti.AntidiagonalSpecialOrthogonal
