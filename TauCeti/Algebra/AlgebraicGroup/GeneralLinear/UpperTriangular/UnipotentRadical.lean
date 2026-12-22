/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Radical
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The unipotent radical of the upper-triangular group

The standard upper-triangular group is the dynamic parabolic for the injective weights
$`i \mapsto n - 1 - i`. Its weight-unipotent subgroup consists exactly of upper-unitriangular
matrices. Specializing the weight-parabolic calculation therefore identifies this subgroup with
the unipotent radical of the upper-triangular affine group.

## Main declaration

* {forward}`TauCeti.GeneralLinear.UpperTriangular.mem_upperUnitriangularPointsSubgroup_iff`:
  the relative weight-unipotent ideal cuts out exactly the existing upper-unitriangular matrix
  group over every commutative value algebra.
* {forward}`TauCeti.GeneralLinear.UpperTriangular.unipotentRadicalDefiningIdeal_finiteTypeCoordinateHopfAlgebra`:
  the relative upper-unitriangular Hopf ideal is the unipotent-radical defining ideal.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Chapters 13 and 17.
* T. A. Springer, _Linear Algebraic Groups_, Sections 6.2--6.3.
-/

public section

open CategoryTheory

namespace TauCeti.GeneralLinear.UpperTriangular

universe u v

noncomputable section

/-- The relative weight-unipotent ideal cuts out exactly the existing upper-unitriangular
matrix group, compatibly with the upper-triangular inclusion into $`\operatorname{GL}_n`. -/
@[simp↓ high]
theorem mem_upperUnitriangularPointsSubgroup_iff
    (R : Type u) [CommRing R] (n : ℕ) {A : Type v} [CommRing A] [Algebra R A]
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    f ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R n)
        (GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal R (weights n))
        (CommAlgCat.of R A) ↔
      (pointsMulEquiv (R := R) (n := n) (A := A) f : GL (Fin n) A) ∈
        upperUnitriangularGroup (Fin n) A := by
  rw [GeneralLinear.Dynamic.mem_weightUnipotentInParabolicPointsSubgroup_iff,
    GeneralLinear.mem_weightUnipotentDefiningPointsSubgroup_iff,
    UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def,
    GeneralLinear.pointsMulEquiv_apply, pointsMulEquiv_coe]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hji
      have hne : i ≠ j := fun h ↦ hji.ne h.symm
      have hw : weights n i ≤ weights n j :=
        (weights_lt_weights_iff n i j).mpr hji |>.le
      simpa [Matrix.one_apply, hne] using h i j hw
    · intro i
      simpa using h i i le_rfl
  · rintro ⟨htri, hdiag⟩ i j hij
    rcases hij.eq_or_lt with hij | hij
    · have : i = j := weights_injective n hij
      subst j
      simpa using hdiag i
    · have hji : j < i := (weights_lt_weights_iff n i j).mp hij
      simpa [Matrix.one_apply, hji.ne'] using htri hji

/-- *The unipotent radical of the standard upper-triangular group is its
upper-unitriangular subgroup.* The relative ideal is identified pointwise by
{name}`mem_upperUnitriangularPointsSubgroup_iff`. This is the weight-parabolic case
{name}`unipotentRadicalDefiningIdeal_weightParabolicFiniteTypeCoordinateHopfAlgebra` at the weights
{lean}`weights n`. -/
theorem unipotentRadicalDefiningIdeal_finiteTypeCoordinateHopfAlgebra
    (k : Type u) [Field k] (n : ℕ) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (finiteTypeCoordinateHopfAlgebra k n) =
      GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal k (weights n) :=
  unipotentRadicalDefiningIdeal_weightParabolicFiniteTypeCoordinateHopfAlgebra k (weights n)

end

end TauCeti.GeneralLinear.UpperTriangular
