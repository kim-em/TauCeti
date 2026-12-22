/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.Unitary.Special
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# Metric, orientation and kernel of the adjoint representations of $`U(n)`

The unitary group $`U(n)` acts on its Lie algebra $`\mathfrak{u}(n)` and on $`\mathfrak{su}(n)` by
conjugation, $`\operatorname{Ad}_U X = U X U^{\mathsf{H}}`
({name}`TauCeti.unitaryAdjointRepresentation`, {name}`TauCeti.specialUnitaryAdjointRepresentation`).
This file shows that these are representations by orientation-preserving isometries of the invariant
metric, and computes their kernel. These are the data that make the bundle
$`P \times_{\operatorname{Ad}} \mathfrak{su}(r)` associated with a principal bundle $`P` with
structure group $`\operatorname{PU}(r) = U(r) / U(1)` (which is $`\operatorname{PSU}(r)`) an
oriented Euclidean vector bundle of rank $`r^2 - 1`.

* *The metric.* $`\operatorname{Ad}_U` preserves the real trace form
  $`\langle X, Y \rangle = \operatorname{Re} \operatorname{tr}(X Y^{\mathsf{H}})`
  ({name}`LieSubalgebra.reTraceForm`), which is positive definite and on skew-Hermitian matrices
  equals $`-\operatorname{Re} \operatorname{tr}(X Y)`
  ({forward}`TauCeti.isIsometry_reTraceForm_unitaryAdjointRepresentation`,
  {forward}`TauCeti.isIsometry_reTraceForm_specialUnitaryAdjointRepresentation`, and for
  $`\operatorname{SU}(n)`
  {forward}`TauCeti.isIsometry_reTraceForm_specialUnitaryGroupAdjointRepresentation`). Its positive
  multiples, such as $`-tr(X Y) / (4\pi^2)`, are invariant as well.
* *The orientation.* $`\det \operatorname{Ad}_U = 1` on $`\mathfrak{u}(n)` and on
  $`\mathfrak{su}(n)` ({forward}`TauCeti.det_unitaryAdjointRepresentation`,
  {forward}`TauCeti.det_specialUnitaryAdjointRepresentation`), so by
  {name (scope := "Mathlib.LinearAlgebra.Orientation")}`Orientation.map_eq_iff_det_pos` the adjoint
  action preserves every orientation. The determinant of an isometry is $`\pm1`, and every
  $`U \in U(n)` is a square $`V^2` in $`U(n)` ({name}`Matrix.UnitaryGroup.isSquare`), so
  $`\det \operatorname{Ad}_U = (\det \operatorname{Ad}_V)^2 \ge 0`
  ({name}`TauCeti.BilinForm.IsIsometry.det_eq_one_of_isSquare`); this square root replaces the usual
  appeal to the connectedness of $`U(n)`. On $`\mathfrak{su}(n)` this makes $`\operatorname{Ad}` a
  homomorphism from $`U(n)` to $`\operatorname{SO}(\mathfrak{su}(n))` into the determinant-one
  isometries of the metric ({forward}`TauCeti.specialUnitaryAdjointHom`).
* *The kernel.* $`\operatorname{Ad}_U` is the identity on $`\mathfrak{su}(n)`, or on
  $`\mathfrak{u}(n)`, exactly when $`U` is a unit scalar $`c \cdot 1`
  ({forward}`TauCeti.ker_specialUnitaryAdjointRepresentation`,
  {forward}`TauCeti.ker_unitaryAdjointRepresentation`), because a matrix commuting with
  $`\mathfrak{su}(n)` is scalar
  ({name}`TauCeti.mem_range_scalar_of_forall_mem_specialUnitaryLieAlgebra_commute`). So the rotation
  representation descends to a faithful representation from $`\operatorname{PU}(n)` to
  $`\operatorname{SO}(\mathfrak{su}(n))` of the projective unitary group
  ({forward}`TauCeti.projectiveUnitaryAdjointHom`,
  {forward}`TauCeti.projectiveUnitaryAdjointHom_injective`).

## Main definitions

* {forward}`TauCeti.specialUnitaryAdjointHom`: $`\operatorname{Ad}`, a group homomorphism from
  $`U(n)` to $`\operatorname{SO}(\mathfrak{su}(n))`.
* {forward}`TauCeti.projectiveUnitaryAdjointHom`: $`\operatorname{Ad}`, a group homomorphism from
  $`\operatorname{PU}(n)` to $`\operatorname{SO}(\mathfrak{su}(n))`.

## References

* Brian C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition,
  Springer GTM 222, 2015, Chapter 3 (the adjoint representation of a matrix Lie group).
-/

public section

open Matrix Module

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The invariant metric -/

/-- *The adjoint action of $`U(n)` on $`\mathfrak{u}(n)` is by isometries* of the invariant metric
$`\langle X, Y \rangle = \operatorname{Re} \operatorname{tr}(X Y^{\mathsf{H}}) = -\operatorname{Re} \operatorname{tr}(X Y)`.
-/
theorem isIsometry_reTraceForm_unitaryAdjointRepresentation (U : unitaryGroup ι ℂ) :
    BilinForm.IsIsometry (unitaryLieAlgebra ι).reTraceForm (unitaryAdjointRepresentation ι U) :=
  BilinForm.isIsometry_iff.mpr fun X Y ↦ by
    simp only [LieSubalgebra.reTraceForm_apply, coe_unitaryAdjointRepresentation_apply,
      reTraceForm_eq_frobenius_real_inner, star_eq_conjTranspose,
      UnitaryGroup.frobenius_real_inner_conj]

/-- *The adjoint action of $`U(n)` on $`\mathfrak{su}(n)` is by isometries* of the invariant metric
$`\langle X, Y \rangle = \operatorname{Re} \operatorname{tr}(X Y^{\mathsf{H}}) = -\operatorname{Re} \operatorname{tr}(X Y)`.
-/
theorem isIsometry_reTraceForm_specialUnitaryAdjointRepresentation (U : unitaryGroup ι ℂ) :
    BilinForm.IsIsometry (specialUnitaryLieAlgebra ι).reTraceForm
      (specialUnitaryAdjointRepresentation ι U) :=
  BilinForm.isIsometry_iff.mpr fun X Y ↦ by
    simp only [LieSubalgebra.reTraceForm_apply, coe_specialUnitaryAdjointRepresentation_apply,
      reTraceForm_eq_frobenius_real_inner, star_eq_conjTranspose,
      UnitaryGroup.frobenius_real_inner_conj]

/-- *The adjoint action of $`\operatorname{SU}(n)` on $`\mathfrak{su}(n)` is by isometries* of the
invariant metric
$`\langle X, Y \rangle = \operatorname{Re} \operatorname{tr}(X Y^{\mathsf{H}}) = -\operatorname{Re} \operatorname{tr}(X Y)`.
-/
theorem isIsometry_reTraceForm_specialUnitaryGroupAdjointRepresentation
    (U : specialUnitaryGroup ι ℂ) :
    BilinForm.IsIsometry (specialUnitaryLieAlgebra ι).reTraceForm
      (specialUnitaryGroupAdjointRepresentation ι U) := by
  rw [specialUnitaryGroupAdjointRepresentation_apply]
  exact isIsometry_reTraceForm_specialUnitaryAdjointRepresentation _

/-! ### The orientation -/

/-- *The adjoint action of $`U(n)` on $`\mathfrak{u}(n)` has determinant $`1`*, so it preserves
every orientation of $`\mathfrak{u}(n)`
({name (scope := "Mathlib.LinearAlgebra.Orientation")}`Orientation.map_eq_iff_det_pos`). -/
theorem det_unitaryAdjointRepresentation (U : unitaryGroup ι ℂ) :
    LinearMap.det (unitaryAdjointRepresentation ι U) = 1 := by
  obtain ⟨V, rfl⟩ := UnitaryGroup.isSquare U
  exact (isIsometry_reTraceForm_unitaryAdjointRepresentation (V * V)).det_eq_one_of_isSquare
    (LinearMap.BilinForm.separatingLeft_of_anisotropic
      (unitaryLieAlgebra ι).posDef_reTraceForm.anisotropic) ⟨_, map_mul _ V V⟩

/-- *The adjoint action of $`U(n)` on $`\mathfrak{su}(n)` has determinant $`1`*, so it preserves
every orientation of $`\mathfrak{su}(n)`
({name (scope := "Mathlib.LinearAlgebra.Orientation")}`Orientation.map_eq_iff_det_pos`). -/
theorem det_specialUnitaryAdjointRepresentation (U : unitaryGroup ι ℂ) :
    LinearMap.det (specialUnitaryAdjointRepresentation ι U) = 1 := by
  obtain ⟨V, rfl⟩ := UnitaryGroup.isSquare U
  exact (isIsometry_reTraceForm_specialUnitaryAdjointRepresentation (V * V)).det_eq_one_of_isSquare
    (LinearMap.BilinForm.separatingLeft_of_anisotropic
      (specialUnitaryLieAlgebra ι).posDef_reTraceForm.anisotropic) ⟨_, map_mul _ V V⟩

variable (ι) in
/-- The *adjoint representation of $`U(n)` on $`\mathfrak{su}(n)` by rotations*:
$`\operatorname{Ad}_U` as an element of the special orthogonal group
$`\operatorname{SO}(\mathfrak{su}(n))` of the invariant metric
$`\langle X, Y \rangle = \operatorname{Re} \operatorname{tr}(X Y^{\mathsf{H}})`, the group of its
isometries of determinant $`1`. An associated bundle
$`P \times_{\operatorname{Ad}} \mathfrak{su}(n)` thus carries a metric and an orientation from those
of $`\mathfrak{su}(n)`. -/
noncomputable def specialUnitaryAdjointHom :
    unitaryGroup ι ℂ →*
      LinearMap.BilinForm.specialIsometryGroup (specialUnitaryLieAlgebra ι).reTraceForm :=
  ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ _).toMonoidHom.comp
    (specialUnitaryAdjointRepresentation ι).asGroupHom).codRestrict _ fun U ↦
    LinearMap.BilinForm.mem_specialIsometryGroup_iff.mpr
      ⟨LinearMap.BilinForm.mem_isometryGroup.mpr
        (isIsometry_reTraceForm_specialUnitaryAdjointRepresentation U),
        Units.ext <| (LinearEquiv.coe_det _).trans (det_specialUnitaryAdjointRepresentation U)⟩

/-- The rotation {lean}`specialUnitaryAdjointHom ι U` acts as $`\operatorname{Ad}_U`. -/
@[simp]
theorem specialUnitaryAdjointHom_apply (U : unitaryGroup ι ℂ) (X : specialUnitaryLieAlgebra ι) :
    (specialUnitaryAdjointHom ι U : specialUnitaryLieAlgebra ι ≃ₗ[ℝ] specialUnitaryLieAlgebra ι) X =
      specialUnitaryAdjointRepresentation ι U X :=
  (rfl)

/-! ### The kernel -/

/-- A unitary matrix commuting with every element of $`\mathfrak{su}(n)` is a unit scalar. -/
private theorem mem_range_scalarHom_of_forall_mul_mul_star_eq_self {U : unitaryGroup ι ℂ}
    (h : ∀ X ∈ specialUnitaryLieAlgebra ι, U * X * star (U : Matrix ι ι ℂ) = X) :
    U ∈ (UnitaryGroup.scalarHom ι ℂ).range := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
  obtain ⟨c, hc⟩ := mem_range_scalar_of_forall_mem_specialUnitaryLieAlgebra_commute fun X hX ↦
    ((commute_unitary_iff_star_right_conjugate U.property).mpr (h X hX)).symm
  exact UnitaryGroup.mem_range_scalarHom_iff.mpr ⟨c, hc.symm⟩

/-- *The kernel of the adjoint action on $`\mathfrak{su}(n)`* is the subgroup of unit scalars
$`c \cdot 1`: $`\operatorname{Ad}_U` is the identity of $`\mathfrak{su}(n)` exactly when $`U` is a
scalar matrix. -/
theorem ker_specialUnitaryAdjointRepresentation :
    (specialUnitaryAdjointRepresentation ι).ker = (UnitaryGroup.scalarHom ι ℂ).range := by
  ext U
  refine ⟨fun h ↦ mem_range_scalarHom_of_forall_mul_mul_star_eq_self fun X hX ↦ ?_,
    fun h ↦ LinearMap.ext fun X ↦ Subtype.ext ?_⟩
  · simpa using congrArg Subtype.val (LinearMap.congr_fun (MonoidHom.mem_ker.mp h) ⟨X, hX⟩)
  · simpa using UnitaryGroup.mul_mul_star_eq_self_of_mem_range_scalarHom h X

/-- *The kernel of the adjoint action on $`\mathfrak{u}(n)`* is the subgroup of unit scalars
$`c \cdot 1`. -/
theorem ker_unitaryAdjointRepresentation :
    (unitaryAdjointRepresentation ι).ker = (UnitaryGroup.scalarHom ι ℂ).range := by
  ext U
  refine ⟨fun h ↦ mem_range_scalarHom_of_forall_mul_mul_star_eq_self fun X hX ↦ ?_,
    fun h ↦ LinearMap.ext fun X ↦ Subtype.ext ?_⟩
  · simpa using congrArg Subtype.val
      (LinearMap.congr_fun (MonoidHom.mem_ker.mp h)
        ⟨X, specialUnitaryLieAlgebra_le_unitaryLieAlgebra ι hX⟩)
  · simpa using UnitaryGroup.mul_mul_star_eq_self_of_mem_range_scalarHom h X

/-- The kernel of the rotation representation from $`U(n)` to $`\operatorname{SO}(\mathfrak{su}(n))`
is the subgroup of unit scalars. -/
theorem ker_specialUnitaryAdjointHom :
    (specialUnitaryAdjointHom ι).ker = (UnitaryGroup.scalarHom ι ℂ).range := by
  rw [← ker_specialUnitaryAdjointRepresentation]
  ext U
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, LinearEquiv.ext_iff, LinearMap.ext_iff,
    specialUnitaryAdjointHom_apply, OneMemClass.coe_one, one_apply_eq_self]

/-! ### The projective unitary group -/

variable (ι) in
/-- The *adjoint representation of the projective unitary group*
$`\operatorname{PU}(n) = U(n) / U(1)` on $`\mathfrak{su}(n)`, by rotations: the rotation
representation {name}`TauCeti.specialUnitaryAdjointHom` descends to the quotient by the unit
scalars, its kernel. It is faithful ({forward}`TauCeti.projectiveUnitaryAdjointHom_injective`). -/
noncomputable def projectiveUnitaryAdjointHom :
    ProjectiveUnitaryGroup ι ℂ →*
      LinearMap.BilinForm.specialIsometryGroup (specialUnitaryLieAlgebra ι).reTraceForm :=
  QuotientGroup.lift _ (specialUnitaryAdjointHom ι) ker_specialUnitaryAdjointHom.ge

/-- The class of {lean}`U` in $`\operatorname{PU}(n)` acts on $`\mathfrak{su}(n)` as
$`\operatorname{Ad}_U`. -/
@[simp]
theorem projectiveUnitaryAdjointHom_mk (U : unitaryGroup ι ℂ) :
    projectiveUnitaryAdjointHom ι U = specialUnitaryAdjointHom ι U :=
  (rfl)

/-- *The adjoint action of $`\operatorname{PU}(n)` on $`\mathfrak{su}(n)` is faithful.* -/
theorem projectiveUnitaryAdjointHom_injective :
    Function.Injective (projectiveUnitaryAdjointHom ι) :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr ker_specialUnitaryAdjointHom.symm

end TauCeti
