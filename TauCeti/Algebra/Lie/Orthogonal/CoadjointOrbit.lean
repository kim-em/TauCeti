/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.Algebra.Lie.Orthogonal.Basic
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares
import scripts.DocRoles

set_option doc.verso true

/-!
# The coadjoint orbits of the rotation group $`\operatorname{SO}(3)`

The orthogonal group $`O(n)` = {name}`Matrix.orthogonalGroup` of $`n` and $`R` acts on its Lie
algebra $`\operatorname{so}(n)` = {name}`LieAlgebra.Orthogonal.so` of $`n` and $`R` of
skew-symmetric matrices by conjugation,
$`\operatorname{Ad}_g A = g A g^{-1} = g A g^{T}`
({forward}`TauCeti.orthogonalAdjointRepresentation`), by Lie algebra automorphisms
({forward}`TauCeti.orthogonalAdjointRepresentation_lie`). The coadjoint action is its dual,
$`(\operatorname{Ad}^*_g \nu)(A) = \nu(\operatorname{Ad}_{g^{-1}} A)`
({forward}`TauCeti.orthogonalCoadjointRepresentation`), as for the coadjoint representation of a Lie
group. Both restrict to the special orthogonal group $`\operatorname{SO}(n)` =
{name}`Matrix.specialOrthogonalGroup` of $`n` and $`R`
({forward}`TauCeti.specialOrthogonalAdjointRepresentation`,
{forward}`TauCeti.specialOrthogonalCoadjointRepresentation`).

For $`n = 3`, identify $`\operatorname{so}(3)` with $`R^3` by the hat map $`u \mapsto \hat{u}`
({name}`TauCeti.soThreeEquiv`) and $`\operatorname{so}(3)^*` with $`R^3` by the dot product,
$`\nu_m(\hat{u}) = m \cdot u` ({name}`TauCeti.soThreeDualEquiv`). A rotation conjugates
{forward_lean}`û` to $`(g u)^{\wedge}` ({name}`TauCeti.mul_crossProductMatrix_mul_transpose`), so in
these coordinates both actions are the standard action of $`\operatorname{SO}(3)` on $`R^3`:

$`\operatorname{Ad}_g \hat{u} = (g u)^{\wedge}`, $`\operatorname{Ad}^*_g \nu_m = \nu_{g m}`

({forward}`TauCeti.specialOrthogonalAdjointRepresentation_soThreeEquiv`,
{forward}`TauCeti.specialOrthogonalCoadjointRepresentation_soThreeDualEquiv`). Hence the coadjoint
stabilizer of $`\nu_m` is the group of rotations fixing $`m`
({forward}`TauCeti.mem_stabilizer_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv_iff`).

Over $`\mathbb{R}`, rotations preserve the dot product, and they act transitively on each sphere
about the origin ({name}`Matrix.exists_mem_specialOrthogonalGroup_mulVec_eq`). So *the coadjoint
orbit of $`\operatorname{SO}(3)` through $`\nu_m` is the sphere of radius $`\sqrt{m \cdot m}`*:

$`\{\operatorname{Ad}^*_g \nu_m \mid g \in \operatorname{SO}(3)\} = \{\nu_p \mid p \cdot p = m \cdot m\}`

({forward}`TauCeti.range_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv`). For $`m = 0`
this is the single point $`0`. The infinitesimal counterparts, the coadjoint action
$`[\hat{\xi}, \nu_m] = \nu_{\xi \times m}` of $`\operatorname{so}(3)` and the tangent plane
$`m^{\perp}` of the orbit, are in {module}`TauCeti.Algebra.Lie.Orthogonal.CrossProduct`, and the
Kirillov–Kostant–Souriau form of these spheres is in
{module -checked}`TauCeti.Geometry.Symplectic.Coadjoint.Sphere`.

## Main definitions

* {forward}`TauCeti.orthogonalAdjointRepresentation`,
  {forward}`TauCeti.orthogonalCoadjointRepresentation`: the adjoint and coadjoint representations of
  $`O(n)`.
* {forward}`TauCeti.specialOrthogonalAdjointRepresentation`,
  {forward}`TauCeti.specialOrthogonalCoadjointRepresentation`: their restrictions to
  $`\operatorname{SO}(n)`.

## Main results

* {forward}`TauCeti.orthogonalAdjointRepresentation_lie`,
  {forward}`TauCeti.specialOrthogonalAdjointRepresentation_lie`: the adjoint action is by Lie
  algebra automorphisms.
* {forward}`TauCeti.specialOrthogonalAdjointRepresentation_soThreeEquiv`,
  {forward}`TauCeti.specialOrthogonalCoadjointRepresentation_soThreeDualEquiv`: for
  $`\operatorname{SO}(3)` both actions are the rotation of $`R^3`.
* {forward}`TauCeti.isInvariantForm_specialOrthogonalAdjointRepresentation_soThreeForm`: the dot
  product on $`\operatorname{so}(3)` is invariant under the adjoint action of
  $`\operatorname{SO}(3)`.
* {forward}`TauCeti.mem_stabilizer_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv_iff`:
  the coadjoint stabilizer of $`\nu_m` consists of the rotations fixing $`m`.
* {forward}`TauCeti.soThreeDualEquiv_mem_range_specialOrthogonalCoadjointRepresentation_iff`,
  {forward}`TauCeti.range_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv`: the coadjoint
  orbits of $`\operatorname{SO}(3)` are the spheres about the origin.

## References

* J. E. Marsden and T. S. Ratiu, _Introduction to Mechanics and Symmetry_, second edition, Texts in
  Applied Mathematics 17, Springer, 1999, Section 14.2 (the coadjoint orbits of
  $`\operatorname{SO}(3)`).
* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

open Matrix Module LieAlgebra.Orthogonal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-! ### The adjoint and coadjoint representations of $`O(n)` and $`\operatorname{SO}(n)` -/

variable (n R) in
/-- The *adjoint representation* of the orthogonal group $`O(n)` on its Lie algebra
$`\operatorname{so}(n)` of skew-symmetric matrices, by conjugation
$`\operatorname{Ad}_g A = g A g^{-1} = g A g^{T}`. -/
def orthogonalAdjointRepresentation : Representation R (orthogonalGroup n R) (so n R) where
  toFun g :=
    { toFun A :=
        ⟨(g : Matrix n n R) * A * (g : Matrix n n R)ᵀ, mul_mul_transpose_mem_so _ A.property⟩
      map_add' A B := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' c A := Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun A ↦ Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun A ↦ Subtype.ext (by simp [Matrix.mul_assoc])

@[simp]
theorem coe_orthogonalAdjointRepresentation_apply (g : orthogonalGroup n R) (A : so n R) :
    (orthogonalAdjointRepresentation n R g A : Matrix n n R) =
      (g : Matrix n n R) * A * (g : Matrix n n R)ᵀ :=
  (rfl)

/-- *The adjoint action is by Lie algebra automorphisms*:
$`\operatorname{Ad}_g [A, B] = [\operatorname{Ad}_g A, \operatorname{Ad}_g B]`. -/
theorem orthogonalAdjointRepresentation_lie (g : orthogonalGroup n R) (A B : so n R) :
    orthogonalAdjointRepresentation n R g ⁅A, B⁆ =
      ⁅orthogonalAdjointRepresentation n R g A, orthogonalAdjointRepresentation n R g B⁆ := by
  have hg : (g : Matrix n n R)ᵀ * g = 1 := (mem_orthogonalGroup_iff' _ _).1 g.property
  apply Subtype.ext
  simp only [coe_orthogonalAdjointRepresentation_apply, LieSubalgebra.coe_bracket,
    Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (g : Matrix n n R)ᵀ, hg, Matrix.one_mul]

variable (n R) in
/-- The *coadjoint representation* of $`O(n)` on the dual of $`\operatorname{so}(n)`,
$`(\operatorname{Ad}^*_g \nu)(A) = \nu(\operatorname{Ad}_{g^{-1}} A)`, the dual of the adjoint
representation. -/
def orthogonalCoadjointRepresentation :
    Representation R (orthogonalGroup n R) (Dual R (so n R)) :=
  (orthogonalAdjointRepresentation n R).dual

@[simp]
theorem orthogonalCoadjointRepresentation_apply_apply (g : orthogonalGroup n R)
    (ν : Dual R (so n R)) (A : so n R) :
    orthogonalCoadjointRepresentation n R g ν A = ν (orthogonalAdjointRepresentation n R g⁻¹ A) :=
  (rfl)

variable (n R) in
/-- The *adjoint representation* of the special orthogonal group $`\operatorname{SO}(n)` on
$`\operatorname{so}(n)`, the restriction of {name}`TauCeti.orthogonalAdjointRepresentation` to
$`\operatorname{SO}(n) \le O(n)`. -/
def specialOrthogonalAdjointRepresentation :
    Representation R (specialOrthogonalGroup n R) (so n R) :=
  (orthogonalAdjointRepresentation n R).comp specialOrthogonalGroup.toOrthogonalGroup

theorem specialOrthogonalAdjointRepresentation_apply (g : specialOrthogonalGroup n R) :
    specialOrthogonalAdjointRepresentation n R g =
      orthogonalAdjointRepresentation n R (specialOrthogonalGroup.toOrthogonalGroup g) :=
  (rfl)

@[simp]
theorem coe_specialOrthogonalAdjointRepresentation_apply (g : specialOrthogonalGroup n R)
    (A : so n R) :
    (specialOrthogonalAdjointRepresentation n R g A : Matrix n n R) =
      (g : Matrix n n R) * A * (g : Matrix n n R)ᵀ := by
  simp [specialOrthogonalAdjointRepresentation_apply]

/-- *The adjoint action of $`\operatorname{SO}(n)` is by Lie algebra automorphisms*:
$`\operatorname{Ad}_g [A, B] = [\operatorname{Ad}_g A, \operatorname{Ad}_g B]`. -/
theorem specialOrthogonalAdjointRepresentation_lie (g : specialOrthogonalGroup n R)
    (A B : so n R) :
    specialOrthogonalAdjointRepresentation n R g ⁅A, B⁆ =
      ⁅specialOrthogonalAdjointRepresentation n R g A,
        specialOrthogonalAdjointRepresentation n R g B⁆ := by
  simp only [specialOrthogonalAdjointRepresentation_apply, orthogonalAdjointRepresentation_lie]

variable (n R) in
/-- The *coadjoint representation* of $`\operatorname{SO}(n)` on the dual of
$`\operatorname{so}(n)`, the restriction of {name}`TauCeti.orthogonalCoadjointRepresentation` to
$`\operatorname{SO}(n) \le O(n)`. -/
def specialOrthogonalCoadjointRepresentation :
    Representation R (specialOrthogonalGroup n R) (Dual R (so n R)) :=
  (orthogonalCoadjointRepresentation n R).comp specialOrthogonalGroup.toOrthogonalGroup

theorem specialOrthogonalCoadjointRepresentation_apply (g : specialOrthogonalGroup n R) :
    specialOrthogonalCoadjointRepresentation n R g =
      orthogonalCoadjointRepresentation n R (specialOrthogonalGroup.toOrthogonalGroup g) :=
  (rfl)

@[simp]
theorem specialOrthogonalCoadjointRepresentation_apply_apply (g : specialOrthogonalGroup n R)
    (ν : Dual R (so n R)) (A : so n R) :
    specialOrthogonalCoadjointRepresentation n R g ν A =
      ν (specialOrthogonalAdjointRepresentation n R g⁻¹ A) := by
  simp [specialOrthogonalCoadjointRepresentation_apply,
    specialOrthogonalAdjointRepresentation_apply, orthogonalCoadjointRepresentation_apply_apply]

/-! ### $`\operatorname{SO}(3)` in the coordinates of the hat map -/

section Three

variable [NoZeroDivisors R] [NeZero (2 : R)]

/-- *The adjoint action of $`\operatorname{SO}(3)` is the rotation of $`R^3`*:
$`\operatorname{Ad}_g \hat{u} = (g u)^{\wedge}`. -/
@[simp]
theorem specialOrthogonalAdjointRepresentation_soThreeEquiv
    (g : specialOrthogonalGroup (Fin 3) R) (u : Fin 3 → R) :
    specialOrthogonalAdjointRepresentation (Fin 3) R g (soThreeEquiv R u) =
      soThreeEquiv R ((g : Matrix (Fin 3) (Fin 3) R) *ᵥ u) :=
  Subtype.ext (by
    rw [coe_specialOrthogonalAdjointRepresentation_apply, coe_soThreeEquiv, coe_soThreeEquiv,
      mul_crossProductMatrix_mul_transpose g.property])

/-- *The coadjoint action of $`\operatorname{SO}(3)` is the rotation of $`R^3`*:
$`\operatorname{Ad}^*_g \nu_m = \nu_{g m}`. -/
@[simp]
theorem specialOrthogonalCoadjointRepresentation_soThreeDualEquiv
    (g : specialOrthogonalGroup (Fin 3) R) (m : Fin 3 → R) :
    specialOrthogonalCoadjointRepresentation (Fin 3) R g (soThreeDualEquiv R m) =
      soThreeDualEquiv R ((g : Matrix (Fin 3) (Fin 3) R) *ᵥ m) := by
  refine LinearMap.ext fun A ↦ ?_
  obtain ⟨u, rfl⟩ := (soThreeEquiv R).surjective A
  simp [specialOrthogonalCoadjointRepresentation_apply_apply, dotProduct_mulVec, vecMul_transpose]

/-- *The dot product on $`\operatorname{so}(3)` is invariant under the adjoint action of
$`\operatorname{SO}(3)`*: rotations preserve the dot product, so
$`B(\operatorname{Ad}_g \hat{u}, \operatorname{Ad}_g \hat{v}) = (g u) \cdot (g v) = u \cdot v`. -/
theorem isInvariantForm_specialOrthogonalAdjointRepresentation_soThreeForm :
    TauCeti.Representation.IsInvariantForm (specialOrthogonalAdjointRepresentation (Fin 3) R)
      (soThreeForm R) := by
  refine TauCeti.Representation.isInvariantForm_iff.mpr fun g A C ↦ ?_
  obtain ⟨u, rfl⟩ := (soThreeEquiv R).surjective A
  obtain ⟨v, rfl⟩ := (soThreeEquiv R).surjective C
  simp only [specialOrthogonalAdjointRepresentation_soThreeEquiv, soThreeForm_apply_soThreeEquiv]
  exact mem_orthogonalGroup_iff_dotProduct_mulVec.mp g.property.1 u v

/-- *The coadjoint stabilizer of $`\nu_m` is the group of rotations fixing {lean}`m`.* -/
theorem mem_stabilizer_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv_iff
    {g : specialOrthogonalGroup (Fin 3) R} {m : Fin 3 → R} :
    g ∈ (specialOrthogonalCoadjointRepresentation (Fin 3) R).stabilizer (soThreeDualEquiv R m) ↔
      (g : Matrix (Fin 3) (Fin 3) R) *ᵥ m = m := by
  rw [Representation.mem_stabilizer, specialOrthogonalCoadjointRepresentation_soThreeDualEquiv,
    (soThreeDualEquiv R).injective.eq_iff]

end Three

/-! ### The coadjoint orbits of $`\operatorname{SO}(3)` are spheres -/

/-- *The coadjoint orbits of $`\operatorname{SO}(3)` are the spheres about the origin*: $`\nu_p`
lies in the orbit of $`\nu_m` exactly when {lean}`p ⬝ᵥ p = m ⬝ᵥ m`. -/
theorem soThreeDualEquiv_mem_range_specialOrthogonalCoadjointRepresentation_iff
    {m p : Fin 3 → ℝ} :
    soThreeDualEquiv ℝ p ∈ Set.range (fun g ↦
        specialOrthogonalCoadjointRepresentation (Fin 3) ℝ g (soThreeDualEquiv ℝ m)) ↔
      p ⬝ᵥ p = m ⬝ᵥ m := by
  simp only [specialOrthogonalCoadjointRepresentation_soThreeDualEquiv, Set.mem_range,
    (soThreeDualEquiv ℝ).injective.eq_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact mem_orthogonalGroup_iff_dotProduct_mulVec.1 g.property.1 m m
  · intro h
    obtain ⟨A, hA, hAm⟩ := exists_mem_specialOrthogonalGroup_mulVec_eq (by simp) h.symm
    exact ⟨⟨A, hA⟩, hAm⟩

/-- *The coadjoint orbit of $`\operatorname{SO}(3)` through $`\nu_m` is the sphere of radius
{lean}`√(m ⬝ᵥ m)`*, read in $`\operatorname{so}(3)^*` through the dot product. -/
theorem range_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv (m : Fin 3 → ℝ) :
    Set.range (fun g ↦
        specialOrthogonalCoadjointRepresentation (Fin 3) ℝ g (soThreeDualEquiv ℝ m)) =
      soThreeDualEquiv ℝ '' {p | p ⬝ᵥ p = m ⬝ᵥ m} := by
  ext ν
  obtain ⟨p, rfl⟩ := (soThreeDualEquiv ℝ).surjective ν
  rw [soThreeDualEquiv_mem_range_specialOrthogonalCoadjointRepresentation_iff,
    (soThreeDualEquiv ℝ).injective.mem_set_image, Set.mem_ofPred_eq]

end TauCeti
