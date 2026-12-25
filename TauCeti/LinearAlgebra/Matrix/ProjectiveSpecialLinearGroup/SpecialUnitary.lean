/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective special unitary group inside $`\operatorname{PSL}(n, \mathbb{k})`

A special unitary matrix has determinant one, so the special unitary group
$`\operatorname{SU}(n, \alpha)` is a subgroup of the special linear group
$`\operatorname{SL}(n, \alpha)` ({forward}`Matrix.specialUnitaryGroup.toSL`). Composing with the
quotient map gives a homomorphism {forward}`Matrix.specialUnitaryGroup.toPSL` to the projective
special linear group
$`\operatorname{PSL}(n, \alpha) = \operatorname{SL}(n, \alpha) / Z(\operatorname{SL}(n, \alpha))`.
Its range is the projective special unitary group $`\operatorname{PSU}(n)`, and its kernel consists
of the special unitary matrices that are central in $`\operatorname{SL}(n, \alpha)`.

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` every central element of
$`\operatorname{SL}(n, \mathbb{k})` is a scalar root of unity and hence unitary, so a class in
$`\operatorname{PSL}(n, \mathbb{k})` lies in $`\operatorname{PSU}(n)` exactly when one, equivalently
every, matrix representing it is unitary
({forward}`Matrix.specialUnitaryGroup.mk_mem_range_toPSL_iff`). Over $`\mathbb{C}`, the kernel of
{forward (full := Matrix.specialUnitaryGroup.toPSL)}`toPSL` coincides with the center of
$`\operatorname{SU}(n)` ({forward}`Matrix.specialUnitaryGroup.ker_toPSL_eq_center`), derived from
{name}`Matrix.specialUnitaryGroup.mem_center_iff`. (Over $`\mathbb{R}` this fails in dimension two,
where $`\operatorname{SO}(2)` is abelian.) For $`n = 2` the kernel of
{forward (full := Matrix.specialUnitaryGroup.toPSL)}`toPSL` is $`\{1, -1\}`
({forward}`Matrix.specialUnitaryGroup.mem_ker_toPSL_iff`), so
$`\operatorname{PSU}(2) = \operatorname{SU}(2) / \{\pm 1\}`. For $`\mathbb{k} = \mathbb{C}`,
$`\operatorname{PSU}(2)` acts on the Riemann sphere by the Möbius transformations commuting with its
antipodal map (see {module -checked}`TauCeti.Topology.Compactification.OnePoint.Antipode`),
classically the rotations of the round sphere.

## Main declarations

* {forward}`Matrix.specialUnitaryGroup.toSL`: the inclusion
  $`\operatorname{SU}(n) \to \operatorname{SL}(n)`.
* {forward}`Matrix.specialUnitaryGroup.toGL_toSL`: in $`\operatorname{GL}(n)`, it agrees with the
  unitary units.
* {forward}`Matrix.specialUnitaryGroup.toPSL`: the homomorphism
  $`\operatorname{SU}(n) \to \operatorname{PSL}(n)`, whose range is $`\operatorname{PSU}(n)`.
* {forward}`Matrix.specialUnitaryGroup.ker_toPSL`: its kernel is the preimage of the center of
  $`\operatorname{SL}(n)`.
* {forward}`Matrix.specialUnitaryGroup.ker_toPSL_le_center`:
  $`\ker \operatorname{toPSL} \le Z(\operatorname{SU}(n))`.
* {forward}`Matrix.specialUnitaryGroup.instMulDistribMulActionRangeToPSL` and
  {forward}`Matrix.specialUnitaryGroup.toPSL_rangeRestrict_smul`: projective conjugation action of
  $`\operatorname{PSU}(n)` on $`\operatorname{SU}(n)`.
* {forward}`Matrix.specialUnitaryGroup.mk_mem_range_toPSL_iff`: over $`\mathbb{R}` or $`\mathbb{C}`,
  the class of a matrix of $`\operatorname{SL}(n)` lies in $`\operatorname{PSU}(n)` exactly when the
  matrix is unitary.
* {forward}`Matrix.specialUnitaryGroup.mem_ker_toPSL_iff`: over a ring without zero divisors, such
  as $`\mathbb{R}` or $`\mathbb{C}`, the kernel of $`\operatorname{SU}(2) \to \operatorname{PSL}(2)`
  is $`\{1, -1\}`.
* {forward}`Matrix.specialUnitaryGroup.ker_toPSL_eq_center`: over $`\mathbb{C}`, the kernel of
  $`\operatorname{SU}(n) \to \operatorname{PSL}(n)` equals the center of $`\operatorname{SU}(n)`.

## References

* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91, Springer,
  1983, Chapters 2 and 4 (unitary matrices and complex Möbius transformations).
-/

public section

open scoped MatrixGroups

namespace Matrix

namespace specialUnitaryGroup

variable {n : Type*} [DecidableEq n] [Fintype n] {α : Type*} [CommRing α] [StarRing α]

/-- The inclusion of the special unitary group into the special linear group: a special unitary
matrix has determinant one. -/
def toSL : specialUnitaryGroup n α →* SpecialLinearGroup n α where
  toFun A := ⟨A, (mem_specialUnitaryGroup_iff.mp A.property).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_toSL (A : specialUnitaryGroup n α) :
    ((toSL A : SpecialLinearGroup n α) : Matrix n n α) = A :=
  (rfl)

/-- A special unitary matrix, viewed in $`\operatorname{GL}(n, \alpha)`, is the unit of the
corresponding unitary matrix. -/
theorem toGL_toSL (A : specialUnitaryGroup n α) :
    SpecialLinearGroup.toGL (toSL A) =
      Unitary.toUnits (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup A) :=
  Units.ext (rfl)

theorem toSL_injective : Function.Injective (toSL : specialUnitaryGroup n α →* _) :=
  fun A B h => Subtype.ext <| by
    simpa using congrArg (fun M : SpecialLinearGroup n α => (M : Matrix n n α)) h

/-- A matrix of the special linear group comes from the special unitary group exactly when it is
unitary. -/
theorem mem_range_toSL_iff {A : SpecialLinearGroup n α} :
    A ∈ (toSL : specialUnitaryGroup n α →* _).range ↔ (A : Matrix n n α) ∈ unitaryGroup n α := by
  refine ⟨?_, fun hA => ⟨⟨A, hA, A.property⟩, rfl⟩⟩
  rintro ⟨B, rfl⟩
  exact (mem_specialUnitaryGroup_iff.mp B.property).1

/-- The homomorphism from the special unitary group to the projective special linear group, the
inclusion into $`\operatorname{SL}(n, \alpha)` followed by the quotient by its center. Its range is
the projective special unitary group $`\operatorname{PSU}(n)`. -/
def toPSL : specialUnitaryGroup n α →* ProjectiveSpecialLinearGroup n α :=
  (QuotientGroup.mk' _).comp toSL

@[simp]
theorem toPSL_apply (A : specialUnitaryGroup n α) :
    toPSL A = (toSL A : ProjectiveSpecialLinearGroup n α) :=
  (rfl)

/-- The kernel of $`\operatorname{SU}(n) \to \operatorname{PSL}(n)` consists of the special unitary
matrices that are central in the special linear group. -/
theorem ker_toPSL :
    (toPSL : specialUnitaryGroup n α →* _).ker =
      (Subgroup.center (SpecialLinearGroup n α)).comap toSL := by
  rw [toPSL, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']

/-- The kernel of $`\operatorname{SU}(n) \to \operatorname{PSL}(n)` is always contained in the
center of $`\operatorname{SU}(n)`. -/
theorem ker_toPSL_le_center :
    (toPSL : specialUnitaryGroup n α →* _).ker ≤ Subgroup.center (specialUnitaryGroup n α) := by
  rw [ker_toPSL]
  exact Subgroup.comap_center_le_center toSL_injective

/-- Projective conjugation of $`\operatorname{PSU}(n)` on $`\operatorname{SU}(n)`, descended from
conjugation by $`\operatorname{SU}(n)` via {name}`ker_toPSL_le_center`. -/
noncomputable instance instMulDistribMulActionRangeToPSL :
    MulDistribMulAction
      (toPSL : specialUnitaryGroup n α →* ProjectiveSpecialLinearGroup n α).range
      (specialUnitaryGroup n α) :=
  MulDistribMulAction.compHom (specialUnitaryGroup n α) <|
    MonoidHom.liftOfSurjective
      (toPSL : specialUnitaryGroup n α →* ProjectiveSpecialLinearGroup n α).rangeRestrict
      toPSL.rangeRestrict_surjective
      ⟨(MulDistribMulAction.toMulAut (ConjAct (specialUnitaryGroup n α))
          (specialUnitaryGroup n α)).comp ConjAct.toConjAct.toMonoidHom, by
        rw [MonoidHom.ker_rangeRestrict]
        refine IsMemLE.le_iff_mem_imp_mem.mpr fun u hu =>
          MonoidHom.mem_ker.mpr <| MulEquiv.ext fun A => ?_
        simpa [ConjAct.toConjAct_smul_eq_self_iff, commute_iff_eq] using
          (Subgroup.mem_center_iff.mp (ker_toPSL_le_center hu) A).symm⟩

/-- On an element {lean}`toPSL.rangeRestrict u` $`\in \operatorname{PSU}(n)`, projective conjugation
on $`\operatorname{SU}(n)` agrees with conjugation by $`u \in \operatorname{SU}(n)`. -/
@[simp]
theorem toPSL_rangeRestrict_smul (u A : specialUnitaryGroup n α) :
    (toPSL : specialUnitaryGroup n α →* ProjectiveSpecialLinearGroup n α).rangeRestrict u • A =
      ConjAct.toConjAct u • A := by
  simp [MulAction.compHom_smul_def, MonoidHom.liftOfRightInverse_comp_apply]

/-- Over a ring without zero divisors, such as $`\mathbb{R}` or $`\mathbb{C}`, the kernel of
$`\operatorname{SU}(2) \to \operatorname{PSL}(2)` is $`\{1, -1\}`, so that
$`\operatorname{PSU}(2) = \operatorname{SU}(2) / \{\pm 1\}`. -/
theorem mem_ker_toPSL_iff [NoZeroDivisors α] {A : specialUnitaryGroup (Fin 2) α} :
    A ∈ (toPSL : specialUnitaryGroup (Fin 2) α →* _).ker ↔
      (A : Matrix (Fin 2) (Fin 2) α) = 1 ∨ (A : Matrix (Fin 2) (Fin 2) α) = -1 := by
  rw [ker_toPSL, Subgroup.mem_comap, SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, hA⟩
    have hr' : r * r = 1 := by simpa [sq] using hr
    rcases mul_self_eq_one_iff.mp hr' with rfl | rfl
    · exact Or.inl (by rw [← coe_toSL A, ← hA, map_one])
    · exact Or.inr (by rw [← coe_toSL A, ← hA, map_neg, map_one])
  · rintro (hA | hA)
    · exact ⟨1, by simp, by rw [map_one, coe_toSL, hA]⟩
    · exact ⟨-1, by norm_num, by rw [map_neg, map_one, coe_toSL, hA]⟩

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Over $`\mathbb{R}` or $`\mathbb{C}` every central element of $`\operatorname{SL}(n, \mathbb{k})`
is unitary: it is a scalar matrix whose scalar is a root of unity, hence of norm one. -/
theorem center_le_range_toSL :
    Subgroup.center (SpecialLinearGroup n 𝕜) ≤ (toSL : specialUnitaryGroup n 𝕜 →* _).range := by
  intro A hA
  obtain ⟨r, hr, hrA⟩ := SpecialLinearGroup.mem_center_iff.mp hA
  exact ⟨(scalarCenter hr : specialUnitaryGroup n 𝕜),
    Subtype.ext (by rw [coe_toSL, coe_scalarCenter, hrA])⟩

/-- *The projective special unitary group.* Over $`\mathbb{R}` or $`\mathbb{C}`, the class in
$`\operatorname{PSL}(n, \mathbb{k})` of a matrix of $`\operatorname{SL}(n, \mathbb{k})` lies in the
range $`\operatorname{PSU}(n)` of $`\operatorname{SU}(n)` exactly when the matrix is unitary. -/
theorem mk_mem_range_toPSL_iff {A : SpecialLinearGroup n 𝕜} :
    (A : ProjectiveSpecialLinearGroup n 𝕜) ∈ (toPSL : specialUnitaryGroup n 𝕜 →* _).range ↔
      (A : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜 := by
  refine ⟨?_, fun hA => ⟨⟨A, hA, A.property⟩, rfl⟩⟩
  rintro ⟨B, hB⟩
  have hcen : (toSL B)⁻¹ * A ∈ (toSL : specialUnitaryGroup n 𝕜 →* _).range :=
    center_le_range_toSL (QuotientGroup.eq.mp hB)
  rw [← mem_range_toSL_iff, show A = toSL B * ((toSL B)⁻¹ * A) by group]
  exact mul_mem ⟨B, rfl⟩ hcen

end RCLike

section Complex

/-- Over $`\mathbb{C}`, the kernel of $`\operatorname{SU}(n) \to \operatorname{PSL}(n)` coincides
with the center of $`\operatorname{SU}(n)`. -/
theorem ker_toPSL_eq_center :
    (toPSL : specialUnitaryGroup n ℂ →* _).ker = Subgroup.center (specialUnitaryGroup n ℂ) := by
  ext A
  rw [ker_toPSL, Subgroup.mem_comap, SpecialLinearGroup.mem_center_iff, coe_toSL, mem_center_iff]

end Complex

end specialUnitaryGroup

end Matrix
