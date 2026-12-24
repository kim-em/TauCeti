/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary.Special
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialUnitary
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Lie.Subgroup.Unitary.TangentSpace
import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The tangent spaces of the special unitary group

The special unitary group $`\operatorname{SU}(n)` =
{forward_lean (ns := Matrix.specialUnitaryGroup)}`Matrix.specialUnitaryGroup n 𝕜`, over
$`\mathbb{R}` or $`\mathbb{C}`, carries the native smooth Lie-group structure of
{module}`TauCeti.Geometry.Manifold.Instances.Unitary.Special`, for which the inclusion into the
matrices is a smooth embedding. This file identifies the image of its tangent space at $`A` under
the differential of that inclusion: it is the subspace $`A\,\mathfrak{su}(n)` of the matrices, where
$`\mathfrak{su}(n)` is the Lie algebra of trace-free skew-Hermitian matrices. Equivalently, a matrix
$`V` is tangent to $`\operatorname{SU}(n)` at $`A` exactly when $`A^\mathsf{H} V` is skew-Hermitian
and trace-free ({forward}`Matrix.specialUnitaryGroup.mem_range_mfderiv_val_iff`).

* Every tangent vector lies in $`A\,\mathfrak{su}(n)`: the differential of the inclusion takes
  values in the tangent cone of $`\operatorname{SU}(n)` in the matrices, which is
  $`A\,\mathfrak{su}(n)` ({name}`ClosedSubgroup.tangentConeAt_eq_matrixTangentSpace`). This
  description of the tangent cone uses only the topology of the matrices, so it applies to the
  $`\mathcal{l}^2` operator norm used here.
* Every $`A X` with $`X \in \mathfrak{su}(n)` is tangent: it is the velocity at $`t = 0` of the
  smooth exponential curve $`t \mapsto A \exp(t X)` in $`\operatorname{SU}(n)`
  ({forward}`Matrix.specialUnitaryGroup.mulExpCurve`).

The same subspace is the tangent space of $`\operatorname{SU}(n)` for the closed-subgroup structure
of {name}`ClosedSubgroup.specialUnitary` applied to $`n` and 𝕜 under the $`L^\infty` operator
topology ({name}`ClosedSubgroup.range_mvfderiv_subtypeVal_subtypeVal`); the statements here concern
the native structure of {name}`Matrix.specialUnitaryGroup` applied to $`n` and 𝕜.

Since the inclusion is an immersion, its differential at the identity identifies the Lie algebra of
the Lie group $`\operatorname{SU}(n)` with $`\mathfrak{su}(n)`. Over $`\mathbb{C}` this gives its
dimension $`n^2 - 1` ({forward}`Matrix.specialUnitaryGroup.finrank_groupLieAlgebra`), the dimension
of the smooth manifold $`\operatorname{SU}(n)`.

As for the smooth structure itself, matrices carry the $`\mathcal{l}^2` operator norm: the
statements are made with {lit}`open scoped Matrix.Norms.L2Operator` and the local instance
{name}`Matrix.l2OpNormedAlgebraReal`.

## Main definitions

* {forward}`Matrix.specialUnitaryGroup.mulExpCurve`: the exponential curve $`t \mapsto A \exp(t X)`
  through $`A`, for $`X \in \mathfrak{su}(n)`, with its value at $`0`, smoothness and velocity
  ({forward}`Matrix.specialUnitaryGroup.mulExpCurve_zero`,
  {forward}`Matrix.specialUnitaryGroup.contMDiff_mulExpCurve`,
  {forward}`Matrix.specialUnitaryGroup.hasDerivAt_coe_mulExpCurve`).

## Main results

* {forward}`Matrix.specialUnitaryGroup.mem_range_mfderiv_val_iff`,
  {forward}`Matrix.specialUnitaryGroup.mem_range_mfderiv_val_iff_mul_star`: the tangent space of
  $`\operatorname{SU}(n)` at $`A`, as a subspace of the matrices, consists of the $`V` with
  $`A^\mathsf{H} V` trace-free and skew-Hermitian, equivalently with $`V A^\mathsf{H}` trace-free
  and skew-Hermitian.
* {forward}`Matrix.specialUnitaryGroup.finrank_groupLieAlgebra`: the Lie algebra of
  $`\operatorname{SU}(n)`, and so the model space of its smooth structure, has real dimension
  $`n^2 - 1`.

## References

* B. C. Hall, _Lie Groups, Lie Algebras, and Representations_, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3 and 3.7 (the Lie algebras of matrix Lie groups and their tangent spaces).
-/

public section

noncomputable section

open Module NormedSpace Set
open scoped ContDiff Manifold Matrix Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- $`\operatorname{SU}(n)` as a set of matrices is the image of the closed subgroup
{lean}`ClosedSubgroup.specialUnitary n 𝕜` of the unitary group. -/
private theorem range_val_eq_image_specialUnitary :
    range (Subtype.val : specialUnitaryGroup n 𝕜 → Matrix n n 𝕜) =
      ((↑) : unitaryGroup n 𝕜 → Matrix n n 𝕜) '' (ClosedSubgroup.specialUnitary n 𝕜) := by
  ext V
  simp only [mem_range, Subtype.exists, exists_prop, exists_eq_right, mem_image, SetLike.mem_coe,
    ClosedSubgroup.mem_specialUnitary_iff]
  constructor
  · intro hV
    exact ⟨V, (mem_specialUnitaryGroup_iff.mp hV).1, (mem_specialUnitaryGroup_iff.mp hV).2, rfl⟩
  · rintro ⟨_, hU, hdet, rfl⟩
    exact mem_specialUnitaryGroup_iff.mpr ⟨hU, hdet⟩

/-- The element of the closed subgroup {lean}`ClosedSubgroup.specialUnitary n 𝕜` with the same
matrix as {lean}`A`. -/
private def toClosedSubgroup (A : specialUnitaryGroup n 𝕜) : ClosedSubgroup.specialUnitary n 𝕜 :=
  ⟨⟨A, (mem_specialUnitaryGroup_iff.mp A.property).1⟩,
    (ClosedSubgroup.mem_specialUnitary_iff n 𝕜).mpr (mem_specialUnitaryGroup_iff.mp A.property).2⟩

private theorem coe_toClosedSubgroup (A : specialUnitaryGroup n 𝕜) :
    ((toClosedSubgroup A : unitaryGroup n 𝕜) : Matrix n n 𝕜) = A :=
  (rfl)

/-- *The exponential curve through {lean}`A`.* For a trace-free skew-Hermitian matrix {lean}`X`, an
element of the Lie algebra $`\mathfrak{su}(n)`, the curve $`t \mapsto A \exp(t X)` in
$`\operatorname{SU}(n)`; it passes through {lean}`A` at $`t = 0` with velocity $`A X`
({forward}`Matrix.specialUnitaryGroup.hasDerivAt_coe_mulExpCurve`). -/
def mulExpCurve (A : specialUnitaryGroup n 𝕜) {X : Matrix n n 𝕜} (hX : Xᴴ = -X ∧ X.trace = 0)
    (t : ℝ) : specialUnitaryGroup n 𝕜 :=
  A * ⟨NormedSpace.exp (t • X),
    (forall_exp_smul_mem_specialUnitaryGroup_iff_conjTranspose_eq_neg_and_trace_eq_zero X).2 hX t⟩

@[simp]
theorem coe_mulExpCurve (A : specialUnitaryGroup n 𝕜) {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X ∧ X.trace = 0) (t : ℝ) :
    (mulExpCurve A hX t : Matrix n n 𝕜) = A * NormedSpace.exp (t • X) :=
  (rfl)

@[simp]
theorem mulExpCurve_zero (A : specialUnitaryGroup n 𝕜) {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X ∧ X.trace = 0) : mulExpCurve A hX 0 = A :=
  Subtype.ext (by simp)

/-- The exponential curve through {lean}`A` is smooth. -/
theorem contMDiff_mulExpCurve (A : specialUnitaryGroup n 𝕜) {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X ∧ X.trace = 0) : ContMDiff 𝓘(ℝ) (model n 𝕜) ∞ (mulExpCurve A hX) :=
  contMDiff_iff.2 (contDiff_const.mul ((TauCeti.contDiff_exp_smul X).of_le le_top)).contMDiff

/-- The exponential curve through {lean}`A` has velocity $`A X` at $`t = 0`. -/
theorem hasDerivAt_coe_mulExpCurve (A : specialUnitaryGroup n 𝕜) {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X ∧ X.trace = 0) :
    HasDerivAt (fun t ↦ (mulExpCurve A hX t : Matrix n n 𝕜)) ((A : Matrix n n 𝕜) * X) 0 := by
  have h := (hasDerivAt_exp_smul_const X (0 : ℝ)).const_mul (A : Matrix n n 𝕜)
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h

/-- Every tangent vector of $`\operatorname{SU}(n)` at {lean}`A` lies in $`A\,\mathfrak{su}(n)`: the
differential of the inclusion takes values in the tangent cone of $`\operatorname{SU}(n)`. -/
private theorem mem_matrixTangentSpace_of_mem_range {A : specialUnitaryGroup n 𝕜} {V : Matrix n n 𝕜}
    (hV : V ∈ (mfderiv (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val A).range) :
    V ∈ (ClosedSubgroup.specialUnitary n 𝕜).matrixTangentSpace (toClosedSubgroup A) := by
  obtain ⟨u, rfl⟩ := hV
  have hmaps := HasMFDerivWithinAt.mapsTo_mtangentConeAt (s := univ)
    (contMDiff_val.mdifferentiableAt (x := A) (by simp)).hasMFDerivAt.hasMFDerivWithinAt
  have hu := hmaps (x := u) <| by
    simp only [TauCeti.mtangentConeAt_def, preimage_univ, univ_inter, modelWithCornersSelf_coe,
      range_id, tangentConeAt_univ]
    exact mem_univ _
  rw [image_univ, TauCeti.mtangentConeAt_eq_tangentConeAt, range_val_eq_image_specialUnitary,
    (coe_toClosedSubgroup A).symm,
    ClosedSubgroup.tangentConeAt_eq_matrixTangentSpace] at hu
  exact hu

/-- Every $`A X` with {lean}`X` in $`\mathfrak{su}(n)` is tangent to $`\operatorname{SU}(n)` at
{lean}`A`: it is the velocity at $`t = 0` of the exponential curve $`t \mapsto A \exp(t X)`. -/
private theorem mul_mem_range {A : specialUnitaryGroup n 𝕜} {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X ∧ X.trace = 0) :
    (A : Matrix n n 𝕜) * X ∈ (mfderiv (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val A).range := by
  have hγ := contMDiff_mulExpCurve A hX
  have hval : MDifferentiableAt (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val (mulExpCurve A hX 0) :=
    contMDiff_val.mdifferentiableAt (by simp)
  -- The chain rule along `Subtype.val ∘ γ = fun t ↦ A * exp (t • X)`, on the unit vector.
  have h1 := DFunLike.congr_fun ((mfderiv_comp 0 hval (hγ.mdifferentiableAt (by simp))).symm.trans
    (hasDerivAt_coe_mulExpCurve A hX).hasFDerivAt.hasMFDerivAt.mfderiv) (1 : ℝ)
  rw [mulExpCurve_zero] at h1
  exact ⟨_, h1.trans (one_smul ℝ _)⟩

/-- The image of the tangent space of $`\operatorname{SU}(n)` at {lean}`A` in the matrices is the
tangent space $`A\,\mathfrak{su}(n)` of the closed subgroup
{lean}`ClosedSubgroup.specialUnitary n 𝕜` at {lean}`A`. -/
private theorem mem_range_mfderiv_val_iff_mem_matrixTangentSpace {A : specialUnitaryGroup n 𝕜}
    {V : Matrix n n 𝕜} :
    V ∈ (mfderiv (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val A).range ↔
      V ∈ (ClosedSubgroup.specialUnitary n 𝕜).matrixTangentSpace (toClosedSubgroup A) := by
  refine ⟨mem_matrixTangentSpace_of_mem_range, fun hV ↦ ?_⟩
  have h := mul_mem_range (A := A) (ClosedSubgroup.mem_matrixLieAlgebra_specialUnitary_iff.mp
    (ClosedSubgroup.mem_matrixTangentSpace_iff.mp hV))
  have hAV : (A : Matrix n n 𝕜) *
      (star ((toClosedSubgroup A : unitaryGroup n 𝕜) : Matrix n n 𝕜) * V) = V := by
    rw [coe_toClosedSubgroup, ← Matrix.mul_assoc, specialUnitaryGroup.mul_star_self A,
      Matrix.one_mul]
  exact hAV ▸ h

/-- *The tangent spaces of $`\operatorname{SU}(n)`.* A matrix {lean}`V` lies in the image of the
tangent space of $`\operatorname{SU}(n)` at {lean}`A` under the differential of the inclusion into
the matrices exactly when $`A^\mathsf{H} V` is skew-Hermitian and trace-free, that is, when
$`V \in A\,\mathfrak{su}(n)`. -/
theorem mem_range_mfderiv_val_iff {A : specialUnitaryGroup n 𝕜} {V : Matrix n n 𝕜} :
    V ∈ (mfderiv (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val A).range ↔
      (star (A : Matrix n n 𝕜) * V)ᴴ = -(star (A : Matrix n n 𝕜) * V) ∧
        (star (A : Matrix n n 𝕜) * V).trace = 0 := by
  rw [mem_range_mfderiv_val_iff_mem_matrixTangentSpace, ClosedSubgroup.mem_matrixTangentSpace_iff,
    ClosedSubgroup.mem_matrixLieAlgebra_specialUnitary_iff, coe_toClosedSubgroup]

/-- *The tangent spaces of $`\operatorname{SU}(n)`, right-translated.* A matrix {lean}`V` lies in
the image of the tangent space of $`\operatorname{SU}(n)` at {lean}`A` under the differential of the
inclusion into the matrices exactly when $`V A^\mathsf{H}` is skew-Hermitian and trace-free, that
is, when $`V \in \mathfrak{su}(n)\,A`. -/
theorem mem_range_mfderiv_val_iff_mul_star {A : specialUnitaryGroup n 𝕜} {V : Matrix n n 𝕜} :
    V ∈ (mfderiv (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val A).range ↔
      (V * star (A : Matrix n n 𝕜))ᴴ = -(V * star (A : Matrix n n 𝕜)) ∧
        (V * star (A : Matrix n n 𝕜)).trace = 0 := by
  rw [mem_range_mfderiv_val_iff_mem_matrixTangentSpace,
    ClosedSubgroup.mem_matrixTangentSpace_iff_mul_star,
    ClosedSubgroup.mem_matrixLieAlgebra_specialUnitary_iff, coe_toClosedSubgroup]

/-- *The dimension of $`\operatorname{SU}(n)`.* The Lie algebra of the special unitary group
$`\operatorname{SU}(n)` over $`\mathbb{C}`, which is the model space of its smooth structure, has
real dimension $`n^2 - 1`. -/
theorem finrank_groupLieAlgebra :
    finrank ℝ (GroupLieAlgebra (model n ℂ) (specialUnitaryGroup n ℂ)) =
      Fintype.card n * Fintype.card n - 1 := by
  -- The differential of the inclusion at `1` is injective, with range `𝔰𝔲(n)`.
  have hinj := (isImmersion_val (n := n) (𝕜 := ℂ)).isImmersionAt 1 |>.mfderiv_injective (by simp)
  have hrange : ((mfderiv (model n ℂ) 𝓘(ℝ, Matrix n n ℂ) Subtype.val
      (1 : specialUnitaryGroup n ℂ)).range : Submodule ℝ (Matrix n n ℂ)) =
        (TauCeti.specialUnitaryLieAlgebra n).toSubmodule :=
    -- Membership in the range is stated in the tangent space of the matrices, which is the
    -- matrices themselves.
    SetLike.ext fun V : Matrix n n ℂ ↦ (mem_range_mfderiv_val_iff (A := 1) (V := V)).trans <| by
      simp only [OneMemClass.coe_one, star_one, Matrix.one_mul]
      exact (TauCeti.mem_specialUnitaryLieAlgebra_iff (X := V)).symm
  rw [← TauCeti.finrank_specialUnitaryLieAlgebra, ← LinearMap.finrank_range_of_inj hinj]
  exact congrArg (fun S : Submodule ℝ (Matrix n n ℂ) ↦ finrank ℝ S) hrange

end Matrix.specialUnitaryGroup
