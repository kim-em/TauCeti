/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal
import TauCeti.Analysis.InnerProductSpace.TwoDim
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint representation of a unitary group

Let $`R` be a finite-dimensional real normed star algebra. The adjoint action of
$`g \in \operatorname{unitary}(R)` on the Lie algebra of the unitary group is conjugation by $`g` in
$`R`: the differential at the identity of the inclusion $`\operatorname{unitary}(R) \to R` carries
$`\operatorname{Ad}_g \xi` to $`g X g^\star = g X g^{-1}`, where $`X` is the image of $`\xi`
({forward}`Unitary.tangentSpaceCastModel_mfderiv_val_adjointRepresentation`). Indeed conjugation by
$`g` on $`\operatorname{unitary}(R)` is the restriction of the linear map $`A \mapsto g A g^\star`
of $`R`. Read through the identification {name}`Unitary.lieAlgebraEquiv` of the Lie algebra with the
skew-adjoint elements of $`R`, $`\operatorname{Ad}_g` is conjugation by $`g`
({forward}`Unitary.coe_lieAlgebraEquiv_adjointRepresentation`).

For the orthogonal group $`O(V) = \operatorname{unitary}(V \to_{L[\mathbb{R}]} V)` of a
finite-dimensional real inner product space, whose Lie algebra is identified with the skew-adjoint
operators $`\operatorname{so}(V)` by {name}`TauCeti.orthogonalLieAlgebraEquiv`, this says
that $`\operatorname{Ad}_g` acts on $`\operatorname{so}(V)` by $`A \mapsto g A g^{-1}`
({forward}`TauCeti.coe_orthogonalLieAlgebraEquiv_adjointRepresentation`).

In dimension two this conjugation is multiplication by the determinant:
$`g A g^\star = \det(g) \cdot A` for every skew-adjoint $`A`
({name}`ContinuousLinearMap.mul_mul_star_eq_det_smul`). So the adjoint and coadjoint representations
of $`O(2)` are the sign of the determinant,

$`\operatorname{Ad}_g \xi = \det(g) \cdot \xi`, $`\operatorname{Ad}^*_g \nu = \det(g) \cdot \nu`

({forward}`TauCeti.adjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two`,
{forward}`TauCeti.coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two`). The rotations,
the special orthogonal group $`\operatorname{SO}(2)`, act trivially, and every reflection acts by
$`-1`. In particular the only coadjoint-invariant element of $`\operatorname{so}(2)^*` is $`0`
({forward}`TauCeti.coadjointRepresentation_unitary_eq_self_iff_of_finrank_eq_two`), although
$`\operatorname{SO}(2)` fixes all of them.

## Main results

* {forward}`Unitary.tangentSpaceCastModel_mfderiv_val_adjointRepresentation`: the adjoint action of
  a unitary group is conjugation in the ambient algebra.
* {forward}`Unitary.coe_lieAlgebraEquiv_adjointRepresentation`: the same statement on the
  skew-adjoint elements.
* {forward}`TauCeti.coe_orthogonalLieAlgebraEquiv_adjointRepresentation`: the same statement on
  $`\operatorname{so}(V)`.
* {forward}`TauCeti.adjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two`,
  {forward}`TauCeti.coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two`: in dimension
  two, $`O(2)` acts on its Lie algebra and on its dual by the determinant.
* {forward}`TauCeti.coadjointRepresentation_unitary_eq_self_iff_of_finrank_eq_two`: in dimension
  two, $`g` fixes $`\nu \in so(2)^*` exactly when $`g` is a rotation or $`\nu = 0`.
-/

public section

noncomputable section

open Manifold Module
open scoped ContDiff Manifold

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace Unitary

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  [StarRing R] [ContinuousStar R]

/-- *The adjoint action of a unitary group is conjugation.* The differential at the identity of the
inclusion {lean}`unitary R → R` carries $`\operatorname{Ad}_g \xi` to $`g X g^\star`, where $`X` is
the image of {lean}`ξ`.
-/
theorem tangentSpaceCastModel_mfderiv_val_adjointRepresentation (g : unitary R)
    (ξ : GroupLieAlgebra (model R) (unitary R)) :
    tangentSpaceCastModel 𝓘(ℝ, R) (1 : R) (mfderiv (model R) 𝓘(ℝ, R) Subtype.val 1
      (TauCeti.Lie.adjointRepresentation ℝ (model R) (unitary R) g ξ)) =
      (g : R) * tangentSpaceCastModel 𝓘(ℝ, R) (1 : R)
        (mfderiv (model R) 𝓘(ℝ, R) Subtype.val 1 ξ) * star (g : R) := by
  -- Conjugation by `g` on `unitary R` is the restriction of `A ↦ g A g⋆` on `R`.
  let L : R →L[ℝ] R := (ContinuousLinearMap.mul ℝ R (g : R)).comp
    ((ContinuousLinearMap.mul ℝ R).flip (star (g : R)))
  have hconj : Subtype.val ∘ TauCeti.Lie.conjDiffeomorph (I := model R) (n := 1) g =
      L ∘ Subtype.val := by
    funext h
    simp [L, mul_assoc, ← Unitary.star_eq_inv]
  have hval : MDifferentiableAt (model R) 𝓘(ℝ, R) (Subtype.val : unitary R → R) 1 :=
    contMDiff_val.mdifferentiableAt (by simp)
  have hc : TauCeti.Lie.conjDiffeomorph (I := model R) (n := 1) g 1 = 1 := by simp
  have hval' : HasMFDerivAt (model R) 𝓘(ℝ, R) (Subtype.val : unitary R → R)
      (TauCeti.Lie.conjDiffeomorph (I := model R) (n := 1) g 1)
      (mfderiv (model R) 𝓘(ℝ, R) (Subtype.val : unitary R → R) 1) := by
    rw [hc]
    exact hval.hasMFDerivAt
  -- The chain rule computes the derivative of `Subtype.val ∘ conj g = L ∘ Subtype.val` twice.
  have hlhs := hval'.comp 1
    ((TauCeti.Lie.conjDiffeomorph (I := model R) (n := 1) g).mdifferentiable one_ne_zero
      1).hasMFDerivAt
  rw [hconj] at hlhs
  have heq := hlhs.mfderiv.symm.trans ((L.hasMFDerivAt (x := (1 : R))).comp 1
    hval.hasMFDerivAt).mfderiv
  rw [TauCeti.Lie.adjointRepresentation_apply, TauCeti.Lie.adjointContinuousLinearMap_apply]
  -- Both sides of `heq` applied to `ξ` unfold the compositions and the identity casts of tangent
  -- spaces of the model space `R`.
  exact (congrArg (fun T ↦ T ξ) heq).trans
    (mul_assoc (g : R) (mfderiv (model R) 𝓘(ℝ, R) Subtype.val 1 ξ) (star (g : R))).symm

/-- *The adjoint action of a unitary group on the skew-adjoint elements is conjugation.* Under the
isomorphism {name}`Unitary.lieAlgebraEquiv` of the Lie algebra of {lean}`unitary R` with the
skew-adjoint elements of {lean}`R`, the adjoint action $`\operatorname{Ad}_g` becomes
$`X \mapsto g X g^\star = g X g^{-1}`. -/
theorem coe_lieAlgebraEquiv_adjointRepresentation [StarModule ℝ R] (g : unitary R)
    (ξ : GroupLieAlgebra (model R) (unitary R)) :
    (lieAlgebraEquiv R (TauCeti.Lie.adjointRepresentation ℝ (model R) (unitary R) g ξ) : R) =
      (g : R) * lieAlgebraEquiv R ξ * star (g : R) := by
  rw [coe_lieAlgebraEquiv_apply, coe_lieAlgebraEquiv_apply]
  exact tangentSpaceCastModel_mfderiv_val_adjointRepresentation g ξ

end Unitary

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "O(" V ")" => unitary (V →L[ℝ] V)

local notation "𝔬(" V ")" => GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))

/-- *The adjoint action of the orthogonal group on $`\operatorname{so}(V)` is conjugation*:
$`\operatorname{Ad}_g \xi` corresponds to $`g A g^{-1} = g A g^\star`, where $`A \in so(V)`
corresponds to {lean}`ξ`. -/
theorem coe_orthogonalLieAlgebraEquiv_adjointRepresentation (g : O(V)) (ξ : 𝔬(V)) :
    (orthogonalLieAlgebraEquiv V
        (Lie.adjointRepresentation ℝ (Unitary.model (V →L[ℝ] V)) O(V) g ξ) : Module.End ℝ V) =
      ((g : V →L[ℝ] V) : Module.End ℝ V) * (orthogonalLieAlgebraEquiv V ξ : Module.End ℝ V) *
        ((star (g : V →L[ℝ] V) : V →L[ℝ] V) : Module.End ℝ V) := by
  rw [coe_orthogonalLieAlgebraEquiv_apply, coe_orthogonalLieAlgebraEquiv_apply,
    Unitary.tangentSpaceCastModel_mfderiv_val_adjointRepresentation,
    ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul]

/-- *The adjoint representation of $`O(2)` is the determinant.* For a two-dimensional real inner
product space {lean}`V`, every orthogonal transformation {lean}`g` acts on the Lie algebra of
$`O(V)` by multiplication by $`\det g = \pm1`. -/
theorem adjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two (hV : finrank ℝ V = 2)
    (g : O(V)) (ξ : 𝔬(V)) :
    Lie.adjointRepresentation ℝ (Unitary.model (V →L[ℝ] V)) O(V) g ξ =
      (g : V →L[ℝ] V).det • ξ := by
  apply EquivLike.injective (orthogonalLieAlgebraEquiv V)
  apply Subtype.ext
  rw [coe_orthogonalLieAlgebraEquiv_adjointRepresentation, map_smul, SetLike.val_smul,
    coe_orthogonalLieAlgebraEquiv_apply]
  exact congrArg ContinuousLinearMap.toLinearMap
    (ContinuousLinearMap.mul_mul_star_eq_det_smul hV
      (Unitary.tangentSpaceCastModel_mfderiv_val_mem_skewAdjoint ξ) g)

/-- *The coadjoint representation of $`O(2)` is the determinant.* For a two-dimensional real inner
product space {lean}`V`, every orthogonal transformation {lean}`g` acts on the dual of the Lie
algebra of $`O(V)` by multiplication by $`\det g = \pm1`: rotations act trivially and reflections by
$`-1`. -/
theorem coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two (hV : finrank ℝ V = 2)
    (g : O(V)) (ν : Module.Dual ℝ 𝔬(V)) :
    Lie.coadjointRepresentation ℝ (Unitary.model (V →L[ℝ] V)) O(V) g ν =
      (g : V →L[ℝ] V).det • ν := by
  ext ξ
  rw [Lie.coadjointRepresentation_apply, ← Lie.adjointRepresentation_apply,
    adjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two hV, map_smul,
    Unitary.det_inv_eq_det, LinearMap.smul_apply]

/-- *The coadjoint fixed points of $`O(2)`.* For a two-dimensional real inner product space
{lean}`V`, an orthogonal transformation {lean}`g` fixes $`\nu \in so(V)^*` exactly when {lean}`g` is
a rotation or $`\nu = 0`. -/
theorem coadjointRepresentation_unitary_eq_self_iff_of_finrank_eq_two (hV : finrank ℝ V = 2)
    {g : O(V)} {ν : Module.Dual ℝ 𝔬(V)} :
    Lie.coadjointRepresentation ℝ (Unitary.model (V →L[ℝ] V)) O(V) g ν = ν ↔
      g ∈ specialOrthogonalGroup V ∨ ν = 0 := by
  rw [coadjointRepresentation_unitary_eq_det_smul_of_finrank_eq_two hV,
    mem_specialOrthogonalGroup_iff]
  rcases Unitary.det_eq_one_or_eq_neg_one g with hg | hg
  · simp [hg]
  · have h : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [hg, h, false_or]
    refine ⟨fun hν ↦ LinearMap.ext fun ξ ↦ ?_, fun hν ↦ by rw [hν, smul_zero]⟩
    have := LinearMap.congr_fun hν ξ
    rw [LinearMap.smul_apply, smul_eq_mul] at this
    rw [LinearMap.zero_apply]
    linarith

end TauCeti
