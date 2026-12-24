/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Subgroup.Unitary.SpecialOrthogonal
public import TauCeti.Geometry.Symplectic.Cotangent.Rotation
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LieAlgebraValued
import scripts.DocRoles

set_option doc.verso true

/-!
# The moment map of the cotangent-lifted special orthogonal group

The special orthogonal group $`\operatorname{SO}(n)` = {name}`Matrix.specialOrthogonalGroup` of $`n`
over $`\mathbb{R}` is a Lie group ({module}`TauCeti.Geometry.Manifold.Instances.Unitary.Special`)
acting smoothly on $`\mathbb{R}^n = n \to \mathbb{R}` by matrix multiplication, $`g \cdot v = g v`.
Its cotangent lift to the manifold $`T\cdot\mathbb{R}^n` has the group-level moment map
$`\langle\mu(q, p), \xi\rangle = p(\xi_V(q))` ({name}`TauCeti.CotangentBundle.momentMap`), which is
coadjoint-equivariant ({name}`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`). This file
identifies it with the rotation moment map $`A \mapsto p(A q)` of $`\operatorname{so}(n)`
({name}`TauCeti.rotationMomentMap`):

$`\mu(q, p) = \operatorname{rotationMomentMap}(q, p) \circ \Psi`

in the global coordinates $`T\cdot\mathbb{R}^n \simeq \mathbb{R}^n \times (\mathbb{R}^n)^*`, where
$`\Psi` is the identification of the Lie algebra of $`\operatorname{SO}(n)` with
$`\operatorname{so}(n)` by the differential of the inclusion into the matrices
({name}`TauCeti.specialOrthogonalLieAlgebraEquiv`). Since the rotation moment map is the restriction
of the moment map {name}`TauCeti.cotangentMomentMap` of $`\operatorname{gl}(n)` along
$`so(n) \to gl(n)` ({name}`TauCeti.rotationMomentMap_eq_comp`), so is $`\mu`. The proof uses the
fundamental vector fields $`\xi_V(v) = \Psi(\xi) v`
({name}`TauCeti.fundamentalVectorField_specialOrthogonalGroup`).

In dimension three, through the hat map $`u \mapsto (v \mapsto u \times v)`
({name}`TauCeti.soThreeEquiv`), the moment map is the angular momentum:
$`\langle\mu(q, p), \xi\rangle = u \cdot (q \times p)` when $`\Psi(\xi) = \hat{u}`
({name}`TauCeti.cotangentAngularMomentum`). The same statements for the orthogonal group $`O(V)` of
a Euclidean space are {name}`TauCeti.CotangentBundle.momentMap_unitary_eq_cotangentMomentMap_comp`
and {name}`TauCeti.CotangentBundle.momentMap_unitary_apply_eq_inner_angularMomentum`. Read in the
dual of the Lie algebra of $`\operatorname{SO}(3)`, identified with $`\mathbb{R}^3` by
{name}`TauCeti.specialOrthogonalThreeDualEquiv`, this says $`\mu(q, p) = \nu_{q \times p}`. In the
coordinates $`T\cdot\mathbb{R}^n \simeq \mathbb{R}^n \times (\mathbb{R}^n)^*` a rotation $`g` acts
by $`(q, p) \mapsto (g q, p \circ g^{-1})`.

Read in the Lie algebra of $`\operatorname{SO}(3)` itself, through the invariant dot product
$`B(\hat{u}, \hat{v}) = u \cdot v` ({name}`TauCeti.specialOrthogonalThreeForm`), the momentum map is
the infinitesimal rotation about the angular momentum, $`\mu_B(q, p) = (q \times p)^{\wedge}`
({name}`TauCeti.lieAlgebraMomentMap`). As $`\mu` is coadjoint-equivariant and $`B` is invariant,
$`\mu_B` is equivariant for the adjoint action $`\operatorname{Ad}_g \hat{u} = (g u)^{\wedge}`, so
the angular momentum is equivariant: $`(g q) \times (g p) = g (q \times p)`.

## Main results

* {forward}`TauCeti.CotangentBundle.momentMap_specialOrthogonalGroup_eq_rotationMomentMap_comp`: the
  moment map of the cotangent-lifted action of $`\operatorname{SO}(n)` on $`T\cdot\mathbb{R}^n` is
  the rotation moment map.
* {forward (full := TauCeti.CotangentBundle.momentMap_specialOrthogonalGroup_apply_eq_dotProduct_cotangentAngularMomentum)}`momentMap_specialOrthogonalGroup_apply_eq_dotProduct_cotangentAngularMomentum`,
  in the namespace {name}`TauCeti.CotangentBundle`: for $`\operatorname{SO}(3)` the moment map is
  the angular momentum $`q \times p`;
  {forward}`TauCeti.CotangentBundle.momentMap_specialOrthogonalGroup_eq` is the same statement in
  the dual of the Lie algebra, $`\mu(q, p) = \nu_{q \times p}`.
* {forward}`TauCeti.CotangentBundle.fst_modelSpaceDiffeomorph_smul`,
  {forward}`TauCeti.CotangentBundle.snd_modelSpaceDiffeomorph_smul_apply`: the cotangent-lifted
  action of $`\operatorname{SO}(n)` in coordinates.
* {forward}`TauCeti.CotangentBundle.momentMap_specialOrthogonalGroup_surjective`: for
  $`\operatorname{SO}(3)` the moment map is onto.
* {forward}`TauCeti.CotangentBundle.lieAlgebraMomentMap_momentMap_specialOrthogonalGroup`: for
  $`\operatorname{SO}(3)` the momentum map with values in the Lie algebra, through the invariant dot
  product, is $`(q \times p)^{\wedge}`.
* {forward}`TauCeti.CotangentBundle.cotangentAngularMomentum_smul`: the angular momentum is
  equivariant.

## References

* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 11.4 and 12.1 (the angular momentum as the momentum
  map of cotangent-lifted rotations).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 22.4.
-/

public section

noncomputable section

open LieAlgebra.Orthogonal Manifold
open scoped Matrix Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace CotangentBundle

/-- *The moment map of the cotangent-lifted action of $`\operatorname{SO}(n)` is the rotation moment
map.* The special orthogonal group $`\operatorname{SO}(n)` acts on
$`\mathbb{R}^n = n \to \mathbb{R}` by matrix multiplication. The moment map
$`\langle\mu(q, p), \xi\rangle = p(\xi_V(q))` of its cotangent lift to $`T\cdot\mathbb{R}^n` is, in
the global coordinates $`T\cdot\mathbb{R}^n \simeq \mathbb{R}^n \times (\mathbb{R}^n)^*`, the
rotation moment map $`A \mapsto p(A q)` ({name}`TauCeti.rotationMomentMap`), read through the
identification of the Lie algebra of $`\operatorname{SO}(n)` with $`\operatorname{so}(n)`
({name}`TauCeti.specialOrthogonalLieAlgebraEquiv`). In particular it is the restriction of the
moment map {name}`TauCeti.cotangentMomentMap` of $`\operatorname{gl}(n)` along $`so(n) \to gl(n)`
({name}`TauCeti.rotationMomentMap_eq_comp`). -/
theorem momentMap_specialOrthogonalGroup_eq_rotationMomentMap_comp
    (z : CotangentBundle 𝓘(ℝ, n → ℝ) (n → ℝ)) :
    momentMap (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ) z =
      (rotationMomentMap n (modelSpaceDiffeomorph (n → ℝ) z)).comp
        (specialOrthogonalLieAlgebraEquiv n).toLinearMap := by
  refine momentMap_eq_rotationMomentMap_comp (fun ξ ↦ LinearMap.ext fun v ↦ ?_) z
  rw [fundamentalLinearMap_apply_eq_fundamentalVectorField,
    fundamentalVectorField_specialOrthogonalGroup]
  -- Both sides are `X *ᵥ v` for the matrix `X` of `ξ`, read in the tangent space at `v`.
  rfl

/-- *The moment map of the cotangent-lifted action of $`\operatorname{SO}(3)` is the angular
momentum.* For the element {lean}`ξ` of the Lie algebra of $`\operatorname{SO}(3)` whose
infinitesimal rotation is $`v \mapsto u \times v`, that is, with {lean}`ξ` corresponding to
{forward_lean}`û` under {name}`TauCeti.specialOrthogonalLieAlgebraEquiv` and the hat map
{name}`TauCeti.soThreeEquiv`, the moment map of the cotangent lift to $`T\cdot\mathbb{R}^3` is
$`\langle\mu(q, p), \xi\rangle = u \cdot (q \times p)` ({name}`TauCeti.cotangentAngularMomentum`).
-/
theorem momentMap_specialOrthogonalGroup_apply_eq_dotProduct_cotangentAngularMomentum
    (z : CotangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    momentMap (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ) z ξ =
      (soThreeEquiv ℝ).symm (specialOrthogonalLieAlgebraEquiv (Fin 3) ξ) ⬝ᵥ
        cotangentAngularMomentum (modelSpaceDiffeomorph (Fin 3 → ℝ) z) := by
  rw [momentMap_specialOrthogonalGroup_eq_rotationMomentMap_comp, LinearMap.comp_apply,
    LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom, ← rotationMomentMap_soThreeEquiv,
    LinearEquiv.apply_symm_apply]

/-! ### The action in coordinates -/

section Coordinates

open _root_.Matrix

/-- The differential of the rotation $`v \mapsto g v` of $`\mathbb{R}^n` is {lean}`g`. -/
private theorem mfderiv_smul_specialOrthogonalGroup (g : Matrix.specialOrthogonalGroup n ℝ)
    (x w : n → ℝ) :
    mfderiv 𝓘(ℝ, n → ℝ) 𝓘(ℝ, n → ℝ) (fun v : n → ℝ ↦ g • v) x w = g • w := by
  have h : (fun v : n → ℝ ↦ g • v) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (g : Matrix n n ℝ))) := by
    funext v
    simp [Submonoid.smul_def]
  rw [h, (LinearMap.toContinuousLinearMap
    (Matrix.toLin' (g : Matrix n n ℝ))).hasMFDerivAt.mfderiv, Submonoid.smul_def,
    smul_eq_mulVec]
  -- The map is applied to `w` in the tangent space `TangentSpace 𝓘(ℝ, ℝⁿ) x`, which is `ℝⁿ` by
  -- definition but blocks rewriting with the matrix lemmas; there `toLin' g w = g *ᵥ w`.
  rfl

/-- In the coordinates $`T\cdot\mathbb{R}^n \simeq \mathbb{R}^n \times (\mathbb{R}^n)^*`, the
rotation {lean}`g` moves the base point $`q` to $`g q`. -/
theorem fst_modelSpaceDiffeomorph_smul (g : Matrix.specialOrthogonalGroup n ℝ)
    (z : CotangentBundle 𝓘(ℝ, n → ℝ) (n → ℝ)) :
    (modelSpaceDiffeomorph (n → ℝ) (g • z)).1 =
      (g : Matrix n n ℝ) *ᵥ (modelSpaceDiffeomorph (n → ℝ) z).1 := by
  rw [modelSpaceDiffeomorph_apply, modelSpaceDiffeomorph_apply, proj_smul, Submonoid.smul_def,
    smul_eq_mulVec]

/-- In the coordinates $`T\cdot\mathbb{R}^n \simeq \mathbb{R}^n \times (\mathbb{R}^n)^*`, the
rotation {lean}`g` moves the covector $`p` to $`p \circ g^{-1}`. -/
theorem snd_modelSpaceDiffeomorph_smul_apply (g : Matrix.specialOrthogonalGroup n ℝ)
    (z : CotangentBundle 𝓘(ℝ, n → ℝ) (n → ℝ)) (w : n → ℝ) :
    (modelSpaceDiffeomorph (n → ℝ) (g • z)).2 w =
      (modelSpaceDiffeomorph (n → ℝ) z).2
        (((g⁻¹ : Matrix.specialOrthogonalGroup n ℝ) : Matrix n n ℝ) *ᵥ w) := by
  have h := smul_snd_apply g z w
  rw [mfderiv_smul_specialOrthogonalGroup, Submonoid.smul_def, smul_eq_mulVec] at h
  rw [modelSpaceDiffeomorph_apply, modelSpaceDiffeomorph_apply]
  exact h

/-! ### The moment map and the action in coordinates for $`\operatorname{SO}(3)` -/

/-- The rotation group `SO(3)`. -/
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The cotangent bundle `T*ℝ³`. -/
local notation "T*ℝ³" => CotangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)

/-- *The moment map of the cotangent-lifted rotations is the angular momentum*, read in the dual
of the Lie algebra of $`\operatorname{SO}(3)`: $`\mu(q, p) = \nu_{q \times p}`. -/
theorem momentMap_specialOrthogonalGroup_eq (z : T*ℝ³) :
    momentMap (Matrix.specialUnitaryGroup.model (Fin 3) ℝ) SO₃ z =
      specialOrthogonalThreeDualEquiv
        (cotangentAngularMomentum (modelSpaceDiffeomorph (Fin 3 → ℝ) z)) := by
  ext ξ
  rw [momentMap_specialOrthogonalGroup_apply_eq_dotProduct_cotangentAngularMomentum,
    specialOrthogonalThreeDualEquiv_apply, dotProduct_comm]

/-- *Every covector is a value of the angular momentum*: the moment map of the cotangent-lifted
rotations of $`\mathbb{R}^3` is onto the dual of the Lie algebra of $`\operatorname{SO}(3)`, so each
of its levels is nonempty. -/
theorem momentMap_specialOrthogonalGroup_surjective :
    Function.Surjective
      (momentMap (Matrix.specialUnitaryGroup.model (Fin 3) ℝ) SO₃ : T*ℝ³ → _) := by
  intro c
  obtain ⟨x, hx⟩ := cotangentAngularMomentum_surjective (specialOrthogonalThreeDualEquiv.symm c)
  refine ⟨(modelSpaceDiffeomorph (Fin 3 → ℝ)).symm x, ?_⟩
  rw [momentMap_specialOrthogonalGroup_eq, Diffeomorph.apply_symm_apply, hx,
    LinearEquiv.apply_symm_apply]

/-- *The momentum map of the cotangent-lifted rotations, with values in the Lie algebra, is the
angular momentum.* Read in the Lie algebra of $`\operatorname{SO}(3)` through the invariant dot
product {forward_lean}`B = TauCeti.specialOrthogonalThreeForm`, the momentum map of the cotangent
lift to $`T\cdot\mathbb{R}^3` is $`\mu_B(q, p) = (q \times p)^{\wedge}`, the infinitesimal rotation
$`v \mapsto (q \times p) \times v` about the angular momentum. -/
theorem lieAlgebraMomentMap_momentMap_specialOrthogonalGroup (z : T*ℝ³) :
    lieAlgebraMomentMap specialOrthogonalThreeForm nondegenerate_specialOrthogonalThreeForm
        (momentMap (Matrix.specialUnitaryGroup.model (Fin 3) ℝ) SO₃) z =
      specialOrthogonalThreeEquiv
        (cotangentAngularMomentum (modelSpaceDiffeomorph (Fin 3 → ℝ) z)) := by
  rw [lieAlgebraMomentMap_eq_iff, specialOrthogonalThreeForm_specialOrthogonalThreeEquiv,
    momentMap_specialOrthogonalGroup_eq]

/-- *The angular momentum is equivariant*: rotating a covector $`p` at $`q` by
$`g \in \operatorname{SO}(3)` rotates its angular momentum, $`(g q) \times (g p) = g (q \times p)`.
The momentum map of the cotangent lift is coadjoint-equivariant, so its values in the Lie algebra,
the infinitesimal rotations $`(q \times p)^{\wedge}`, are equivariant for the adjoint action
$`\operatorname{Ad}_g \hat{u} = (g u)^{\wedge}`. -/
theorem cotangentAngularMomentum_smul (g : SO₃) (z : T*ℝ³) :
    cotangentAngularMomentum (modelSpaceDiffeomorph (Fin 3 → ℝ) (g • z)) =
      (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        cotangentAngularMomentum (modelSpaceDiffeomorph (Fin 3 → ℝ) z) := by
  have h := (lieAlgebraMomentMap_smul_eq_adjointRepresentation_iff
    (hB := nondegenerate_specialOrthogonalThreeForm)
    isInvariantForm_specialOrthogonalThreeForm).2 (isEquivariantMomentMap_momentMap.apply_smul g z)
  rw [lieAlgebraMomentMap_momentMap_specialOrthogonalGroup,
    lieAlgebraMomentMap_momentMap_specialOrthogonalGroup,
    adjointRepresentation_specialOrthogonalThreeEquiv] at h
  exact specialOrthogonalThreeEquiv.injective h

end Coordinates

end CotangentBundle

end TauCeti
