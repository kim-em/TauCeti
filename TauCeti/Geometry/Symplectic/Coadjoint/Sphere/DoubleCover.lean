/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.DoubleCover
public import TauCeti.Geometry.Symplectic.Coadjoint.Map
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere.Quotient

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# The coadjoint orbits of the Lie group $`\operatorname{SU}(2)` as spheres

The double cover $`\varphi` = {name}`TauCeti.SU2.toSO3` :
$`\operatorname{SU}(2) \to \operatorname{SO}(3)` is a surjective homomorphism of Lie groups whose
differential $`d\varphi` at the identity is bijective
({name}`TauCeti.SU2.bijective_groupLieAlgebraMap_toSO3`), in particular surjective. So for every
functional $`\nu` on the Lie algebra of $`\operatorname{SO}(3)` the map $`[g] \mapsto [\varphi g]`
is a symplectomorphism from the coadjoint orbit
$`\operatorname{SU}(2) / \operatorname{SU}(2)_{\nu \circ d\varphi}` onto
$`\operatorname{SO}(3) / \operatorname{SO}(3)_{\nu}`, for the Kirillov–Kostant–Souriau forms
({name}`MonoidHom.coadjointOrbitDiffeomorph`). The coadjoint orbits of $`\operatorname{SO}(3)` are
the spheres ({name}`TauCeti.coadjointOrbitSphereDiffeomorph`): for $`r \ne 0`, a point $`x_0` of the
unit sphere $`S^2` and $`\nu = \nu_{r x_0}` ({name}`TauCeti.specialOrthogonalThreeDualEquiv`), the
map $`[k] \mapsto k x_0` is a symplectomorphism
$`(\operatorname{SO}(3) / \operatorname{SO}(3)_{\nu}, \omega_{\nu}) \simeq (S^2, r \sigma)`.

This file composes the two. The map $`[g] \mapsto \varphi(g) x_0` is a diffeomorphism
$`\operatorname{SU}(2) / \operatorname{SU}(2)_{\nu \circ d\varphi} \simeq S^2`
({forward}`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`), equivariant along $`\varphi`, carrying the
orbit map $`[g] \mapsto \operatorname{Ad}^*_g(\nu \circ d\varphi)` to
$`x \mapsto \nu_{r x} \circ d\varphi`, and pulling $`r \sigma` back to the KKS form of
$`\nu \circ d\varphi`. Hence the KKS area of the coadjoint orbit of $`\operatorname{SU}(2)` through
$`\nu \circ d\varphi` is $`4\pi r`
({forward}`TauCeti.SU2.integralTopForm_coadjointOrbitForm_comp_groupLieAlgebraMap_toSO3`), the same
as for $`\operatorname{SO}(3)`, as for the matrix model of $`\mathfrak{su}(2)` in
{module -checked}`TauCeti.Geometry.Symplectic.Coadjoint.Sphere.SpecialUnitary`.

What changes is the isotropy, computed in
{module}`TauCeti.Geometry.Lie.Subgroup.Unitary.DoubleCover`: the coadjoint stabilizer of
$`\nu_m \circ d\varphi` in $`\operatorname{SU}(2)` is the preimage of the group of rotations fixing
$`m` ({name}`TauCeti.SU2.mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff`), and for $`\nu_{c e_3}`
with $`c \ne 0` it is the diagonal maximal torus $`T`
({name}`TauCeti.SU2.stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two`), whose generator has
period $`4\pi` while the rotations about $`e_3` have period $`2\pi`. So the sphere is
$`\operatorname{SU}(2) / T` and $`\operatorname{SO}(3) / \operatorname{SO}(2)` at once.

As for the special unitary groups, matrices carry the $`\mathcal{l}^2` operator norm: the statements
are made with {syntax command}`open scoped Matrix.Norms.L2Operator` and the local instance
{name}`Matrix.l2OpNormedAlgebraReal`.

## Main definitions

* {forward}`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`: the diffeomorphism
  $`[g] \mapsto \varphi(g) x_0` from the coadjoint orbit of $`\nu_{r x_0} \circ d\varphi` in
  $`\operatorname{SU}(2)` onto $`S^2`.

## Main results

* {forward}`TauCeti.SU2.coe_coadjointOrbitSphereDiffeomorph`: it is the composite of the
  diffeomorphism of coadjoint orbits along $`\varphi` and the $`\operatorname{SO}(3)` sphere
  identification.
* {forward}`TauCeti.SU2.coadjointOrbitSphereDiffeomorph_mk`,
  {forward}`TauCeti.SU2.coadjointOrbitSphereDiffeomorph_symm_smul`,
  {forward}`TauCeti.SU2.coadjointOrbitSphereDiffeomorph_smul`: its values, its inverse and its
  equivariance along the double cover.
* {forward}`TauCeti.SU2.comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph`:
  it carries the orbit map to $`x \mapsto \nu_{r x} \circ d\varphi`.
* {forward}`TauCeti.SU2.coadjointRepresentation_comp_specialOrthogonalThreeDualEquiv_smul`: the
  coadjoint action of $`g` sends $`\nu_{r x} \circ d\varphi` to
  $`\nu_{r \varphi(g) x} \circ d\varphi`.
* {forward}`TauCeti.SU2.surjective_toSO3_smul_sphere`: $`\operatorname{SU}(2)` acts transitively on
  $`S^2` through $`\varphi`.
* {forward}`TauCeti.SU2.range_orbitMap_coadjointRepresentation`: the coadjoint orbit of
  $`\nu_{r x_0} \circ d\varphi` is the set of the functionals $`\nu_{r x} \circ d\varphi`, for every
  $`r`.
* {forward}`TauCeti.SU2.mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm`: it pulls
  $`r \sigma` back to the KKS form.
* {forward}`TauCeti.SU2.integralTopForm_coadjointOrbitForm_comp_groupLieAlgebraMap_toSO3`: the KKS
  area of the coadjoint orbit is $`4\pi r`.

## Implementation notes

{forward (full := TauCeti.SU2.coadjointOrbitSphereDiffeomorph_mk)}`coadjointOrbitSphereDiffeomorph_mk`,
{forward (full := TauCeti.SU2.coadjointOrbitSphereDiffeomorph_symm_smul)}`coadjointOrbitSphereDiffeomorph_symm_smul`
and
{forward (full := TauCeti.SU2.coadjointOrbitSphereDiffeomorph_smul)}`coadjointOrbitSphereDiffeomorph_smul`
are deliberately not {attr}`@[simp]`. The type arguments of the coercion in their statements contain
the coadjoint covector several times, so they have tens of thousands of discrimination-tree keys. As
simp lemmas they turned the per-module simp summary in the olean into a chain of 27,113 cells, which
made the olean more than five times larger and every importing module's simp set larger with it. The
leantar bundled with Lean v4.37.0-rc1 recurses along such a chain and overflows its stack when the
build cache is packed or unpacked; the one bundled with v4.37.0-rc2 runs on a thread with a 1 GiB
stack, but the size cost remains. Pass them to {tactic}`simp` by name.

The same problem was fixed for F₄ in
[Tau Ceti PR #46031](https://github.com/TauCetiProject/TauCeti/pull/46031) and
[Tau Ceti PR #46080](https://github.com/TauCetiProject/TauCeti/pull/46080); this module's case is
[Tau Ceti issue #53982](https://github.com/TauCetiProject/TauCeti/issues/53982).

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, second edition, Springer,
  1999, Sections 9.2 and 14.2 ($`\operatorname{SU}(2)`, $`\operatorname{SO}(3)` and their coadjoint
  orbits).
-/

public section

noncomputable section

open Function Metric Matrix WithLp TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti.SU2

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal finrank_euclideanSpace_fin_succ_fact

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The differential of the double cover at the identity, as a linear map. -/
local notation "dφ" => ContinuousLinearMap.toLinearMap (MonoidHom.groupLieAlgebraMap toSO3 I₂ I₃)

/-- The coadjoint stabilizers in `SU(2)`. -/
local notation "Stab" => Representation.stabilizer (Lie.coadjointRepresentation ℝ I₂ SU2)

/-! ### The coadjoint orbit as the sphere -/

variable {r : ℝ} (hr : r ≠ 0) (x₀ : S²)

/-- *The coadjoint orbit of $`\nu_{r x_0} \circ d\varphi` in $`\operatorname{SU}(2)` as the sphere*:
the diffeomorphism $`[g] \mapsto \varphi(g) x_0` from
$`\operatorname{SU}(2) / \operatorname{SU}(2)_{\nu \circ d\varphi}` onto $`S^2`, for
$`\nu = \nu_{r x_0}` and $`r \ne 0`. It is the diffeomorphism $`[g] \mapsto [\varphi g]` onto the
coadjoint orbit $`\operatorname{SO}(3) / \operatorname{SO}(3)_{\nu}`
({name}`MonoidHom.coadjointOrbitDiffeomorph`) followed by the diffeomorphism $`[k] \mapsto k x_0`
onto $`S^2` ({name}`TauCeti.coadjointOrbitSphereDiffeomorph`). -/
def coadjointOrbitSphereDiffeomorph :
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I₂
        (Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ))) (𝓡 2)
      (SU2 ⧸ Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) S² ∞ :=
  (toSO3.coadjointOrbitDiffeomorph bijective_groupLieAlgebraMap_toSO3.surjective
      (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))
      (QuotientGroup.mk_surjective.comp toSO3_surjective)).trans
    (_root_.TauCeti.coadjointOrbitSphereDiffeomorph hr x₀)

/-- The diffeomorphism is the diffeomorphism $`[g] \mapsto [\varphi g]` of coadjoint orbits
({name}`MonoidHom.coadjointOrbitDiffeomorph`) followed by the $`\operatorname{SO}(3)` sphere
identification $`[k] \mapsto k x_0` ({name}`TauCeti.coadjointOrbitSphereDiffeomorph`). -/
theorem coe_coadjointOrbitSphereDiffeomorph :
    ⇑(coadjointOrbitSphereDiffeomorph hr x₀) =
      _root_.TauCeti.coadjointOrbitSphereDiffeomorph hr x₀ ∘
        toSO3.coadjointOrbitDiffeomorph bijective_groupLieAlgebraMap_toSO3.surjective
          (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))
          (QuotientGroup.mk_surjective.comp toSO3_surjective) :=
  Diffeomorph.coe_trans _ _

/-- The diffeomorphism sends the coset of {lean}`g` to the rotated point $`\varphi(g) \cdot x_0`. -/
theorem coadjointOrbitSphereDiffeomorph_mk (g : SU2) :
    coadjointOrbitSphereDiffeomorph hr x₀ g = toSO3 g • x₀ := by
  rw [coe_coadjointOrbitSphereDiffeomorph, Function.comp_apply,
    MonoidHom.coadjointOrbitDiffeomorph_mk, _root_.TauCeti.coadjointOrbitSphereDiffeomorph_mk]

/-- The inverse of the diffeomorphism sends the rotated point $`\varphi(g) \cdot x_0` to the coset
of {lean}`g`. -/
theorem coadjointOrbitSphereDiffeomorph_symm_smul (g : SU2) :
    (coadjointOrbitSphereDiffeomorph hr x₀).symm (toSO3 g • x₀) = g := by
  rw [← coadjointOrbitSphereDiffeomorph_mk hr x₀ g, Diffeomorph.symm_apply_apply]

/-- The diffeomorphism is equivariant along the double cover: it sends $`g \cdot y` to
$`\varphi(g) \cdot \Phi y`. -/
theorem coadjointOrbitSphereDiffeomorph_smul (g : SU2)
    (y : SU2 ⧸ Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) :
    coadjointOrbitSphereDiffeomorph hr x₀ (g • y) =
      toSO3 g • coadjointOrbitSphereDiffeomorph hr x₀ y := by
  induction y using QuotientGroup.induction_on with | H h =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, coadjointOrbitSphereDiffeomorph_mk,
    coadjointOrbitSphereDiffeomorph_mk, map_mul, mul_smul]

/-- *The diffeomorphism intertwines the orbit maps.* The point {lean}`y` of the coadjoint orbit is
the functional $`\nu_{r x} \circ d\varphi` of its image $`x` in $`S^2`: the orbit map
$`[g] \mapsto \operatorname{Ad}^*_g(\nu \circ d\varphi)` becomes the parametrization
$`x \mapsto \nu_{r x} \circ d\varphi` of the coadjoint sphere of radius $`|r|`. -/
theorem comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph
    (y : SU2 ⧸ Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) :
    (specialOrthogonalThreeDualEquiv
        (r • ofLp (coadjointOrbitSphereDiffeomorph hr x₀ y : ℝ³))).comp dφ =
      (Lie.coadjointRepresentation ℝ I₂ SU2).orbitMap
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ) y := by
  rw [← MonoidHom.orbitMap_coadjointOrbitDiffeomorph_comp_groupLieAlgebraMap _
      bijective_groupLieAlgebraMap_toSO3.surjective _
      (QuotientGroup.mk_surjective.comp toSO3_surjective),
    ← specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph hr x₀,
    coe_coadjointOrbitSphereDiffeomorph, Function.comp_apply]

/-- *The coadjoint action of $`\operatorname{SU}(2)` rotates the coadjoint spheres*:
$`\operatorname{Ad}^*_g(\nu_{r x} \circ d\varphi)` is $`\nu_{r \varphi(g) x} \circ d\varphi`, for
every {lean}`r`, including $`r = 0`, where both sides vanish. -/
theorem coadjointRepresentation_comp_specialOrthogonalThreeDualEquiv_smul (r : ℝ) (g : SU2)
    (x : S²) :
    Lie.coadjointRepresentation ℝ I₂ SU2 g
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x : ℝ³))).comp dφ) =
      (specialOrthogonalThreeDualEquiv (r • ofLp ((toSO3 g • x : S²) : ℝ³))).comp dφ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [zero_smul, map_zero, LinearMap.zero_comp]
  · have h := comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph hr x g
    rw [coadjointOrbitSphereDiffeomorph_mk, Representation.orbitMap_mk] at h
    exact h.symm

/-- $`\operatorname{SU}(2)` acts transitively on $`S^2` through the double cover $`\varphi`. -/
theorem surjective_toSO3_smul_sphere : Surjective fun g : SU2 ↦ toSO3 g • x₀ :=
  (surjective_specialOrthogonalGroup_smul_sphere x₀).comp toSO3_surjective

/-- *The coadjoint orbits of $`\operatorname{SU}(2)` are spheres.* The coadjoint orbit of
$`\nu_{r x_0} \circ d\varphi` consists of the functionals $`\nu_{r x} \circ d\varphi` for
$`x \in S^2`, for every {lean}`r`. For $`r = 0` the sphere collapses to the point $`0`. -/
theorem range_orbitMap_coadjointRepresentation (r : ℝ) :
    Set.range ((Lie.coadjointRepresentation ℝ I₂ SU2).orbitMap
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) =
      Set.range fun x : S² ↦ (specialOrthogonalThreeDualEquiv (r • ofLp (x : ℝ³))).comp dφ := by
  rw [Representation.range_orbitMap, ← (surjective_toSO3_smul_sphere x₀).range_comp]
  exact congrArg Set.range
    (funext (coadjointRepresentation_comp_specialOrthogonalThreeDualEquiv_smul r · x₀))

/-- *The coadjoint orbit of $`\operatorname{SU}(2)` through $`\nu_{r x_0} \circ d\varphi` is the
sphere with $`r \sigma`.* The diffeomorphism $`[g] \mapsto \varphi(g) x_0` pulls the multiple
$`r \sigma` of the area form of $`S^2` back to the Kirillov–Kostant–Souriau form of
$`\nu_{r x_0} \circ d\varphi`: it is a symplectomorphism
$`(\operatorname{SU}(2) / \operatorname{SU}(2)_{\nu \circ d\varphi}, \omega_{\nu \circ d\varphi}) \simeq (S^2, r \sigma)`.
-/
theorem mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm :
    SmoothForm.mpullback (coadjointOrbitSphereDiffeomorph hr x₀)
        (coadjointOrbitSphereDiffeomorph hr x₀).contMDiff (r • sphereAreaForm) =
      Module.Dual.coadjointOrbitForm
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ) := by
  let Ψ := toSO3.coadjointOrbitDiffeomorph bijective_groupLieAlgebraMap_toSO3.surjective
    (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))
    (QuotientGroup.mk_surjective.comp toSO3_surjective)
  let Φ := _root_.TauCeti.coadjointOrbitSphereDiffeomorph hr x₀
  rw [SmoothForm.mpullback_congr _ (Φ.contMDiff.comp Ψ.contMDiff)
      (coe_coadjointOrbitSphereDiffeomorph hr x₀),
    ← SmoothForm.mpullback_mpullback _ _ Ψ.contMDiff Φ.contMDiff,
    _root_.TauCeti.mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm,
    MonoidHom.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm]

/-- *The Kirillov–Kostant–Souriau area of a coadjoint orbit of $`\operatorname{SU}(2)` is
$`4\pi r`.* Orient the coadjoint orbit
$`\operatorname{SU}(2) / \operatorname{SU}(2)_{\nu \circ d\varphi}` of $`\nu = \nu_{r x_0}` by an
orientation {lean}`o` for which the diffeomorphism $`[g] \mapsto \varphi(g) x_0` onto $`S^2`, with
its outward-normal orientation, preserves orientation. Then the KKS form of {forward_lean}`ν ∘ dφ`
integrates to $`4\pi r` over the orbit, the area of the corresponding coadjoint orbit of
$`\operatorname{SO}(3)`
({name}`TauCeti.integralTopForm_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul`). -/
theorem integralTopForm_coadjointOrbitForm_comp_groupLieAlgebraMap_toSO3
    (o : Manifold.Orientation 𝓘(ℝ, Subgroup.QuotientModelSpace I₂
      (Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ))) _ (Fin 2))
    (ho : ∀ y, Manifold.Orientation.IsOrientationPreservingAt o
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      (coadjointOrbitSphereDiffeomorph hr x₀) y) :
    integralTopForm o
        (Module.Dual.coadjointOrbitForm
          ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)).val =
      4 * Real.pi * r := by
  -- Change variables along the orientation-preserving diffeomorphism onto `S²`.
  rw [← mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr x₀,
    SmoothForm.coe_mpullback,
    Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
      (f := coadjointOrbitSphereDiffeomorph hr x₀)
      (coadjointOrbitSphereDiffeomorph hr x₀).toHomeomorph.isOpenEmbedding ho (by simp),
    integralTopForm_smul_sphereAreaForm]

end TauCeti.SU2
