/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.Perfect
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere.DoubleCover

import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import scripts.DocRoles

set_option doc.verso true

/-!
# Heights and Betti numbers of the coadjoint spheres of $`\operatorname{SU}(2)`

Let $`\varphi : \operatorname{SU}(2) \to \operatorname{SO}(3)` ({name}`TauCeti.SU2.toSO3`) be the
double cover, with bijective differential $`d\varphi` at the identity, and let $`\nu_m` be the
functional on the Lie algebra of $`\operatorname{SO}(3)` given by $`m \in \mathbb{R}^3`
({name}`TauCeti.specialOrthogonalThreeDualEquiv`). For $`r \ne 0` and a point $`x_0` of the unit
sphere $`S^2 \subset \mathbb{R}^3`, the coadjoint orbit
$`O = \operatorname{SU}(2) / \operatorname{SU}(2)_{\nu}` of $`\nu = \nu_{r x_0} \circ d\varphi` is
identified with $`S^2` by the diffeomorphism $`\Phi : [g] \mapsto \varphi(g) x_0`
({name}`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`), and these orbits are all the nonzero
coadjoint orbits of $`\operatorname{SU}(2)`. This file computes the Morse theory of the heights
$`f_X = \langle\mu, X\rangle` of the orbit map $`\mu : O \to \mathfrak{su}(2)^*`, as the general
theory of heights on coadjoint orbits of compact Lie groups predicts
({module}`TauCeti.Geometry.Symplectic.Coadjoint.Height`).

* *The height is a linear height of the sphere.* Write $`a \in \mathbb{R}^3` for the rotation axis
  of $`d\varphi(X)`, so that $`d\varphi(X)` is the infinitesimal rotation $`a \times_3 \cdot`. Then
  $`f_X = \langle \Phi(\cdot), r a \rangle`
  ({forward}`TauCeti.SU2.orbitMap_coadjointRepresentation_apply_eq_inner`). For $`X \ne 0` the
  vector $`w = r a` is nonzero, and $`f_X` is the positive multiple $`\|w\|` of the height
  $`x \mapsto \langle x, w / \|w\| \rangle` of the sphere composed with $`\Phi`
  ({forward (full := TauCeti.SU2.exists_pos_orbitMap_coadjointRepresentation_apply_eq_smul_sphereHeight_comp)}`exists_pos_orbitMap_coadjointRepresentation_apply_eq_smul_sphereHeight_comp`,
  in the namespace {name}`TauCeti.SU2`).
* *Two critical points, of indices $`0` and $`2`.* Hence for $`X \ne 0` the height $`f_X` is a Morse
  function on $`O` ({forward}`TauCeti.SU2.isMorse_orbitMap_coadjointRepresentation_apply`), with
  exactly one critical point of index $`0`, its minimum, one of index $`2`, its maximum, and none of
  any other index ({forward}`TauCeti.SU2.criticalCount_orbitMap_coadjointRepresentation_apply`).
* *The Betti numbers are $`(1, 0, 1)`.* Heights on coadjoint orbits of compact Lie groups are
  perfect Morse functions
  ({name}`Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard`), so the
  Betti numbers of $`O` over every division ring $`k` are $`b_0 = b_2 = 1` and $`b_j = 0` otherwise
  ({forward}`TauCeti.SU2.bettiNumber_quotient_stabilizer_coadjointRepresentation`), the Betti
  numbers of the sphere $`S^2` ({name}`TauCeti.bettiNumber_sphere`).

## Main results

* {forward}`TauCeti.SU2.orbitMap_coadjointRepresentation_apply_eq_inner`: the height $`f_X` is
  $`\langle \Phi(\cdot), r a \rangle`.
* {forward}`TauCeti.SU2.isMorse_orbitMap_coadjointRepresentation_apply`: for $`X \ne 0`, $`f_X` is
  Morse.
* {forward}`TauCeti.SU2.criticalCount_orbitMap_coadjointRepresentation_apply`: for $`X \ne 0`,
  $`f_X` has one critical point of index $`0`, one of index $`2` and no other.
* {forward}`TauCeti.SU2.bettiNumber_quotient_stabilizer_coadjointRepresentation`: the Betti numbers
  of the coadjoint orbit are $`(1, 0, 1)`.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

noncomputable section

open Function Metric Matrix WithLp TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator RealInnerProductSpace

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

variable {r : ℝ} (hr : r ≠ 0) (x₀ : S²)

include hr in
/-- *The heights of a coadjoint sphere of $`\operatorname{SU}(2)` are linear heights of the sphere.*
On the coadjoint orbit of $`\nu_{r x_0} \circ d\varphi`, the height of {lean}`X` at {lean}`y` is
$`\langle \Phi(y), r a \rangle`, where $`\Phi` is the diffeomorphism onto $`S^2` and $`a` is the
rotation axis of {lean}`dφ X`. -/
theorem orbitMap_coadjointRepresentation_apply_eq_inner (X : GroupLieAlgebra I₂ SU2)
    (y : SU2 ⧸ Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) :
    (Lie.coadjointRepresentation ℝ I₂ SU2).orbitMap
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ) y X =
      ⟪(coadjointOrbitSphereDiffeomorph hr x₀ y : ℝ³),
        r • toLp 2 ((soThreeEquiv ℝ).symm (specialOrthogonalLieAlgebraEquiv (Fin 3) (dφ X)))⟫ := by
  rw [← comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph hr x₀ y,
    real_inner_comm]
  simp [specialOrthogonalThreeDualEquiv_apply, EuclideanSpace.inner_eq_star_dotProduct]

include hr in
/-- *A nonzero height is a positive multiple of a sphere height.* For $`X \ne 0`, the height of
{lean}`X` on the coadjoint orbit of $`\nu_{r x_0} \circ d\varphi` is $`c \cdot (h_v \circ \Phi)` for
some $`c > 0` and a unit vector $`v`, where $`h_v(x) = \langle x, v \rangle` is the height of the
sphere ({name}`TauCeti.sphereHeight`) and $`\Phi` the diffeomorphism onto $`S^2`. -/
theorem exists_pos_orbitMap_coadjointRepresentation_apply_eq_smul_sphereHeight_comp
    {X : GroupLieAlgebra I₂ SU2} (hX : X ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ v : S²,
      (fun y ↦ (Lie.coadjointRepresentation ℝ I₂ SU2).orbitMap
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ) y X) =
        c • (sphereHeight v ∘ coadjointOrbitSphereDiffeomorph hr x₀) := by
  set w : ℝ³ :=
    r • toLp 2 ((soThreeEquiv ℝ).symm (specialOrthogonalLieAlgebraEquiv (Fin 3) (dφ X))) with hw
  -- The axis `a` of `dφ X` is nonzero, since `dφ` and the identifications with `ℝ³` are injective.
  have hw0 : w ≠ 0 := by
    refine smul_ne_zero hr ((toLp_eq_zero 2).not.2 fun h ↦ hX ?_)
    apply bijective_groupLieAlgebraMap_toSO3.injective
    apply (specialOrthogonalLieAlgebraEquiv (Fin 3)).injective
    apply (soThreeEquiv ℝ).symm.injective
    simpa using h
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hv : ‖w‖⁻¹ • w ∈ S² := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  clear_value w
  refine ⟨‖w‖, hn, ⟨‖w‖⁻¹ • w, hv⟩, funext fun y ↦ ?_⟩
  rw [orbitMap_coadjointRepresentation_apply_eq_inner hr x₀ X y, ← hw]
  simp [sphereHeight_apply, inner_smul_right, hn.ne']

include hr in
/-- *Nonzero heights on a coadjoint sphere of $`\operatorname{SU}(2)` are Morse functions.* -/
theorem isMorse_orbitMap_coadjointRepresentation_apply {X : GroupLieAlgebra I₂ SU2} (hX : X ≠ 0) :
    IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I₂
        (Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)))
      (fun y ↦ (Lie.coadjointRepresentation ℝ I₂ SU2).orbitMap
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ) y X) := by
  obtain ⟨c, hc, v, hf⟩ :=
    exists_pos_orbitMap_coadjointRepresentation_apply_eq_smul_sphereHeight_comp hr x₀ hX
  rw [hf]
  exact ((isMorse_sphereHeight v).comp_isLocalDiffeomorph
    (coadjointOrbitSphereDiffeomorph hr x₀).isLocalDiffeomorph).const_smul hc.ne'

include hr in
/-- *A nonzero height on a coadjoint sphere of $`\operatorname{SU}(2)` has two critical points, of
indices $`0` and $`2`.* For $`X \ne 0`, the height of {lean}`X` on the coadjoint orbit of
$`\nu_{r x_0} \circ d\varphi` has exactly one critical point of index $`0`, one of index $`2` and
none of any other index. -/
theorem criticalCount_orbitMap_coadjointRepresentation_apply {X : GroupLieAlgebra I₂ SU2}
    (hX : X ≠ 0) (j : ℕ) :
    criticalCount 𝓘(ℝ, Subgroup.QuotientModelSpace I₂
        (Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)))
      (fun y ↦ (Lie.coadjointRepresentation ℝ I₂ SU2).orbitMap
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ) y X) j =
      (if j = 2 then 1 else 0) + if j = 0 then 1 else 0 := by
  obtain ⟨c, hc, v, hf⟩ :=
    exists_pos_orbitMap_coadjointRepresentation_apply_eq_smul_sphereHeight_comp hr x₀ hX
  rw [hf, criticalCount_const_smul_of_pos hc,
    (coadjointOrbitSphereDiffeomorph hr x₀).isLocalDiffeomorph.criticalCount_comp
      (coadjointOrbitSphereDiffeomorph hr x₀).bijective (by simp) (contMDiff_sphereHeight v),
    criticalCount_sphereHeight]

include hr in
/-- *The Betti numbers of a coadjoint sphere of $`\operatorname{SU}(2)` are $`(1, 0, 1)`.* Over
every division ring {lean}`k`, the coadjoint orbit of $`\nu_{r x_0} \circ d\varphi`, for $`r \ne 0`,
has $`b_0 = b_2 = 1` and $`b_j = 0` for every other {lean}`j`. These are the numbers of critical
points of each index of a nonzero height, a perfect Morse function. -/
theorem bettiNumber_quotient_stabilizer_coadjointRepresentation (k : Type) [DivisionRing k]
    (j : ℕ) :
    bettiNumber k (SU2 ⧸ Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) j =
      (if j = 2 then 1 else 0) + if j = 0 then 1 else 0 := by
  -- Some `X ∈ 𝔰𝔲(2)` is nonzero, since `dφ` is onto the three-dimensional Lie algebra of `SO(3)`.
  have : Nontrivial (GroupLieAlgebra I₃ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three]; norm_num)
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : GroupLieAlgebra I₃ (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
  obtain ⟨X, rfl⟩ := bijective_groupLieAlgebraMap_toSO3.surjective ξ
  have hX : X ≠ 0 := by
    rintro rfl
    exact hξ (map_zero _)
  rw [Module.Dual.bettiNumber_quotient_stabilizer_coadjointRepresentation_eq_ncard _ k
      (isMorse_orbitMap_coadjointRepresentation_apply hr x₀ hX),
    Set.ncard_def, ← criticalCount_def,
    criticalCount_orbitMap_coadjointRepresentation_apply hr x₀ hX]
  split_ifs <;> simp_all

end TauCeti.SU2
