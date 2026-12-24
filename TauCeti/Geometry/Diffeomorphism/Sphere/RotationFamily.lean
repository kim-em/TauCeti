/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PlaneRotation
public import TauCeti.Geometry.Diffeomorphism.Covered
public import TauCeti.Geometry.Diffeomorphism.Sphere
public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Manifold.Degree.SphereRotation
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Topology.Algebra.OrthogonalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Geometry.Sphere.Equator
import scripts.DocRoles

set_option doc.verso true

/-!
# The rotation family of a sphere as a family of diffeomorphisms, and $`2`-covering of odd spheres

Let $`E` be a real inner product space with unit sphere $`S^n`, and fix $`p \in S^n`. A unit tangent
vector $`v` of the sphere at $`p`, that is a unit vector of $`p^\perp = (\mathbb{R} \cdot p)^\perp`,
spans with $`p` an oriented plane of $`E`, the image of the linear isometry
$`w \mapsto \operatorname{Re} w \cdot p + \operatorname{Im} w \cdot v` from $`\mathbb{C}`
({forward}`TauCeti.sphereRotationPlane`). A point $`z` of the unit circle rotates this plane by the
angle of $`z`, fixing its orthogonal complement ({name}`LinearIsometry.planeRotation`). This gives a
family of rotations of $`E`, parametrized by $`S^{n-1} \times S^1`
({forward}`TauCeti.sphereRotationIsometry`),

$`R (v, z) p = \operatorname{Re} z \cdot p + \operatorname{Im} z \cdot v`,
$`R (v, z) v = -\operatorname{Im} z \cdot p + \operatorname{Re} z \cdot v`,

and $`R(v, z)` fixes every vector orthogonal to $`p` and $`v`. The rotations depend continuously on
$`(v, z)` in the operator norm, so their restrictions to the sphere form a continuous family of
diffeomorphisms of $`S^n` for the weak Whitney topology ({forward}`TauCeti.sphereRotationDiff`),
landing in the identity path component of $`\operatorname{Diff}^k(S^n)`
({forward}`TauCeti.joined_one_sphereRotationDiff`). Evaluated at $`p`, this family is the rotation
family {name}`TauCeti.sphereRotationFamily` at $`p` of the sphere
({forward}`TauCeti.sphereRotationDiff_apply_self`,
{forward}`TauCeti.evalAt_comp_sphereRotationDiff`).

The rotation family has degree $`2` on odd-dimensional spheres
({name}`Orientation.degreeAtRegularValue_sphereRotationFamily_of_even`). Since it is the evaluation
of a family of diffeomorphisms, the image of the fundamental class of $`S^{n-1} \times S^1` under
that family is a class of $`H_n(\operatorname{Diff}(S^n); \mathbb{Z})` whose evaluation is the image
of the fundamental class under the rotation family, and that image is the degree times $`[S^n]`
({name}`TauCeti.Manifold.Orientation.mapFundamentalClass_eq_degreeAtRegularValue_smul`). So odd
spheres are $`2`-covered by diffeomorphisms, at every base point and for every orientation
({forward}`TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_sphere_two_of_even`; in terms
of the dimension $`n` of the sphere,
{forward}`TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_sphere_of_odd` and
{forward}`TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_euclideanSphere_of_odd`,
including $`S^1`). This is the direct proof of Barraud, Damian, Humilière and Oancea, which needs no
computation of homotopy groups of $`\operatorname{SO}(n)`.

For $`E = \mathbb{R}^N` the rotations are special orthogonal matrices. They form a continuous family
$`S^{N-2} \times S^1 \to \operatorname{SO}(N)` ({forward}`TauCeti.sphereRotationMatrix`) whose orbit
map at $`p` is the rotation family ({forward}`TauCeti.sphereRotationMatrix_smul_self`), so the
rotation family factors through the orbit map $`\operatorname{SO}(N) \to S^{N-1}` of $`p`.

More generally the rotation family has degree $`1 + (-1)^{n - 1}` on $`S^n`, so the fundamental
class of $`S^{n-1} \times S^1` is sent to $`(1 + (-1)^{n - 1}) \cdot [S^n]`
({forward}`Orientation.mapFundamentalClass_sphereRotationFamily`) and $`S^n` is
$`(1 + (-1)^{n - 1})`-covered
({forward}`TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_sphere_one_add_neg_one_pow`).
The comparison of the smooth and homological degrees is applied directly with the product model of
$`S^{n-1} \times S^1` on $`\mathbb{R}^{n-1} \times \mathbb{R}`, which differs from the model
$`\mathbb{R}^n` of $`S^n`.

## Main definitions

* {forward}`TauCeti.sphereRotationPlane` of $`p` and $`v`: the linear isometry
  $`w \mapsto \operatorname{Re} w \cdot p + \operatorname{Im} w \cdot v` from $`\mathbb{C}` onto the
  plane spanned by $`p` and $`v`.
* {forward}`TauCeti.sphereRotationIsometry` of $`p` at $`(v, z)`: the rotation of $`E` by the angle
  of $`z` in that plane.
* {forward}`TauCeti.sphereRotationDiff` of $`p` and $`k`: the rotations as a continuous family of
  $`C^k` diffeomorphisms of the sphere.
* {forward}`TauCeti.sphereRotationMatrix` of $`p`: for $`E = \mathbb{R}^N`, the rotations as a
  continuous family of special orthogonal matrices.

## Main results

* {forward}`TauCeti.sphereRotationIsometry_apply_self`,
  {forward}`TauCeti.sphereRotationIsometry_apply_tangent`,
  {forward}`TauCeti.sphereRotationIsometry_apply_of_inner_eq_zero`: the rotation on $`p`, on $`v`,
  and on vectors orthogonal to both.
* {forward}`TauCeti.continuous_sphereRotationIsometry`: the rotation depends continuously on
  $`(v, z)`.
* {forward}`TauCeti.sphereRotationDiff_apply_self`,
  {forward}`TauCeti.evalAt_comp_sphereRotationDiff`: evaluating the family of diffeomorphisms at
  $`p` (pointwise or via {name}`Diffeomorph.evalAt` at $`p`) gives the rotation family of the
  sphere.
* {forward}`TauCeti.joined_one_sphereRotationDiff`: every diffeomorphism in the family lies in the
  identity path component of $`\operatorname{Diff}^k(S^n)`.
* {forward}`TauCeti.toLinearIsometryEquiv_sphereRotationMatrix`: the matrix
  {forward}`TauCeti.sphereRotationMatrix` of $`p` at $`x` acts on $`\mathbb{R}^N` as the rotation
  {forward}`TauCeti.sphereRotationIsometry` of $`p` at $`x`.
* {forward}`TauCeti.sphereRotationMatrix_smul_self`: the matrices act on $`p` by the rotation
  family.
* {forward}`Orientation.mapFundamentalClass_sphereRotationFamily`: the rotation family sends
  $`[S^m \times S^1]` to $`(1 + (-1)^m) \cdot [S^{m+1}]`.
* {forward}`TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_sphere_one_add_neg_one_pow`:
  $`S^{m+1}` is $`(1 + (-1)^m)`-covered by diffeomorphisms.
* {forward}`TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_sphere_two_of_even`,
  {forward}`TauCeti.HomologicalOrientation.exists_isCoveredByDiffeomorphisms_sphere_of_even`: odd
  spheres are $`2`-covered by diffeomorphisms (the second proof of Proposition 6.34 of
  Barraud–Damian–Humilière–Oancea).
* {forward}`TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_sphere_of_odd`,
  {forward}`TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_euclideanSphere_of_odd`,
  {forward}`TauCeti.HomologicalOrientation.exists_isCoveredByDiffeomorphisms_sphere_of_odd`,
  {forward}`TauCeti.HomologicalOrientation.exists_isCoveredByDiffeomorphisms_euclideanSphere_of_odd`:
  the same, indexed by the odd dimension $`n` of the sphere $`S^n` (the covering input to
  Proposition 6.33 in the second proof of Proposition 6.34).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.3 (second proof of
  Proposition 6.34).
-/

public section

noncomputable section

open Metric Module
open scoped RealInnerProductSpace Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

section RotationFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The *plane spanned by a point {lean}`p` of the sphere and a unit tangent vector {lean}`v` at
{lean}`p`*, as the linear isometry
$`w \mapsto \operatorname{Re} w \cdot p + \operatorname{Im} w \cdot v` from $`\mathbb{C}`. It sends
$`1` to {lean}`p` and $`i` to {lean}`v`. -/
def sphereRotationPlane (p : sphere (0 : E) 1) (v : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) :
    ℂ →ₗᵢ[ℝ] E where
  toLinearMap := (Complex.reCLM.smulRight (p : E) +
    Complex.imCLM.smulRight ((v : (ℝ ∙ (p : E))ᗮ) : E)).toLinearMap
  norm_map' w := by
    -- `p` and `v` are orthonormal, and `Re w ^ 2 + Im w ^ 2 = ‖w‖ ^ 2`.
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have hv : ‖((v : (ℝ ∙ (p : E))ᗮ) : E)‖ = 1 := norm_eq_of_mem_sphere v
    have hpv : ⟪(p : E), ((v : (ℝ ∙ (p : E))ᗮ) : E)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (v : (ℝ ∙ (p : E))ᗮ).property
    simp [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right, hpv, hv,
      Complex.sq_norm, Complex.normSq_apply]
    ring

@[simp]
theorem sphereRotationPlane_apply (p : sphere (0 : E) 1) (v : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)
    (w : ℂ) : sphereRotationPlane p v w = w.re • (p : E) + w.im • ((v : (ℝ ∙ (p : E))ᗮ) : E) :=
  (rfl)

/-- The plane spanned by {lean}`p` and $`v` depends continuously on $`v`, in the operator norm. -/
theorem continuous_sphereRotationPlane (p : sphere (0 : E) 1) :
    Continuous fun v : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 ↦
      (sphereRotationPlane p v).toContinuousLinearMap := by
  have hv : Continuous fun v : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 ↦ ((v : (ℝ ∙ (p : E))ᗮ) : E) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  refine ((continuous_const (y := Complex.reCLM.smulRight (p : E))).add
    ((StrongDual.smulRightL ℝ ℂ E Complex.imCLM).continuous.comp hv)).congr fun v ↦ ?_
  ext w
  simp

/-- The *rotation of {lean}`E` by the angle of $`z` in the plane spanned by {lean}`p` and $`v`*, for
a point {lean}`p` of the unit sphere, a unit tangent vector $`v` at {lean}`p` and a point $`z` of
the unit circle of $`\mathbb{C}`. It sends {lean}`p` to
$`\operatorname{Re} z \cdot p + \operatorname{Im} z \cdot v` and $`v` to
$`-\operatorname{Im} z \cdot p + \operatorname{Re} z \cdot v`, and fixes the vectors orthogonal to
{lean}`p` and $`v`. -/
def sphereRotationIsometry (p : sphere (0 : E) 1)
    (x : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1) : E ≃ₗᵢ[ℝ] E :=
  (sphereRotationPlane p x.1).planeRotation ⟨x.2, x.2.property⟩

theorem sphereRotationIsometry_def (p : sphere (0 : E) 1)
    (x : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1) :
    sphereRotationIsometry p x = (sphereRotationPlane p x.1).planeRotation ⟨x.2, x.2.property⟩ :=
  (rfl)

/-- *The rotation moves {lean}`p` along the great circle in the direction $`v`*: it sends {lean}`p`
to $`\operatorname{Re} z \cdot p + \operatorname{Im} z \cdot v`, the value of the rotation family of
the sphere at $`(v, z)`. -/
@[simp]
theorem sphereRotationIsometry_apply_self (p : sphere (0 : E) 1)
    (x : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1) :
    sphereRotationIsometry p x p = sphereRotationFamily p x := by
  simpa [sphereRotationIsometry] using
    (sphereRotationPlane p x.1).planeRotation_apply_map ⟨x.2, x.2.property⟩ 1

/-- The rotation sends the tangent vector $`v` to
$`-\operatorname{Im} z \cdot p + \operatorname{Re} z \cdot v`. -/
@[simp]
theorem sphereRotationIsometry_apply_tangent (p : sphere (0 : E) 1)
    (x : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1) :
    sphereRotationIsometry p x ((x.1 : (ℝ ∙ (p : E))ᗮ) : E) =
      -(x.2 : ℂ).im • (p : E) + (x.2 : ℂ).re • ((x.1 : (ℝ ∙ (p : E))ᗮ) : E) := by
  simpa [sphereRotationIsometry] using
    (sphereRotationPlane p x.1).planeRotation_apply_map ⟨x.2, x.2.property⟩ Complex.I

/-- The rotation fixes the vectors orthogonal to {lean}`p` and to $`v`. -/
theorem sphereRotationIsometry_apply_of_inner_eq_zero (p : sphere (0 : E) 1)
    (x : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1) {y : E} (hp : ⟪(p : E), y⟫ = 0)
    (hv : ⟪((x.1 : (ℝ ∙ (p : E))ᗮ) : E), y⟫ = 0) : sphereRotationIsometry p x y = y := by
  refine LinearIsometry.planeRotation_apply_of_mem_orthogonal _ _ ?_
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨w, rfl⟩
  simp [inner_add_left, real_inner_smul_left, hp, hv]

/-- At angle $`1 \in S^1`, {lean}`sphereRotationIsometry p` is the identity isometry. -/
theorem sphereRotationIsometry_of_coe_eq_one (p : sphere (0 : E) 1)
    (v : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) {z : sphere (0 : ℂ) 1} (hz : (z : ℂ) = 1) :
    sphereRotationIsometry p (v, z) = 1 :=
  (congrArg (sphereRotationPlane p v).planeRotation
    (Circle.ext hz : (⟨z, z.property⟩ : Circle) = 1)).trans
    (sphereRotationPlane p v).planeRotation.map_one

/-- *The rotations depend continuously on the tangent vector and the angle*, in the operator
norm. -/
theorem continuous_sphereRotationIsometry (p : sphere (0 : E) 1) :
    Continuous fun x : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1 ↦
      ((sphereRotationIsometry p x).toContinuousLinearEquiv : E →L[ℝ] E) :=
  ((continuous_sphereRotationPlane p).comp continuous_fst).planeRotation
    ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)

variable [FiniteDimensional ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- *The rotation family of the sphere as a family of diffeomorphisms*: the restrictions to the unit
sphere $`S^n` of the rotations {forward}`TauCeti.sphereRotationIsometry` of $`p` at $`(v, z)`, as a
continuous map from $`S^{n-1} \times S^1` to the group of $`C^k` diffeomorphisms of $`S^n` with the
weak Whitney topology. Its evaluation at {lean}`p` is the rotation family
{lean}`TauCeti.sphereRotationFamily p` ({forward}`TauCeti.evalAt_comp_sphereRotationDiff`). -/
def sphereRotationDiff (p : sphere (0 : E) 1) (k : ℕ∞ω) :
    C(sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1, Diff (𝓡 n) (sphere (0 : E) 1) k) where
  toFun x := LinearIsometryEquiv.unitSphereDiffHom k (sphereRotationIsometry p x)
  continuous_toFun := by
    refine Diffeomorph.continuous_weakWhitney_iff.mpr ?_
    simpa only [LinearIsometryEquiv.unitSphereDiffHom_apply] using
      (continuous_sphereRotationIsometry p).toContMDiffMap_unitSphereDiffeomorph

theorem sphereRotationDiff_apply (p : sphere (0 : E) 1) (k : ℕ∞ω)
    (x : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1) :
    sphereRotationDiff (n := n) p k x =
      LinearIsometryEquiv.unitSphereDiffHom k (sphereRotationIsometry p x) :=
  (rfl)

@[simp]
theorem coe_sphereRotationDiff_apply (p : sphere (0 : E) 1) (k : ℕ∞ω)
    (x : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1) (y : sphere (0 : E) 1) :
    (sphereRotationDiff (n := n) p k x y : E) = sphereRotationIsometry p x y := by
  simp [sphereRotationDiff]

/-- The rotations send {lean}`p` to the value of the rotation family of the sphere. -/
@[simp]
theorem sphereRotationDiff_apply_self (p : sphere (0 : E) 1) (k : ℕ∞ω)
    (x : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1) :
    sphereRotationDiff (n := n) p k x p = sphereRotationFamily p x :=
  Subtype.ext (by simp)

/-- *Evaluating the rotations at {lean}`p` gives the rotation family of the sphere.* -/
theorem evalAt_comp_sphereRotationDiff (p : sphere (0 : E) 1) (k : ℕ∞ω) :
    (Diffeomorph.evalAt p).comp (sphereRotationDiff (n := n) p k) =
      ⟨sphereRotationFamily p, continuous_sphereRotationFamily p⟩ := by
  ext x : 2
  simp

/-- At angle $`1 \in S^1`, {lean}`sphereRotationDiff (n := n) p k` is the identity diffeomorphism.
-/
theorem sphereRotationDiff_of_coe_eq_one (p : sphere (0 : E) 1) (k : ℕ∞ω)
    (v : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) {z : sphere (0 : ℂ) 1} (hz : (z : ℂ) = 1) :
    sphereRotationDiff (n := n) p k (v, z) = 1 := by
  rw [sphereRotationDiff_apply, sphereRotationIsometry_of_coe_eq_one p v hz, map_one]

/-- Every diffeomorphism in {lean}`sphereRotationDiff (n := n) p k` lies in the identity path
component of $`\operatorname{Diff}^k(S^n)`. -/
theorem joined_one_sphereRotationDiff (p : sphere (0 : E) 1) (k : ℕ∞ω)
    (x : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : ℂ) 1) :
    Joined 1 (sphereRotationDiff (n := n) p k x) := by
  have hj : Joined (x.1, Circle.homeomorphSphere 1) x := by
    simpa only [Circle.homeomorphSphere.apply_symm_apply] using
      (PathConnectedSpace.joined (1 : Circle) (Circle.homeomorphSphere.symm x.2)).map
        (continuous_const.prodMk Circle.homeomorphSphere.continuous)
  have hz1 : (Circle.homeomorphSphere 1 : ℂ) = 1 :=
    congrArg Subtype.val Circle.homeomorphSphere_one
  simpa only [sphereRotationDiff_of_coe_eq_one p k x.1 hz1] using
    hj.map (sphereRotationDiff (n := n) p k).continuous

end RotationFamily

/-! ### The rotations as special orthogonal matrices -/

section Matrix

open _root_.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- *The rotations of $`\mathbb{R}^N` in the planes through {lean}`p` as special orthogonal
matrices*: the matrix of the rotation {forward}`TauCeti.sphereRotationIsometry` of $`p` at $`(v, z)`
by the angle of $`z` in the plane spanned by {lean}`p` and $`v`, as a continuous map
$`S^{N-2} \times S^1 \to \operatorname{SO}(N)`. It acts on {lean}`p` by the rotation family of the
sphere ({forward}`TauCeti.sphereRotationMatrix_smul_self`). The coordinates of $`\mathbb{R}^N` are
indexed by an arbitrary finite type {lean}`ι` with $`N` elements. -/
def sphereRotationMatrix (p : sphere (0 : EuclideanSpace ℝ ι) 1) :
    C(sphere (0 : (ℝ ∙ (p : EuclideanSpace ℝ ι))ᗮ) 1 × sphere (0 : ℂ) 1,
      specialOrthogonalGroup ι ℝ) where
  toFun x := ⟨UnitaryGroup.ofLinearIsometryEquiv (sphereRotationIsometry p x),
    mem_specialOrthogonalGroup_iff.2 ⟨(UnitaryGroup.ofLinearIsometryEquiv _).property, by
      rw [← UnitaryGroup.det_toLinearIsometryEquiv,
        UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv, sphereRotationIsometry_def]
      exact LinearIsometry.det_planeRotation _ _⟩⟩
  continuous_toFun := (continuous_subtypeVal.comp (UnitaryGroup.continuous_ofLinearIsometryEquiv
    (continuous_sphereRotationIsometry p))).subtype_mk _

/-- The matrix {lean}`TauCeti.sphereRotationMatrix p x` is the unitary matrix of the rotation
{lean}`TauCeti.sphereRotationIsometry p x`. -/
@[simp]
theorem coe_sphereRotationMatrix (p : sphere (0 : EuclideanSpace ℝ ι) 1)
    (x : sphere (0 : (ℝ ∙ (p : EuclideanSpace ℝ ι))ᗮ) 1 × sphere (0 : ℂ) 1) :
    (sphereRotationMatrix p x : Matrix ι ι ℝ) =
      UnitaryGroup.ofLinearIsometryEquiv (sphereRotationIsometry p x) :=
  (rfl)

/-- The matrix {lean}`TauCeti.sphereRotationMatrix p x`, as a unitary matrix through the inclusion
of $`\operatorname{SO}(N)` in $`O(N)` along which $`\operatorname{SO}(N)` acts on the sphere, acts
on $`\mathbb{R}^N` as the rotation {lean}`TauCeti.sphereRotationIsometry p x`. -/
@[simp]
theorem toLinearIsometryEquiv_sphereRotationMatrix (p : sphere (0 : EuclideanSpace ℝ ι) 1)
    (x : sphere (0 : (ℝ ∙ (p : EuclideanSpace ℝ ι))ᗮ) 1 × sphere (0 : ℂ) 1) :
    UnitaryGroup.toLinearIsometryEquiv
        (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup (sphereRotationMatrix p x)) =
      sphereRotationIsometry p x :=
  UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv _

/-- The matrix {lean}`TauCeti.sphereRotationMatrix p x` acts on the unit sphere as the rotation
{lean}`TauCeti.sphereRotationIsometry p x`. -/
theorem sphereRotationMatrix_smul (p : sphere (0 : EuclideanSpace ℝ ι) 1)
    (x : sphere (0 : (ℝ ∙ (p : EuclideanSpace ℝ ι))ᗮ) 1 × sphere (0 : ℂ) 1)
    (y : sphere (0 : EuclideanSpace ℝ ι) 1) :
    sphereRotationMatrix p x • y = sphereRotationIsometry p x • y := by
  rw [← toLinearIsometryEquiv_sphereRotationMatrix]
  rfl

/-- *The matrices act on {lean}`p` by the rotation family of the sphere.* -/
@[simp]
theorem sphereRotationMatrix_smul_self (p : sphere (0 : EuclideanSpace ℝ ι) 1)
    (x : sphere (0 : (ℝ ∙ (p : EuclideanSpace ℝ ι))ᗮ) 1 × sphere (0 : ℂ) 1) :
    sphereRotationMatrix p x • p = sphereRotationFamily p x :=
  Subtype.ext <| by
    rw [sphereRotationMatrix_smul, LinearIsometryEquiv.coe_smul_unitSphere,
      sphereRotationIsometry_apply_self]

end Matrix

/-! ### Odd spheres are covered by rotations -/

section Covering

attribute [local instance low] chartedSpaceProd

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ}
  [Fact (finrank ℝ F = m + 1 + 1)]

/-- Pushing forward the product fundamental class of $`S^m \times S^1` along
{lean}`sphereRotationFamily p` yields $`(1 + (-1)^m)` times the fundamental class of $`S^{m+1}`. -/
theorem _root_.Orientation.mapFundamentalClass_sphereRotationFamily
    (oF : Orientation ℝ F (Fin (m + 1 + 1))) (p : sphere (0 : F) 1)
    (hdim : finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1)) = m + 1 := by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]) :
    (((oF.orthogonalSpanSingleton (ne_zero_of_mem_unit_sphere p)).sphereOrientation.prod
        Complex.orientation.sphereOrientation).toHomologicalOrientation
        hdim).mapFundamentalClass hdim
      ⟨sphereRotationFamily p, continuous_sphereRotationFamily p⟩ =
    (1 + (-1) ^ m) •
      (oF.sphereOrientation.toHomologicalOrientation finrank_euclideanSpace_fin).fundamentalClass
        finrank_euclideanSpace_fin := by
  have := connectedSpace_sphere (E := F) (m + 1)
  obtain ⟨q, hqp, hqp'⟩ := exists_ne_and_ne_neg_sphere
    (by rw [Fact.out (p := finrank ℝ F = m + 1 + 1)]; omega) p
  refine (Manifold.Orientation.mapFundamentalClass_eq_degreeAtRegularValue_smul hdim
    finrank_euclideanSpace_fin _ oF.sphereOrientation
    (isRegularValue_sphereRotationFamily p hqp hqp')).trans ?_
  rw [ContinuousMap.coe_mk, oF.degreeAtRegularValue_sphereRotationFamily p hqp hqp']
  -- `mapFundamentalClass` and `fundamentalClass` have definitionally equal carrier types
  -- (`singularHomologyFunctor` vs `SSet.homology`).
  rfl

namespace HomologicalOrientation

/-- *Spheres covered by rotations.* The unit sphere $`S^{m+1}` of an $`(m + 2)`-dimensional real
inner product space is $`(1 + (-1)^m)`-covered by $`C^k` diffeomorphisms at every base point, for
every orientation and every smoothness exponent {lean}`k`: the rotations of $`S^{m+1}` parametrized
by $`S^m \times S^1` push the fundamental class of $`S^m \times S^1` to a class of
$`H_{m+1}(\operatorname{Diff}(S^{m+1}); \mathbb{Z})` evaluating to $`(1 + (-1)^m) \cdot [S^{m+1}]`,
since their evaluation at the base point is the rotation family. -/
theorem isCoveredByDiffeomorphisms_sphere_one_add_neg_one_pow
    (o : HomologicalOrientation (sphere (0 : F) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (k : ℕ∞ω) (x₀ : sphere (0 : F) 1) :
    o.IsCoveredByDiffeomorphisms finrank_euclideanSpace_fin k x₀ (1 + (-1) ^ m) := by
  have := connectedSpace_sphere (E := F) (m + 1)
  -- Every orientation is the outward-normal orientation up to sign.
  let oF : Orientation ℝ F (Fin (m + 1 + 1)) :=
    (finBasisOfFinrankEq ℝ F (Fact.out : finrank ℝ F = m + 1 + 1)).orientation
  let o₀ := oF.sphereOrientation.toHomologicalOrientation finrank_euclideanSpace_fin
  refine (isCoveredByDiffeomorphisms_iff_of_preconnectedSpace o₀ o x₀ x₀).1 ?_
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1)) = m + 1 := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  refine .of_mapFundamentalClass
    (((oF.orthogonalSpanSingleton (ne_zero_of_mem_unit_sphere x₀)).sphereOrientation.prod
      Complex.orientation.sphereOrientation).toHomologicalOrientation hdim)
    hdim (sphereRotationDiff (n := m + 1) x₀ k) ?_
  rw [evalAt_comp_sphereRotationDiff, o₀.mapFundamentalClass_id]
  exact oF.mapFundamentalClass_sphereRotationFamily x₀ hdim

/-- *Odd spheres are $`2`-covered by diffeomorphisms* (the second proof of Proposition 6.34 of
Barraud–Damian–Humilière–Oancea). For even {lean}`m`, the odd-dimensional sphere $`S^{m+1}` is
$`2`-covered by diffeomorphisms, at every base point, for every orientation and every smoothness
exponent. -/
theorem isCoveredByDiffeomorphisms_sphere_two_of_even
    (o : HomologicalOrientation (sphere (0 : F) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (hm : Even m) (k : ℕ∞ω) (x₀ : sphere (0 : F) 1) :
    o.IsCoveredByDiffeomorphisms finrank_euclideanSpace_fin k x₀ 2 := by
  have h := o.isCoveredByDiffeomorphisms_sphere_one_add_neg_one_pow k x₀
  rwa [hm.neg_one_pow, one_add_one_eq_two] at h

/-- *Odd spheres are $`\mathcal{l}`-covered by diffeomorphisms for some $`\mathcal{l} > 0`*, without
any torsion hypothesis on homotopy groups of orthogonal groups. -/
theorem exists_isCoveredByDiffeomorphisms_sphere_of_even
    (o : HomologicalOrientation (sphere (0 : F) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1))
    (hm : Even m) (k : ℕ∞ω) (x₀ : sphere (0 : F) 1) :
    ∃ ℓ : ℤ, 0 < ℓ ∧ o.IsCoveredByDiffeomorphisms finrank_euclideanSpace_fin k x₀ ℓ :=
  ⟨2, two_pos, o.isCoveredByDiffeomorphisms_sphere_two_of_even hm k x₀⟩

/-- *Odd-dimensional spheres are $`2`-covered by diffeomorphisms* (the covering step in the second
proof of Proposition 6.34 of Barraud–Damian–Humilière–Oancea). Whenever {lean}`n` is odd, the
{lean}`n`-dimensional unit sphere $`S^n` of {lean}`E` is $`2`-covered by $`C^k` diffeomorphisms at
every base point {lean}`x₀`, for every homological orientation {lean}`o` and every smoothness
exponent {lean}`k : ℕ∞ω`, with no homotopy-group torsion hypothesis. -/
theorem isCoveredByDiffeomorphisms_sphere_of_odd
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : Odd n)
    (o : HomologicalOrientation (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)) n)
    (k : ℕ∞ω) (x₀ : sphere (0 : E) 1) :
    o.IsCoveredByDiffeomorphisms finrank_euclideanSpace_fin k x₀ 2 := by
  obtain ⟨j, rfl⟩ := hn
  exact o.isCoveredByDiffeomorphisms_sphere_two_of_even (even_two_mul j) k x₀

/-- *Odd-dimensional spheres are $`\mathcal{l}`-covered by diffeomorphisms for some
$`\mathcal{l} > 0`* (via $`\mathcal{l} = 2`, the covering input to Proposition 6.33 in the second
proof of Proposition 6.34 of Barraud–Damian–Humilière–Oancea). -/
theorem exists_isCoveredByDiffeomorphisms_sphere_of_odd
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)] (hn : Odd n)
    (o : HomologicalOrientation (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)) n)
    (k : ℕ∞ω) (x₀ : sphere (0 : E) 1) :
    ∃ ℓ : ℤ, 0 < ℓ ∧ o.IsCoveredByDiffeomorphisms finrank_euclideanSpace_fin k x₀ ℓ :=
  ⟨2, two_pos, o.isCoveredByDiffeomorphisms_sphere_of_odd hn k x₀⟩

/-- *Every odd-dimensional Euclidean sphere $`S^n` is $`2`-covered by $`C^k` diffeomorphisms* (the
covering step in the second proof of Proposition 6.34 of Barraud–Damian–Humilière–Oancea). -/
theorem isCoveredByDiffeomorphisms_euclideanSphere_of_odd {n : ℕ} (hn : Odd n)
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace ℝ (Fin n)) n)
    (k : ℕ∞ω) (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    o.IsCoveredByDiffeomorphisms finrank_euclideanSpace_fin k x₀ 2 :=
  letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  o.isCoveredByDiffeomorphisms_sphere_of_odd hn k x₀

/-- *Every odd-dimensional Euclidean sphere $`S^n` is $`\mathcal{l}`-covered by $`C^k`
diffeomorphisms for some $`\mathcal{l} > 0`* (namely $`\mathcal{l} = 2`). -/
theorem exists_isCoveredByDiffeomorphisms_euclideanSphere_of_odd {n : ℕ} (hn : Odd n)
    (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace ℝ (Fin n)) n)
    (k : ℕ∞ω) (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ ℓ : ℤ, 0 < ℓ ∧ o.IsCoveredByDiffeomorphisms finrank_euclideanSpace_fin k x₀ ℓ :=
  ⟨2, two_pos, o.isCoveredByDiffeomorphisms_euclideanSphere_of_odd hn k x₀⟩

end HomologicalOrientation

end Covering

end TauCeti
