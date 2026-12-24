/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.Geometry.Sphere.LinearIsometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Identification of the unit circle in two-dimensional Euclidean space with the complex circle

The unit sphere {lean}`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` is isometric to Mathlib's
complex unit circle {lean}`Circle = {z : ℂ | ‖z‖ = 1}` via the standard orthonormal basis isometry
{name}`Complex.orthonormalBasisOneI`.

## Main declarations

* {forward}`TauCeti.Sphere1`, {forward}`TauCeti.Sphere1.east`: the unit circle in $`\mathbb{R}^2`
  and its point $`(1, 0)`.
* {forward}`TauCeti.EuclideanSpace.sphereIsometryEquivCircle`: the isometry equivalence between the
  unit circle in two-dimensional Euclidean space and {name}`Circle`.
* {forward}`TauCeti.EuclideanSpace.sphereHomeomorphCircle`: the homeomorphism between the unit
  circle in two-dimensional Euclidean space and {name}`Circle`.
* {forward}`TauCeti.EuclideanSpace.coe_sphereIsometryEquivCircle_apply`: forward evaluation of the
  isometry equivalence on underlying points.
* {forward}`TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply`: forward evaluation of the
  homeomorphism on underlying points.
* {forward}`TauCeti.EuclideanSpace.coe_sphereIsometryEquivCircle_symm_apply`: backward evaluation of
  the isometry equivalence on underlying points.
* {forward}`TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_apply`: backward evaluation of
  the homeomorphism on underlying points.
* {forward}`TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp`: the point $`e^{i\theta}` of
  {name}`Circle` corresponds to $`(\cos \theta, \sin \theta)`.
* {forward}`TauCeti.EuclideanSpace.sphereIsometryEquivCircle_neg`: the isometry equivalence negates
  under the antipodal map.
* {forward}`TauCeti.EuclideanSpace.sphereHomeomorphCircle_neg`: the homeomorphism negates under
  the antipodal map.
* {forward}`TauCeti.sphereOneHomeomorphCircle`, {forward}`TauCeti.sphereOneIsoCircle`: Mathlib's
  circle {lean}`TopCat.sphere 1` is homeomorphic, and isomorphic in {name}`TopCat`, to
  {name}`Circle`, lifted to the same universe.
* {forward}`TauCeti.sphereOneIsoCircleUnlifted`: in universe $`0`, {lean}`TopCat.sphere 1` is
  isomorphic in {name}`TopCat` to {name}`Circle` itself.
* {forward}`TauCeti.sphereOnePiIsoCirclePi`: the torus {forward_lean}`ι → TopCat.sphere 1` is
  isomorphic in {name}`TopCat` to the torus {forward_lean}`ι → Circle`, lifted to the same universe.
* {forward}`AddCircle.homeomorphSphere`: an additive circle $`\mathbb{R} / T\mathbb{Z}` with nonzero
  period is homeomorphic to {lean}`TopCat.sphere 1`, through {name}`AddCircle.homeomorphCircle`.
-/

public section

namespace TauCeti

open Metric
open scoped EuclideanSpace

/-- The unit circle $`S^1 \subseteq \mathbb{R}^2`. -/
abbrev Sphere1 : Type := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The point $`(1, 0)` of the unit circle. -/
noncomputable def Sphere1.east : Sphere1 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The point $`(1, 0)` of the unit circle, as a vector of $`\mathbb{R}^2`. -/
@[simp]
theorem Sphere1.coe_east :
    (Sphere1.east : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := by
  rw [Sphere1.east]

namespace EuclideanSpace

noncomputable section

/-- The unit circle in two-dimensional real Euclidean space is isometric to Mathlib's complex
unit circle {name}`Circle`.

Note: {name}`Circle` is by definition the unit sphere {lean}`sphere (0 : ℂ) 1` in $`\mathbb{C}` (via
{lean}`Submonoid.unitSphere ℂ`), so the metric and topological instances agree definitionally with
those on {lean}`sphere (0 : ℂ) 1`. The type ascription {name}`Circle` is therefore definitionally
equal to {lean}`sphere (0 : ℂ) 1`. -/
def sphereIsometryEquivCircle :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ᵢ Circle :=
  LinearIsometryEquiv.unitSphereIsometryEquiv Complex.orthonormalBasisOneI.repr.symm

/-- The unit circle in two-dimensional real Euclidean space is homeomorphic to Mathlib's complex
unit circle {name}`Circle`. -/
def sphereHomeomorphCircle :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
  sphereIsometryEquivCircle.toHomeomorph

/-- The Euclidean-circle isometry is the standard orthonormal-coordinate isometry on
underlying points. -/
@[simp]
lemma coe_sphereIsometryEquivCircle_apply
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (sphereIsometryEquivCircle x : ℂ) = Complex.orthonormalBasisOneI.repr.symm x :=
  LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply Complex.orthonormalBasisOneI.repr.symm x

/-- The Euclidean-circle homeomorphism is the standard orthonormal-coordinate isometry on
underlying points. -/
@[simp]
lemma coe_sphereHomeomorphCircle_apply
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (sphereHomeomorphCircle x : ℂ) = Complex.orthonormalBasisOneI.repr.symm x :=
  coe_sphereIsometryEquivCircle_apply x

/-- The inverse Euclidean-circle isometry is the standard coordinate representation on
underlying points. -/
@[simp]
lemma coe_sphereIsometryEquivCircle_symm_apply (z : Circle) :
    (sphereIsometryEquivCircle.symm z : EuclideanSpace ℝ (Fin 2)) =
      Complex.orthonormalBasisOneI.repr (z : ℂ) := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  rw [← coe_sphereIsometryEquivCircle_apply, IsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- The inverse Euclidean-circle homeomorphism is the standard coordinate representation on
underlying points. -/
@[simp]
lemma coe_sphereHomeomorphCircle_symm_apply (z : Circle) :
    (sphereHomeomorphCircle.symm z : EuclideanSpace ℝ (Fin 2)) =
      Complex.orthonormalBasisOneI.repr (z : ℂ) :=
  coe_sphereIsometryEquivCircle_symm_apply z

/-- The point $`e^{i\theta}` of {name}`Circle` corresponds to the point
$`(\cos \theta, \sin \theta)` of the unit circle in $`\mathbb{R}^2`. -/
lemma coe_sphereHomeomorphCircle_symm_exp (θ : ℝ) :
    (sphereHomeomorphCircle.symm (Circle.exp θ) : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos θ, Real.sin θ] := by
  rw [coe_sphereHomeomorphCircle_symm_apply]
  ext j
  fin_cases j <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The Euclidean-circle isometry negates under the antipodal map. -/
@[simp]
lemma sphereIsometryEquivCircle_neg
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereIsometryEquivCircle (-x) = -(sphereIsometryEquivCircle x) := by
  ext
  simp [map_neg]

/-- The Euclidean-circle homeomorphism negates under the antipodal map. -/
@[simp]
lemma sphereHomeomorphCircle_neg
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereHomeomorphCircle (-x) = -(sphereHomeomorphCircle x) :=
  sphereIsometryEquivCircle_neg x

end

end EuclideanSpace

section TopCatSphere

/-! ### Mathlib's circle {lean}`TopCat.sphere 1` -/

noncomputable section

universe u

/-- Mathlib's circle {lean}`TopCat.sphere 1`, the unit circle of $`\mathbb{R}^2` lifted to universe
$`u`, is homeomorphic to Mathlib's complex unit circle {name}`Circle` lifted to the same universe.
-/
def sphereOneHomeomorphCircle : TopCat.sphere.{u} 1 ≃ₜ ULift.{u} Circle :=
  (Homeomorph.ulift.trans EuclideanSpace.sphereHomeomorphCircle).trans Homeomorph.ulift.symm

@[simp]
lemma sphereOneHomeomorphCircle_apply_down (x : TopCat.sphere.{u} 1) :
    (sphereOneHomeomorphCircle x).down = EuclideanSpace.sphereHomeomorphCircle x.down :=
  (rfl)

@[simp]
lemma sphereOneHomeomorphCircle_symm_apply_down (z : ULift.{u} Circle) :
    (sphereOneHomeomorphCircle.symm z).down = EuclideanSpace.sphereHomeomorphCircle.symm z.down :=
  (rfl)

/-- Mathlib's circle {lean}`TopCat.sphere 1` is isomorphic in {name}`TopCat` to Mathlib's complex
unit circle {name}`Circle`, lifted to the same universe. -/
def sphereOneIsoCircle : TopCat.sphere.{u} 1 ≅ TopCat.of (ULift.{u} Circle) :=
  TopCat.isoOfHomeo sphereOneHomeomorphCircle

@[simp]
lemma sphereOneIsoCircle_hom_apply (x : TopCat.sphere.{u} 1) :
    sphereOneIsoCircle.hom x = sphereOneHomeomorphCircle x :=
  (rfl)

@[simp]
lemma sphereOneIsoCircle_inv_apply (z : ULift.{u} Circle) :
    sphereOneIsoCircle.inv z = sphereOneHomeomorphCircle.symm z :=
  (rfl)

/-- The torus {lean}`ι → TopCat.sphere 1` is isomorphic in {name}`TopCat` to the torus
{lean}`ι → Circle`, with {name}`Circle` lifted to the same universe, by
{name}`TauCeti.sphereOneHomeomorphCircle` in each factor. -/
def sphereOnePiIsoCirclePi (ι : Type u) :
    TopCat.of (ι → TopCat.sphere.{u} 1) ≅ TopCat.of (ι → ULift.{u} Circle) :=
  TopCat.isoOfHomeo (Homeomorph.piCongrRight fun _ ↦ sphereOneHomeomorphCircle)

@[simp]
lemma sphereOnePiIsoCirclePi_hom_apply {ι : Type u} (x : ι → TopCat.sphere.{u} 1) (i : ι) :
    (sphereOnePiIsoCirclePi ι).hom x i = sphereOneHomeomorphCircle (x i) :=
  (rfl)

@[simp]
lemma sphereOnePiIsoCirclePi_inv_apply {ι : Type u} (z : ι → ULift.{u} Circle) (i : ι) :
    (sphereOnePiIsoCirclePi ι).inv z i = sphereOneHomeomorphCircle.symm (z i) :=
  (rfl)

/-- Mathlib's circle {lean}`TopCat.sphere 1` in universe $`0` is isomorphic in {name}`TopCat` to
Mathlib's complex unit circle {name}`Circle` itself, without a universe lift. -/
def sphereOneIsoCircleUnlifted : TopCat.sphere.{0} 1 ≅ TopCat.of Circle :=
  sphereOneIsoCircle ≪≫ TopCat.isoOfHomeo Homeomorph.ulift

@[simp]
lemma sphereOneIsoCircleUnlifted_hom_apply (x : TopCat.sphere.{0} 1) :
    sphereOneIsoCircleUnlifted.hom x = EuclideanSpace.sphereHomeomorphCircle x.down :=
  (rfl)

@[simp]
lemma sphereOneIsoCircleUnlifted_inv_apply (z : Circle) :
    sphereOneIsoCircleUnlifted.inv z = ⟨EuclideanSpace.sphereHomeomorphCircle.symm z⟩ :=
  (rfl)

end

end TopCatSphere

end TauCeti

namespace AddCircle

noncomputable section

universe u

variable {T : ℝ}

/-- An additive circle $`\mathbb{R} / T\mathbb{Z}` with nonzero period is homeomorphic to Mathlib's
circle {lean}`TopCat.sphere 1`, through the complex unit circle ({name}`AddCircle.homeomorphCircle`
and {name}`TauCeti.sphereOneHomeomorphCircle`). -/
def homeomorphSphere (hT : T ≠ 0) : AddCircle T ≃ₜ TopCat.sphere.{u} 1 :=
  (homeomorphCircle hT).trans (TauCeti.sphereOneHomeomorphCircle.trans Homeomorph.ulift).symm

@[simp]
lemma homeomorphSphere_apply_down (hT : T ≠ 0) (x : AddCircle T) :
    (homeomorphSphere.{u} hT x).down =
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (toCircle x) :=
  congrArg TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm (homeomorphCircle_apply hT x)

@[simp]
lemma homeomorphSphere_symm_apply (hT : T ≠ 0) (y : TopCat.sphere.{u} 1) :
    (homeomorphSphere hT).symm y =
      (homeomorphCircle hT).symm (TauCeti.EuclideanSpace.sphereHomeomorphCircle y.down) :=
  (rfl)

end

end AddCircle
