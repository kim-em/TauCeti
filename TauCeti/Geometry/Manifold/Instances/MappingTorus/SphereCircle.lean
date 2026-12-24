/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Orientation
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Geometry.Sphere.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# An oriented mapping torus of $`S^2 \times S^1` built from two reflections

Let $`E` be a three-dimensional real inner product space with unit sphere $`S^2`, let $`v \ne 0` be
a vector of $`E`, and let $`S^1` be the unit circle of $`\mathbb{C}`. The diffeomorphism

$`\tau(p, w) = (\rho(p), \operatorname{conj}(w))`

of $`S^2 \times S^1` ({forward}`TauCeti.sphereCircleReflection` applied to $`v`) reflects the sphere
across the plane $`v^\perp` ($`\rho`, the {name}`Submodule.reflection` across
$`(\mathbb{R} v)^\perp`) and conjugates the circle. For $`E = \mathbb{R}^3` and $`v` the second
coordinate vector this is $`((x, y, z), e^{i\theta}) \mapsto ((x, -y, z), e^{-i\theta})`. It is an
involution.

Each factor of $`\tau` reverses the orientation of its sphere: both are restrictions of linear
isometries of determinant $`-1` ({name}`Orientation.isOrientationReversingAt_unitSphereEquiv`). So
$`\tau` preserves the product orientation of $`S^2 \times S^1`
({forward}`TauCeti.isOrientationPreservingAt_sphereCircleReflection`), and its smooth mapping torus

$`X = (\mathbb{R} \times S^2 \times S^1) / ((t, q) \sim (t + 1, \tau q))`

carries the orientation $`dt` followed by the product orientation
({forward}`TauCeti.sphereCircleReflection.torusOrientation`). It is compact, since $`S^2 \times S^1`
is, so $`X` is an oriented closed four-manifold. Reflecting only the sphere factor would not do: the
mapping torus of $`\rho \times id` is not orientable
({forward}`TauCeti.not_orientable_smoothMappingTorus_prodCongr_refl`).

This is the ambient manifold of a classical example in Morse–Bott theory, not developed in this
file: for a unit vector $`u` orthogonal to $`v` (for $`E = \mathbb{R}^3` and $`v` the second
coordinate vector, the third one, giving the height $`z`), the height $`\langle u, p \rangle` and
the real part of $`w` are invariant under $`\tau`, so for $`0 < \varepsilon < 1` the function
$`[t, p, w] \mapsto \langle u, p \rangle + \varepsilon \operatorname{Re}(w)` is defined on $`X`,
with four critical circles, and the space of its gradient trajectories between two of them is a
Klein bottle. So a Morse–Bott function on an oriented manifold can have nonorientable trajectory
spaces between oriented critical submanifolds.

## Main definitions

* {forward}`TauCeti.sphereCircleReflection` applied to $`v`: the diffeomorphism
  $`(p, w) \mapsto (\rho(p), \operatorname{conj}(w))` of $`S^2 \times S^1`.
* {forward}`TauCeti.sphereCircleReflection.torusOrientation`: the orientation of its mapping torus.

## Main results

* {forward}`TauCeti.isOrientationPreservingAt_sphereCircleReflection`: $`\tau` preserves the product
  orientation of $`S^2 \times S^1`.
* {forward}`TauCeti.det_mfderiv_sphereCircleReflection_pos`: at a fixed point of $`\tau` its
  differential has positive determinant.
* {forward}`TauCeti.orientable_smoothMappingTorus_sphereCircleReflection`: its mapping torus is
  orientable; it is compact by {name}`TauCeti.SmoothMappingTorus.instCompactSpace`.
* {forward}`TauCeti.not_orientable_smoothMappingTorus_prodCongr_refl`: the mapping torus of the
  reflection of the sphere factor alone is not orientable.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (orientations of Morse–Bott trajectory spaces).
* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 15 (orientations of products and of quotients).
-/

public section

noncomputable section

open Metric Module Submodule
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2 + 1)]

/-- A space of dimension $`2 + 1` is finite-dimensional, so its unit sphere is compact. -/
local instance finiteDimensional_sphereCircleAmbient : FiniteDimensional ℝ E :=
  .of_fact_finrank_eq_succ 2

variable (v : E)

/-- The diffeomorphism $`\tau(p, w) = (\rho(p), \operatorname{conj}(w))` of $`S^2 \times S^1`, where
$`\rho` is the reflection of {lean}`E` across the plane $`v^\perp` and $`S^1` is the unit circle of
$`\mathbb{C}`. -/
def sphereCircleReflection :
    (sphere (0 : E) 1 × sphere (0 : ℂ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡 1), (𝓡 2).prod (𝓡 1)⟯
      (sphere (0 : E) 1 × sphere (0 : ℂ) 1) :=
  ((ℝ ∙ v)ᗮ.reflection.unitSphereDiffeomorph ∞).prodCongr
    (Complex.conjLIE.unitSphereDiffeomorph ∞)

/-- $`\tau` is the product of the restrictions to the unit spheres of the reflection across
$`v^\perp` and of complex conjugation. -/
theorem coe_sphereCircleReflection :
    ⇑(sphereCircleReflection v) =
      Prod.map (ℝ ∙ v)ᗮ.reflection.unitSphereEquiv Complex.conjLIE.unitSphereEquiv := by
  rw [sphereCircleReflection, Diffeomorph.coe_prodCongr,
    LinearIsometryEquiv.coe_unitSphereDiffeomorph, LinearIsometryEquiv.coe_unitSphereDiffeomorph]

/-- The sphere coordinate of $`\tau (p, w)` is the reflection $`\rho p` of $`p` across $`v^\perp`.
-/
@[simp]
theorem coe_sphereCircleReflection_apply_fst (x : sphere (0 : E) 1 × sphere (0 : ℂ) 1) :
    ((sphereCircleReflection v x).1 : E) = (ℝ ∙ v)ᗮ.reflection (x.1 : E) :=
  LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply _ _

/-- The circle coordinate of $`\tau (p, w)` is the conjugate of $`w`. -/
@[simp]
theorem coe_sphereCircleReflection_apply_snd (x : sphere (0 : E) 1 × sphere (0 : ℂ) 1) :
    ((sphereCircleReflection v x).2 : ℂ) = (starRingEnd ℂ) (x.2 : ℂ) :=
  LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply _ _

/-- $`\tau` is an involution. -/
@[simp]
theorem sphereCircleReflection_sphereCircleReflection
    (x : sphere (0 : E) 1 × sphere (0 : ℂ) 1) :
    sphereCircleReflection v (sphereCircleReflection v x) = x := by
  ext <;> simp

variable {v}

/-- *$`\tau` preserves the orientation of $`S^2 \times S^1`.* Both of its factors reverse
orientation, so it preserves the product of the outward-normal orientations, for every orientation
{lean}`o` of {lean}`E`. -/
theorem isOrientationPreservingAt_sphereCircleReflection (hv : v ≠ 0)
    (o : Orientation ℝ E (Fin (2 + 1))) (x : sphere (0 : E) 1 × sphere (0 : ℂ) 1) :
    Manifold.Orientation.IsOrientationPreservingAt
      (o.sphereOrientation.prod Complex.orientation.sphereOrientation)
      (o.sphereOrientation.prod Complex.orientation.sphereOrientation)
      (sphereCircleReflection v) x := by
  have hρ := o.isOrientationReversingAt_unitSphereEquiv
    (by rw [← LinearEquiv.coe_det, linearEquiv_det_reflection_orthogonal_singleton hv]
        exact neg_one_lt_zero) x.1
  have hκ := Complex.orientation.isOrientationReversingAt_unitSphereEquiv
    (e := Complex.conjLIE) (by rw [Complex.det_conjLIE]; exact neg_one_lt_zero) x.2
  rw [coe_sphereCircleReflection]
  exact hρ.prodMap hκ

/-- *At a fixed point of $`\tau` its differential has positive determinant.* Both factors fix their
coordinate of the point and are restrictions of linear isometries of determinant $`-1`, so their
differentials have negative determinant (for $`E = \mathbb{R}^3` and {lean}`v` the second coordinate
vector, $`d\tau = \operatorname{diag}(1, -1, -1)` at the poles and at $`w = \pm1`). -/
theorem det_mfderiv_sphereCircleReflection_pos (hv : v ≠ 0)
    {x : sphere (0 : E) 1 × sphere (0 : ℂ) 1}
    (hx : Function.IsFixedPt (sphereCircleReflection v) x) :
    0 < LinearMap.det ((mfderiv ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) (sphereCircleReflection v)
      x).toLinearMap :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
  have hρ := det_mfderiv_unitSphereEquiv_neg (n := 2) (e := (ℝ ∙ v)ᗮ.reflection)
    (by rw [← LinearEquiv.coe_det, linearEquiv_det_reflection_orthogonal_singleton hv]
        exact neg_one_lt_zero)
    (u := x.1) (by rw [← coe_sphereCircleReflection_apply_fst, hx])
  have hκ := det_mfderiv_unitSphereEquiv_neg (n := 1) (e := Complex.conjLIE)
    (by rw [Complex.det_conjLIE]; exact neg_one_lt_zero)
    (u := x.2) (by simpa using
      (coe_sphereCircleReflection_apply_snd v x).symm.trans (congrArg (fun y ↦ (y.2 : ℂ)) hx))
  rw [coe_sphereCircleReflection, mfderiv_prodMap
    ((LinearIsometryEquiv.contMDiff_unitSphereEquiv (n := 2) (k := 2) (m := 1)
      _).mdifferentiableAt one_ne_zero)
    ((LinearIsometryEquiv.contMDiff_unitSphereEquiv (n := 1) (k := 1) (m := 1)
      _).mdifferentiableAt one_ne_zero)]
  -- `rw [LinearMap.det_prodMap]` cannot fire: the factors map `T_{x.i}` to `T_{τ x.i}`, which
  -- agree only definitionally, so the product formula is applied as a term.
  simp only [ContinuousLinearMap.coe_prodMap]
  exact (mul_pos_of_neg_of_neg hρ hκ).trans_eq (LinearMap.det_prodMap _ _).symm

namespace sphereCircleReflection

variable (hv : v ≠ 0) (o : Orientation ℝ E (Fin (2 + 1)))

/-- The orientation of the four-dimensional mapping torus of $`\tau`: the time direction $`dt`
followed by the product orientation of $`S^2 \times S^1` induced by an orientation {lean}`o` of
{lean}`E` and the standard orientation of $`\mathbb{C}`. The quotient map $`(t, q) \mapsto [t, q]`
preserves orientation from the product orientation of $`\mathbb{R} \times S^2 \times S^1`
({name}`TauCeti.SmoothMappingTorus.isOrientationPreservingAt_uncurry_mk`). -/
def torusOrientation :
    Manifold.Orientation (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1)))
      (SmoothMappingTorus (sphereCircleReflection v)) (Fin (1 + (2 + 1))) :=
  SmoothMappingTorus.orientation _ _ (isOrientationPreservingAt_sphereCircleReflection hv o)

/-- The orientation of the mapping torus of $`\tau` is the mapping-torus orientation
{name}`TauCeti.SmoothMappingTorus.orientation` induced by the $`\tau`-invariant product orientation,
so its lemmas, such as {name}`TauCeti.SmoothMappingTorus.isOrientationPreservingAt_uncurry_mk`,
apply to it. -/
theorem torusOrientation_def :
    torusOrientation hv o =
      SmoothMappingTorus.orientation _ _ (isOrientationPreservingAt_sphereCircleReflection hv o) :=
  (rfl)

end sphereCircleReflection

/-- *The mapping torus of $`\tau` is orientable.* It is also compact
({name}`TauCeti.SmoothMappingTorus.instCompactSpace`), so it is an oriented closed four-manifold. -/
theorem orientable_smoothMappingTorus_sphereCircleReflection (hv : v ≠ 0) :
    Orientable (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1)))
      (SmoothMappingTorus (sphereCircleReflection v)) := by
  let b := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = 2 + 1)
  exact ⟨⟨(sphereCircleReflection.torusOrientation hv b.orientation).reindex
    (finCongr (by simp))⟩⟩

/-- *Reflecting only the sphere factor gives a nonorientable mapping torus.* The diffeomorphism
$`(p, w) \mapsto (\rho p, w)` of $`S^2 \times S^1` reverses its orientation, and $`S^2 \times S^1`
is connected. -/
theorem not_orientable_smoothMappingTorus_prodCongr_refl (hv : v ≠ 0) :
    ¬ Orientable (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 1)))
      (SmoothMappingTorus (((ℝ ∙ v)ᗮ.reflection.unitSphereDiffeomorph (n := 2) (k := 2) ∞).prodCongr
        (Diffeomorph.refl (𝓡 1) (sphere (0 : ℂ) 1) ∞))) := by
  have := connectedSpace_sphere (E := E) 2
  have := connectedSpace_sphere (E := ℂ) 1
  let o := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = 2 + 1)).orientation
  let w : sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  have hρ := o.isOrientationReversingAt_unitSphereEquiv
    (by rw [← LinearEquiv.coe_det, linearEquiv_det_reflection_orthogonal_singleton hv]
        exact neg_one_lt_zero) (Classical.arbitrary _)
  refine SmoothMappingTorus.not_orientable_of_isOrientationReversingAt _
    (o.sphereOrientation.prod Complex.orientation.sphereOrientation)
    (x := (Classical.arbitrary _, w)) ?_
  rw [← Manifold.Orientation.isOrientationPreservingAt_neg_right,
    ← Manifold.Orientation.prod_neg_left, Diffeomorph.coe_prodCongr,
    LinearIsometryEquiv.coe_unitSphereDiffeomorph, Diffeomorph.coe_refl]
  exact ((Manifold.Orientation.isOrientationPreservingAt_neg_right _ _ _ _).2 hρ).prodMap
    (Manifold.Orientation.isOrientationPreservingAt_id _ w)

end TauCeti
