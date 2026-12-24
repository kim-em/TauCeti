/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic

import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import scripts.DocRoles

set_option doc.verso true

/-!
# The critical Hessian of the height function on the sphere

Let $`v` be a unit vector of a real inner product space $`E` of dimension $`n + 1`, and let
$`h_v(x) = \langle x, v \rangle` be the height function on the unit sphere
({name}`TauCeti.sphereHeight`). Its critical points are the poles $`\pm v`, and there its critical
Hessian is

$`\operatorname{Hess}_x h_v(a, b) = -h_v(x) \langle a, b \rangle`,

where the tangent vectors $`a`, $`b` are read in $`E` through the differential of the inclusion of
the sphere ({forward}`TauCeti.criticalHessian_sphereHeight`): minus the inner product at the north
pole $`v`, where $`h_v = 1`, and the inner product at the south pole $`-v`, where $`h_v = -1`. This
is the second fundamental form $`\operatorname{II}(a, b) = -\langle a, b \rangle x` of the unit
sphere paired with the height direction $`v`, as for any linear function restricted to a
hypersurface at a critical point.

The computation takes place in the preferred chart at the north pole, stereographic projection from
the south pole. There the height is {name}`TauCeti.stereographicHeight`, whose second derivative at
the origin is minus the inner product ({name}`TauCeti.fderiv_fderiv_stereographicHeight_zero`), and
the differential of the inclusion of the sphere is isometric at the centre of the chart
({name}`TauCeti.inner_mvfderiv_subtypeVal_sphere`).

## Main results

* {forward}`TauCeti.criticalHessian_sphereHeight_self`: the critical Hessian at the north pole.
* {forward}`TauCeti.criticalHessian_sphereHeight_neg`: the critical Hessian at the south pole.
* {forward}`TauCeti.criticalHessian_sphereHeight`: the critical Hessian at a critical point $`x` is
  $`-h_v(x)` times the inner product.
* {forward}`TauCeti.criticalPoints_mul_sphereHeight`: for $`c \ne 0`, the critical points of the
  rescaled height $`c h_v` are $`\pm v`; by {name}`TauCeti.IsMorse.const_smul` it is a Morse
  function.
* {forward}`TauCeti.criticalHessian_mul_sphereHeight` and
  {forward}`TauCeti.manifoldMorseIndex_mul_sphereHeight`: the critical Hessian of the rescaled
  height $`c h_v` at a critical point $`x` is $`-c h_v(x)` times the inner product, so its Morse
  index is $`n` when $`c h_v(x) > 0` and $`0` otherwise.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (the second fundamental form of a hypersurface).
-/

public section

open Metric Module
open scoped Manifold InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- *The Hessian of the height at the north pole.* At the north pole {lean}`v` the critical Hessian
of the height {lean}`fun x : E ↦ ⟪x, (v : E)⟫_ℝ` is minus the inner product of tangent vectors read
in {lean}`E`. -/
theorem criticalHessian_sphereHeight_self (v : sphere (0 : E) 1) (a b : TangentSpace (𝓡 n) v) :
    criticalHessian (𝓡 n) (sphereHeight v) v a b =
      -⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) v a,
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) v b⟫_ℝ := by
  rw [criticalHessian_apply_eq_fderiv_fderiv, sphereHeight_comp_extChartAt_symm,
    extChartAt_sphere_apply_self, fderiv_fderiv_stereographicHeight_zero, neg_apply, neg_apply,
    innerSL_apply_apply, inner_mvfderiv_subtypeVal_sphere]

/-- *The Hessian of the height at the south pole.* At the south pole $`-v` the critical Hessian of
the height {lean}`fun x : E ↦ ⟪x, (v : E)⟫_ℝ` is the inner product of tangent vectors read in
{lean}`E`. -/
theorem criticalHessian_sphereHeight_neg (v : sphere (0 : E) 1)
    (a b : TangentSpace (𝓡 n) (-v)) :
    criticalHessian (𝓡 n) (sphereHeight v) (-v) a b =
      ⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (-v) a,
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (-v) b⟫_ℝ := by
  have h := criticalHessian_sphereHeight_self (n := n) (-v) a b
  rw [sphereHeight_neg, criticalHessian_neg, neg_apply, neg_apply] at h
  exact neg_injective h

/-- *The Hessian of the height at its critical points.* At a critical point {lean}`x` of the height
$`h_v(x) = \langle x, v \rangle`, one of the poles $`\pm v`, the critical Hessian is $`-h_v(x)`
times the inner product of tangent vectors read in {lean}`E`: the second fundamental form
$`\operatorname{II}(a, b) = -\langle a, b \rangle x` of the unit sphere paired with the height
direction {lean}`v`. -/
theorem criticalHessian_sphereHeight {v x : sphere (0 : E) 1}
    (hx : x ∈ criticalPoints (𝓡 n) (sphereHeight v)) (a b : TangentSpace (𝓡 n) x) :
    criticalHessian (𝓡 n) (sphereHeight v) x a b =
      -(sphereHeight v x * ⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x a,
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x b⟫_ℝ) := by
  rw [criticalPoints_sphereHeight, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · rw [criticalHessian_sphereHeight_self, sphereHeight_self, one_mul]
  · rw [criticalHessian_sphereHeight_neg, sphereHeight_neg_self, neg_one_mul, neg_neg]

/-- *The Hessian of a rescaled height at its critical points.* At a critical point {lean}`x` of the
height $`h_v`, the critical Hessian of $`c h_v` is $`-c h_v(x)` times the inner product of tangent
vectors read in {lean}`E`. -/
theorem criticalHessian_mul_sphereHeight (c : ℝ) {v x : sphere (0 : E) 1}
    (hx : x ∈ criticalPoints (𝓡 n) (sphereHeight v)) (a b : TangentSpace (𝓡 n) x) :
    criticalHessian (𝓡 n) (fun y ↦ c * sphereHeight v y) x a b =
      -(c * sphereHeight v x) * ⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x a,
        mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x b⟫_ℝ := by
  have hcomp : (fun y ↦ c * sphereHeight v y) = (fun t ↦ c * t) ∘ sphereHeight v := rfl
  rw [hcomp, criticalHessian_scalar_comp (φ := fun t ↦ c * t) (contMDiff_sphereHeight v x)
      (contDiff_const.mul contDiff_id).contDiffAt hx]
  simp only [smul_apply, smul_eq_mul, criticalHessian_sphereHeight hx, deriv_const_mul_id]
  ring

/-- For $`c \ne 0`, the critical points of the rescaled height $`c h_v` are the poles $`\pm v`. -/
theorem criticalPoints_mul_sphereHeight {c : ℝ} (hc : c ≠ 0) (v : sphere (0 : E) 1) :
    criticalPoints (𝓡 n) (fun y ↦ c * sphereHeight v y) = {v, -v} := by
  ext x
  rw [← criticalPoints_sphereHeight (n := n) v]
  exact mem_criticalPoints_scalar_comp_iff (φ := fun t ↦ c * t)
    ((contMDiff_sphereHeight (m := 1) v x).mdifferentiableAt one_ne_zero) (by simpa using hc)

/-- *The Morse index of a rescaled height.* At a critical point {lean}`x` of the height $`h_v`, the
Morse index of $`c h_v` is {lean}`n` when its Hessian $`-c h_v(x) \langle \cdot, \cdot \rangle` is
negative definite, and $`0` otherwise, when that Hessian is positive semidefinite. -/
theorem manifoldMorseIndex_mul_sphereHeight (c : ℝ) {v x : sphere (0 : E) 1}
    (hx : x ∈ criticalPoints (𝓡 n) (sphereHeight v)) :
    manifoldMorseIndex (𝓡 n) (fun y ↦ c * sphereHeight v y) x =
      if 0 < c * sphereHeight v x then n else 0 := by
  split_ifs with hpos
  · have h := (manifoldMorseIndex_eq_finrank_iff (I := 𝓡 n)).2 fun a ha ↦ by
      rw [criticalHessian_mul_sphereHeight c hx]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hpos)
        (inner_mvfderiv_subtypeVal_sphere_self_pos x ha)
    rwa [finrank_euclideanSpace_fin] at h
  · rw [manifoldMorseIndex_eq_sigNeg_criticalHessian,
      ← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
    intro a
    rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
      criticalHessian_mul_sphereHeight c hx]
    exact mul_nonneg (neg_nonneg.2 (not_lt.1 hpos)) real_inner_self_nonneg

end TauCeti
