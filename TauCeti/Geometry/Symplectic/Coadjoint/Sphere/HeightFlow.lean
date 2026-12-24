/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Morse.MinCriticalCount
public import TauCeti.Geometry.Manifold.Morse.Sphere.Hessian
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
public import TauCeti.LinearAlgebra.CrossProduct.Rodrigues
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.IntegralCurve.Sphere
import TauCeti.LinearAlgebra.CrossProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hamiltonian flows of the heights of the two-sphere

Let $`S^2 \subset \mathbb{R}^3` be the unit sphere with its area form
$`\sigma_x(v, w) = x \cdot (v \times w)` ({name}`TauCeti.sphereAreaForm`), and for a point
$`v \in S^2` and $`a \in \mathbb{R}` let $`H = a h_v` be the rescaled height
$`H(y) = a \langle y, v \rangle` ({name}`TauCeti.sphereHeight`). Its Hamiltonian vector field, for
the convention $`\iota_{X_H} \sigma = dH`, is the rotation field $`x \mapsto a v \times x`
({name}`TauCeti.mvfderiv_hamiltonianVectorField_sphereAreaForm`). This file integrates it: the
Hamiltonian flow of $`H` turns the sphere about the axis $`v` at angular speed $`a`, and its
time-$`t` map is the rotation of angle $`a t` given by Rodrigues' formula
({name}`TauCeti.rodriguesRotation`)

$`\varphi_t(x) = x + \sin(a t)(v \times x) + (1 - \cos(a t))(v \times (v \times x))`

({forward}`TauCeti.ofLp_coe_flowOf_hamiltonianVectorField_mul_sphereHeight`). As the Hamiltonian
does not depend on time, its time-dependent flow from time $`s` to time $`t` is the same rotation,
of angle $`a(t - s)`
({forward}`TauCeti.timeDependentFlowOf_hamiltonianVectorField_mul_sphereHeight`).

So the fixed points of $`\varphi_t` are read off the angle. A point is fixed by $`\varphi_t` exactly
when $`\cos(a(t)) = 1` or the point is one of the poles $`\pm v`
({forward}`TauCeti.flowOf_hamiltonianVectorField_mul_sphereHeight_eq_self_iff`): a rotation of angle
$`a t \notin 2\pi\mathbb{Z}` fixes the two poles and nothing else
({forward}`TauCeti.fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`), while a rotation of
angle in $`2\pi\mathbb{Z}` is the identity
({forward}`TauCeti.flowOf_hamiltonianVectorField_mul_sphereHeight_eq_id`).

These flows test the two sides of the comparison between the fixed points of Hamiltonian
diffeomorphisms and the critical points of functions on $`S^2`, whose least number $`c(S^2)`
({name}`TauCeti.minCriticalCount`) is $`2` ({name}`TauCeti.minCriticalCount_sphere`).

* Every time map of an autonomous Hamiltonian flow has at least $`c(M)` fixed points, since the
  critical points of the Hamiltonian are rest points
  ({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Arnold")}`TauCeti.SmoothTwoForm.IsNondegenerate.minCriticalCount_le_encard_fixedPoints_timeDependentFlowOf`
  in {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). On $`S^2` the bound is attained: a rotation
  that is not the identity has exactly $`c(S^2) = 2` fixed points
  ({forward}`TauCeti.encard_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`).
* Conversely, fixed points of a time map need not be critical points of the Hamiltonian. For
  $`a t \in 2\pi\mathbb{Z}`, $`a \ne 0`, the flow makes full turns, every point of $`S^2` is fixed,
  and only the two poles are critical points of $`H`
  ({forward}`TauCeti.criticalPoints_ssubset_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`).
  So a lower bound for the fixed points of a general Hamiltonian diffeomorphism is not a count of
  equilibria.

## Main results

* {forward}`TauCeti.ofLp_coe_flowOf_hamiltonianVectorField_mul_sphereHeight`: the Hamiltonian flow
  of $`a h_v` is the rotation about $`v` of angle $`a t`, by Rodrigues' formula.
* {forward}`TauCeti.timeDependentFlowOf_hamiltonianVectorField_mul_sphereHeight`: its time-dependent
  flow is the same rotation.
* {forward}`TauCeti.flowOf_hamiltonianVectorField_mul_sphereHeight_eq_self_iff`: its fixed points
  are the poles $`\pm v`, and every point when $`\cos(a(t)) = 1`.
* {forward}`TauCeti.fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`: for
  $`\cos(a(t)) \ne 1` the fixed points are exactly $`\pm v`.
* {forward}`TauCeti.flowOf_hamiltonianVectorField_mul_sphereHeight_eq_id`: for $`\cos(a(t)) = 1` the
  time-$`t` map is the identity.
* {forward}`TauCeti.encard_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`: a rotation
  that is not the identity has exactly $`c(S^2)` fixed points.
* {forward}`TauCeti.criticalPoints_ssubset_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight`:
  for a full turn, the critical points of $`a h_v` are a proper subset of the fixed points.

## Implementation notes

Rodrigues' formula and its properties are {name}`TauCeti.rodriguesRotation` and its API in
{module}`TauCeti.LinearAlgebra.CrossProduct.Rodrigues`. The rotation is recognised as an integral
curve of the Hamiltonian vector field ({forward}`TauCeti.isMIntegralCurve_rotationCurve`) by
comparing velocities in $`\mathbb{R}^3`, through
{name}`TauCeti.isMIntegralCurve_codRestrict_sphere`.

## References

* O. Rodrigues, *Des lois géométriques qui régissent les déplacements d'un système solide dans
  l'espace*, J. Math. Pures Appl. 5 (1840), 380–440 (the rotation formula).
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, second edition, Springer,
  1999, Section 14.6 (the rotations of the sphere as Hamiltonian flows of the heights).
* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, Appendix 9 (fixed points of symplectic diffeomorphisms and
  critical points of functions).
-/

public section

noncomputable section

open Function Metric Module Matrix Set WithLp Real
open scoped Manifold ContDiff EuclideanSpace

namespace TauCeti

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-! ### The flow on the sphere -/

section Sphere

/-- The rescaled height $`a h_v` is the dot product with {lean}`a • ofLp (v : ℝ³)`. -/
private theorem mul_sphereHeight_eq (a : ℝ) (v : S²) :
    (fun y : S² ↦ a * sphereHeight v y) = fun y : S² ↦ ofLp (y : ℝ³) ⬝ᵥ (a • ofLp (v : ℝ³)) := by
  funext y
  simp [sphereHeight_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The Hamiltonian vector field of $`a h_v` is a smooth vector field. -/
private theorem contMDiff_hamiltonianVectorField_mul_sphereHeight (a : ℝ) (v : S²) :
    ContMDiff (𝓡 2) (𝓡 2).tangent 1
      (T% (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y)) :=
  isSymplectic_sphereAreaForm.isNondegenerate.contMDiff_hamiltonianVectorField (by simp)
    (contMDiff_const.mul (contMDiff_sphereHeight v))

/-- The curve in $`\mathbb{R}^3` of the rotations of {lean}`x` about {lean}`v` by the angles $`a t`.
-/
private def rotationCurve (a : ℝ) (v x : S²) (t : ℝ) : ℝ³ :=
  toLp 2 (rodriguesRotation (ofLp (v : ℝ³)) (a * t) (ofLp (x : ℝ³)))

private theorem ofLp_rotationCurve (a : ℝ) (v x : S²) (t : ℝ) :
    ofLp (rotationCurve a v x t) = rodriguesRotation (ofLp (v : ℝ³)) (a * t) (ofLp (x : ℝ³)) :=
  ofLp_toLp 2 _

private theorem rotationCurve_mem_sphere (a : ℝ) (v x : S²) (t : ℝ) :
    rotationCurve a v x t ∈ S² := by
  have hv := EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere v.property
  rw [← toLp_ofLp 2 (rotationCurve a v x t), EuclideanSpace.toLp_mem_sphere_zero_one_iff,
    ofLp_rotationCurve, rodriguesRotation_dotProduct_self hv]
  exact EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere x.property

/-- The rotation curve starts at {lean}`x`. -/
private theorem codRestrict_rotationCurve_zero (a : ℝ) (v x : S²) :
    codRestrict (rotationCurve a v x) S² (rotationCurve_mem_sphere a v x) 0 = x :=
  Subtype.ext <| ofLp_injective 2 <| by
    rw [val_codRestrict_apply, ofLp_rotationCurve, mul_zero, rodriguesRotation_zero]

/-- The rotation curve is smooth. -/
private theorem contDiff_rotationCurve (a : ℝ) (v x : S²) : ContDiff ℝ 1 (rotationCurve a v x) := by
  unfold rotationCurve
  fun_prop

/-- The rotation curve solves $`c' = (a v) \times c` in $`\mathbb{R}^3`. -/
private theorem hasDerivAt_rotationCurve (a : ℝ) (v x : S²) (t : ℝ) :
    HasDerivAt (rotationCurve a v x)
      (toLp 2 ((a • ofLp (v : ℝ³)) ⨯₃ ofLp (rotationCurve a v x t))) t := by
  have h := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t
    (hasDerivAt_rodriguesRotation
      (EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere v.property) (ofLp (x : ℝ³)) a t)
  rw [ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply, comp_def] at h
  rw [ofLp_rotationCurve]
  unfold rotationCurve
  exact h

/-- The rotation of {lean}`x` about {lean}`v` at angular speed {lean}`a` is an integral curve of the
Hamiltonian vector field of $`a h_v`: in $`\mathbb{R}^3` it solves $`c' = (a v) \times c`, which is
the Hamiltonian vector field read through the inclusion of the sphere. -/
private theorem isMIntegralCurve_rotationCurve (a : ℝ) (v x : S²) :
    IsMIntegralCurve (codRestrict (rotationCurve a v x) S² (rotationCurve_mem_sphere a v x))
      (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y) := by
  refine isMIntegralCurve_codRestrict_sphere (contDiff_rotationCurve a v x)
    (rotationCurve_mem_sphere a v x) fun t ↦ ?_
  rw [mul_sphereHeight_eq, mvfderiv_hamiltonianVectorField_sphereAreaForm, Subtype.coe_mk]
  exact hasDerivAt_rotationCurve a v x t

/-- *The Hamiltonian flow of a height of $`S^2` is a rotation.* For the area form of $`S^2`, the
time-{lean}`t` map of the Hamiltonian flow of $`a h_v`, $`h_v(y) = \langle y, v \rangle`, is the
rotation of angle $`a t` about the axis {lean}`v`, given by Rodrigues' formula. -/
theorem ofLp_coe_flowOf_hamiltonianVectorField_mul_sphereHeight (a : ℝ) (v x : S²) (t : ℝ) :
    ofLp ((flowOf (I := 𝓡 2)
      (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y) t x : S²) : ℝ³) =
      rodriguesRotation (ofLp (v : ℝ³)) (a * t) (ofLp (x : ℝ³)) := by
  conv_lhs => rw [← codRestrict_rotationCurve_zero a v x]
  rw [flowOf_eq_of_isMIntegralCurve (I := 𝓡 2)
    (contMDiff_hamiltonianVectorField_mul_sphereHeight a v)
    (isMIntegralCurve_rotationCurve a v x) t,
    val_codRestrict_apply, ofLp_rotationCurve]

/-- The flow of $`a h_v` is the time-independent case of its time-dependent Hamiltonian flow: the
evolution from time {lean}`s` to time {lean}`t` is the time-$`(t - s)` map, the rotation of angle
$`a(t - s)`. -/
theorem timeDependentFlowOf_hamiltonianVectorField_mul_sphereHeight (a : ℝ) (v : S²) (s t : ℝ) :
    timeDependentFlowOf (I := 𝓡 2)
        (fun _ ↦ sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y) s t =
      flowOf (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y) (t - s) := by
  funext x
  -- The rotation through `x` is defined for all time, so the flow is defined at `(t - s, x)`.
  have hmem : (t - s, x) ∈ flowDomain
      (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y) :=
    mem_flowDomain.2 ((isMIntegralCurve_rotationCurve a v x).maximalIntegralCurveInterval_eq_univ
      (codRestrict_rotationCurve_zero a v x) ▸ mem_univ _)
  exact (timeDependentFlowOf_const_eq_flowOf_of_mem
    (contMDiff_hamiltonianVectorField_mul_sphereHeight a v) hmem).2

/-- *The fixed points of a rotation of $`S^2`.* A point is fixed by the time-{lean}`t` map of the
Hamiltonian flow of $`a h_v` exactly when the rotation angle $`a t` has cosine $`1` or the point is
one of the poles $`\pm v`. -/
theorem flowOf_hamiltonianVectorField_mul_sphereHeight_eq_self_iff {a t : ℝ} {v x : S²} :
    flowOf (I := 𝓡 2) (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y)
      t x = x ↔
      cos (a * t) = 1 ∨ x = v ∨ x = -v := by
  have hv := EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere v.property
  have hx := EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere x.property
  have hpole : (ofLp (x : ℝ³) = ofLp (v : ℝ³) ∨ ofLp (x : ℝ³) = -ofLp (v : ℝ³)) ↔
      (x = v ∨ x = -v) := by
    rw [Subtype.ext_iff, Subtype.ext_iff, coe_neg_sphere, ← ofLp_neg, (ofLp_injective 2).eq_iff,
      (ofLp_injective 2).eq_iff]
  rw [Subtype.ext_iff, ← (ofLp_injective 2).eq_iff,
    ofLp_coe_flowOf_hamiltonianVectorField_mul_sphereHeight, rodriguesRotation_eq_self_iff hv,
    cross_eq_zero_iff_eq_or_eq_neg (hv.trans hx.symm), hpole]

/-- A rotation of $`S^2` of angle $`a t` with $`\cos(a(t)) \ne 1` fixes exactly the poles $`\pm v`.
-/
theorem fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight {a t : ℝ} (v : S²)
    (h : cos (a * t) ≠ 1) :
    fixedPoints (flowOf (I := 𝓡 2) (sphereAreaForm.hamiltonianVectorField fun y : S² ↦
      a * sphereHeight v y) t) = {v, -v} := by
  ext x
  simp only [mem_fixedPoints, IsFixedPt, h, false_or, mem_insert_iff, mem_singleton_iff,
    flowOf_hamiltonianVectorField_mul_sphereHeight_eq_self_iff]

/-- A rotation of $`S^2` of angle $`a t` with $`\cos(a(t)) = 1`, a whole number of turns, is the
identity. -/
theorem flowOf_hamiltonianVectorField_mul_sphereHeight_eq_id {a t : ℝ} (v : S²)
    (h : cos (a * t) = 1) :
    flowOf (I := 𝓡 2) (sphereAreaForm.hamiltonianVectorField fun y : S² ↦ a * sphereHeight v y)
      t = id :=
  funext fun _ ↦ flowOf_hamiltonianVectorField_mul_sphereHeight_eq_self_iff.2 (Or.inl h)

/-- *Rotations attain the critical-point bound on $`S^2`.* A rotation of $`S^2` that is not the
identity, the time-{lean}`t` map of the Hamiltonian flow of $`a h_v` with $`\cos(a(t)) \ne 1`, has
exactly $`c(S^2) = 2` fixed points, the least number of critical points of a smooth function on
$`S^2`. -/
theorem encard_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight {a t : ℝ} (v : S²)
    (h : cos (a * t) ≠ 1) :
    (fixedPoints (flowOf (I := 𝓡 2) (sphereAreaForm.hamiltonianVectorField fun y : S² ↦
      a * sphereHeight v y) t)).encard = minCriticalCount (𝓡 2) S² := by
  rw [fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight v h,
    Set.encard_pair (ne_neg_of_mem_unit_sphere ℝ v),
    minCriticalCount_sphere]

/-- *Fixed points of a time map need not be critical points.* If $`a \ne 0` and $`\cos(a(t)) = 1`,
the time-{lean}`t` map of the Hamiltonian flow of $`a h_v` makes whole turns and fixes every point
of $`S^2`, while $`a h_v` has only the two poles as critical points. -/
theorem criticalPoints_ssubset_fixedPoints_flowOf_hamiltonianVectorField_mul_sphereHeight
    {a t : ℝ} (v : S²) (ha : a ≠ 0) (h : cos (a * t) = 1) :
    criticalPoints (𝓡 2) (fun y : S² ↦ a * sphereHeight v y) ⊂
      fixedPoints (flowOf (I := 𝓡 2) (sphereAreaForm.hamiltonianVectorField fun y : S² ↦
        a * sphereHeight v y) t) := by
  rw [flowOf_hamiltonianVectorField_mul_sphereHeight_eq_id v h, fixedPoints_id,
    criticalPoints_mul_sphereHeight ha v, ssubset_univ_iff]
  -- A point of the equator, at height `0`, is neither pole.
  obtain ⟨x, hx⟩ : (0 : ℝ) ∈ range (sphereHeight v) := by
    rw [range_sphereHeight (n := 2) (by norm_num) v]
    norm_num
  intro hall
  have hmem : x ∈ ({v, -v} : Set S²) := hall ▸ mem_univ x
  rcases hmem with h | h
  · rw [h, sphereHeight_self] at hx
    exact one_ne_zero hx
  · rw [h, sphereHeight_neg_self] at hx
    exact neg_ne_zero.2 one_ne_zero hx

end Sphere

end TauCeti
