/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.CoadjointOrbit
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.UnitSphere
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Comoment
public import TauCeti.Geometry.Symplectic.Manifold.Sphere

import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Symplectic.Manifold.Surface
import scripts.DocRoles

set_option doc.verso true

/-!
# The two-sphere as a coadjoint orbit of $`\operatorname{SO}(3)`

Identify $`\operatorname{so}(3)` with $`\mathbb{R}^3`, with the cross product as bracket, by the hat
map $`\xi \mapsto \hat{\xi}` ({name}`TauCeti.soThreeEquiv`), and $`\operatorname{so}(3)^*` with
$`\mathbb{R}^3` by the dot product, $`\nu_n(\hat{\xi}) = n \cdot \xi`
({name}`TauCeti.soThreeDualEquiv`). The coadjoint orbits of $`\operatorname{SO}(3)` are then the
spheres about the origin
({name}`TauCeti.range_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv`), and the orbit
through $`\nu_n` with $`\sqrt{n \cdot n} = r > 0` carries the Kirillov–Kostant–Souriau form
$`\omega_n(\hat{\xi}, \hat{\eta}) = n \cdot (\xi \times \eta)`
({name}`TauCeti.kksForm_soThreeDualEquiv_mk`) on its tangent vectors $`\xi \times n`. This file
builds this symplectic manifold on the unit sphere $`S^2 \subset \mathbb{R}^3`, parametrizing the
orbit of radius $`r` by $`x \mapsto r x`: the functionals $`\nu_{r x}` for $`x \in S^2` form exactly
one coadjoint orbit of $`\operatorname{SO}(3)`
({forward}`TauCeti.range_soThreeDualEquiv_smul_sphere`).

The *area form* of $`S^2` is $`\sigma_x(v, w) = x \cdot (v \times w)`
({name}`TauCeti.sphereAreaForm`), the symplectic volume form of the sphere with its outward-normal
orientation, defined in {module}`TauCeti.Geometry.Symplectic.Manifold.Sphere`.

The infinitesimal rotation $`A \in so(3)` moves $`x \in S^2` with velocity $`A x = \xi \times x`,
where $`A = \hat{\xi}`. These rotation fields are the Hamiltonian vector fields of the height
functions $`h_{\xi}(x) = x \cdot \xi`, with the convention $`\iota_{X_f} \sigma = df`, and the
heights satisfy

$`\{h_{\xi}, h_{\eta}\} = h_{\xi \times \eta}`

({forward}`TauCeti.sphereAreaForm_poissonBracket`). So the rotations form an infinitesimal action of
$`\operatorname{so}(3)` on $`S^2` ({forward}`TauCeti.sphereRotationAction`) whose moment map is the
inclusion $`x \mapsto \nu_x \in so(3)^*` ({forward}`TauCeti.isMomentMap_sphereRotationAction`), with
vanishing cocycle ({forward}`TauCeti.momentCocycle_sphereRotationAction`). The rotations fill every
tangent plane ({forward}`TauCeti.orbitTangent_sphereRotationAction`). On the generators the area
form is the KKS form: for every $`r`,

$`r \sigma_x(A x, B x) = \omega_{\nu_{r x}}([A], [B])`

({forward}`TauCeti.mul_eval₂_sphereAreaForm_sphereRotationAction`). Since the rotations span every
tangent plane, this determines $`r \sigma`: it is the KKS form of the sphere of radius $`r`,
transported to $`S^2` along $`x \mapsto r x`. The sign is forced: for $`r \ne 0`,
$`x \mapsto \nu_{r x}` is a moment map for $`r \sigma` but not for the form $`-(r \sigma)` of the
opposite sign convention ({forward}`TauCeti.not_isMomentMap_neg_smul_sphereAreaForm`). Since the
unit sphere has area $`4\pi`
({name}`Orientation.integralTopForm_sphereOrientation_sphereVolumeForm`), the integral of
$`r \sigma` over $`S^2` with its outward-normal orientation is $`4\pi r`
({forward}`TauCeti.integralTopForm_smul_sphereAreaForm`). For $`r > 0` this is the KKS area of the
coadjoint sphere of radius $`r`, not its Euclidean area $`4\pi r^2`: read on that sphere, the KKS
form is $`1 / r` times its Euclidean area form. For $`r \le 0` the integral is a signed value; for
its own symplectic orientation, the outward-normal orientation of $`S^2` when $`r > 0` and its
opposite when $`r < 0`, the form $`r \sigma`, $`r \ne 0`, integrates to $`4\pi |r|`
({forward}`TauCeti.integralTopForm_orientation_smul_sphereAreaForm`). By change of variables, a
nondegenerate two-form pulled back from $`r \sigma` along a diffeomorphism onto $`S^2` also has area
$`4\pi |r|` for its own orientation
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_orientation_of_mpullback_smul_sphereAreaForm)}`integralTopForm_orientation_of_mpullback_smul_sphereAreaForm`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). Since an exact top form integrates
to zero over the closed manifold $`S^2`, no nonzero multiple of $`\sigma` is exact
({forward}`TauCeti.smul_sphereAreaForm_notMem_exactForms`). The unsigned total Liouville measure
$`4\pi |r|` of $`r \sigma` is computed in
{module -checked}`TauCeti.Geometry.Symplectic.Manifold.Sphere.Area`
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Sphere.Area")}`Orientation.liouvilleMeasure_smul_sphereVolumeForm_univ`).

## Main definitions

* {forward}`TauCeti.sphereRotationAction`: the infinitesimal action of $`\operatorname{so}(3)` on
  $`S^2` by rotations.

## Main results

* {forward}`TauCeti.mvfderiv_hamiltonianVectorField_sphereAreaForm`: the Hamiltonian vector field of
  the height $`h_{\xi}` is the rotation field $`x \mapsto \xi \times x`.
* {forward}`TauCeti.sphereAreaForm_poissonBracket`: $`\{h_{\xi}, h_{\eta}\} = h_{\xi \times \eta}`.
* {forward}`TauCeti.isMomentMap_sphereRotationAction`: the inclusion $`S^2 \to so(3)^*` is a moment
  map of the rotation action, and {forward}`TauCeti.momentCocycle_sphereRotationAction`: it is
  infinitesimally equivariant.
* {forward}`TauCeti.range_soThreeDualEquiv_smul_sphere`: $`x \mapsto \nu_{r x}` maps $`S^2` onto a
  coadjoint orbit of $`\operatorname{SO}(3)`.
* {forward}`TauCeti.mul_eval₂_sphereAreaForm_sphereRotationAction`: $`r \sigma` is the KKS form on
  generators.
* {forward}`TauCeti.not_isMomentMap_neg_smul_sphereAreaForm`: for $`r \ne 0`, $`x \mapsto \nu_{r x}`
  is not a moment map for $`-(r \sigma)`.
* {forward}`TauCeti.integralTopForm_smul_sphereAreaForm`: $`r \sigma` integrates to $`4\pi r` over
  $`S^2`, the KKS area of the coadjoint sphere of radius $`r > 0`.
* {forward}`TauCeti.integralTopForm_orientation_smul_sphereAreaForm`: for $`r \ne 0`, $`r \sigma`
  integrates to $`4\pi |r|` over $`S^2` for its symplectic orientation.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_orientation_of_mpullback_smul_sphereAreaForm)}`integralTopForm_orientation_of_mpullback_smul_sphereAreaForm`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`: a nondegenerate form pulled back
  from $`r \sigma` along a diffeomorphism onto $`S^2` has area $`4\pi |r|` for its symplectic
  orientation.
* {forward}`TauCeti.smul_sphereAreaForm_notMem_exactForms`: $`r \sigma` is not exact for $`r \ne 0`.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, second edition, Springer,
  1999, Sections 14.2 and 14.6 (the coadjoint orbits of $`\operatorname{SO}(3)` and their KKS form).
-/

public section

noncomputable section

open Metric Module Matrix WithLp LieAlgebra.Orthogonal
open scoped Manifold ContDiff EuclideanSpace

namespace TauCeti

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The inclusion of the unit sphere into `ℝ³`. -/
local notation "ι" => ((↑) : S² → ℝ³)

/-! ### Rotations and heights -/

/-- The rotation $`\xi \times x` of a point {lean}`x` of $`S^2` is orthogonal to {lean}`x`. -/
private theorem cross_mem_orthogonal (ξ : Fin 3 → ℝ) (x : S²) :
    toLp 2 (ξ ⨯₃ ofLp (x : ℝ³)) ∈ (ℝ ∙ (x : ℝ³))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, ofLp_toLp, dotProduct_comm]
  exact dot_cross_self _ _

private theorem exists_mvfderiv_eq_cross (ξ : Fin 3 → ℝ) (x : S²) :
    ∃ v : TangentSpace (𝓡 2) x, mvfderiv (𝓡 2) ι x v = toLp 2 (ξ ⨯₃ ofLp (x : ℝ³)) :=
  exists_mvfderiv_coe_sphere_eq x
    (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (cross_mem_orthogonal ξ x))

/-- The tangent vector $`\xi \times x` at $`x \in S^2`. -/
private def rotationTangent (ξ : Fin 3 → ℝ) (x : S²) : TangentSpace (𝓡 2) x :=
  (exists_mvfderiv_eq_cross ξ x).choose

private theorem mvfderiv_rotationTangent (ξ : Fin 3 → ℝ) (x : S²) :
    mvfderiv (𝓡 2) ι x (rotationTangent ξ x) = toLp 2 (ξ ⨯₃ ofLp (x : ℝ³)) :=
  (exists_mvfderiv_eq_cross ξ x).choose_spec

/-- The height function $`x \mapsto x \cdot \xi` is the restriction of the linear functional
$`\langle \xi, \cdot \rangle`. -/
private theorem height_eq (ξ : Fin 3 → ℝ) :
    (fun x : S² ↦ ofLp (x : ℝ³) ⬝ᵥ ξ) = innerSL ℝ (toLp 2 ξ) ∘ ι := by
  funext x
  simp [EuclideanSpace.inner_eq_star_dotProduct]

private theorem contMDiff_height (ξ : Fin 3 → ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x : S² ↦ ofLp (x : ℝ³) ⬝ᵥ ξ := by
  rw [height_eq]
  exact (innerSL ℝ (toLp 2 ξ)).contDiff.contMDiff.comp contMDiff_coe_sphere

private theorem mvfderiv_height (ξ : Fin 3 → ℝ) (x : S²) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun x : S² ↦ ofLp (x : ℝ³) ⬝ᵥ ξ) x v = ofLp (mvfderiv (𝓡 2) ι x v) ⬝ᵥ ξ := by
  rw [height_eq, ContinuousLinearMap.mvfderiv_comp_apply _
    ((contMDiff_coe_sphere x).mdifferentiableAt one_ne_zero), innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toLp]

/-- Tangent vectors of $`S^2` at {lean}`x`, read in $`\mathbb{R}^3`, are orthogonal to {lean}`x`. -/
private theorem dotProduct_mvfderiv_eq_zero (x : S²) (v : TangentSpace (𝓡 2) x) :
    ofLp (mvfderiv (𝓡 2) ι x v) ⬝ᵥ ofLp (x : ℝ³) = 0 := by
  have h := Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self (x : ℝ³))
    (range_mvfderiv_subtypeVal (n := 2) x ▸ LinearMap.mem_range_self _ v)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h

/-- The rotation field $`x \mapsto \xi \times x` is a Hamiltonian vector field of the height
$`x \mapsto x \cdot \xi`. -/
private theorem isHamiltonianVectorField_rotationTangent (ξ : Fin 3 → ℝ) :
    sphereAreaForm.IsHamiltonianVectorField (fun x : S² ↦ ofLp (x : ℝ³) ⬝ᵥ ξ)
      (rotationTangent ξ) := SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ by
  have hxv := (dotProduct_comm _ _).trans (dotProduct_mvfderiv_eq_zero x v)
  -- `x ⬝ ((ξ × x) × w) = (ξ ⬝ w) (x ⬝ x) - (x ⬝ w) (x ⬝ ξ) = ξ ⬝ w` for `w ⊥ x`.
  rw [eval₂_sphereAreaForm, mvfderiv_rotationTangent, ofLp_toLp, cross_cross_eq_smul_sub_smul,
    mvfderiv_height]
  simp_all [EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere x.property,
    dotProduct_comm ξ]

private theorem hamiltonianVectorField_height (ξ : Fin 3 → ℝ) :
    sphereAreaForm.hamiltonianVectorField (fun x : S² ↦ ofLp (x : ℝ³) ⬝ᵥ ξ) = rotationTangent ξ :=
  (isSymplectic_sphereAreaForm.isNondegenerate.isHamiltonianVectorField_iff_eq.1
    (isHamiltonianVectorField_rotationTangent ξ)).symm

/-- *The Hamiltonian vector field of a height function on $`S^2` is a rotation*: for the area form,
the height $`h_{\xi}(x) = x \cdot \xi` generates the rotation field $`x \mapsto \xi \times x`. -/
theorem mvfderiv_hamiltonianVectorField_sphereAreaForm (ξ : Fin 3 → ℝ) (x : S²) :
    mvfderiv (𝓡 2) ι x
        (sphereAreaForm.hamiltonianVectorField (fun y : S² ↦ ofLp (y : ℝ³) ⬝ᵥ ξ) x) =
      toLp 2 (ξ ⨯₃ ofLp (x : ℝ³)) := by
  rw [hamiltonianVectorField_height, mvfderiv_rotationTangent]

/-- *The heights of $`S^2` close under the Poisson bracket*: for the area form,
$`\{h_{\xi}, h_{\eta}\} = h_{\xi \times \eta}`, where $`h_{\xi}(x) = x \cdot \xi`. -/
theorem sphereAreaForm_poissonBracket (ξ η : Fin 3 → ℝ) :
    sphereAreaForm.poissonBracket (fun x : S² ↦ ofLp (x : ℝ³) ⬝ᵥ ξ)
        (fun x : S² ↦ ofLp (x : ℝ³) ⬝ᵥ η) =
      fun x : S² ↦ ofLp (x : ℝ³) ⬝ᵥ ξ ⨯₃ η := by
  funext x
  -- `{h_ξ, h_η}(x) = dh_ξ(η × x) = (η × x) ⬝ ξ = x ⬝ (ξ × η)`.
  rw [SmoothTwoForm.poissonBracket_def, hamiltonianVectorField_height,
    hamiltonianVectorField_height,
    SmoothTwoForm.isHamiltonianVectorField_iff.1 (isHamiltonianVectorField_rotationTangent ξ) x,
    mvfderiv_height, mvfderiv_rotationTangent]
  simp [dotProduct_comm, triple_product_permutation (ofLp (x : ℝ³))]

/-! ### The rotation action of $`\operatorname{so}(3)` and its moment map -/

private theorem contMDiff_soThreeDualEquiv_apply (A : so (Fin 3) ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x : S² ↦ soThreeDualEquiv ℝ (ofLp (x : ℝ³)) A := by
  simp_rw [soThreeDualEquiv_apply]
  exact contMDiff_height _

private theorem poissonBracket_soThreeDualEquiv_apply (A B : so (Fin 3) ℝ) :
    sphereAreaForm.poissonBracket (fun x : S² ↦ soThreeDualEquiv ℝ (ofLp (x : ℝ³)) A)
        (fun x : S² ↦ soThreeDualEquiv ℝ (ofLp (x : ℝ³)) B) =
      fun x : S² ↦ soThreeDualEquiv ℝ (ofLp (x : ℝ³)) ⁅A, B⁆ := by
  have hAB : (soThreeEquiv ℝ).symm ⁅A, B⁆ =
      (soThreeEquiv ℝ).symm A ⨯₃ (soThreeEquiv ℝ).symm B := by
    conv_lhs => rw [← (soThreeEquiv ℝ).apply_symm_apply A, ← (soThreeEquiv ℝ).apply_symm_apply B]
    rw [lie_soThreeEquiv, LinearEquiv.symm_apply_apply]
  simp_rw [soThreeDualEquiv_apply, hAB]
  exact sphereAreaForm_poissonBracket _ _

/-- The *infinitesimal action of $`\operatorname{so}(3)` on $`S^2` by rotations*: $`A \in so(3)`
generates the vector field $`x \mapsto A x`, which is $`x \mapsto \xi \times x` for $`A = \hat{\xi}`
({forward}`TauCeti.mvfderiv_sphereRotationAction_apply`). It is the action generated by the
Hamiltonians $`x \mapsto \nu_x(A)` of the area form, so the inclusion $`x \mapsto \nu_x` of $`S^2`
into $`\operatorname{so}(3)^*` is its moment map
({forward}`TauCeti.isMomentMap_sphereRotationAction`). -/
def sphereRotationAction : InfinitesimalAction (so (Fin 3) ℝ) (𝓡 2) S² :=
  isSymplectic_sphereAreaForm.comomentAction (fun x : S² ↦ soThreeDualEquiv ℝ (ofLp (x : ℝ³)))
    contMDiff_soThreeDualEquiv_apply poissonBracket_soThreeDualEquiv_apply

/-- The rotation generated by $`A \in so(3)` moves $`x \in S^2` with velocity $`A x`, read in
$`\mathbb{R}^3`. -/
theorem mvfderiv_sphereRotationAction_apply (A : so (Fin 3) ℝ) (x : S²) :
    mvfderiv (𝓡 2) ι x (sphereRotationAction A x) =
      toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (x : ℝ³)) := by
  have hA : (fun y : S² ↦ soThreeDualEquiv ℝ (ofLp (y : ℝ³)) A) =
      fun y : S² ↦ ofLp (y : ℝ³) ⬝ᵥ (soThreeEquiv ℝ).symm A :=
    funext fun y ↦ soThreeDualEquiv_apply _ A
  rw [sphereRotationAction, SmoothTwoForm.IsSymplectic.comomentAction_apply, hA,
    mvfderiv_hamiltonianVectorField_sphereAreaForm]
  conv_rhs => rw [← (soThreeEquiv ℝ).apply_symm_apply A]
  rw [coe_soThreeEquiv, crossProductMatrix_mulVec]

/-- *The inclusion of $`S^2` into $`\operatorname{so}(3)^*` is a moment map* for the rotation action
and the area form: the component $`x \mapsto \nu_x(A) = x \cdot \xi` of $`A = \hat{\xi}` has
Hamiltonian vector field $`x \mapsto A x`. -/
theorem isMomentMap_sphereRotationAction :
    sphereAreaForm.IsMomentMap sphereRotationAction
      fun x : S² ↦ soThreeDualEquiv ℝ (ofLp (x : ℝ³)) :=
  isSymplectic_sphereAreaForm.isMomentMap_comomentAction _ _ _

/-- The moment map $`x \mapsto \nu_x` of the rotation action on $`S^2` is infinitesimally
equivariant: its cocycle vanishes at every point. -/
theorem momentCocycle_sphereRotationAction (x : S²) :
    sphereAreaForm.momentCocycle sphereRotationAction
      (fun y : S² ↦ soThreeDualEquiv ℝ (ofLp (y : ℝ³))) x = 0 :=
  isSymplectic_sphereAreaForm.momentCocycle_comomentAction _ _ _ x

/-- *The area form is the Kirillov–Kostant–Souriau form.* For every {lean}`r`, the form $`r \sigma`
takes the value $`\nu_{r x}([A, B])` of the KKS form of $`\nu_{r x}` on the rotations $`A x` and
$`B x`. Since these rotations span the tangent plane at {lean}`x`
({forward}`TauCeti.orbitTangent_sphereRotationAction`), this determines $`r \sigma` at {lean}`x`. -/
theorem mul_eval₂_sphereAreaForm_sphereRotationAction (r : ℝ) (x : S²) (A B : so (Fin 3) ℝ) :
    r * SmoothBundleForm.eval₂ sphereAreaForm x (sphereRotationAction A x)
        (sphereRotationAction B x) =
      (soThreeDualEquiv ℝ (r • ofLp (x : ℝ³))).kksForm (Submodule.Quotient.mk A)
        (Submodule.Quotient.mk B) := by
  rw [SmoothTwoForm.momentCocycle_eq_zero_iff.1 (momentCocycle_sphereRotationAction x) A B,
    Dual.kksForm_mk, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- *The rotations fill the tangent planes of $`S^2`*: every tangent vector at {lean}`x` is the
rotation $`x \mapsto \xi \times x` for $`\xi = x \times v`. So $`S^2` is a single infinitesimal
orbit. -/
theorem orbitTangent_sphereRotationAction (x : S²) : sphereRotationAction.orbitTangent x = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ (sphereRotationAction.mem_orbitTangent_iff x).2
    ⟨soThreeEquiv ℝ (ofLp (x : ℝ³) ⨯₃ ofLp (mvfderiv (𝓡 2) ι x v)), ?_⟩
  have hxv := dotProduct_mvfderiv_eq_zero x v
  apply injective_mvfderiv_subtypeVal_sphere x
  apply ofLp_injective
  -- `(x × v) × x = (x ⬝ x) v - (v ⬝ x) x = v` for `v ⊥ x`.
  rw [mvfderiv_sphereRotationAction_apply, coe_soThreeEquiv, crossProductMatrix_mulVec,
    cross_cross_eq_smul_sub_smul, hxv]
  simp [EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere x.property]

/-- *The opposite sign of the KKS form breaks the moment map equation.* For $`r \ne 0`, the
parametrization $`x \mapsto \nu_{r x}` of the coadjoint sphere is a moment map of the rotations for
$`r \sigma`, the KKS form, but not for $`-(r \sigma)`, the form $`\nu([\xi, \eta])` with the
opposite sign (which integrates to $`-4\pi r`, by
{forward}`TauCeti.integralTopForm_smul_sphereAreaForm`). For the nondegenerate form $`r \sigma`, the
negative of a moment map is a moment map only of the zero action, while the rotations fill every
tangent plane. -/
theorem not_isMomentMap_neg_smul_sphereAreaForm {r : ℝ} (hr : r ≠ 0) :
    ¬ (-(r • sphereAreaForm)).IsMomentMap sphereRotationAction
      fun x : S² ↦ soThreeDualEquiv ℝ (r • ofLp (x : ℝ³)) := by
  have h : (r • sphereAreaForm).IsMomentMap sphereRotationAction
      fun x : S² ↦ soThreeDualEquiv ℝ (r • ofLp (x : ℝ³)) := by
    simpa only [map_smul] using isMomentMap_sphereRotationAction.smul r
  rw [SmoothTwoForm.isMomentMap_neg_iff,
    h.isMomentMap_neg_iff_forall_eq_zero (isSymplectic_sphereAreaForm.isNondegenerate.smul r hr)]
  intro h0
  obtain ⟨x⟩ : Nonempty S² := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  -- A nonzero tangent vector at `x` is a rotation `A x`, which would vanish.
  have : Nontrivial (TangentSpace (𝓡 2) x) :=
    inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace (𝓡 2) x)
  obtain ⟨A, hA⟩ := (sphereRotationAction.mem_orbitTangent_iff (x := x) (v := v)).1
    (orbitTangent_sphereRotationAction x ▸ Submodule.mem_top)
  exact hv (hA ▸ h0 A x)

/-- *The scaled sphere is a coadjoint orbit of $`\operatorname{SO}(3)`.* For every {lean}`r` and
every $`x_0 \in S^2`, the functionals $`\nu_{r x}` for $`x \in S^2` are exactly the coadjoint orbit
of $`\operatorname{SO}(3)` through $`\nu_{r x_0}`. So $`x \mapsto \nu_{r x}` parametrizes the
coadjoint sphere of radius $`|r|`, whose KKS form is transported to $`r \sigma` by
{name}`TauCeti.mul_eval₂_sphereAreaForm_sphereRotationAction`; for $`r = 0` the orbit is the point
$`0`. -/
theorem range_soThreeDualEquiv_smul_sphere (r : ℝ) (x₀ : S²) :
    Set.range (fun x : S² ↦ soThreeDualEquiv ℝ (r • ofLp (x : ℝ³))) =
      Set.range (fun g ↦ specialOrthogonalCoadjointRepresentation (Fin 3) ℝ g
        (soThreeDualEquiv ℝ (r • ofLp (x₀ : ℝ³)))) := by
  rw [range_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv]
  refine Set.ext fun ν ↦ ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨r • ofLp (x : ℝ³), ?_, rfl⟩
    simp [EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere x.property,
      EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere x₀.property]
  · rintro ⟨p, hp, rfl⟩
    simp only [Set.mem_ofPred_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_one,
      EuclideanSpace.dotProduct_ofLp_self_eq_one_of_mem_sphere x₀.property] at hp
    rcases eq_or_ne r 0 with rfl | hr
    · rw [mul_zero, dotProduct_self_eq_zero] at hp
      exact ⟨x₀, by simp [hp]⟩
    -- Otherwise `p = r x` for the unit vector `x = r⁻¹ p`.
    have hx : toLp 2 (r⁻¹ • p) ∈ S² :=
      EuclideanSpace.toLp_mem_sphere_zero_one_iff.2 (by simp [hp, hr])
    exact ⟨⟨_, hx⟩, by simp [smul_smul, hr]⟩

/-! ### The area -/

/-- *The KKS area of the coadjoint sphere of radius $`r > 0` is $`4\pi r`.* For every real
{lean}`r`, the form $`r \sigma` integrates to $`4\pi r` over $`S^2` with its outward-normal
orientation. For $`r > 0`, $`r \sigma` is the KKS form of the coadjoint sphere of radius {lean}`r`
transported to $`S^2` ({name}`TauCeti.mul_eval₂_sphereAreaForm_sphereRotationAction`), so this is
its KKS area; for $`r \le 0` it is a signed integral. -/
theorem integralTopForm_smul_sphereAreaForm (r : ℝ) :
    integralTopForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      (r • sphereAreaForm).val = 4 * Real.pi * r := by
  rw [Submodule.coe_smul, integralTopForm_smul, sphereAreaForm_eq_sphereVolumeForm,
    Orientation.integralTopForm_sphereOrientation_sphereVolumeForm, mul_comm]

/-- *The area of $`r \sigma` for its own orientation is $`4\pi |r|`.* For $`r \ne 0`, the form
$`r \sigma` on $`S^2` integrates to $`4\pi |r|` for its symplectic orientation, whatever the sign of
{lean}`r`. -/
theorem integralTopForm_orientation_smul_sphereAreaForm {r : ℝ} (hr : r ≠ 0) :
    integralTopForm ((isSymplectic_sphereAreaForm.isNondegenerate.smul r hr).orientation
      finrank_euclideanSpace_fin) (r • sphereAreaForm).val = 4 * Real.pi * |r| := by
  rcases hr.lt_or_gt with hr | hr
  · rw [orientation_smul_sphereAreaForm_of_neg hr, integralTopForm_neg,
      integralTopForm_smul_sphereAreaForm, abs_of_neg hr]
    ring
  · rw [orientation_smul_sphereAreaForm_of_pos hr, integralTopForm_smul_sphereAreaForm,
      abs_of_pos hr]

/-- *The area of a symplectic sphere.* If a diffeomorphism $`\Phi : N \simeq S^2` pulls $`r \sigma`
back to a nondegenerate two-form {lean}`τ`, then {lean}`τ` integrates to $`4\pi |r|` over {lean}`N`
for its symplectic orientation. Here $`r \ne 0`, since {lean}`τ` is nondegenerate. -/
theorem SmoothTwoForm.IsNondegenerate.integralTopForm_orientation_of_mpullback_smul_sphereAreaForm
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {τ : SmoothTwoForm I N} (hτ : τ.IsNondegenerate) (h2 : finrank ℝ E = 2)
    {r : ℝ} (Φ : Diffeomorph I (𝓡 2) N S² ∞)
    (h : SmoothForm.mpullback Φ Φ.contMDiff (r • sphereAreaForm) = τ) :
    integralTopForm (hτ.orientation h2) τ.val = 4 * Real.pi * |r| := by
  subst h
  obtain rfl | hr := eq_or_ne r 0
  · -- For `r = 0` the form `τ` is zero, which is degenerate at every point.
    obtain ⟨y⟩ : Nonempty S² := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    refine absurd ?_ ((SmoothTwoForm.isNondegenerate_iff_forall_ne_zero_of_finrank_eq_two h2).1 hτ
      (Φ.symm y))
    rw [zero_smul, map_zero]
    exact ContinuousAlternatingMap.ext (SmoothBundleForm.val_zero_apply _)
  -- Change variables along `Φ`, which preserves the symplectic orientations.
  rw [SmoothForm.coe_mpullback,
    Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt (f := Φ)
      (fun x ↦ hτ.isOrientationPreservingAt_orientation h2
        (isSymplectic_sphereAreaForm.isNondegenerate.smul r hr) finrank_euclideanSpace_fin
        Φ.contMDiff rfl x) (by simp),
    integralTopForm_orientation_smul_sphereAreaForm hr]

/-- *No nonzero multiple of the area form of $`S^2` is exact.* For $`r \ne 0`, the form $`r \sigma`
is not exact, so $`\sigma` represents a nonzero class in the second de Rham cohomology of $`S^2`. -/
theorem smul_sphereAreaForm_notMem_exactForms {r : ℝ} (hr : r ≠ 0) :
    r • sphereAreaForm ∉ exactForms (𝓡 2) S² 2 := fun h ↦ by
  have h0 := integralTopForm_eq_zero_of_mem_exactForms
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation h
  rw [integralTopForm_smul_sphereAreaForm] at h0
  exact hr (by simpa [Real.pi_ne_zero] using h0)

end TauCeti
