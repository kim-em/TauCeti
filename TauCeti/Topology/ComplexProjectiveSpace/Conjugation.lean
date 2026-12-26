/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import TauCeti.Analysis.InnerProductSpace.Conjugation
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex conjugation of $`\mathrm{CP}^n`

Coordinatewise conjugation $`x \mapsto \operatorname{conj}(x)` of $`\mathbb{C}^{n+1}` preserves the
unit sphere and carries complex lines to complex lines, since
$`c x \mapsto \operatorname{conj}(c) \cdot \operatorname{conj}(x)`. So it descends to an involution
of complex projective space, *complex conjugation* $`[x] \mapsto [\operatorname{conj}(x)]`
({forward}`TauCeti.ComplexProjectiveSpace.conjugation`), which in homogeneous coordinates conjugates
every coordinate
({forward}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_conjugation_mk`).

* *Dual hyperplanes and Plücker points.* For a unit vector $`x`, the Hermitian orthogonal complement
  $`x^\perp` is, in homogeneous coordinates, the hyperplane dual to the conjugate point
  $`[\operatorname{conj}(x)]` for the bilinear pairing $`u \cdot w = \sum_i u_i w_i`, since
  $`\operatorname{conj}(x) \cdot u = \langle x, u \rangle_{\mathbb{C}}`
  ({forward}`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`).
  For a plane $`x^\perp` of $`\mathbb{C}^3`, the cross product of two distinct points of it, whose
  coordinates are the Plücker coordinates of the plane, is $`[\operatorname{conj}(x)]`
  ({forward}`TauCeti.ComplexProjectiveSpace.cross_mk_eq_homeomorphProjectivization_conjugation_mk`,
  {forward}`TauCeti.ComplexProjectiveSpace.mk_crossProduct_eq_homeomorphProjectivization_conjugation_mk`).

A map of a Grassmannian built from the Hermitian structure can be antiholomorphic, and composing
with conjugation corrects this: the Plücker point of the plane $`L^\perp` of $`\mathbb{C}^3` is the
conjugate of $`L`
({name (scope := "TauCeti.Topology.ComplexProjectiveSpace.Plucker")}`Euclidean.grassmannian.pluckerPoint`,
in {module -checked}`TauCeti.Topology.ComplexProjectiveSpace.Plucker`). Conjugation is a
homeomorphism ({forward}`TauCeti.ComplexProjectiveSpace.conjugationHomeomorph`); its smoothness and
its effect on the Fubini–Study form are in
{module -checked}`TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation`.

## Main definitions

* {forward_lean}`TauCeti.ComplexProjectiveSpace.conjugation n`: complex conjugation
  $`[x] \mapsto [\operatorname{conj}(x)]` of $`\mathrm{CP}^n`.
* {forward_lean}`TauCeti.ComplexProjectiveSpace.conjugationHomeomorph n`: conjugation as a
  homeomorphism.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.conjugation_mk`,
  {forward}`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_conjugation_mk`,
  {forward}`TauCeti.ComplexProjectiveSpace.conjugation_homeomorphProjectivization_symm_mk`:
  conjugation on the class of a unit vector and in homogeneous coordinates.
* {forward}`TauCeti.ComplexProjectiveSpace.conjugation_conjugation`: conjugation is an involution.
* {forward}`TauCeti.ComplexProjectiveSpace.conjugation_basePoint`: it fixes the base point $`[e_0]`.
* {forward}`TauCeti.ComplexProjectiveSpace.orthogonal_homeomorphProjectivization_conjugation_mk_iff`:
  the hyperplane $`x^\perp` is the hyperplane dual to $`[\operatorname{conj}(x)]`.
* {forward}`TauCeti.ComplexProjectiveSpace.cross_mk_eq_homeomorphProjectivization_conjugation_mk`,
  {forward}`TauCeti.ComplexProjectiveSpace.mk_crossProduct_eq_homeomorphProjectivization_conjugation_mk`:
  the Plücker point of a plane $`x^\perp` of $`\mathbb{C}^3` is $`[\operatorname{conj}(x)]`.
-/

public section

noncomputable section

open Function Metric
open scoped InnerProductSpace Matrix

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- *Complex conjugation of $`\mathrm{CP}^n`*, $`[x] \mapsto [\operatorname{conj}(x)]`: the descent
of coordinatewise conjugation of the unit sphere $`S^{2n+1} \subset \mathbb{C}^{n+1}`, the
conjugation of the standard orthonormal basis, which carries unit multiples $`c x` to unit multiples
$`\operatorname{conj}(c) \cdot \operatorname{conj}(x)`. It is a smooth involution
({name (scope := "TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation")}`TauCeti.ComplexProjectiveSpace.contMDiff_conjugation`,
{forward}`TauCeti.ComplexProjectiveSpace.conjugation_conjugation`) reversing the Fubini–Study form
({name (scope := "TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation")}`TauCeti.ComplexProjectiveSpace.mpullback_conjugation_fubiniStudyForm`).
-/
def conjugation : ComplexProjectiveSpace n → ComplexProjectiveSpace n :=
  ComplexProjectiveSpace.lift n
    (fun x ↦ mk n ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation x, by simp⟩)
    fun c x ↦ (congrArg (mk n) (Subtype.ext (by
      simp only [Sphere.coe_sphere_smul, LinearIsometryEquiv.map_smulₛₗ]))).trans
      (mk_smul n ⟨starRingEnd ℂ c, by simp⟩ _)

/-- *Conjugation on the class of a unit vector* {lean}`x` is the class of the conjugate unit vector
$`\operatorname{conj}(x)`, the conjugation of {lean}`x` in the standard orthonormal basis. -/
@[simp]
theorem conjugation_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    conjugation n (mk n x) =
      mk n ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation x, by simp⟩ :=
  ComplexProjectiveSpace.lift_mk n _ _ x

/-- *Conjugation in homogeneous coordinates*:
$`[x_0 : \cdots : x_n] \mapsto [\operatorname{conj}(x_0) : \cdots : \operatorname{conj}(x_n)]`, read
through the homeomorphism $`\mathrm{CP}^n \simeq_{t} \mathbb{P}(\mathbb{C}^{n+1})`. -/
theorem homeomorphProjectivization_conjugation_mk
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    homeomorphProjectivization n (conjugation n (mk n x)) =
      Projectivization.mk ℂ (star (WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1)))))
        (star_ne_zero.2 ((WithLp.ofLp_eq_zero _).not.2
          (ne_zero_of_mem_sphere one_ne_zero x))) := by
  rw [conjugation_mk, homeomorphProjectivization_mk]
  congr 1
  ext i
  rw [← EuclideanSpace.basisFun_inner, OrthonormalBasis.inner_conjugation,
    EuclideanSpace.basisFun_inner, starRingEnd_apply, Pi.star_apply]

/-- *Conjugation of a point in homogeneous coordinates*: the point $`[v]` of $`\mathrm{CP}^n`, read
through the homeomorphism $`\mathrm{CP}^n \simeq_{t} \mathbb{P}(\mathbb{C}^{n+1})`, goes to
$`[\operatorname{conj}(v)]`. -/
@[simp]
theorem conjugation_homeomorphProjectivization_symm_mk (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    conjugation n ((homeomorphProjectivization n).symm (Projectivization.mk ℂ v hv)) =
      (homeomorphProjectivization n).symm
        (Projectivization.mk ℂ (star v) (star_ne_zero.2 hv)) := by
  rw [Homeomorph.eq_symm_apply, homeomorphProjectivization_symm_mk_eq_mk_inv_norm_smul,
    homeomorphProjectivization_conjugation_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨(‖WithLp.toLp 2 v‖⁻¹ : ℂ), by simp [star_smul]⟩

/-- *Conjugation is an involution* of $`\mathrm{CP}^n`. -/
@[simp]
theorem conjugation_conjugation (x : ComplexProjectiveSpace n) :
    conjugation n (conjugation n x) = x := by
  induction x using ComplexProjectiveSpace.inductionOn with | h x => ?_
  rw [conjugation_mk, conjugation_mk]
  exact congrArg (mk n) (Subtype.ext (OrthonormalBasis.conjugation_conjugation _ _))

/-- Conjugation of $`\mathrm{CP}^n` is involutive. -/
theorem conjugation_involutive : Involutive (conjugation n) :=
  conjugation_conjugation

/-- *Conjugation of $`\mathrm{CP}^n` is continuous*: it descends the continuous conjugation of the
unit sphere along the quotient map. -/
theorem continuous_conjugation : Continuous (conjugation n) := by
  refine (isOpenQuotientMap_mk n).isQuotientMap.continuous_iff.2 ?_
  rw [show conjugation n ∘ mk n = mk n ∘ fun x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation x, by simp⟩ from
    funext conjugation_mk]
  exact (continuous_mk n).comp
    (((EuclideanSpace.basisFun (Fin (n + 1)) ℂ).conjugation.continuous.comp
      continuous_subtypeVal).subtype_mk _)

variable (n) in
/-- *Complex conjugation of $`\mathrm{CP}^n` as a homeomorphism*, its own inverse
({forward}`TauCeti.ComplexProjectiveSpace.conjugationHomeomorph_symm`). -/
def conjugationHomeomorph : ComplexProjectiveSpace n ≃ₜ ComplexProjectiveSpace n where
  toEquiv := conjugation_involutive.toPerm _
  continuous_toFun := continuous_conjugation
  continuous_invFun := continuous_conjugation

@[simp]
theorem coe_conjugationHomeomorph : ⇑(conjugationHomeomorph n) = conjugation n :=
  (rfl)

@[simp]
theorem conjugationHomeomorph_symm : (conjugationHomeomorph n).symm = conjugationHomeomorph n :=
  (rfl)

/-- *Conjugation fixes the base point* $`[e_0]`, whose coordinates are real. -/
@[simp]
theorem conjugation_basePoint : conjugation n (basePoint n) = basePoint n := by
  rw [basePoint_def, conjugation_mk]
  exact congrArg (mk n) (Subtype.ext (by
    simpa [EuclideanSpace.basisFun_apply] using
      OrthonormalBasis.conjugation_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℂ) 0))

/-! ### The hyperplane dual to a conjugate point -/

/-- *The hyperplane $`x^\perp` is dual to the conjugate point $`[\operatorname{conj}(x)]`.* A point
$`[u]` of the projective space $`\mathbb{P}(\mathbb{C}^{n+1})` is orthogonal to
$`[\operatorname{conj}(x)]` for the bilinear pairing $`u \cdot w = \sum_i u_i w_i` exactly when
{lean}`u` lies in the Hermitian orthogonal complement $`x^\perp`, since
$`\operatorname{conj}(x) \cdot u = \langle x, u \rangle_{\mathbb{C}}`. -/
theorem orthogonal_homeomorphProjectivization_conjugation_mk_iff
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) {u : Fin (n + 1) → ℂ} (hu : u ≠ 0) :
    (homeomorphProjectivization n (conjugation n (mk n x))).orthogonal
        (Projectivization.mk ℂ u hu) ↔
      ⟪(x : EuclideanSpace ℂ (Fin (n + 1))), WithLp.toLp 2 u⟫_ℂ = 0 := by
  rw [homeomorphProjectivization_conjugation_mk, Projectivization.orthogonal_mk,
    EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm]

/-- *The Plücker point of the plane $`x^\perp` of $`\mathbb{C}^3` is the conjugate point
$`[\operatorname{conj}(x)]`.* Let $`[u]` and $`[v]` be two distinct points of the projective plane
$`\mathbb{P}(\mathbb{C}^3)` lying in the plane $`x^\perp`, the Hermitian orthogonal complement of a
unit vector {lean}`x`. The Plücker coordinates of the plane they span are the coordinates of the
cross product {lean}`u ⨯₃ v`, and its class, the point
{lean}`Projectivization.cross (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ v hv)`, is
$`[\operatorname{conj}(x)]`: the image of $`[x]` under complex conjugation. -/
theorem cross_mk_eq_homeomorphProjectivization_conjugation_mk [DecidableEq ℂ]
    (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hux : ⟪(x : EuclideanSpace ℂ (Fin 3)), WithLp.toLp 2 u⟫_ℂ = 0)
    (hvx : ⟪(x : EuclideanSpace ℂ (Fin 3)), WithLp.toLp 2 v⟫_ℂ = 0)
    (huv : Projectivization.mk ℂ u hu ≠ Projectivization.mk ℂ v hv) :
    Projectivization.cross (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ v hv) =
      homeomorphProjectivization 2 (conjugation 2 (mk 2 x)) := by
  -- Both `u ×₃ v` and `conj x` are orthogonal to `u` and `v` for the bilinear pairing, and the
  -- triple product expansion `(u ×₃ v) ×₃ conj x = (u ⬝ᵥ conj x) v - (v ⬝ᵥ conj x) u = 0`
  -- shows that they are proportional.
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp] at hux hvx
  rw [Projectivization.cross_mk_of_ne hu hv huv, homeomorphProjectivization_conjugation_mk,
    Projectivization.mk_eq_mk_iff_crossProduct_eq_zero, cross_cross_eq_smul_sub_smul, hux, hvx,
    zero_smul, zero_smul, sub_zero]

/-- *The cross product of two vectors of the plane $`x^\perp` of $`\mathbb{C}^3` spans
$`\operatorname{conj}(x)`.* Let {lean}`u` and {lean}`v` be linearly independent vectors, that is
with {lean}`u ⨯₃ v ≠ 0`, in the Hermitian orthogonal complement $`x^\perp` of a unit vector
{lean}`x`. Then the line spanned by their cross product, whose coordinates are the Plücker
coordinates of the plane $`x^\perp`, is $`[\operatorname{conj}(x)]`. -/
theorem mk_crossProduct_eq_homeomorphProjectivization_conjugation_mk
    (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) {u v : Fin 3 → ℂ} (huv : u ⨯₃ v ≠ 0)
    (hux : ⟪(x : EuclideanSpace ℂ (Fin 3)), WithLp.toLp 2 u⟫_ℂ = 0)
    (hvx : ⟪(x : EuclideanSpace ℂ (Fin 3)), WithLp.toLp 2 v⟫_ℂ = 0) :
    Projectivization.mk ℂ (u ⨯₃ v) huv = homeomorphProjectivization 2 (conjugation 2 (mk 2 x)) := by
  classical
  have hu : u ≠ 0 := by rintro rfl; simp at huv
  have hv : v ≠ 0 := by rintro rfl; simp at huv
  have hne : Projectivization.mk ℂ u hu ≠ Projectivization.mk ℂ v hv := by
    rwa [Ne, Projectivization.mk_eq_mk_iff_crossProduct_eq_zero]
  rw [← Projectivization.cross_mk_of_ne hu hv hne]
  exact cross_mk_eq_homeomorphProjectivization_conjugation_mk x hu hv hux hvx hne

end TauCeti.ComplexProjectiveSpace
