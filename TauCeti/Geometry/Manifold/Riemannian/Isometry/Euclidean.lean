/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Analysis.Normed.Affine.Isometry.SemidirectProduct
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# The isometry group of Euclidean space

A real inner product space $`F` is a Riemannian manifold for the flat metric given by the inner
product on each tangent space, and its Riemannian distance is the norm distance. This file
identifies its Riemannian isometries with its affine isometries:

* an affine isometry $`F \to G` (a real {name}`AffineIsometryEquiv`) is smooth, and its differential
  at every point is its linear part, which preserves inner products, so it is a Riemannian isometry;
* conversely, a Riemannian isometry preserves the Riemannian distance, which is the norm
  distance, so it is affine by the Mazur–Ulam theorem
  ({name}`IsometryEquiv.toRealAffineIsometryEquiv`).

For self-maps this is an isomorphism between the Riemannian isometry group $`\operatorname{Isom}(F)`
and the affine isometry group $`F \to F` (real {name}`AffineIsometryEquiv`s) of rigid motions.
Translations act transitively, so Euclidean space is a homogeneous Riemannian manifold, and the
isotropy group of the origin is the orthogonal group $`F \to F` (real {name}`LinearIsometryEquiv`s).
With {forward_lean}`F = EuclideanSpace ℝ (Fin 3)` this is the Euclidean model geometry
$`(\mathbb{E}^3, \operatorname{Isom}(\mathbb{E}^3))`, one of Thurston's eight three-dimensional
geometries.

## Main definitions

* {forward}`AffineIsometryEquiv.toRiemannianIsometry`: an affine isometry as a Riemannian isometry.
* {forward}`TauCeti.RiemannianIsometry.toAffineIsometryEquiv`: a Riemannian isometry of real inner
  product spaces as an affine isometry.
* {forward}`TauCeti.RiemannianIsometry.affineIsometryMulEquiv`: the isomorphism between the
  Riemannian isometry group of a real inner product space and its affine isometry group.
* {forward}`TauCeti.RiemannianIsometry.stabilizerZeroMulEquiv`: the isomorphism between the isotropy
  group of the origin and the linear isometry group.
* {forward}`TauCeti.RiemannianIsometry.semidirectProductMulEquiv`: the Euclidean group as the
  semidirect product of translations and orthogonal transformations.

## Main results

* {forward}`TauCeti.RiemannianIsometry.isPretransitive_innerProductSpace`: the isometry group of a
  real inner product space acts transitively on it.
* {forward}`TauCeti.RiemannianIsometry.real_eq_id_or_pointReflection_of_involutive`: an involutive
  isometry of the real line is the identity or a point reflection.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176, Chapters 2 and 3
  (homogeneous Riemannian manifolds, and Euclidean space with its group of rigid motions).
* W. P. Thurston, _Three-Dimensional Geometry and Topology, Vol. 1_, Princeton (1997), §3.8
  (the eight model geometries).
-/

public section

open Bundle Function Manifold
open scoped ContDiff Manifold

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

namespace AffineIsometryEquiv

/-- An affine isometry between real inner product spaces is a smooth Riemannian isometry for their
flat metrics: its differential at every point is its linear part, a linear isometry. -/
def toRiemannianIsometry (f : F ≃ᵃⁱ[ℝ] G) :
    TauCeti.RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, G) F G where
  toEquiv := f.toEquiv
  contMDiff_toFun := f.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff
  contMDiff_invFun := f.symm.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff
  inner_mfderiv' x v w := by
    have hf : HasFDerivAt f (f.linearIsometryEquiv.toContinuousLinearEquiv : F →L[ℝ] G) x := by
      convert f.toAffineIsometry.toContinuousAffineMap.hasFDerivAt (x := x) using 1
      · ext u
        simp
      · ext u
        simpa using (f.map_vsub u 0).trans
          (f.toAffineIsometry.toContinuousAffineMap.contLinear_apply_vsub u 0).symm
    have h : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) f x =
        (f.linearIsometryEquiv.toContinuousLinearEquiv : F →L[ℝ] G) :=
      hf.hasMFDerivAt.mfderiv
    exact (congrArg₂ (inner ℝ) (DFunLike.congr_fun h v) (DFunLike.congr_fun h w)).trans
      (f.linearIsometryEquiv.inner_map_map v w)

/-- The Riemannian isometry of an affine isometry has the same underlying function. -/
@[simp]
theorem coe_toRiemannianIsometry (f : F ≃ᵃⁱ[ℝ] G) : ⇑f.toRiemannianIsometry = f := (rfl)

end AffineIsometryEquiv

namespace TauCeti.RiemannianIsometry

/-- A Riemannian isometry between real inner product spaces is an affine isometry: it preserves
the Riemannian distance, which is the norm distance, so it is affine by the Mazur–Ulam theorem. -/
def toAffineIsometryEquiv (Φ : RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, G) F G) : F ≃ᵃⁱ[ℝ] G :=
  (Φ : F ≃ᵢ G).toRealAffineIsometryEquiv

/-- The affine isometry of a Riemannian isometry has the same underlying function. -/
@[simp]
theorem coe_toAffineIsometryEquiv (Φ : RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, G) F G) :
    ⇑Φ.toAffineIsometryEquiv = Φ := by
  simp [toAffineIsometryEquiv]

/-- An involutive Riemannian isometry of the Euclidean line is the identity or reflection
about a point. -/
theorem real_eq_id_or_pointReflection_of_involutive (B : Isom 𝓘(ℝ) ℝ)
    (hinv : Involutive B) : (∀ z, B z = z) ∨ ∃ a : ℝ, ∀ z, B z = 2 * a - z := by
  let b := B.toAffineIsometryEquiv
  have h (z : ℝ) : b.linearIsometryEquiv z = B z - B 0 := by
    simpa only [vsub_eq_sub, sub_zero, b, coe_toAffineIsometryEquiv] using b.map_vsub z 0
  rcases b.linearIsometryEquiv.eq_refl_or_eq_neg (by simp) with hlin | hlin
  · have hform (z : ℝ) : B z = z + B 0 := by
      have hz := h z
      rw [hlin, LinearIsometryEquiv.coe_refl, id_eq] at hz
      linarith
    have hzero := hinv 0
    rw [hform (B 0), hform 0] at hzero
    left
    intro z
    linarith [hform z]
  · refine Or.inr ⟨B 0 / 2, fun z ↦ ?_⟩
    have hz := h z
    rw [hlin, LinearIsometryEquiv.coe_neg] at hz
    linarith

/-- Viewing an affine isometry as a Riemannian isometry and back gives the original map. -/
@[simp]
theorem toAffineIsometryEquiv_toRiemannianIsometry (f : F ≃ᵃⁱ[ℝ] G) :
    f.toRiemannianIsometry.toAffineIsometryEquiv = f := by
  ext x
  simp

/-- A Riemannian isometry of real inner product spaces is determined by its affine isometry. -/
@[simp]
theorem toRiemannianIsometry_toAffineIsometryEquiv
    (Φ : RiemannianIsometry 𝓘(ℝ, F) 𝓘(ℝ, G) F G) :
    Φ.toAffineIsometryEquiv.toRiemannianIsometry = Φ := by
  ext x
  simp

/-- The Riemannian isometry group of a real inner product space is its affine isometry group, the
group of rigid motions. -/
def affineIsometryMulEquiv : Isom 𝓘(ℝ, F) F ≃* (F ≃ᵃⁱ[ℝ] F) where
  toFun := toAffineIsometryEquiv
  invFun := AffineIsometryEquiv.toRiemannianIsometry
  left_inv := toRiemannianIsometry_toAffineIsometryEquiv
  right_inv := toAffineIsometryEquiv_toRiemannianIsometry
  map_mul' Φ Ψ := by
    ext x
    simp

/-- The isomorphism of isometry groups sends a Riemannian isometry to its affine isometry. -/
@[simp]
theorem affineIsometryMulEquiv_apply (Φ : Isom 𝓘(ℝ, F) F) :
    affineIsometryMulEquiv Φ = Φ.toAffineIsometryEquiv := (rfl)

/-- The inverse isomorphism of isometry groups views an affine isometry as a Riemannian one. -/
@[simp]
theorem affineIsometryMulEquiv_symm_apply (f : F ≃ᵃⁱ[ℝ] F) :
    affineIsometryMulEquiv.symm f = f.toRiemannianIsometry := (rfl)

/-- The full Riemannian isometry group of a real inner product space is the semidirect product of
its translations and its orthogonal group. For {forward_lean}`F = EuclideanSpace ℝ (Fin n)` this is
the Euclidean group decomposition $`E(n) = \mathbb{R}^n \rtimes O(n)`. -/
def semidirectProductMulEquiv : Isom 𝓘(ℝ, F) F ≃*
    Multiplicative F ⋊[LinearIsometryEquiv.multiplicativeAutHom] (F ≃ₗᵢ[ℝ] F) :=
  affineIsometryMulEquiv.trans AffineIsometryEquiv.semidirectProductMulEquiv

/-- The translation coordinate of a Euclidean Riemannian isometry is its image of zero. -/
@[simp]
theorem semidirectProductMulEquiv_left (Φ : Isom 𝓘(ℝ, F) F) :
    (semidirectProductMulEquiv Φ).left = Multiplicative.ofAdd (Φ 0) := by
  simp [semidirectProductMulEquiv]

/-- The orthogonal coordinate is the linear part of the canonical affine isometry. -/
@[simp]
theorem semidirectProductMulEquiv_right (Φ : Isom 𝓘(ℝ, F) F) :
    (semidirectProductMulEquiv Φ).right = Φ.toAffineIsometryEquiv.linearIsometryEquiv := by
  simp [semidirectProductMulEquiv]

/-- The Riemannian isometry corresponding to $`(v, L)` acts as $`x \mapsto v + L x`. -/
@[simp]
theorem semidirectProductMulEquiv_symm_apply
    (p : Multiplicative F ⋊[LinearIsometryEquiv.multiplicativeAutHom] (F ≃ₗᵢ[ℝ] F)) (x : F) :
    semidirectProductMulEquiv.symm p x = p.left.toAdd + p.right x := by
  simp [semidirectProductMulEquiv]

/-- The isotropy group of the origin in the isometry group of a real inner product space is its
linear isometry group, the orthogonal group $`O(F)`: an isometry fixing the origin is linear by the
Mazur–Ulam theorem. -/
def stabilizerZeroMulEquiv :
    MulAction.stabilizer (Isom 𝓘(ℝ, F) F) (0 : F) ≃* (F ≃ₗᵢ[ℝ] F) where
  toFun Φ := (Φ.val : F ≃ᵢ F).toRealLinearIsometryEquivOfMapZero
    (by simpa using MulAction.mem_stabilizer_iff.mp Φ.property)
  invFun L := ⟨L.toAffineIsometryEquiv.toRiemannianIsometry, by simp⟩
  left_inv Φ := by
    ext x
    simp
  right_inv L := by
    ext x
    simp
  map_mul' Φ Ψ := by
    ext x
    simp

/-- The linear isometry of an isometry fixing the origin has the same underlying function. -/
@[simp]
theorem coe_stabilizerZeroMulEquiv
    (Φ : MulAction.stabilizer (Isom 𝓘(ℝ, F) F) (0 : F)) :
    ⇑(stabilizerZeroMulEquiv Φ) = Φ.val := by
  simp [stabilizerZeroMulEquiv]

/-- A linear isometry, viewed as an isometry fixing the origin, has the same underlying function.
-/
@[simp]
theorem coe_stabilizerZeroMulEquiv_symm (L : F ≃ₗᵢ[ℝ] F) :
    ⇑(stabilizerZeroMulEquiv.symm L).val = L := by
  simp [stabilizerZeroMulEquiv]

/-- Euclidean space is a homogeneous Riemannian manifold: translations are isometries, so the
isometry group of a real inner product space acts transitively on it. -/
instance isPretransitive_innerProductSpace :
    MulAction.IsPretransitive (Isom 𝓘(ℝ, F) F) F where
  exists_smul_eq x y :=
    ⟨(AffineIsometryEquiv.constVAdd ℝ F (y - x)).toRiemannianIsometry, by simp⟩

end TauCeti.RiemannianIsometry

end
