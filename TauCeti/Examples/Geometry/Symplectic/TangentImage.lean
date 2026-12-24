/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Isotropic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: symplectic, Lagrangian, isotropic and coisotropic submanifolds of $`\mathbb{R}^4`

Write $`\mathbb{R}^4` as $`(\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})`
with coordinates $`((q_1, p_1), (q_2, p_2))` and the constant symplectic form
$`\omega = dq_1 \land dp_1 + dq_2 \land dp_2`, the product of two copies of the area form
$`dq \land dp` of the plane ({name}`TauCeti.stdSymplecticForm`). These examples exercise the four
tangent-image predicates of a map into a symplectic manifold on embedded coordinate subspaces, and
separate them from one another. Unqualified names below are in
the namespace TauCeti.Examples.SymplecticTangentImage.

* *A symplectic plane.* The plane $`\{q_2 = p_2 = 0\}`, embedded by
  $`(q_1, p_1) \mapsto ((q_1, p_1), (0, 0))`, is a symplectic submanifold
  ({forward (full := TauCeti.Examples.SymplecticTangentImage.isSymplecticSubmanifoldEmbedding_inl)}`isSymplecticSubmanifoldEmbedding_inl`),
  and it is not isotropic
  ({forward (full := TauCeti.Examples.SymplecticTangentImage.not_isIsotropicMap_inl)}`not_isIsotropicMap_inl`),
  since $`\omega(\partial_{q_1}, \partial_{p_1}) = 1`.
* *A Lagrangian plane.* The plane $`\{p_1 = p_2 = 0\}`, embedded by
  $`(q_1, q_2) \mapsto ((q_1, 0), (q_2, 0))`, is a Lagrangian embedding
  ({forward (full := TauCeti.Examples.SymplecticTangentImage.isLagrangianEmbedding_prodMap_inl)}`isLagrangianEmbedding_prodMap_inl`),
  and it has no symplectic tangent images
  ({forward (full := TauCeti.Examples.SymplecticTangentImage.not_hasSymplecticTangentImages_prodMap_inl)}`not_hasSymplecticTangentImages_prodMap_inl`).
* *Lines are isotropic.* Every line $`t \mapsto t a` through a nonzero vector $`a` is an isotropic
  embedding
  ({forward (full := TauCeti.Examples.SymplecticTangentImage.isIsotropicEmbedding_toSpanSingleton)}`isIsotropicEmbedding_toSpanSingleton`)
  and is not coisotropic
  ({forward (full := TauCeti.Examples.SymplecticTangentImage.not_isCoisotropicMap_toSpanSingleton)}`not_isCoisotropicMap_toSpanSingleton`),
  since the coisotropic count $`4 \le 2 \cdot 1` fails.
* *Hypersurfaces are coisotropic.* Every immersion of a three-dimensional manifold into
  $`\mathbb{R}^4` is coisotropic, its tangent images having codimension one
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.isCoisotropicMap_of_finrank_le_finrank_add_one`).
  For instance the hyperplane $`\{p_2 = 0\}`, embedded by
  $`((q_1, p_1), q_2) \mapsto ((q_1, p_1), (q_2, 0))`, is a coisotropic embedding
  ({forward (full := TauCeti.Examples.SymplecticTangentImage.isCoisotropicEmbedding_prodMap_id_inl)}`isCoisotropicEmbedding_prodMap_id_inl`);
  it is not isotropic
  ({forward (full := TauCeti.Examples.SymplecticTangentImage.not_isIsotropicMap_prodMap_id_inl)}`not_isIsotropicMap_prodMap_id_inl`),
  since the isotropic count $`2 \cdot 3 \le 4` fails.
* *A point in the plane.* In the plane $`\mathbb{R} \times \mathbb{R}` with $`dq \land dp`, the
  origin, embedded as the image of the zero-dimensional space {lean}`Fin 0 → ℝ`, is an isotropic
  embedding
  ({forward (full := TauCeti.Examples.SymplecticTangentImage.isIsotropicEmbedding_zero)}`isIsotropicEmbedding_zero`),
  since its source has dimension $`0 \le 1` and so every tangent image is isotropic. It is not
  coisotropic
  ({forward (full := TauCeti.Examples.SymplecticTangentImage.not_isCoisotropicMap_zero)}`not_isCoisotropicMap_zero`),
  since the coisotropic count $`2 \le 2 \cdot 0` fails.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.3 (symplectic, isotropic, coisotropic and Lagrangian subspaces).
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 2.1.
-/

public section

noncomputable section

open Module Manifold ContinuousLinearMap
open scoped Manifold ContDiff

namespace TauCeti.Examples.SymplecticTangentImage

open SmoothTwoForm.IsNondegenerate

/-! ### The symplectic plane $`\{q_2 = p_2 = 0\}` -/

/-- *The plane $`\{q_2 = p_2 = 0\}` is symplectic.* The embedding
$`(q_1, p_1) \mapsto ((q_1, p_1), (0, 0))` of the plane into $`\mathbb{R}^4` is a symplectic
submanifold embedding for $`dq_1 \land dp_1 + dq_2 \land dp_2`. -/
theorem isSymplecticSubmanifoldEmbedding_inl :
    (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsSymplecticSubmanifoldEmbedding
      𝓘(ℝ, ℝ × ℝ) (inl ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
  (isSymplecticSubmanifoldEmbedding_iff_of_isSmoothEmbedding
    (isSmoothEmbedding_of_injective fun _ _ h ↦ congrArg Prod.fst h)).2
    (SymplecticForm.hasSymplecticTangentImages_inl _ _)

/-- *The plane $`\{q_2 = p_2 = 0\}` is not isotropic*:
$`\omega(\partial_{q_1}, \partial_{p_1}) = 1`. -/
theorem not_isIsotropicMap_inl :
    ¬ (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsIsotropicMap
      𝓘(ℝ, ℝ × ℝ) (inl ℝ (ℝ × ℝ) (ℝ × ℝ)) := fun h ↦ by
  have h₀ := isIsotropicMap_iff.1 h 0 ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  rw [SymplecticForm.eval₂_constSmooth_mfderiv_continuousLinearMap _ (inl ℝ (ℝ × ℝ) (ℝ × ℝ)) 0
    ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))] at h₀
  simp at h₀

/-! ### The Lagrangian plane $`\{p_1 = p_2 = 0\}` -/

/-- The embedding $`(q_1, q_2) \mapsto ((q_1, 0), (q_2, 0))` of the plane $`\{p_1 = p_2 = 0\}` is
isotropic: the form $`dq_1 \land dp_1 + dq_2 \land dp_2` vanishes on pairs of vectors with zero
momentum components. -/
private theorem isIsotropicMap_prodMap_inl :
    (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsIsotropicMap
      𝓘(ℝ, ℝ × ℝ) ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ)) := by
  have key : ∀ v w : ℝ × ℝ, (stdSymplecticForm (V := ℝ)).prod stdSymplecticForm
      ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ) v) ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ) w) = 0 := by
    rintro ⟨v₁, v₂⟩ ⟨w₁, w₂⟩
    simp
  exact isIsotropicMap_iff.2 fun x v w ↦
    (SymplecticForm.eval₂_constSmooth_mfderiv_continuousLinearMap _ _ x v w).trans (key v w)

/-- *The plane $`\{p_1 = p_2 = 0\}` is Lagrangian.* The embedding
$`(q_1, q_2) \mapsto ((q_1, 0), (q_2, 0))` of the plane into $`\mathbb{R}^4` is a Lagrangian
embedding for $`dq_1 \land dp_1 + dq_2 \land dp_2`. -/
theorem isLagrangianEmbedding_prodMap_inl :
    (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsLagrangianEmbedding
      𝓘(ℝ, ℝ × ℝ) ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ)) := by
  have hf : IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞
      ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ)) :=
    isSmoothEmbedding_of_injective fun _ _ h ↦ by simp_all [Prod.ext_iff]
  exact isIsotropicMap_prodMap_inl.isLagrangianEmbedding_of_finrank hf (by simp)

/-- *The plane $`\{p_1 = p_2 = 0\}` is not symplectic.* A nonzero Lagrangian subspace carries the
zero restriction of $`\omega`, so the Lagrangian plane has no symplectic tangent images. -/
theorem not_hasSymplecticTangentImages_prodMap_inl :
    ¬ (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).HasSymplecticTangentImages
      𝓘(ℝ, ℝ × ℝ) ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ)) := fun h ↦ by
  have hiso := (SymplecticForm.isLagrangianMap_continuousLinearMap_iff _ _).1
    isLagrangianEmbedding_prodMap_inl.isLagrangianMap
  have hbot := hiso.isIsotropic.eq_bot_of_isSymplectic
    ((SymplecticForm.hasSymplecticTangentImages_continuousLinearMap_iff _ _).1 h)
  have hmem : (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) ∈
      LinearMap.range ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ)).toLinearMap :=
    ⟨((1 : ℝ), (0 : ℝ)), by simp⟩
  rw [hbot, Submodule.mem_bot] at hmem
  simp at hmem

/-! ### Lines -/

/-- *Lines in $`\mathbb{R}^4` are isotropic.* For a nonzero vector {lean}`a`, the line
$`t \mapsto t a` is an isotropic embedding for $`dq_1 \land dp_1 + dq_2 \land dp_2`, like every map
from a one-dimensional manifold. -/
theorem isIsotropicEmbedding_toSpanSingleton {a : (ℝ × ℝ) × (ℝ × ℝ)} (ha : a ≠ 0) :
    (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsIsotropicEmbedding
      𝓘(ℝ, ℝ) (toSpanSingleton ℝ a) :=
  (isIsotropicEmbedding_iff_of_isSmoothEmbedding
    (isSmoothEmbedding_of_injective (smul_left_injective ℝ ha))).2
    (isIsotropicMap_of_finrank_le_one (by simp))

/-- *Lines in $`\mathbb{R}^4` are not coisotropic*: a coisotropic map comes from a manifold of at
least half the dimension, and $`4 \le 2 \cdot 1` fails. -/
theorem not_isCoisotropicMap_toSpanSingleton (a : (ℝ × ℝ) × (ℝ × ℝ)) :
    ¬ (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsCoisotropicMap
      𝓘(ℝ, ℝ) (toSpanSingleton ℝ a) := fun h ↦ by
  have := h.finrank_le_two_mul_finrank 0
  simp at this

/-! ### Hypersurfaces -/

/-- *The hyperplane $`\{p_2 = 0\}` is coisotropic.* The embedding
$`((q_1, p_1), q_2) \mapsto ((q_1, p_1), (q_2, 0))` of the hyperplane into $`\mathbb{R}^4` is a
coisotropic embedding for $`dq_1 \land dp_1 + dq_2 \land dp_2`, like every immersed hypersurface:
its tangent images have codimension one. -/
theorem isCoisotropicEmbedding_prodMap_id_inl :
    (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsCoisotropicEmbedding
      𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (inl ℝ ℝ ℝ)) := by
  have hf : IsSmoothEmbedding 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (inl ℝ ℝ ℝ)) :=
    isSmoothEmbedding_of_injective fun _ _ h ↦ by simp_all [Prod.ext_iff]
  exact (isCoisotropicEmbedding_iff_of_isSmoothEmbedding hf).2
    (isCoisotropicMap_of_finrank_le_finrank_add_one (by simp)
      (hf.isImmersion.mfderiv_injective (by simp)))

/-- *The hyperplane $`\{p_2 = 0\}` is not isotropic*: an isotropic immersion comes from a manifold
of at most half the dimension, and $`2 \cdot 3 \le 4` fails. -/
theorem not_isIsotropicMap_prodMap_id_inl :
    ¬ (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsIsotropicMap
      𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (inl ℝ ℝ ℝ)) := fun h ↦ by
  have := h.two_mul_finrank_le
    (isCoisotropicEmbedding_prodMap_id_inl.isImmersion.mfderiv_injective (by simp) 0)
  simp at this

/-! ### A point in the plane -/

/-- *A point of the plane is isotropic.* The origin of $`\mathbb{R} \times \mathbb{R}`, the image of
the zero-dimensional space {lean}`Fin 0 → ℝ` under the zero map, is an isotropic embedding for
$`dq \land dp`: its source has dimension $`0 \le 1`, so every tangent image is isotropic. -/
theorem isIsotropicEmbedding_zero :
    (SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := ℝ))).IsIsotropicEmbedding
      𝓘(ℝ, Fin 0 → ℝ) (0 : (Fin 0 → ℝ) →L[ℝ] ℝ × ℝ) :=
  (isIsotropicEmbedding_iff_of_isSmoothEmbedding
    (isSmoothEmbedding_of_injective (Function.injective_of_subsingleton _))).2
    (isIsotropicMap_of_finrank_le_one (by simp))

/-- *A point of the plane is not coisotropic*: the coisotropic count $`2 \le 2 \cdot 0` fails. -/
theorem not_isCoisotropicMap_zero :
    ¬ (SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := ℝ))).IsCoisotropicMap
      𝓘(ℝ, Fin 0 → ℝ) (0 : (Fin 0 → ℝ) →L[ℝ] ℝ × ℝ) := fun h ↦ by
  have := h.finrank_le_two_mul_finrank 0
  simp at this

end TauCeti.Examples.SymplecticTangentImage
