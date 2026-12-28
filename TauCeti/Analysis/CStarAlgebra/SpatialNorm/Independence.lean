/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.CStarAlgebra.SpatialNorm
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.CStarAlgebra.Matrix.Slice

set_option doc.verso true

/-!
# Representation independence of the spatial C\*-norm

Let $`A` and $`B` be C\*-algebras, and let $`\pi_1 : A \to B(H_1)`, $`\pi_2 : B \to B(H_2)` be
star homomorphisms into the bounded operators on complex Hilbert spaces. They give the operator
$`(\pi_1 \otimes \pi_2)(x)`, the image under {name}`TauCeti.spatialTensorLinearMap` of
{name}`TensorProduct.map` applied to $`\pi_1`, $`\pi_2` and $`x`, on the completed Hilbert
tensor product $`H_1 \otimes_2 H_2` for each $`x \in A \otimes_{\mathbb{C}} B`. This file proves
that the norm of this operator does not depend on the choice of _faithful_ (injective)
representations ({forward}`TauCeti.norm_spatialTensorLinearMap_map_eq`), and that faithful
representations give the largest such norm ({forward}`TauCeti.norm_spatialTensorLinearMap_map_le`).
For closed concrete C\*-algebras $`A \subseteq B(E)` and $`B \subseteq B(F)`, the spatial norm
$`\|x\|_{\min}` of {module}`TauCeti.Analysis.CStarAlgebra.SpatialNorm` is therefore the norm of
$`(\pi_1 \otimes \pi_2)(x)` for every pair of faithful representations
({forward}`NonUnitalStarSubalgebra.norm_spatialTensorLinearMap_map_eq_spatialNorm`, Takesaki I,
Theorem IV.4.9), and it bounds that norm for every pair of representations
({forward}`NonUnitalStarSubalgebra.norm_spatialTensorLinearMap_map_le_spatialNorm`).

The proof treats one factor at a time. For $`y \in A \otimes B(F)` and a finite orthonormal family
$`e_1, \ldots, e_n` in $`F`, contracting the second factor against the vector functionals
$`b \mapsto \langle e_k, b e_l \rangle` ({name}`LinearMap.tensorComponent`) gives a matrix
$`S \in M_n(A)`, and $`\pi(S) \in M_n(B(H))` is the matrix of right slices
$`\operatorname{sliceRight}(e_l, e_k)` ({name}`TensorProduct.sliceRight`) of the operator
$`(\pi \otimes 1)(y)` ({name}`TauCeti.sliceRight_spatialTensorLinearMap`,
{name}`TauCeti.sliceRight_spatialTensorLinearMap_rTensor`). The norm of an operator on
$`H \otimes_2 F` is the supremum of the norms of these slice matrices over all finite orthonormal
families ({name}`TensorProduct.norm_ofMatrix_sliceRight_le`,
{name}`TensorProduct.opNorm_le_of_forall_norm_ofMatrix_sliceRight_le`). The matrix amplification
of a star homomorphism of C\*-algebras is contractive, and isometric when the homomorphism is
injective, so $`\|\pi(S)\| \le \|S\| = \|\sigma(S)\| \le \|(\sigma \otimes 1)(y)\|` for
faithful $`\sigma`. The second factor reduces to the first through the flip
$`H \otimes_2 K \simeq K \otimes_2 H` ({name}`TauCeti.norm_spatialTensorLinearMap_comm`).

## Main declarations

* {forward}`TauCeti.norm_spatialTensorLinearMap_map_le`:
  $`\|(\pi_1 \otimes \pi_2)(x)\| \le \|(\sigma_1 \otimes \sigma_2)(x)\|` when $`\sigma_1` and
  $`\sigma_2` are injective.
* {forward}`TauCeti.norm_spatialTensorLinearMap_map_eq`: _representation independence_, the norms
  agree for any two pairs of faithful representations.
* {forward}`NonUnitalStarSubalgebra.norm_spatialTensorLinearMap_map_eq_spatialNorm`: for closed
  concrete operator algebras, $`\|(\pi_1 \otimes \pi_2)(x)\| = \|x\|_{\min}` for faithful
  $`\pi_1`, $`\pi_2`.
* {forward}`NonUnitalStarSubalgebra.norm_spatialTensorLinearMap_map_le_spatialNorm`:
  $`\|(\pi_1 \otimes \pi_2)(x)\| \le \|x\|_{\min}` for arbitrary star homomorphisms $`\pi_1`,
  $`\pi_2`.

## References

* M. Takesaki, _Theory of Operator Algebras I_, Chapter IV, §4 (Theorem IV.4.9 is the
  representation independence of the spatial norm).
-/

public section

noncomputable section

open UniformSpace TensorProduct ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

namespace TauCeti

/-! # Representation independence -/

variable {A B H K F : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- _One-sided comparison_: for a star homomorphism {lean}`π` and an injective star homomorphism
{lean}`σ` of a C\*-algebra {lean}`A`,
$`\|(\pi \otimes 1)(y)\| \le \|(\sigma \otimes 1)(y)\|` for all $`y \in A \otimes B(F)`. -/
theorem norm_spatialTensorLinearMap_rTensor_le (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (σ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (hσ : Function.Injective σ) (y : A ⊗[ℂ] (F →L[ℂ] F)) :
    ‖spatialTensorLinearMap ℂ H F H F ((π : A →ₗ[ℂ] H →L[ℂ] H).rTensor _ y)‖ ≤
      ‖spatialTensorLinearMap ℂ K F K F ((σ : A →ₗ[ℂ] K →L[ℂ] K).rTensor _ y)‖ := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  refine opNorm_le_of_forall_norm_ofMatrix_sliceRight_le _ fun n e he ↦ ?_
  let S : CStarMatrix (Fin n) (Fin n) A :=
    CStarMatrix.ofMatrix <| Matrix.of fun k l ↦
      LinearMap.tensorComponent (vectorFunctional (e l) (e k) : (F →L[ℂ] F) →L[ℂ] ℂ).toLinearMap y
  -- The slice matrices of `(π ⊗ 1)(y)` and `(σ ⊗ 1)(y)` are the entrywise images `π(S)`, `σ(S)`.
  calc _ = ‖CStarMatrix.mapₙₐ π S‖ := by
        simp [S, CStarMatrix.map, CStarMatrix.ofMatrix_apply]
    _ ≤ ‖S‖ := NonUnitalStarAlgHom.norm_apply_le _ _
    _ = ‖CStarMatrix.mapₙₐ σ S‖ :=
        (NonUnitalStarAlgHom.norm_map _ (CStarMatrix.map_injective hσ) S).symm
    _ = ‖CStarMatrix.ofMatrix fun k l ↦ sliceRight (e l) (e k)
          (spatialTensorLinearMap ℂ K F K F ((σ : A →ₗ[ℂ] K →L[ℂ] K).rTensor _ y))‖ := by
        simp [S, CStarMatrix.map, CStarMatrix.ofMatrix_apply]
    _ ≤ _ := norm_ofMatrix_sliceRight_le he _

/-- _One-sided comparison in the second factor_: for a star homomorphism {lean}`π` and an
injective star homomorphism {lean}`σ` of a C\*-algebra {lean}`B`,
$`\|(1 \otimes \pi)(y)\| \le \|(1 \otimes \sigma)(y)\|` for all $`y \in B(E) \otimes B`. -/
theorem norm_spatialTensorLinearMap_lTensor_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (σ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (hσ : Function.Injective σ) (y : (E →L[ℂ] E) ⊗[ℂ] B) :
    ‖spatialTensorLinearMap ℂ E H E H ((π : B →ₗ[ℂ] H →L[ℂ] H).lTensor _ y)‖ ≤
      ‖spatialTensorLinearMap ℂ E K E K ((σ : B →ₗ[ℂ] K →L[ℂ] K).lTensor _ y)‖ := by
  calc _ = ‖spatialTensorLinearMap ℂ H E H E
        ((π : B →ₗ[ℂ] H →L[ℂ] H).rTensor _ (TensorProduct.comm ℂ _ _ y))‖ := by
        rw [LinearMap.rTensor_comm, norm_spatialTensorLinearMap_comm]
    _ ≤ ‖spatialTensorLinearMap ℂ K E K E
        ((σ : B →ₗ[ℂ] K →L[ℂ] K).rTensor _ (TensorProduct.comm ℂ _ _ y))‖ :=
        norm_spatialTensorLinearMap_rTensor_le π σ hσ _
    _ = _ := by rw [LinearMap.rTensor_comm, norm_spatialTensorLinearMap_comm]

variable {H₁ H₂ K₁ K₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- Faithful representations give the _largest_ spatial operator norm: for star homomorphisms
{lean}`π₁`, {lean}`π₂` and injective star homomorphisms {lean}`σ₁`, {lean}`σ₂` of C\*-algebras
{lean}`A`, {lean}`B`, $`\|(\pi_1 \otimes \pi_2)(x)\| \le \|(\sigma_1 \otimes \sigma_2)(x)\|`
for all $`x \in A \otimes B`. -/
theorem norm_spatialTensorLinearMap_map_le (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (σ₁ : A →⋆ₙₐ[ℂ] (K₁ →L[ℂ] K₁))
    (σ₂ : B →⋆ₙₐ[ℂ] (K₂ →L[ℂ] K₂)) (hσ₁ : Function.Injective σ₁)
    (hσ₂ : Function.Injective σ₂) (x : A ⊗[ℂ] B) :
    ‖spatialTensorLinearMap ℂ H₁ H₂ H₁ H₂ (map (π₁ : A →ₗ[ℂ] H₁ →L[ℂ] H₁)
        (π₂ : B →ₗ[ℂ] H₂ →L[ℂ] H₂) x)‖ ≤
      ‖spatialTensorLinearMap ℂ K₁ K₂ K₁ K₂ (map (σ₁ : A →ₗ[ℂ] K₁ →L[ℂ] K₁)
        (σ₂ : B →ₗ[ℂ] K₂ →L[ℂ] K₂) x)‖ := by
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
    ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
  calc _ ≤ ‖spatialTensorLinearMap ℂ K₁ H₂ K₁ H₂ ((σ₁ : A →ₗ[ℂ] K₁ →L[ℂ] K₁).rTensor _
          ((π₂ : B →ₗ[ℂ] H₂ →L[ℂ] H₂).lTensor _ x))‖ :=
        norm_spatialTensorLinearMap_rTensor_le π₁ σ₁ hσ₁ _
    _ = ‖spatialTensorLinearMap ℂ K₁ H₂ K₁ H₂ ((π₂ : B →ₗ[ℂ] H₂ →L[ℂ] H₂).lTensor _
          ((σ₁ : A →ₗ[ℂ] K₁ →L[ℂ] K₁).rTensor _ x))‖ := by
        congr 2
        rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.comp_apply,
          LinearMap.lTensor_comp_rTensor]
    _ ≤ _ := norm_spatialTensorLinearMap_lTensor_le π₂ σ₂ hσ₂ _

/-- *Representation independence of the spatial norm* (Takesaki I, Theorem IV.4.9): for faithful
representations {lean}`π₁`, {lean}`σ₁` of {lean}`A` and {lean}`π₂`, {lean}`σ₂` of {lean}`B`,
$`\|(\pi_1 \otimes \pi_2)(x)\| = \|(\sigma_1 \otimes \sigma_2)(x)\|` for all $`x \in A \otimes B`.
-/
theorem norm_spatialTensorLinearMap_map_eq (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (σ₁ : A →⋆ₙₐ[ℂ] (K₁ →L[ℂ] K₁))
    (σ₂ : B →⋆ₙₐ[ℂ] (K₂ →L[ℂ] K₂)) (hπ₁ : Function.Injective π₁)
    (hπ₂ : Function.Injective π₂) (hσ₁ : Function.Injective σ₁)
    (hσ₂ : Function.Injective σ₂) (x : A ⊗[ℂ] B) :
    ‖spatialTensorLinearMap ℂ H₁ H₂ H₁ H₂ (map (π₁ : A →ₗ[ℂ] H₁ →L[ℂ] H₁)
        (π₂ : B →ₗ[ℂ] H₂ →L[ℂ] H₂) x)‖ =
      ‖spatialTensorLinearMap ℂ K₁ K₂ K₁ K₂ (map (σ₁ : A →ₗ[ℂ] K₁ →L[ℂ] K₁)
        (σ₂ : B →ₗ[ℂ] K₂ →L[ℂ] K₂) x)‖ :=
  (norm_spatialTensorLinearMap_map_le π₁ π₂ σ₁ σ₂ hσ₁ hσ₂ x).antisymm
    (norm_spatialTensorLinearMap_map_le σ₁ σ₂ π₁ π₂ hπ₁ hπ₂ x)

end TauCeti

namespace NonUnitalStarSubalgebra

open TauCeti

variable {E F H₁ H₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  (A : NonUnitalStarSubalgebra ℂ (E →L[ℂ] E)) (B : NonUnitalStarSubalgebra ℂ (F →L[ℂ] F))
  [IsClosed (A : Set (E →L[ℂ] E))] [IsClosed (B : Set (F →L[ℂ] F))]

/-- The spatial norm of closed concrete operator algebras bounds $`\|(\pi_1 \otimes \pi_2)(x)\|` for
all star homomorphisms {lean}`π₁`, {lean}`π₂`. -/
theorem norm_spatialTensorLinearMap_map_le_spatialNorm (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (x : A ⊗[ℂ] B) :
    ‖spatialTensorLinearMap ℂ H₁ H₂ H₁ H₂ (TensorProduct.map (π₁ : A →ₗ[ℂ] H₁ →L[ℂ] H₁)
        (π₂ : B →ₗ[ℂ] H₂ →L[ℂ] H₂) x)‖ ≤ spatialNorm A B x := by
  rw [spatialNorm_def, spatialTensorHom_apply]
  exact norm_spatialTensorLinearMap_map_le π₁ π₂ (NonUnitalStarSubalgebraClass.subtype A)
    (NonUnitalStarSubalgebraClass.subtype B) Subtype.val_injective Subtype.val_injective x

/-- *Representation independence of the spatial norm* (Takesaki I, Theorem IV.4.9): for closed
concrete operator algebras $`A \subseteq B(E)`, $`B \subseteq B(F)` and faithful representations
{lean}`π₁` of {lean}`A` and {lean}`π₂` of {lean}`B`, $`\|(\pi_1 \otimes \pi_2)(x)\| = \|x\|_{\min}`.
-/
theorem norm_spatialTensorLinearMap_map_eq_spatialNorm (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hπ₁ : Function.Injective π₁)
    (hπ₂ : Function.Injective π₂) (x : A ⊗[ℂ] B) :
    ‖spatialTensorLinearMap ℂ H₁ H₂ H₁ H₂ (TensorProduct.map (π₁ : A →ₗ[ℂ] H₁ →L[ℂ] H₁)
        (π₂ : B →ₗ[ℂ] H₂ →L[ℂ] H₂) x)‖ = spatialNorm A B x := by
  rw [spatialNorm_def, spatialTensorHom_apply]
  exact norm_spatialTensorLinearMap_map_eq π₁ π₂ (NonUnitalStarSubalgebraClass.subtype A)
    (NonUnitalStarSubalgebraClass.subtype B) hπ₁ hπ₂ Subtype.val_injective
    Subtype.val_injective x

end NonUnitalStarSubalgebra
