/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product

set_option doc.verso true

/-!
# Tensoring with a projection in the minimal tensor product

For a projection $`p` of a C\*-algebra, $`a \mapsto a \otimes p` and $`b \mapsto p \otimes b` are
star homomorphisms into the minimal tensor product $`A \otimes_{\min} B`, with
$`\|a \otimes p\| = \|a\| \|p\|` and $`\|p \otimes b\| = \|p\| \|b\|`, so they are injective for
$`p \neq 0`. Neither factor needs to be unital; for unital factors and $`p = 1` these are the maps
{name (scope := "TauCeti.Analysis.CStarAlgebra.TensorProduct.Unital")}`TauCeti.CStarTensorProduct.includeLeft`
and
{name (scope := "TauCeti.Analysis.CStarAlgebra.TensorProduct.Unital")}`TauCeti.CStarTensorProduct.includeRight`.

## Main declarations

* {forward}`TauCeti.MinTensorProduct.tmulProjection`,
  {forward}`TauCeti.MinTensorProduct.projectionTmul`: for a projection $`p`, the star
  homomorphisms $`a \mapsto a \otimes p` and $`b \mapsto p \otimes b`, injective for $`p \neq 0`
  ({forward}`TauCeti.MinTensorProduct.tmulProjection_injective`,
  {forward}`TauCeti.MinTensorProduct.projectionTmul_injective`).
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- For a projection $`p \in B`, the star homomorphism $`A \to A \otimes\min B`,
$`a \mapsto a \otimes p`. -/
def tmulProjection {p : B} (hp : IsStarProjection p) : A →⋆ₙₐ[ℂ] MinTensorProduct A B where
  toFun a := of (minCStarTensorNorm A B) (a ⊗ₜ p)
  map_smul' c a := by simp only [← smul_tmul', map_smul, MonoidHom.id_apply]
  map_zero' := by simp
  map_add' a a' := by simp [add_tmul]
  map_mul' a a' := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hp.isIdempotentElem.eq]
  map_star' a := by
    rw [← map_star, star_tmul, hp.isSelfAdjoint.star_eq]

@[simp]
theorem tmulProjection_apply {p : B} (hp : IsStarProjection p) (a : A) :
    tmulProjection hp a = of (minCStarTensorNorm A B) (a ⊗ₜ p) :=
  (rfl)

/-- $`\|a \otimes p\| = \|a\| \|p\|`. -/
theorem norm_tmulProjection {p : B} (hp : IsStarProjection p) (a : A) :
    ‖tmulProjection hp a‖ = ‖a‖ * ‖p‖ := by
  rw [tmulProjection_apply, norm_of_tmul]

/-- For a nonzero projection {lean}`p`, $`a \mapsto a \otimes p` is injective. -/
theorem tmulProjection_injective {p : B} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    Function.Injective (tmulProjection (A := A) hp) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  have h := norm_tmulProjection hp a
  rw [ha, norm_zero, eq_comm, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h
  exact h.resolve_right hp0

/-- For a projection $`p \in A`, the star homomorphism $`B \to A \otimes\min B`,
$`b \mapsto p \otimes b`. -/
def projectionTmul {p : A} (hp : IsStarProjection p) : B →⋆ₙₐ[ℂ] MinTensorProduct A B where
  toFun b := of (minCStarTensorNorm A B) (p ⊗ₜ b)
  map_smul' c b := by simp
  map_zero' := by simp
  map_add' b b' := by simp [tmul_add]
  map_mul' b b' := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hp.isIdempotentElem.eq]
  map_star' b := by
    rw [← map_star, star_tmul, hp.isSelfAdjoint.star_eq]

@[simp]
theorem projectionTmul_apply {p : A} (hp : IsStarProjection p) (b : B) :
    projectionTmul hp b = of (minCStarTensorNorm A B) (p ⊗ₜ b) :=
  (rfl)

/-- $`\|p \otimes b\| = \|p\| \|b\|`. -/
theorem norm_projectionTmul {p : A} (hp : IsStarProjection p) (b : B) :
    ‖projectionTmul hp b‖ = ‖p‖ * ‖b‖ := by
  rw [projectionTmul_apply, norm_of_tmul]

/-- For a nonzero projection {lean}`p`, $`b \mapsto p \otimes b` is injective. -/
theorem projectionTmul_injective {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    Function.Injective (projectionTmul (B := B) hp) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb ↦ ?_
  have h := norm_projectionTmul hp b
  rw [hb, norm_zero, eq_comm, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h
  exact h.resolve_left hp0

end MinTensorProduct

end TauCeti
