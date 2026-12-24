/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The cotangent map of a diffeomorphism of inner product spaces

Identifying covectors with vectors by the inner product, the cotangent map of a diffeomorphism
$`h : E \to F` of complete real inner product spaces at $`x` sends a covector $`\xi` at $`x` to the
covector $`(Dh(x)^{T})^{-1} \xi` at $`h(x)`, characterized by
$`\langle (Dh(x)^{T})^{-1} \xi, Dh(x) v \rangle = \langle \xi, v \rangle`
({forward}`Diffeomorph.inner_adjoint_fderiv_symm_apply_fderiv_apply`). Here $`(Dh(x)^{T})^{-1}` is
the adjoint of $`D(h^{-1})(h x)`.

The adjoint of $`Dh(x)` is a two-sided inverse of the cotangent map
({forward}`Diffeomorph.adjoint_fderiv_adjoint_fderiv_symm_apply`,
{forward}`Diffeomorph.adjoint_fderiv_symm_adjoint_fderiv_apply`), so the cotangent map sends nonzero
covectors to nonzero covectors ({forward}`Diffeomorph.adjoint_fderiv_symm_apply_ne_zero`). The
cotangent map of a composition is the composition of the cotangent maps
({forward}`Diffeomorph.adjoint_fderiv_trans_symm`). For a $`C^n` diffeomorphism the cotangent map
and its inverse depend $`C^m`-smoothly on the base point for $`m + 1 \le n`
({forward}`Diffeomorph.contDiff_adjoint_fderiv_symm`,
{forward}`Diffeomorph.contDiff_adjoint_fderiv_comp_symm`).
-/

public section

open scoped ContDiff Manifold RealInnerProductSpace

open ContinuousLinearMap

namespace Diffeomorph

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {n m : ℕ∞ω}

/-- The cotangent map $`y \mapsto D(h^{-1})(y)^T`, as a function of the image point $`y`, is $`C^m`
for a $`C^n` diffeomorphism {lean}`h` with $`m + 1 \le n`. -/
theorem contDiff_adjoint_fderiv_symm (h : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m fun y ↦ adjoint (fderiv ℝ h.symm y) :=
  (h.symm.contDiff.fderiv_right hmn).adjoint

/-- The inverse $`y \mapsto Dh(h^{-1}(y))^{T}` of the cotangent map, as a function of the image
point $`y`, is $`C^m` for a $`C^n` diffeomorphism {lean}`h` with $`m + 1 \le n`. -/
theorem contDiff_adjoint_fderiv_comp_symm (h : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m fun y ↦ adjoint (fderiv ℝ h (h.symm y)) :=
  (h.contDiff_fderiv_comp_symm hmn).adjoint

/-- The adjoint of $`Dh(h^{-1}(y))` is a left inverse of the adjoint of $`D(h^{-1})(y)`. -/
theorem adjoint_fderiv_comp_adjoint_fderiv_symm (h : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F) (hn : n ≠ 0)
    (y : F) :
    (adjoint (fderiv ℝ h (h.symm y))).comp (adjoint (fderiv ℝ h.symm y)) =
      ContinuousLinearMap.id ℝ E := by
  have hid := h.fderiv_symm_comp_fderiv hn (h.symm y)
  rw [h.apply_symm_apply] at hid
  rw [← adjoint_comp, hid, adjoint_id]

/-- *The cotangent map preserves the pairing of covectors with tangent vectors:* the image
$`(Dh(x)^{T})^{-1} \xi` of {lean}`ξ`, paired with $`Dh(x) v`, is {lean}`ξ` paired with {lean}`v`. -/
@[simp]
theorem inner_adjoint_fderiv_symm_apply_fderiv_apply (h : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F)
    (hn : n ≠ 0) (x ξ v : E) :
    ⟪adjoint (fderiv ℝ h.symm (h x)) ξ, fderiv ℝ h x v⟫ = ⟪ξ, v⟫ := by
  rw [adjoint_inner_left, ← comp_apply, h.fderiv_symm_comp_fderiv hn, id_apply]

/-- The adjoint of $`Dh(x)` is a left inverse of the cotangent map at {lean}`x`. -/
@[simp]
theorem adjoint_fderiv_adjoint_fderiv_symm_apply (h : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F) (hn : n ≠ 0)
    (x : E) (ξ : E) : adjoint (fderiv ℝ h x) (adjoint (fderiv ℝ h.symm (h x)) ξ) = ξ := by
  simpa using congrArg (fun A ↦ A ξ) (h.adjoint_fderiv_comp_adjoint_fderiv_symm hn (h x))

/-- The adjoint of $`Dh(x)` is a right inverse of the cotangent map at {lean}`x`. -/
@[simp]
theorem adjoint_fderiv_symm_adjoint_fderiv_apply (h : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F) (hn : n ≠ 0)
    (x : E) (η : F) : adjoint (fderiv ℝ h.symm (h x)) (adjoint (fderiv ℝ h x) η) = η := by
  have hid := h.fderiv_comp_fderiv_symm hn (h x)
  rw [h.symm_apply_apply] at hid
  rw [← comp_apply, ← adjoint_comp, hid, adjoint_id, id_apply]

/-- The cotangent map sends nonzero covectors to nonzero covectors: it has a left inverse. -/
theorem adjoint_fderiv_symm_apply_ne_zero (h : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F) (hn : n ≠ 0)
    {x ξ : E} (hξ : ξ ≠ 0) : adjoint (fderiv ℝ h.symm (h x)) ξ ≠ 0 := fun h0 ↦
  hξ (by simpa [h0] using (h.adjoint_fderiv_adjoint_fderiv_symm_apply hn x ξ).symm)

/-- The cotangent map of $`h_2 \circ h_1` at {lean}`x` is the cotangent map of {lean}`h₂` at
{lean}`h₁ x` composed with that of {lean}`h₁` at {lean}`x`. -/
theorem adjoint_fderiv_trans_symm (h₁ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F)
    (h₂ : F ≃ₘ^n⟮𝓘(ℝ, F), 𝓘(ℝ, G)⟯ G) (hn : n ≠ 0) (x : E) :
    adjoint (fderiv ℝ (h₁.trans h₂).symm ((h₁.trans h₂) x)) =
      (adjoint (fderiv ℝ h₂.symm (h₂ (h₁ x)))).comp (adjoint (fderiv ℝ h₁.symm (h₁ x))) := by
  rw [symm_trans', fderiv_trans _ _ hn, adjoint_comp]
  simp

end Diffeomorph
