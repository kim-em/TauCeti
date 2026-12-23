/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted Euclidean realizations of families

For $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` (any {forward_lean}`RCLike 𝕜`), a family
$`x : \alpha \to \mathbb{k}` with real weights $`w : \alpha \to \mathbb{R}` maps
$`\mathbb{k}`-linearly into {forward_lean}`EuclideanSpace 𝕜 α` via {forward}`TauCeti.weightedToLp`
applied to $`w` and $`x`, multiplying coordinate $`a` by {name}`Real.sqrt` of $`w(a)` for an
arbitrary coordinate type $`\alpha`. When every weight is strictly positive, this map is injective
({forward}`TauCeti.weightedToLp_injective`). When $`\alpha` is finite ({forward_lean}`[Fintype α]`)
and the weights are nonnegative, the Euclidean inner product and squared norm equal
$`\sum_a w(a) \langle x(a), y(a) \rangle` and $`\sum_a w(a) \lVert x(a) \rVert^2`.

## Main results

* {forward}`TauCeti.weightedToLp`: bundled $`\mathbb{k}`-linear weighted Euclidean realization a
  $`\mathbb{k}`-linear map from $`\alpha \to \mathbb{k}` to {forward_lean}`EuclideanSpace 𝕜 α` for
  any type $`\alpha`.
* {forward}`TauCeti.weightedToLp_injective`: injectivity when every weight is strictly positive (for
  any $`\alpha`).
* {forward}`TauCeti.inner_weightedToLp`, {forward}`TauCeti.norm_sq_weightedToLp`: inner product and
  squared norm of {forward}`TauCeti.weightedToLp` when {forward_lean}`[Fintype α]` and weights are
  nonnegative.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 α : Type*} [RCLike 𝕜]

/-- Weighted Euclidean realization {lean}`(α → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 α`, scaling coordinate $`a`
by {name}`Real.sqrt` of $`w(a)`. -/
noncomputable def weightedToLp (w : α → ℝ) : (α → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 α :=
  (WithLp.linearEquiv 2 𝕜 (α → 𝕜)).symm.toLinearMap.comp
    (LinearMap.piMap fun a ↦ LinearMap.mulLeft 𝕜 ((Real.sqrt (w a) : ℝ) : 𝕜))

/-- Coordinate evaluation of {name}`TauCeti.weightedToLp`. -/
@[simp]
theorem weightedToLp_ofLp (w : α → ℝ) (x : α → 𝕜) (a : α) :
    (weightedToLp w x).ofLp a = (Real.sqrt (w a) : 𝕜) * x a := by
  simp [weightedToLp]

/-- {lean}`TauCeti.weightedToLp (𝕜 := 𝕜) w` is injective when every weight $`w(a)` is strictly
positive. -/
theorem weightedToLp_injective {w : α → ℝ} (hw : ∀ a, 0 < w a) :
    Function.Injective (weightedToLp (𝕜 := 𝕜) w) := by
  rw [weightedToLp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, LinearMap.coe_piMap]
  exact (WithLp.linearEquiv 2 𝕜 (α → 𝕜)).symm.injective.comp
    (Function.Injective.piMap fun a ↦ mul_right_injective₀
      (RCLike.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw a))))

/-- Inner product of two weighted Euclidean realizations over a finite coordinate type {lean}`α`
when the weights {lean}`w` are nonnegative. -/
theorem inner_weightedToLp [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (x y : α → 𝕜) :
    ⟪weightedToLp w x, weightedToLp w y⟫_𝕜 = ∑ a : α, (w a : 𝕜) * ⟪x a, y a⟫_𝕜 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsq : ((Real.sqrt (w a) : ℝ) : 𝕜) * (Real.sqrt (w a) : 𝕜) = (w a : 𝕜) := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hw a)]
  rw [weightedToLp_ofLp, weightedToLp_ofLp, ← smul_eq_mul _ (x a), ← smul_eq_mul _ (y a),
    inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, hsq]

/-- Squared norm of a weighted Euclidean realization over a finite coordinate type {lean}`α` when
the weights {lean}`w` are nonnegative. -/
theorem norm_sq_weightedToLp [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (x : α → 𝕜) :
    ‖weightedToLp w x‖ ^ 2 = ∑ a : α, w a * ‖x a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [weightedToLp_ofLp, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hw a)]

end TauCeti
