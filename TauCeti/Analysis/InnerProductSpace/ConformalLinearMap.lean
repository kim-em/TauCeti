/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Conformal linear maps with a reciprocal conformal factor

Mathlib characterises a conformal linear map $`L` between real inner product spaces by
$`\langle L(u), L(v) \rangle = c \cdot \langle u, v \rangle` with $`c > 0`
({name}`isConformalMap_iff`). In conformal geometry the factor often appears on the other side, as a
_reciprocal_ scale $`\rho` with $`\rho^2 \langle L(u), L(v) \rangle = \langle u, v \rangle`; this is
how Liouville's theorem ({module -checked}`TauCeti.Analysis.Calculus.Conformal.Liouville`)
parametrises a conformal map. This file connects the two forms.

## Main results

* {forward}`TauCeti.isConformalMap_of_sq_mul_inner`: a continuous linear map with
  $`\rho^2 \langle L(u), L(v) \rangle = \langle u, v \rangle` and $`\rho \ne 0` is conformal, hence
  injective ({name}`IsConformalMap.injective`).
* {forward}`TauCeti.eq_inv_norm_apply_of_sq_mul_inner`: a positive reciprocal scale is the
  reciprocal of the length of the image of any unit vector.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : E →L[ℝ] F} {ρ : ℝ}

/-- A continuous linear map which scales inner products by $`\rho^{-2}` for some $`\rho \ne 0`,
written as $`\rho^2 \langle L(u), L(v) \rangle = \langle u, v \rangle`, is conformal. -/
theorem isConformalMap_of_sq_mul_inner (hρ : ∀ u v, ρ ^ 2 * ⟪L u, L v⟫ = ⟪u, v⟫) (hρ0 : ρ ≠ 0) :
    IsConformalMap L := by
  refine (isConformalMap_iff L).2 ⟨(ρ ^ 2)⁻¹, by positivity, fun u v ↦ ?_⟩
  rw [← hρ, inv_mul_cancel_left₀ (pow_ne_zero 2 hρ0)]

/-- If $`\rho > 0` and $`\rho^2 \langle L(u), L(v) \rangle = \langle u, v \rangle` for all $`u` and
$`v`, then {lean}`ρ` is the reciprocal of the length of the image of any unit vector. -/
theorem eq_inv_norm_apply_of_sq_mul_inner (hρ : ∀ u v, ρ ^ 2 * ⟪L u, L v⟫ = ⟪u, v⟫)
    (hρ0 : 0 < ρ) {e : E} (he : ‖e‖ = 1) : ρ = ‖L e‖⁻¹ := by
  have h := hρ e e
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he, one_pow, ← mul_pow] at h
  exact eq_inv_of_mul_eq_one_left
    ((pow_eq_one_iff_of_nonneg (mul_nonneg hρ0.le (norm_nonneg _)) two_ne_zero).1 h)

end TauCeti
