/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine reparametrizations of a profile

For a profile $`\varphi`, the function $`\tau \mapsto \varphi ((A - \tau) / D)` has derivative
$`\varphi' \cdot (-1 / D)`, where $`\varphi'` is the derivative of $`\varphi` at $`(A - \tau) / D`
({forward}`HasDerivAt.comp_sub_div`). If $`\varphi` vanishes on the negative half-line, then
$`\varphi ((A - \tau) / D) = 0` for $`\tau > A` when $`D > 0`
({forward}`TauCeti.comp_sub_div_eq_zero_of_lt`).
-/

public section

/-- The derivative of $`\tau \mapsto \varphi ((A - \tau) / D)`, for {lean}`φ` with derivative
{lean}`φ'` at $`(A - \tau) / D`. -/
theorem _root_.HasDerivAt.comp_sub_div {𝕜 : Type*} [NontriviallyNormedField 𝕜] {φ : 𝕜 → 𝕜}
    {φ' A D τ : 𝕜}
    (hφ : HasDerivAt φ φ' ((A - τ) / D)) :
    HasDerivAt (fun τ => φ ((A - τ) / D)) (φ' * (-1 / D)) τ := by
  have h1 : HasDerivAt (fun τ : 𝕜 => (A - τ) / D) (-1 / D) τ := by
    simpa using ((hasDerivAt_id τ).const_sub A).div_const D
  exact hφ.comp τ h1

namespace TauCeti

/-- A function {lean}`φ` vanishing on the negative half-line gives
$`\tau \mapsto \varphi ((A - \tau) / D)`, which vanishes for $`\tau > A` when $`D > 0`. -/
theorem comp_sub_div_eq_zero_of_lt {β : Type*} [Zero β] {φ : ℝ → β}
    (hneg : ∀ τ < 0, φ τ = 0) {D : ℝ} (hD : 0 < D) {A τ : ℝ} (hτ : A < τ) : φ ((A - τ) / D) = 0 :=
  hneg _ (div_neg_of_neg_of_pos (by linarith) hD)

end TauCeti
