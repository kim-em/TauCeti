/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
import TauCeti.NumberTheory.AddCharacter.FiniteField
import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.MulChar.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Absolute values of complex Jacobi sums

For nontrivial complex multiplicative characters $`\chi` and $`\psi` of a finite field $`F`, the
Jacobi sum $`J(\chi, \psi)` has absolute value $`1` when $`\chi \cdot \psi = 1` (since
$`J(\chi, \chi^{-1}) = -\chi(-1)` by {name}`jacobiSum_nontrivial_inv`) and $`\sqrt{\#F}` when
$`\chi \cdot \psi \ne 1` (from the Gauss-sum factorization {name}`jacobiSum_mul_nontrivial` against
{name}`TauCeti.FiniteField.stdAddChar` and {name}`TauCeti.norm_gaussSum`).

## Main results

* {forward}`TauCeti.norm_jacobiSum_of_mul_eq_one`: $`\|J(\chi, \psi)\| = 1` when $`\chi \ne 1` and
  $`\chi \cdot \psi = 1`.
* {forward}`TauCeti.norm_jacobiSum_of_mul_ne_one`: $`\|J(\chi, \psi)\| = \sqrt{\#F}` when
  $`\chi \ne 1`, $`\psi \ne 1`, and $`\chi \cdot \psi \ne 1`.
* {forward}`TauCeti.norm_jacobiSum`:
  $`\|J(\chi, \psi)\| = \begin{cases} 1 & \text{if } \chi \cdot \psi = 1 \\ \sqrt{\#F} & \text{otherwise} \end{cases}`
  when $`\chi \ne 1` and $`\psi \ne 1`.
-/

public section

namespace TauCeti

/-- The absolute value of a complex Jacobi sum $`J(\chi, \psi)` is $`1` when $`\chi \ne 1` and
$`\chi \cdot \psi = 1`. -/
theorem norm_jacobiSum_of_mul_eq_one {F : Type*} [Field F] [Fintype F] {χ ψ : MulChar F ℂ}
    (hχ : χ ≠ 1) (hmul : χ * ψ = 1) : ‖jacobiSum χ ψ‖ = 1 := by
  have hψ : ψ = χ⁻¹ := eq_inv_of_mul_eq_one_right hmul
  rw [hψ, jacobiSum_nontrivial_inv hχ, norm_neg, ← Units.coe_neg_one, MulChar.norm_apply_unit]

/-- The absolute value of a complex Jacobi sum $`J(\chi, \psi)` is $`\sqrt{\#F}` when $`\chi \ne 1`,
$`\psi \ne 1`, and $`\chi \cdot \psi \ne 1`. -/
theorem norm_jacobiSum_of_mul_ne_one {F : Type*} [Field F] [Fintype F] {χ ψ : MulChar F ℂ}
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hmul : χ * ψ ≠ 1) : ‖jacobiSum χ ψ‖ = √(Fintype.card F) := by
  have hφ := FiniteField.isPrimitive_stdAddChar F
  have hJ := congrArg norm (jacobiSum_mul_nontrivial hmul (FiniteField.stdAddChar F))
  rw [norm_mul, norm_mul, norm_gaussSum hmul hφ, norm_gaussSum hχ hφ, norm_gaussSum hψ hφ] at hJ
  have hpos : 0 < √(Fintype.card F) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  exact mul_left_cancel₀ hpos.ne' hJ

/-- The absolute value of a complex Jacobi sum $`J(\chi, \psi)` for nontrivial characters {lean}`χ`
and {lean}`ψ` is $`1` if $`\chi \cdot \psi = 1` and $`\sqrt{\#F}` if $`\chi \cdot \psi \ne 1`. -/
theorem norm_jacobiSum {F : Type*} [Field F] [Fintype F] {χ ψ : MulChar F ℂ}
    [Decidable (χ * ψ = 1)] (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    ‖jacobiSum χ ψ‖ = if χ * ψ = 1 then 1 else √(Fintype.card F) := by
  split_ifs with hmul
  · exact norm_jacobiSum_of_mul_eq_one hχ hmul
  · exact norm_jacobiSum_of_mul_ne_one hχ hψ hmul

end TauCeti
