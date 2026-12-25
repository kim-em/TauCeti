/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi's product formula and nonvanishing of the theta function

Specializing the field-general quadratic theta product formula ({name}`TauCeti.tsum_zpow_sq`) and
nonvanishing theorem ({name}`TauCeti.tsum_zpow_sq_ne_zero`) from
{module}`TauCeti.Analysis.SpecialFunctions.JacobiTripleProduct` to $`q = e^{\pi i \tau}` on the
upper half-plane gives the infinite product formula and nonvanishing of Mathlib's
{name}`jacobiTheta`.

## Main results

* {forward}`TauCeti.jacobiTheta_eq_tsum_zpow_sq`: {forward_lean}`jacobiTheta τ` written as
  $`\sum_{k \in \mathbb{Z}} (e^{\pi i \tau})^{k^2}`.
* {forward}`TauCeti.jacobiTheta_eq_tprod`: the infinite product expansion of
  {forward_lean}`jacobiTheta τ` on the upper half-plane.
* {forward}`TauCeti.jacobiTheta_ne_zero`, {forward}`TauCeti.jacobiTheta_two_mul_ne_zero`:
  {forward_lean}`jacobiTheta τ ≠ 0` and {forward_lean}`jacobiTheta (2 * z) ≠ 0` on the upper
  half-plane.

## References

* C. G. J. Jacobi, _Fundamenta Nova Theoriae Functionum Ellipticarum_ (1829), §61.
* G. Shimura, _On modular forms of half integral weight_, Ann. of Math. *97* (1973), 440–481.
-/

public section

open Complex
open scoped Real UpperHalfPlane

namespace TauCeti


/-- {lean}`jacobiTheta τ` written as the quadratic nome series
$`\sum_{k \in \mathbb{Z}} (e^{\pi i \tau})^{k^2}`. -/
theorem jacobiTheta_eq_tsum_zpow_sq (τ : ℂ) :
    jacobiTheta τ = ∑' k : ℤ, cexp (π * I * τ) ^ (k ^ 2) := by
  rw [jacobiTheta]
  refine tsum_congr fun k ↦ ?_
  rw [← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- *Jacobi's product formula* for {name}`jacobiTheta` on the upper half-plane: with
$`s = e^{\pi i \tau}` and $`q = e^{2\pi i \tau}`,
$`\theta(\tau) = (\prod_{n \ge 0} (1 + s^{2n+1}))^2 \prod_{n \ge 1} (1 - q^n)`. -/
theorem jacobiTheta_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ =
      (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 2 *
        ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  rw [jacobiTheta_eq_tsum_zpow_sq,
    tsum_zpow_sq (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ),
    ← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]

/-- The Jacobi theta function {name}`jacobiTheta` does not vanish on the upper half-plane. -/
theorem jacobiTheta_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta τ ≠ 0 := by
  rw [jacobiTheta_eq_tsum_zpow_sq]
  exact tsum_zpow_sq_ne_zero (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ)

/-- {lean}`jacobiTheta (2 * z)` does not vanish for {lean}`z` in the upper half-plane. -/
@[simp]
theorem jacobiTheta_two_mul_ne_zero (z : ℍ) : jacobiTheta (2 * (z : ℂ)) ≠ 0 :=
  jacobiTheta_ne_zero (by simpa using mul_pos two_pos z.im_pos)

end TauCeti
