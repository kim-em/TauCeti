/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential $`e^{2\pi i (x \tau + y)}` at $`i\infty`

As $`\operatorname{Im} \tau \to \infty` on the upper half-plane, with no restriction on
$`\operatorname{Re} \tau`, the exponential $`e^{2\pi i (x \tau + y)}` for real $`x` and a fixed
complex shift $`y` tends to zero exactly when $`x > 0`. This complements
{module}`Mathlib.Analysis.Complex.UpperHalfPlane.Exp`.

The identities and norm formulas for $`q = e^{2\pi i \tau}` that hold for every complex $`\tau` are
in {module -checked}`TauCeti.Analysis.SpecialFunctions.Exp.Periodic`, and the norm criteria
characterising the upper half-plane by $`|q| < 1` are in
{module -checked}`TauCeti.Analysis.Complex.Periodic.Basic`, beside the $`q`-parameter of positive
width.

## Main results

* {forward}`TauCeti.UpperHalfPlane.tendsto_exp_two_pi_I_mul_add_iff`: for real $`x` and a fixed
  complex shift $`y`, $`e^{2\pi i (x \tau + y)} \to 0` as $`\operatorname{Im} \tau \to \infty` iff
  $`x > 0`.
-/

public section

open Complex
open UpperHalfPlane hiding I
open scoped Real

namespace TauCeti.UpperHalfPlane

/-- For real {lean}`x` and a fixed complex shift {lean}`y`, $`e^{2\pi i (x \tau + y)}` tends to zero
as $`\operatorname{Im} \tau \to \infty` (with no restriction on $`\operatorname{Re} \tau`) exactly
when $`x > 0`. -/
@[simp]
theorem tendsto_exp_two_pi_I_mul_add_iff {x : ℝ} (y : ℂ) :
    Filter.Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * (x * (τ : ℂ) + y)))
      atImInfty (nhds 0) ↔ 0 < x := by
  have him : Filter.Tendsto (fun τ : ℍ ↦ τ.im) atImInfty Filter.atTop := by
    unfold atImInfty
    exact Filter.tendsto_comap
  have hre (τ : ℍ) : (2 * π * I * (x * (τ : ℂ) + y)).re =
      -(2 * π * x) * τ.im + -(2 * π * y.im) := by
    simp
    ring
  rw [Complex.tendsto_exp_nhds_zero_iff, funext hre]
  trans Filter.Tendsto (fun τ : ℍ ↦ -(2 * π * x) * τ.im) atImInfty Filter.atBot
  · exact ⟨fun h ↦ by simpa using Filter.tendsto_atBot_add_const_right _ (2 * π * y.im) h,
      Filter.tendsto_atBot_add_const_right _ _⟩
  rw [Filter.tendsto_const_mul_atBot_iff_neg him, neg_lt_zero]
  exact mul_pos_iff_of_pos_left Real.two_pi_pos

end TauCeti.UpperHalfPlane
