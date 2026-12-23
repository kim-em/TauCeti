/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Normed.Module.HalfSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of large norm in a coordinate half-plane of $`\mathbb{C}`

Each of the four inequalities {forward_lean}`(z : ℂ).im < c`, {forward_lean}`c < (z : ℂ).im`,
{forward_lean}`(z : ℂ).re < c` and {forward_lean}`c < (z : ℂ).re` cuts out an open half-plane of
$`\mathbb{C}` — two horizontal, two vertical — and each holds points of arbitrarily large norm.
These are the specialisations of {name}`TauCeti.exists_apply_lt_and_lt_norm` and
{name}`TauCeti.exists_lt_apply_and_lt_norm` to {name}`Complex.reLm` and {name}`Complex.imLm`.

This is what a winding-number vanishing argument needs: to transport a winding number through an
unbounded connected region one must exhibit, for each radius, a point of the region beyond it.

Every horizontal translate $`z + R` of a point lies, for all large real $`R`, in any given open
right half-plane {forward_lean}`{w : ℂ | c < w.re}`
({forward}`Complex.eventually_lt_re_add_ofReal`).

## Main results

* {forward}`Complex.reLm_ne_zero`, {forward}`Complex.imLm_ne_zero` — the two coordinate functionals
  of $`\mathbb{C}` are nonzero.
* {forward}`Complex.eventually_lt_re_add_ofReal` — horizontal translates eventually enter every open
  right half-plane.
* {forward}`TauCeti.exists_im_lt_and_lt_norm`, {forward}`TauCeti.exists_lt_im_and_lt_norm`,
  {forward}`TauCeti.exists_re_lt_and_lt_norm`, {forward}`TauCeti.exists_lt_re_and_lt_norm` — the
  four coordinate half-planes.
-/

public section

namespace Complex

/-- The imaginary part is not the zero functional. -/
@[simp] theorem imLm_ne_zero : (imLm : ℂ →ₗ[ℝ] ℝ) ≠ 0 := by
  intro h
  simpa using congrArg (fun ψ => ψ Complex.I) h

/-- The real part is not the zero functional. -/
@[simp] theorem reLm_ne_zero : (reLm : ℂ →ₗ[ℝ] ℝ) ≠ 0 := by
  intro h
  simpa using congrArg (fun ψ => ψ 1) h

/-- The horizontal translate $`z + R` lies in the open right half-plane
{forward_lean}`{w : ℂ | c < w.re}` for all large real $`R`. -/
theorem eventually_lt_re_add_ofReal (z : ℂ) (c : ℝ) :
    ∀ᶠ R : ℝ in Filter.atTop, c < (z + R).re := by
  filter_upwards [Filter.eventually_gt_atTop (c - z.re)] with R hR
  rw [add_re, ofReal_re]
  linarith

end Complex

namespace TauCeti

/-- The open lower half-plane {lean}`{z : ℂ | z.im < c}` contains points of arbitrarily large norm.
-/
theorem exists_im_lt_and_lt_norm (c R : ℝ) : ∃ z : ℂ, z.im < c ∧ R < ‖z‖ :=
  exists_apply_lt_and_lt_norm Complex.imLm_ne_zero c R

/-- The open upper half-plane {lean}`{z : ℂ | c < z.im}` contains points of arbitrarily large norm.
-/
theorem exists_lt_im_and_lt_norm (c R : ℝ) : ∃ z : ℂ, c < z.im ∧ R < ‖z‖ :=
  exists_lt_apply_and_lt_norm Complex.imLm_ne_zero c R

/-- The open left half-plane {lean}`{z : ℂ | z.re < c}` contains points of arbitrarily large norm.
-/
theorem exists_re_lt_and_lt_norm (c R : ℝ) : ∃ z : ℂ, z.re < c ∧ R < ‖z‖ :=
  exists_apply_lt_and_lt_norm Complex.reLm_ne_zero c R

/-- The open right half-plane {lean}`{z : ℂ | c < z.re}` contains points of arbitrarily large norm.
-/
theorem exists_lt_re_and_lt_norm (c R : ℝ) : ∃ z : ℂ, c < z.re ∧ R < ‖z‖ :=
  exists_lt_apply_and_lt_norm Complex.reLm_ne_zero c R

end TauCeti
