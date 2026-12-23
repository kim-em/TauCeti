/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The elliptic points $`i`, $`\rho` and $`\rho + 1` on the fundamental domain boundary

Mathlib gives $`\rho` its square ({name}`UpperHalfPlane.ρ_sq`) and its norm
({name}`UpperHalfPlane.norm_ρ`). This file adds how $`\rho` behaves under the inversion
$`z \mapsto -1/z`, which is what the two $`\rho`-corners of the standard fundamental domain need:
the inversion swaps them, carrying $`\rho` to $`\rho + 1` and back.

Both identities are consequences of {forward}`UpperHalfPlane.ρ_sq`, which states
{forward_lean (ns := UpperHalfPlane)}`(ρ : ℂ) ^ 2 = -ρ - 1`.

The file also collects the elementary values every consumer of the fundamental domain's boundary
needs for its three elliptic points — the corners $`\rho`, $`\rho + 1` and the arc midpoint $`i`:
the real part of $`\rho`, the pairwise distinctness of the three points, their common unit modulus,
the coercion identity for the translated corner, and the unit-circle/real-part characterizations
that classify a boundary point as one of the three.

## Main results

* {forward}`UpperHalfPlane.neg_one_div_ρ`: the inversion carries $`\rho` to $`\rho + 1`.
* {forward}`UpperHalfPlane.neg_one_div_ρ_add_one`: the inversion carries $`\rho + 1` to $`\rho`.
* {forward}`UpperHalfPlane.ρ_add_one_eq_exp`, {forward}`UpperHalfPlane.isPrimitiveRoot_ρ_add_one`:
  the second corner $`\rho + 1 = e^{\pi i/3}` is a primitive sixth root of unity.
* {forward}`UpperHalfPlane.re_ρ`, {forward}`UpperHalfPlane.norm_eq_one_of_mem_ellipticPoints` and
  the pairwise distinctness of $`i`, $`\rho`, $`\rho + 1`.
* {forward}`UpperHalfPlane.coe_vadd_one_ρ`: the translated corner
  {forward_lean (ns := UpperHalfPlane)}`(1 : ℝ) +ᵥ ρ` is $`\rho + 1` in $`\mathbb{C}`.
* {forward}`UpperHalfPlane.eq_I_of_re_eq_zero`, {forward}`UpperHalfPlane.eq_ρ_of_re_eq_neg_half`,
  {forward}`UpperHalfPlane.eq_vadd_one_ρ_of_re_eq_half`: a unit-circle point of $`\mathbb{H}` with
  real part $`0`, $`-1/2`, $`1/2` is $`i`, $`\rho`, $`\rho + 1` respectively.
-/

public section

open Complex

namespace UpperHalfPlane

/-- The inversion carries {name}`ρ` to $`\rho + 1`. -/
@[simp]
lemma neg_one_div_ρ : -1 / (ρ : ℂ) = (ρ : ℂ) + 1 := by
  rw [div_eq_iff (ne_zero ρ)]
  linear_combination -ρ_sq

/-- The second {name}`ρ`-corner has unit modulus, like {name}`ρ` itself. -/
@[simp]
lemma norm_ρ_add_one : ‖(ρ : ℂ) + 1‖ = 1 := by
  simp [← neg_one_div_ρ, norm_ρ]

/-- The inversion carries $`\rho + 1` to {name}`ρ`. -/
@[simp]
lemma neg_one_div_ρ_add_one : -1 / ((ρ : ℂ) + 1) = (ρ : ℂ) := by
  simp [← neg_one_div_ρ]

/-- The second corner $`\rho + 1` is the unit-circle point of angle $`\pi/3`. -/
lemma ρ_add_one_eq_exp :
    (ρ : ℂ) + 1 = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    norm_num [ρ]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    norm_num [ρ]

/-- The second corner $`\rho + 1 = e^{\pi i/3}` is a primitive sixth root of unity. -/
lemma isPrimitiveRoot_ρ_add_one : IsPrimitiveRoot ((ρ : ℂ) + 1) 6 := by
  rw [ρ_add_one_eq_exp]
  convert Complex.isPrimitiveRoot_exp 6 (by norm_num) using 2
  push_cast
  ring

/-- The real part of the corner {name}`ρ`. -/
@[simp]
lemma re_ρ : ρ.re = -(1 / 2) := by
  rw [← coe_re]
  norm_num [ρ]

/-- The elliptic points $`i` and {name}`ρ` are distinct. -/
@[simp]
lemma I_ne_ρ : (UpperHalfPlane.I : ℍ) ≠ ρ :=
  ne_of_apply_ne UpperHalfPlane.re (by norm_num)

/-- The elliptic points $`i` and $`\rho + 1` are distinct. -/
@[simp]
lemma I_ne_vadd_ρ : (UpperHalfPlane.I : ℍ) ≠ (1 : ℝ) +ᵥ ρ :=
  ne_of_apply_ne UpperHalfPlane.re (by norm_num)

/-- The elliptic points {name}`ρ` and $`\rho + 1` are distinct. -/
@[simp]
lemma ρ_ne_vadd_ρ : (ρ : ℍ) ≠ (1 : ℝ) +ᵥ ρ :=
  ne_of_apply_ne UpperHalfPlane.re (by norm_num)

-- Not `@[simp]`: the simpNF linter rewrites the stated LHS through the unconditional simp
-- lemmas `coe_vadd` and `Complex.ofReal_one` to `1 + (ρ : ℂ)`, and restating at that normal
-- form would leave a bare commutativity instance. The lemma is the `rw`-oriented bridge to
-- the `ρ + 1` spelling the corner API uses throughout.
/-- The second corner $`\rho + 1` as a point of $`\mathbb{H}`, computed into $`\mathbb{C}`. -/
lemma coe_vadd_one_ρ : (((1 : ℝ) +ᵥ ρ : ℍ) : ℂ) = (ρ : ℂ) + 1 := by
  simp [add_comm]

/-- A point of the unit circle with real part $`0` is the elliptic point $`i`. -/
lemma eq_I_of_re_eq_zero {p : ℍ} (hnorm : ‖(p : ℂ)‖ = 1) (hre : (p : ℂ).re = 0) :
    p = UpperHalfPlane.I :=
  eq_of_re_of_norm (by simpa using hre) (by simpa using hnorm)

/-- A point of the unit circle with real part $`-1/2` is the corner {name}`ρ`. -/
lemma eq_ρ_of_re_eq_neg_half {p : ℍ} (hnorm : ‖(p : ℂ)‖ = 1) (hre : (p : ℂ).re = -(1 / 2)) :
    p = ρ :=
  eq_of_re_of_norm (by simpa using hre) (hnorm.trans norm_ρ.symm)

/-- A point of the unit circle with real part $`1/2` is the corner $`\rho + 1`. -/
lemma eq_vadd_one_ρ_of_re_eq_half {p : ℍ} (hnorm : ‖(p : ℂ)‖ = 1) (hre : (p : ℂ).re = 1 / 2) :
    p = (1 : ℝ) +ᵥ ρ :=
  eq_of_re_of_norm (by rw [vadd_re, re_ρ, ← coe_re, hre]; norm_num)
    (by rw [hnorm, coe_vadd_one_ρ, norm_ρ_add_one])

/-- The three elliptic points on the boundary of the fundamental domain — the corners {name}`ρ`,
$`\rho + 1` and the arc midpoint $`i` — all lie on the unit circle. -/
lemma norm_eq_one_of_mem_ellipticPoints {z : ℂ}
    (hz : z ∈ ({Complex.I, (ρ : ℂ), (ρ : ℂ) + 1} : Finset ℂ)) : ‖z‖ = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> simp [norm_ρ]

end UpperHalfPlane
