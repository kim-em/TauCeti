/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.StandardWronskians
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Wronskian
import scripts.DocRoles

set_option doc.verso true

/-!
# Connection formulas for the reflected and rotated parabolic cylinder functions

Weber's equation $`w'' = (z^2/4 + a) w` (DLMF 12.2.2) is invariant under $`z \mapsto -z`, and
$`(a, z) \mapsto (-a, \pm i z)` maps it to itself. So $`U(a, -z)`, $`V(a, -z)` and $`U(-a, \pm i z)`
are solutions together with $`U(a, z)` and $`V(a, z)`, and any three solutions are linearly
dependent: for solutions $`f`, $`g`, $`h`,
$`\mathcal{W}\{g, h\} f + \mathcal{W}\{h, f\} g + \mathcal{W}\{f, g\} h = 0`, a determinant with two
equal rows. With the constant Wronskians DLMF 12.2.10–12.2.12 and their analogues for $`V` this
gives the connection formulas DLMF 12.2.15–12.2.20, for all complex $`a` and $`z`.

In the formulas with rotated arguments $`\varepsilon = 1` selects every upper sign and
$`\varepsilon = -1` every lower sign.

## Main results

* {forward}`TauCeti.parabolicCylinderU_neg`:
  $`U(a, -z) = -\sin(\pi a) U(a, z) + \pi/\Gamma(\tfrac12 + a) V(a, z)` (DLMF 12.2.15).
* {forward}`TauCeti.parabolicCylinderV_neg`:
  $`V(a, -z) = \cos(\pi a)/\Gamma(\tfrac12 - a) U(a, z) + \sin(\pi a) V(a, z)` (DLMF 12.2.16).
* {forward}`TauCeti.parabolicCylinderV_eq_Gamma_div_pi_mul`:
  $`V(a, z) = \Gamma(\tfrac12 + a)/\pi \, (\sin(\pi a) U(a, z) + U(a, -z))` away from the poles of
  $`\Gamma(\tfrac12 + a)`.
* {forward}`TauCeti.parabolicCylinderU_connection_mul_I_reciprocal`,
  {forward}`TauCeti.parabolicCylinderU_connection_mul_I`:
  $`\sqrt{2\pi}/\Gamma(\tfrac12 + a) \, U(-a, \pm i z) = e^{\mp i \pi (a/2 - \frac14)} U(a, z) + e^{\pm i \pi (a/2 - \frac14)} U(a, -z)`
  (DLMF 12.2.17).
* {forward}`TauCeti.parabolicCylinderU_connection_rotations_reciprocal`,
  {forward}`TauCeti.parabolicCylinderU_connection_rotations`:
  $`\sqrt{2\pi}/\Gamma(\tfrac12 - a) \, U(a, z) = e^{\mp i \pi (a/2 + \frac14)} U(-a, \pm i z) + e^{\pm i \pi (a/2 + \frac14)} U(-a, \mp i z)`
  (DLMF 12.2.18).
* {forward}`TauCeti.parabolicCylinderU_eq_neg_add_rotation`:
  $`U(a, z) = \pm i e^{\pm i \pi a} U(a, -z) + \sqrt{2\pi}/\Gamma(\tfrac12 + a) \, e^{\pm i \pi (a/2 - \frac14)} U(-a, \pm i z)`
  (DLMF 12.2.19).
* {forward}`TauCeti.parabolicCylinderV_eq_add_rotation`:
  $`V(a, z) = \mp i/\Gamma(\tfrac12 - a) \, U(a, z) + \sqrt{2/\pi} \, e^{\mp i \pi (a/2 - \frac14)} U(-a, \pm i z)`
  (DLMF 12.2.20).
* {forward}`TauCeti.deriv_deriv_parabolicCylinderU_comp_exp_neg_pi_mul_I_div_four`,
  {forward}`TauCeti.deriv_deriv_parabolicCylinderU_comp_exp_pi_mul_I_div_four`:
  $`U(i a, e^{-i\pi/4} z)` and $`U(-i a, e^{i\pi/4} z)` solve the oscillatory equation
  $`w'' + (z^2/4 - a) w = 0` (DLMF 12.2.3).

## References

* _NIST Digital Library of Mathematical Functions_, [§12.2](https://dlmf.nist.gov/12.2),
  equations 12.2.3 and 12.2.15–12.2.20.
* N. M. Temme, _Special Functions_, Wiley, 1996, §7.3.3, p. 179.
* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, 4th ed., Cambridge, 1927,
  §§16.511–16.52, pp. 348–349.

The statements follow B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`), files
[DLMF/ParabolicCylinder/WronskiansAndConnections.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/ParabolicCylinder/WronskiansAndConnections.lean)
(the reflection formula for $`U`, the reflection formula for $`V`, the expression of $`V` through
$`U`, its rotated form),
[DLMF/ParabolicCylinder/Basic/Wronskians.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/ParabolicCylinder/Basic/Wronskians.lean)
({forward (full := TauCeti.parabolicCylinderU_connection_mul_I)}`parabolicCylinderU_connection_mul_I`)
and
[DLMF/ParabolicCylinder/ElementaryProperties.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/ParabolicCylinder/ElementaryProperties.lean)
(the rotated connection formula 12.2.18, its version for all complex $`a`); the proofs here go
through the Wronskians instead of the initial values.
-/

public section

open Complex

open scoped Real

namespace TauCeti

/-! ### Reflection -/

-- The two square roots in the Wronskians of `U` with `V` and with its own reflection.
private theorem parabolicCylinder_sqrt_two_mul_pi :
    (Real.sqrt (2 * π) : ℂ) = Real.sqrt (2 / π) * π := by
  rw [← ofReal_mul]
  congr 1
  rw [show 2 * π = 2 / π * π ^ 2 by field_simp, Real.sqrt_mul (by positivity),
    Real.sqrt_sq Real.pi_pos.le]

private theorem parabolicCylinder_sqrt_two_div_pi_ne_zero : (Real.sqrt (2 / π) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))

/-- *DLMF 12.2.15*: $`U(a, -z) = -\sin(\pi a) U(a, z) + \pi/\Gamma(\tfrac12 + a) V(a, z)`, for all
complex {lean}`a` and {lean}`z`; at the poles of $`\Gamma(\tfrac12 + a)` the coefficient of $`V` is
$`0`. -/
theorem parabolicCylinderU_neg (a z : ℂ) :
    parabolicCylinderU a (-z) =
      -Complex.sin (π * a) * parabolicCylinderU a z +
        π / Gamma (1 / 2 + a) * parabolicCylinderV a z := by
  have h₁ := parabolicCylinderU_mul_deriv_parabolicCylinderV_sub a z
  have h₂ := parabolicCylinderU_mul_deriv_parabolicCylinderU_neg_sub a z
  have h₃ := parabolicCylinderV_mul_deriv_parabolicCylinderU_neg_sub a z
  rw [deriv_comp_neg] at h₂ h₃
  rw [parabolicCylinder_sqrt_two_mul_pi] at h₂
  refine mul_left_cancel₀ parabolicCylinder_sqrt_two_div_pi_ne_zero ?_
  -- The determinant identity for `U(a, −z)`, `U(a, z)`, `V(a, z)`.
  linear_combination parabolicCylinderV a z * h₂ - parabolicCylinderU a (-z) * h₁ -
    parabolicCylinderU a z * h₃

/-- *DLMF 12.2.16*: $`V(a, -z) = \cos(\pi a)/\Gamma(\tfrac12 - a) U(a, z) + \sin(\pi a) V(a, z)`,
for all complex {lean}`a` and {lean}`z`; at the poles of $`\Gamma(\tfrac12 - a)` the coefficient of
$`U` is $`0`. -/
theorem parabolicCylinderV_neg (a z : ℂ) :
    parabolicCylinderV a (-z) =
      Complex.cos (π * a) / Gamma (1 / 2 - a) * parabolicCylinderU a z +
        Complex.sin (π * a) * parabolicCylinderV a z := by
  have h₁ := parabolicCylinderU_mul_deriv_parabolicCylinderV_sub a z
  have h₂ := parabolicCylinderV_mul_deriv_parabolicCylinderU_neg_sub a (-z)
  have h₃ := parabolicCylinderV_mul_deriv_parabolicCylinderV_neg_sub a z
  rw [deriv_comp_neg] at h₂ h₃
  rw [neg_neg] at h₂
  refine mul_left_cancel₀ parabolicCylinder_sqrt_two_div_pi_ne_zero ?_
  -- The determinant identity for `V(a, −z)`, `U(a, z)`, `V(a, z)`.
  linear_combination parabolicCylinderV a z * h₂ - parabolicCylinderV a (-z) * h₁ -
    parabolicCylinderU a z * h₃

/-- Away from the poles of $`\Gamma(\tfrac12 + a)`, Weber's $`V` is the combination
$`V(a, z) = \Gamma(\tfrac12 + a)/\pi \, (\sin(\pi a) U(a, z) + U(a, -z))` of $`U(a, z)` and its
reflection, a rearrangement of DLMF 12.2.15. -/
theorem parabolicCylinderV_eq_Gamma_div_pi_mul {a : ℂ} (ha : ∀ n : ℕ, 1 / 2 + a ≠ -(n : ℂ))
    (z : ℂ) :
    parabolicCylinderV a z = Gamma (1 / 2 + a) / π *
      (Complex.sin (π * a) * parabolicCylinderU a z + parabolicCylinderU a (-z)) := by
  have hΓ := Gamma_ne_zero ha
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h : Gamma (1 / 2 + a) / π * (π / Gamma (1 / 2 + a)) = 1 := by
    rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero hπ hΓ)]
  rw [parabolicCylinderU_neg]
  linear_combination (-parabolicCylinderV a z) * h

/-! ### Rotation by a quarter turn -/

-- The Wronskians DLMF 12.2.12 with both signs at once, the derivative taken of `U(−a, ·)`.
private theorem parabolicCylinderU_wronskian_mul_I {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (a z : ℂ) :
    parabolicCylinderU a z * (ε * I * deriv (parabolicCylinderU (-a)) (ε * I * z)) -
      deriv (parabolicCylinderU a) z * parabolicCylinderU (-a) (ε * I * z) =
        -ε * I * exp (ε * I * π * (a / 2 + 1 / 4)) := by
  rcases hε with rfl | rfl
  · have h := parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_I_sub a z
    rw [deriv_comp_mul_left, smul_eq_mul] at h
    simpa using h
  · have h := parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_neg_I_sub a z
    rw [deriv_comp_mul_left, smul_eq_mul] at h
    simpa using h

private theorem parabolicCylinderV_wronskian_mul_I {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (a z : ℂ) :
    parabolicCylinderV a z * (ε * I * deriv (parabolicCylinderU (-a)) (ε * I * z)) -
      deriv (parabolicCylinderV a) z * parabolicCylinderU (-a) (ε * I * z) =
        -exp (ε * I * π * (a / 2 + 1 / 4)) / Gamma (1 / 2 - a) := by
  rcases hε with rfl | rfl
  · have h := parabolicCylinderV_mul_deriv_parabolicCylinderU_mul_I_sub a z
    rw [deriv_comp_mul_left, smul_eq_mul] at h
    simpa using h
  · have h := parabolicCylinderV_mul_deriv_parabolicCylinderU_mul_neg_I_sub a z
    rw [deriv_comp_mul_left, smul_eq_mul] at h
    simpa using h

-- A quarter turn of the phase: `e^{± i π (a/2 − ¼)} = ∓ i e^{± i π (a/2 + ¼)}`.
private theorem parabolicCylinder_exp_sub_quarter {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (a : ℂ) :
    exp (ε * I * π * (a / 2 - 1 / 4)) = -ε * I * exp (ε * I * π * (a / 2 + 1 / 4)) := by
  rcases hε with rfl | rfl
  · rw [show (1 : ℂ) * I * π * (a / 2 - 1 / 4) = 1 * I * π * (a / 2 + 1 / 4) + -π / 2 * I by ring,
      exp_add, exp_neg_pi_div_two_mul_I]
    ring
  · rw [show (-1 : ℂ) * I * π * (a / 2 - 1 / 4) = -1 * I * π * (a / 2 + 1 / 4) + π / 2 * I by
      ring, exp_add, exp_pi_div_two_mul_I]
    ring

private theorem parabolicCylinder_neg_sign {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : -ε = 1 ∨ -ε = -1 := by
  rcases hε with rfl | rfl <;> simp

/-- *DLMF 12.2.17, reciprocal form*:
$`\sqrt{2\pi}/\Gamma(\tfrac12 + a) \, U(-a, \pm i z) = e^{\mp i \pi (a/2 - \frac14)} U(a, z) + e^{\pm i \pi (a/2 - \frac14)} U(a, -z)`,
for all complex {lean}`a` and {lean}`z`, where $`\varepsilon = 1` selects the upper signs and
$`\varepsilon = -1` the lower signs. At the poles of $`\Gamma(\tfrac12 + a)` the left-hand side is
$`0`. -/
theorem parabolicCylinderU_connection_mul_I_reciprocal
    (a z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    Real.sqrt (2 * π) / Gamma (1 / 2 + a) * parabolicCylinderU (-a) (ε * I * z) =
      exp (-ε * I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a z +
        exp (ε * I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a (-z) := by
  have h₁ := parabolicCylinderU_mul_deriv_parabolicCylinderU_neg_sub a z
  have h₂ := parabolicCylinderU_wronskian_mul_I hε a z
  have h₃ := parabolicCylinderU_wronskian_mul_I (parabolicCylinder_neg_sign hε) a (-z)
  rw [deriv_comp_neg] at h₁
  rw [show -ε * I * -z = ε * I * z by ring] at h₃
  rw [parabolicCylinder_exp_sub_quarter hε,
    parabolicCylinder_exp_sub_quarter (parabolicCylinder_neg_sign hε)]
  -- The determinant identity for `U(−a, ± i z)`, `U(a, z)`, `U(a, −z)`.
  linear_combination parabolicCylinderU a (-z) * h₂ + parabolicCylinderU a z * h₃ -
    parabolicCylinderU (-a) (ε * I * z) * h₁

/-- *DLMF 12.2.17*: away from the poles of $`\Gamma(\tfrac12 + a)`,
$`\sqrt{2\pi} \, U(-a, \pm i z) = \Gamma(\tfrac12 + a) (e^{\mp i \pi (a/2 - \frac14)} U(a, z) + e^{\pm i \pi (a/2 - \frac14)} U(a, -z))`,
where $`\varepsilon = 1` selects the upper signs and $`\varepsilon = -1` the lower signs. -/
theorem parabolicCylinderU_connection_mul_I {a : ℂ}
    (ha : ∀ n : ℕ, 1 / 2 + a ≠ -(n : ℂ)) (z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    Real.sqrt (2 * π) * parabolicCylinderU (-a) (ε * I * z) = Gamma (1 / 2 + a) *
      (exp (-ε * I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a z +
        exp (ε * I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a (-z)) := by
  have hΓ := Gamma_ne_zero ha
  rw [← parabolicCylinderU_connection_mul_I_reciprocal a z ε hε, ← mul_assoc, mul_div_assoc',
    mul_div_cancel_left₀ _ hΓ]

/-- *DLMF 12.2.18, reciprocal form*:
$`\sqrt{2\pi}/\Gamma(\tfrac12 - a) \, U(a, z) = e^{\mp i \pi (a/2 + \frac14)} U(-a, \pm i z) + e^{\pm i \pi (a/2 + \frac14)} U(-a, \mp i z)`,
for all complex {lean}`a` and {lean}`z`, where $`\varepsilon = 1` selects the upper signs and
$`\varepsilon = -1` the lower signs. At the poles of $`\Gamma(\tfrac12 - a)` the left-hand side is
$`0`. -/
theorem parabolicCylinderU_connection_rotations_reciprocal
    (a z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    Real.sqrt (2 * π) / Gamma (1 / 2 - a) * parabolicCylinderU a z =
      exp (-ε * I * π * (a / 2 + 1 / 4)) * parabolicCylinderU (-a) (ε * I * z) +
        exp (ε * I * π * (a / 2 + 1 / 4)) * parabolicCylinderU (-a) (-ε * I * z) := by
  have hε₂ : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  -- DLMF 12.2.17 at `−a`, `± i z` and the opposite sign.
  have h := parabolicCylinderU_connection_mul_I_reciprocal (-a) (ε * I * z) (-ε)
    (parabolicCylinder_neg_sign hε)
  simp only [neg_neg] at h
  rwa [show -ε * I * (ε * I * z) = z by linear_combination (-I ^ 2 * z) * hε₂ - z * I_sq,
    show 1 / 2 + -a = 1 / 2 - a by ring,
    show ε * I * π * (-a / 2 - 1 / 4) = -ε * I * π * (a / 2 + 1 / 4) by ring,
    show -ε * I * π * (-a / 2 - 1 / 4) = ε * I * π * (a / 2 + 1 / 4) by ring,
    show -(ε * I * z) = -ε * I * z by ring] at h

/-- *DLMF 12.2.18*: away from the poles of $`\Gamma(\tfrac12 - a)`,
$`\sqrt{2\pi} \, U(a, z) = \Gamma(\tfrac12 - a) (e^{\mp i \pi (a/2 + \frac14)} U(-a, \pm i z) + e^{\pm i \pi (a/2 + \frac14)} U(-a, \mp i z))`,
where $`\varepsilon = 1` selects the upper signs and $`\varepsilon = -1` the lower signs. -/
theorem parabolicCylinderU_connection_rotations {a : ℂ}
    (ha : ∀ n : ℕ, 1 / 2 - a ≠ -(n : ℂ)) (z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    Real.sqrt (2 * π) * parabolicCylinderU a z = Gamma (1 / 2 - a) *
      (exp (-ε * I * π * (a / 2 + 1 / 4)) * parabolicCylinderU (-a) (ε * I * z) +
        exp (ε * I * π * (a / 2 + 1 / 4)) * parabolicCylinderU (-a) (-ε * I * z)) := by
  have hΓ := Gamma_ne_zero ha
  rw [← parabolicCylinderU_connection_rotations_reciprocal a z ε hε, ← mul_assoc, mul_div_assoc',
    mul_div_cancel_left₀ _ hΓ]

/-- *DLMF 12.2.19*:
$`U(a, z) = \pm i e^{\pm i \pi a} U(a, -z) + \sqrt{2\pi}/\Gamma(\tfrac12 + a) \, e^{\pm i \pi (a/2 - \frac14)} U(-a, \pm i z)`,
for all complex {lean}`a` and {lean}`z`, where $`\varepsilon = 1` selects the upper signs and
$`\varepsilon = -1` the lower signs. At the poles of $`\Gamma(\tfrac12 + a)` the last term is $`0`.
-/
theorem parabolicCylinderU_eq_neg_add_rotation (a z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    parabolicCylinderU a z = ε * I * exp (ε * I * π * a) * parabolicCylinderU a (-z) +
      Real.sqrt (2 * π) / Gamma (1 / 2 + a) * exp (ε * I * π * (a / 2 - 1 / 4)) *
        parabolicCylinderU (-a) (ε * I * z) := by
  have h := parabolicCylinderU_connection_mul_I_reciprocal a z ε hε
  have hq := parabolicCylinder_exp_sub_quarter hε a
  have hm : exp (-ε * I * π * (a / 2 - 1 / 4)) * exp (ε * I * π * (a / 2 - 1 / 4)) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    ring
  rw [show ε * I * π * a = ε * I * π * (a / 2 - 1 / 4) + ε * I * π * (a / 2 + 1 / 4) by ring,
    exp_add]
  linear_combination (-exp (ε * I * π * (a / 2 - 1 / 4))) * h - parabolicCylinderU a z * hm -
    exp (ε * I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a (-z) * hq

/-- *DLMF 12.2.20*:
$`V(a, z) = \mp i/\Gamma(\tfrac12 - a) \, U(a, z) + \sqrt{2/\pi} \, e^{\mp i \pi (a/2 - \frac14)} U(-a, \pm i z)`,
for all complex {lean}`a` and {lean}`z`, where $`\varepsilon = 1` selects the upper signs and
$`\varepsilon = -1` the lower signs. At the poles of $`\Gamma(\tfrac12 - a)` the coefficient of
$`U(a, z)` is $`0`. -/
theorem parabolicCylinderV_eq_add_rotation (a z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    parabolicCylinderV a z = -ε * I / Gamma (1 / 2 - a) * parabolicCylinderU a z +
      Real.sqrt (2 / π) * exp (-ε * I * π * (a / 2 - 1 / 4)) *
        parabolicCylinderU (-a) (ε * I * z) := by
  have hε₂ : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have h₁ := parabolicCylinderU_mul_deriv_parabolicCylinderV_sub a z
  have h₂ := parabolicCylinderU_wronskian_mul_I hε a z
  have h₃ := parabolicCylinderV_wronskian_mul_I hε a z
  have hm : exp (ε * I * π * (a / 2 + 1 / 4)) * exp (-ε * I * π * (a / 2 + 1 / 4)) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    ring
  rw [parabolicCylinder_exp_sub_quarter (parabolicCylinder_neg_sign hε)]
  generalize exp (ε * I * π * (a / 2 + 1 / 4)) = X at *
  generalize exp (-ε * I * π * (a / 2 + 1 / 4)) = Y at *
  -- The determinant identity for `U(−a, ± i z)`, `U(a, z)`, `V(a, z)`, times `∓ i e^{∓ i θ}`.
  linear_combination (ε * I * Y) * (parabolicCylinderU (-a) (ε * I * z) * h₁ -
      parabolicCylinderV a z * h₂ + parabolicCylinderU a z * h₃) +
    ε ^ 2 * X * Y * parabolicCylinderV a z * I_sq - X * Y * parabolicCylinderV a z * hε₂ -
    (parabolicCylinderV a z + ε * I * (Gamma (1 / 2 - a))⁻¹ * parabolicCylinderU a z) * hm

/-! ### The oscillatory equation -/

/-- *DLMF 12.2.3*: $`z \mapsto U(i a, e^{-i\pi/4} z)` solves the oscillatory equation
$`w'' + (z^2/4 - a) w = 0`, written $`w'' = (a - z^2/4) w`. -/
theorem deriv_deriv_parabolicCylinderU_comp_exp_neg_pi_mul_I_div_four (a z : ℂ) :
    deriv^[2] (fun u => parabolicCylinderU (I * a) (exp (-(π * I / 4)) * u)) z =
      (a - z ^ 2 / 4) * parabolicCylinderU (I * a) (exp (-(π * I / 4)) * z) :=
  weber_ode_comp_exp_neg_pi_mul_I_div_four (deriv_deriv_parabolicCylinderU (I * a)) z

/-- *DLMF 12.2.3*: $`z \mapsto U(-i a, e^{i\pi/4} z)` solves the oscillatory equation
$`w'' + (z^2/4 - a) w = 0`, written $`w'' = (a - z^2/4) w`. -/
theorem deriv_deriv_parabolicCylinderU_comp_exp_pi_mul_I_div_four (a z : ℂ) :
    deriv^[2] (fun u => parabolicCylinderU (-(I * a)) (exp (π * I / 4) * u)) z =
      (a - z ^ 2 / 4) * parabolicCylinderU (-(I * a)) (exp (π * I / 4) * z) :=
  weber_ode_comp_exp_pi_mul_I_div_four (deriv_deriv_parabolicCylinderU (-(I * a))) z

end TauCeti
