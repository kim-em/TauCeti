/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Values and powers of the complex exponential at rational multiples of $`\pi i`

The values of the complex exponential at $`\pm\pi i / 6`, $`\pm\pi i / 3` and $`\pm2 \pi i / 3` in
Cartesian form, through $`\sqrt{3}`, and the fact that $`\omega = \exp(2 \pi i / 3)` and
$`\omega^{-1}` are cube roots of unity. The normalized values $`\exp(\pm\pi(i) / 4) / \sqrt{2}` are
$`(1 \pm i)/2`, and the complex cosine and sine at $`\pi / 4` are $`\sqrt{2} / 2`. The squares and
fourth powers of $`\exp(\pm\pi(i) / 4)` give the coefficients in rotations between Weber's equation
and its oscillatory form.

## Main results

* {forward}`Complex.cos_pi_div_four`, {forward}`Complex.sin_pi_div_four`:
  $`\cos (\pi / 4) = \sin (\pi / 4) = \sqrt{2} / 2`;
* {forward}`Complex.exp_pi_mul_I_div_four_sq`, {forward}`Complex.exp_neg_pi_mul_I_div_four_sq`:
  $`\exp (\pm\pi i / 4)^2 = \pm i`;
* {forward}`Complex.exp_pi_mul_I_div_four_pow_four`,
  {forward}`Complex.exp_neg_pi_mul_I_div_four_pow_four`: $`\exp (\pm\pi i / 4)^4 = -1`;
* {forward}`Complex.exp_two_pi_mul_I_div_three`, {forward}`Complex.exp_neg_two_pi_mul_I_div_three`:
  $`\exp(\pm 2 \pi i / 3) = -1/2 \pm (\sqrt{3}/2) i`;
* {forward}`Complex.exp_pi_mul_I_div_three`, {forward}`Complex.exp_neg_pi_mul_I_div_three`:
  $`\exp(\pm \pi i / 3) = 1/2 \pm (\sqrt{3}/2) i`;
* {forward}`Complex.exp_pi_mul_I_div_six`, {forward}`Complex.exp_neg_pi_mul_I_div_six`:
  $`\exp(\pm\pi(i) / 6) = \sqrt{3}/2 \pm i/2`;
* {forward}`Complex.exp_pi_mul_I_div_six_pow_four`: $`\exp (\pi i / 6)^4 = \exp (2 \pi i / 3)`;
* {forward}`Complex.exp_pi_mul_I_div_six_eq_I_mul_exp_neg_pi_mul_I_div_three`:
  $`\exp(\pi i / 6) = i \exp(-\pi i / 3)`;
* {forward}`Complex.neg_exp_two_pi_mul_I_div_three`,
  {forward}`Complex.neg_exp_neg_two_pi_mul_I_div_three`:
  $`-\exp(\pm2 \pi i / 3) = \exp(\mp\pi(i) / 3)`;
* {forward}`Complex.exp_two_pi_mul_I_div_three_pow_three`,
  {forward}`Complex.exp_neg_two_pi_mul_I_div_three_pow_three`: $`\exp (\pm2 \pi i / 3)^3 = 1`;
* {forward}`Complex.exp_pi_mul_I_div_three_pow_three`,
  {forward}`Complex.exp_neg_pi_mul_I_div_three_pow_three`: $`\exp (\pm\pi i / 3)^3 = -1`;
* {forward}`Complex.exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three`:
  $`\exp(2 \pi i / 3) \exp(-2 \pi i / 3) = 1`;
* {forward}`Complex.exp_two_pi_mul_I_div_three_sq`,
  {forward}`Complex.exp_neg_two_pi_mul_I_div_three_sq`:
  $`\exp (\pm2 \pi i / 3)^2 = \exp (\mp2 \pi i / 3)`;
* {forward}`Nat.half_exp_mul_pow_add_half_exp_mul_pow`:
  $`\tfrac{1}{2} \exp(\pi i / 3) \exp(-2 \pi i / 3)^k + \tfrac{1}{2} \exp(-\pi i / 3) \exp(2 \pi i / 3)^k = \cos((2k - 1) \pi / 3)`;
* {forward}`Complex.half_exp_mul_exp_add_add_half_exp_mul_exp_add`: the same weights combine
  $`\exp(a + w \exp(\mp 2 \pi i / 3))` into $`-\exp (a - w / 2) \cos (\sqrt{3} w / 2 + 2 \pi / 3)`.
* {forward}`Complex.exp_two_pi_mul_I_mul_natCast_div_two`: $`\exp (2 \pi i (a / 2)) = (-1)^a` for
  natural $`a`.
-/

public section

open scoped Real ComplexConjugate

namespace Complex

/-- The complex cosine at $`\pi / 4`: {lean}`cos (π / 4) = √2 / 2`. -/
@[simp]
theorem cos_pi_div_four : Complex.cos (π / 4) = √2 / 2 := by
  exact_mod_cast Real.cos_pi_div_four

/-- The complex sine at $`\pi / 4`: {lean}`sin (π / 4) = √2 / 2`. -/
@[simp]
theorem sin_pi_div_four : Complex.sin (π / 4) = √2 / 2 := by
  exact_mod_cast Real.sin_pi_div_four

/-- The normalized positive quarter-phase in Cartesian form: $`e^{\pi i/4}/\sqrt{2} = (1 + i)/2`. -/
theorem exp_pi_mul_I_div_four_div_sqrt_two :
    cexp (π * I / 4) / (Real.sqrt 2 : ℂ) = (1 + I) / 2 := by
  have h := exp_ofReal_mul_I (π / 4)
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have harg : (π : ℂ) * I / 4 = ((π / 4 : ℝ) : ℂ) * I := by push_cast; ring
  rw [harg, h]
  push_cast
  field_simp

/-- The normalized negative quarter-phase in Cartesian form: $`e^{-\pi i/4}/\sqrt{2} = (1 - i)/2`.
-/
theorem exp_neg_pi_mul_I_div_four_div_sqrt_two :
    cexp (-(π * I / 4)) / (Real.sqrt 2 : ℂ) = (1 - I) / 2 := by
  have h := congrArg conj exp_pi_mul_I_div_four_div_sqrt_two
  simpa [← exp_conj, map_ofNat, neg_div, sub_eq_add_neg] using h

/-- $`(e^{\pi i/4})^2 = i`. -/
theorem exp_pi_mul_I_div_four_sq : cexp (π * I / 4) ^ 2 = I := by
  rw [← exp_natCast_mul]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- $`(e^{-\pi i/4})^2 = -i`. -/
theorem exp_neg_pi_mul_I_div_four_sq : cexp (-(π * I / 4)) ^ 2 = -I := by
  rw [exp_neg, inv_pow, exp_pi_mul_I_div_four_sq, inv_I]

/-- $`(e^{\pi i/4})^4 = -1`. -/
theorem exp_pi_mul_I_div_four_pow_four : cexp (π * I / 4) ^ 4 = -1 := by
  calc
    cexp (π * I / 4) ^ 4 = (cexp (π * I / 4) ^ 2) ^ 2 := by ring
    _ = -1 := by rw [exp_pi_mul_I_div_four_sq, I_sq]

/-- $`(e^{-\pi i/4})^4 = -1`. -/
theorem exp_neg_pi_mul_I_div_four_pow_four : cexp (-(π * I / 4)) ^ 4 = -1 := by
  rw [exp_neg, inv_pow, exp_pi_mul_I_div_four_pow_four, inv_neg_one]

/-- $`\omega = e^{2\pi i/3} = -1/2 + (\sqrt{3}/2) i`. -/
theorem exp_two_pi_mul_I_div_three : cexp (2 * π * I / 3) = -1 / 2 + √3 / 2 * I := by
  have h := exp_ofReal_mul_I (π - π / 3)
  rw [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  convert h using 2 <;> push_cast <;> ring

/-- $`\omega^{-1} = e^{-2\pi i/3} = -1/2 - (\sqrt{3}/2) i`. -/
theorem exp_neg_two_pi_mul_I_div_three : cexp (-(2 * π * I / 3)) = -1 / 2 - √3 / 2 * I := by
  have h := exp_ofReal_mul_I (-(π - π / 3))
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at h
  convert h using 2 <;> push_cast <;> ring

/-- $`e^{\pi i/3} = 1/2 + (\sqrt{3}/2) i`. -/
theorem exp_pi_mul_I_div_three : cexp (π * I / 3) = 1 / 2 + √3 / 2 * I := by
  have h := exp_ofReal_mul_I (π / 3)
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  convert h using 2 <;> push_cast <;> ring

/-- $`e^{-\pi i/3} = 1/2 - (\sqrt{3}/2) i`. -/
theorem exp_neg_pi_mul_I_div_three : cexp (-(π * I / 3)) = 1 / 2 - √3 / 2 * I := by
  have h := exp_ofReal_mul_I (-(π / 3))
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  convert h using 2 <;> push_cast <;> ring

/-- $`e^{\pi i/6} = \sqrt{3}/2 + i/2`. -/
theorem exp_pi_mul_I_div_six : cexp (π * I / 6) = √3 / 2 + 1 / 2 * I := by
  have h := exp_ofReal_mul_I (π / 6)
  rw [Real.cos_pi_div_six, Real.sin_pi_div_six] at h
  convert h using 2 <;> push_cast <;> ring

/-- $`e^{-\pi i/6} = \sqrt{3}/2 - i/2`. -/
theorem exp_neg_pi_mul_I_div_six : cexp (-(π * I / 6)) = √3 / 2 - 1 / 2 * I := by
  have h := exp_ofReal_mul_I (-(π / 6))
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six] at h
  convert h using 2 <;> push_cast <;> ring

/-- $`(e^{\pi i/6})^4 = e^{2\pi i/3}`. -/
theorem exp_pi_mul_I_div_six_pow_four : cexp (π * I / 6) ^ 4 = cexp (2 * π * I / 3) := by
  rw [← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- $`e^{\pi i/6} = i e^{-\pi i/3}`. -/
theorem exp_pi_mul_I_div_six_eq_I_mul_exp_neg_pi_mul_I_div_three :
    cexp (π * I / 6) = I * cexp (-(π * I / 3)) := by
  rw [exp_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three]
  linear_combination ((√3 : ℂ) / 2) * I_sq

/-- $`-e^{2\pi i/3} = e^{-\pi i/3}`. -/
theorem neg_exp_two_pi_mul_I_div_three : -cexp (2 * π * I / 3) = cexp (-(π * I / 3)) := by
  rw [exp_two_pi_mul_I_div_three, exp_neg_pi_mul_I_div_three]
  ring

/-- $`-e^{-2\pi i/3} = e^{\pi i/3}`. -/
theorem neg_exp_neg_two_pi_mul_I_div_three : -cexp (-(2 * π * I / 3)) = cexp (π * I / 3) := by
  rw [exp_neg_two_pi_mul_I_div_three, exp_pi_mul_I_div_three]
  ring

/-- $`\omega^3 = 1` for $`\omega = e^{2\pi i/3}`. -/
theorem exp_two_pi_mul_I_div_three_pow_three : cexp (2 * π * I / 3) ^ 3 = 1 := by
  rw [← exp_natCast_mul]
  convert exp_two_pi_mul_I using 2
  push_cast
  ring

/-- $`\omega^{-3} = 1` for $`\omega = e^{2\pi i/3}`. -/
theorem exp_neg_two_pi_mul_I_div_three_pow_three : cexp (-(2 * π * I / 3)) ^ 3 = 1 := by
  rw [exp_neg, inv_pow, exp_two_pi_mul_I_div_three_pow_three, inv_one]

/-- $`(e^{\pi i/3})^3 = -1`. -/
theorem exp_pi_mul_I_div_three_pow_three : cexp (π * I / 3) ^ 3 = -1 := by
  rw [← neg_exp_neg_two_pi_mul_I_div_three, neg_pow, exp_neg_two_pi_mul_I_div_three_pow_three]
  norm_num

/-- $`(e^{-\pi i/3})^3 = -1`. -/
theorem exp_neg_pi_mul_I_div_three_pow_three : cexp (-(π * I / 3)) ^ 3 = -1 := by
  rw [← neg_exp_two_pi_mul_I_div_three, neg_pow, exp_two_pi_mul_I_div_three_pow_three]
  norm_num

/-- $`\omega \omega^{-1} = 1` for $`\omega = e^{2\pi i/3}`: $`e^{2\pi i/3} e^{-2\pi i/3} = 1`. -/
theorem exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three :
    cexp (2 * π * I / 3) * cexp (-(2 * π * I / 3)) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

/-- $`\omega^2 = \omega^{-1}` for $`\omega = e^{2\pi i/3}`: $`(e^{2\pi i/3})^2 = e^{-2\pi i/3}`. -/
theorem exp_two_pi_mul_I_div_three_sq : cexp (2 * π * I / 3) ^ 2 = cexp (-(2 * π * I / 3)) := by
  linear_combination -cexp (2 * π * I / 3) ^ 2 *
      exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three +
    cexp (-(2 * π * I / 3)) * exp_two_pi_mul_I_div_three_pow_three

/-- $`\omega^{-2} = \omega` for $`\omega = e^{2\pi i/3}`: $`(e^{-2\pi i/3})^2 = e^{2\pi i/3}`. -/
theorem exp_neg_two_pi_mul_I_div_three_sq :
    cexp (-(2 * π * I / 3)) ^ 2 = cexp (2 * π * I / 3) := by
  linear_combination -cexp (-(2 * π * I / 3)) ^ 2 *
      exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three +
    cexp (2 * π * I / 3) * exp_neg_two_pi_mul_I_div_three_pow_three

/-- The weights $`\tfrac{1}{2} e^{\pm \pi i/3}` against the {lean}`k`-th powers of
$`e^{\mp 2\pi i/3}` give a cosine:
$`\tfrac{1}{2} e^{\pi i/3} (e^{-2\pi i/3})^k + \tfrac{1}{2} e^{-\pi i/3} (e^{2\pi i/3})^k = \cos((2k - 1)\pi/3)`.
These are the weights of the connection formula
$`\operatorname{Gi}(z) = \tfrac{1}{2} e^{\pi i/3} \operatorname{Hi}(z e^{-2\pi i/3}) + \tfrac{1}{2} e^{-\pi i/3} \operatorname{Hi}(z e^{2\pi i/3})`
(DLMF 9.12.12) applied to the {lean}`k`-th Maclaurin coefficients. -/
theorem _root_.Nat.half_exp_mul_pow_add_half_exp_mul_pow (k : ℕ) :
    1 / 2 * cexp (π * I / 3) * cexp (-(2 * π * I / 3)) ^ k +
        1 / 2 * cexp (-(π * I / 3)) * cexp (2 * π * I / 3) ^ k =
      (Real.cos ((2 * k - 1) * π / 3) : ℂ) := by
  rw [ofReal_cos, cos, ← exp_natCast_mul, ← exp_natCast_mul]
  simp only [mul_assoc, ← exp_add]
  push_cast
  ring_nf

/-- The weights $`\tfrac{1}{2} e^{\pm \pi i/3}` combine the exponentials at the rotations
$`w e^{\mp 2\pi i/3}` into a cosine: for all $`a w : \mathbb{C}`,
$`\tfrac{1}{2} e^{\pi i/3} e^{a + w e^{-2\pi i/3}} + \tfrac{1}{2} e^{-\pi i/3} e^{a + w e^{2\pi i/3}} = -e^{a - w/2} \cos(\sqrt{3} w/2 + 2\pi/3)`.
-/
theorem half_exp_mul_exp_add_add_half_exp_mul_exp_add (a w : ℂ) :
    1 / 2 * cexp (π * I / 3) * cexp (a + w * cexp (-(2 * π * I / 3))) +
        1 / 2 * cexp (-(π * I / 3)) * cexp (a + w * cexp (2 * π * I / 3)) =
      -(cexp (a - w / 2) * cos (√3 * w / 2 + 2 * π / 3)) := by
  -- The weighted exponentials carry the phases `∓y` with `y = √3 w/2 − π/3`, and `y` differs by
  -- `π` from the phase of the cosine on the right.
  have hcos : cos (√3 * w / 2 - π / 3) = -cos (√3 * w / 2 + 2 * π / 3) := by
    rw [← cos_sub_pi]
    ring_nf
  calc _ = 1 / 2 * cexp (a - w / 2 + -(√3 * w / 2 - π / 3) * I) +
        1 / 2 * cexp (a - w / 2 + (√3 * w / 2 - π / 3) * I) := by
        rw [exp_neg_two_pi_mul_I_div_three, exp_two_pi_mul_I_div_three]
        simp only [mul_assoc, ← exp_add]
        ring_nf
    _ = cexp (a - w / 2) * cos (√3 * w / 2 - π / 3) := by
        rw [cos, exp_add, exp_add]
        ring
    _ = _ := by rw [hcos, mul_neg]

/-- At half-integer multiples of $`2 \pi i` the exponential is a sign:
$`\exp (2 \pi i (a / 2)) = (-1)^a` for a natural number {lean}`a`. -/
theorem exp_two_pi_mul_I_mul_natCast_div_two (a : ℕ) :
    cexp (2 * π * I * (a / 2)) = (-1) ^ a := by
  rw [← exp_pi_mul_I, ← exp_natCast_mul]
  congr 1
  ring

end Complex
