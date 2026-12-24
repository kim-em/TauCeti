/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential forms of $`1 \pm e^{i\theta}`

This file records the half-angle form $`1 - e^{i\theta} = -2i e^{i\theta/2} \sin(\theta/2)`, the
companion forms of $`1 \pm e^{2i\theta}`, and the resulting expressions of
$`\sin(a + z) \sin(a - z) / \sin^2 a` and $`\cos(a + z) \cos(a - z) / \cos^2 a` through $`e^{2ia}`
and $`e^{2iz}`. It also factors $`1 - 2x \cos 2z + x^2` as $`(1 - x e^{2iz}) (1 - x e^{-2iz})`,
bounds it from below and expands $`4x \sin 2z / (1 - 2x \cos 2z + x^2)` in its Fourier series in
$`\sin 2mz`. It also gives a signed exponential form of the sine addition formula.

## Main results

* {forward}`Complex.exp_mul_sin_add_exp_mul_sin`:
  $`e^{-\varepsilon\pi i a} \sin(\pi(b - a)) + e^{\varepsilon\pi i(b-a)} \sin(\pi a) = \sin(\pi b)`
  for $`\varepsilon = \pm1`.
* {forward}`Complex.one_sub_exp_mul_I`: $`1 - e^{i\theta} = -2i e^{i\theta/2} \sin(\theta/2)`.
* {forward}`Complex.one_sub_exp_two_mul_I_mul`, {forward}`Complex.one_add_exp_two_mul_I_mul`:
  $`1 - e^{2i\theta} = -2i e^{i\theta} \sin \theta` and
  $`1 + e^{2i\theta} = 2 e^{i\theta} \cos \theta`.
* {forward}`Complex.sin_add_mul_sin_sub_div_sin_sq`,
  {forward}`Complex.cos_add_mul_cos_sub_div_cos_sq`:
  $`\sin(a + z) \sin(a - z) / \sin^2 a = (1 - u e^{2iz}) (1 - u e^{-2iz}) / (1 - u)^2` with
  $`u = e^{2ia}`, and its cosine counterpart.
* {forward}`Complex.one_sub_mul_exp_mul_one_sub_mul_exp_neg`:
  $`(1 - x e^{2iz}) (1 - x e^{-2iz}) = 1 - 2x \cos 2z + x^2`.
* {forward}`Complex.norm_mul_exp_two_mul_I_mul_le`,
  {forward}`Complex.norm_mul_exp_neg_two_mul_I_mul_le`:
  $`\|x e^{\pm2iz}\| \le \|x\| e^{2|\operatorname{Im} z|}`.
* {forward}`Complex.sq_one_sub_le_norm_one_sub_two_mul_cos_add_sq`: for
  $`\|x\| e^{2|\operatorname{Im} z|} \le 1`,
  $`(1 - \|x\| e^{2|\operatorname{Im} z|})^2 \le \|1 - 2x \cos 2z + x^2\|`.
* {forward}`Complex.hasSum_four_mul_pow_mul_sin`: for $`\|x\| e^{2|\operatorname{Im} z|} < 1`, the
  Fourier series $`4x \sin 2z / (1 - 2x \cos 2z + x^2) = 4 \sum_{m \ge 1} x^m \sin 2mz`, from the
  geometric series in $`x e^{\pm2iz}`.

## References

The proof of {forward}`Complex.one_sub_exp_mul_I` is adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file DLMF/Gamma/Multiplication.lean.
{forward}`Complex.sq_one_sub_le_norm_one_sub_two_mul_cos_add_sq` and
{forward}`Complex.hasSum_four_mul_pow_mul_sin` are adapted from B. Braams, lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`), file DLMF/Theta/Products/InfiniteProducts.lean (the
source's norm bound lemma,
{forward (full := Complex.hasSum_four_mul_pow_mul_sin)}`hasSum_four_mul_pow_mul_sin`).
{forward}`Complex.exp_mul_sin_add_exp_mul_sin` is adapted from the source's exponential–sine
connection lemma in B. Braams, lean-DLMF, file DLMF/Confluent/BasicProperties/Wronskians.lean.
-/

open scoped Real

namespace Complex

/-- The trigonometric identity behind the coefficient of $`\mathbf{M}` in DLMF 13.2.41: for
$`\varepsilon = \pm1`,
$`e^{-\varepsilon\pi i a} \sin(\pi(b - a)) + e^{\varepsilon\pi i(b-a)} \sin(\pi a) = \sin(\pi b)`.
-/
public theorem exp_mul_sin_add_exp_mul_sin (a b : ℂ) (s : ℤˣ) :
    exp (-((s : ℂ) * a * π * I)) * sin (π * (b - a)) +
      exp ((s : ℂ) * (b - a) * π * I) * sin (π * a) = sin (π * b) := by
  have hsin (x : ℂ) : sin (π * x) = (exp (-(x * π * I)) - exp (x * π * I)) * I / 2 := by
    have h := two_sin (π * x)
    ring_nf at h ⊢
    linear_combination h / 2
  have hba : exp ((b - a) * π * I) = exp (b * π * I) / exp (a * π * I) := by
    rw [← exp_sub]
    ring_nf
  have hab : exp (-((b - a) * π * I)) = exp (a * π * I) / exp (b * π * I) := by
    rw [← exp_sub]
    ring_nf
  have := exp_ne_zero (a * π * I)
  rw [hsin, hsin, hsin, hab, hba]
  rcases Int.units_eq_one_or s with h | h <;>
    simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
      neg_neg, neg_mul, exp_neg, hba] <;>
    field_simp <;>
    ring

end Complex

@[expose] public section

open scoped Real

namespace Complex

/-- $`1 - e^{i\theta} = -2i e^{i\theta/2} \sin(\theta/2)`. -/
theorem one_sub_exp_mul_I (θ : ℂ) :
    1 - exp (I * θ) = -2 * I * exp (I * θ / 2) * sin (θ / 2) := by
  convert_to 1 - exp (2 * I * (θ / 2)) = -2 * I * exp (I * (θ / 2)) * sin (θ / 2)
  · congr 1; ring_nf
  · ring_nf
  generalize θ / 2 = ω
  have h0 : exp (I * ω) * exp (-I * ω) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    ring
  have h1 : exp (I * ω) * exp (I * ω) = exp (2 * I * ω) := by
    rw [← exp_add]
    congr 1
    ring
  have hL : -2 * I * exp (I * ω) * sin ω = -I * exp (I * ω) * (2 * sin ω) := by ring
  rw [hL, two_sin]
  have hneg : -ω * I = -I * ω := by ring
  have hpos : ω * I = I * ω := mul_comm _ _
  simp_rw [hneg, hpos]
  have hR : -I * exp (I * ω) * ((exp (-I * ω) - exp (I * ω)) * I) =
      -(I * I) * (exp (I * ω) * exp (-I * ω) - exp (I * ω) * exp (I * ω)) := by
    ring
  rw [hR, I_mul_I, h0, h1]
  ring

/-- $`1 - e^{2i\theta} = -2i e^{i\theta} \sin \theta`: {name}`Complex.one_sub_exp_mul_I` at
$`2\theta`. -/
theorem one_sub_exp_two_mul_I_mul (θ : ℂ) :
    1 - exp (2 * I * θ) = -2 * I * exp (I * θ) * sin θ := by
  rw [show 2 * I * θ = I * (2 * θ) by ring, one_sub_exp_mul_I,
    show I * (2 * θ) / 2 = I * θ by ring, show 2 * θ / 2 = θ by ring]

/-- $`1 + e^{2i\theta} = 2 e^{i\theta} \cos \theta`, the cosine counterpart of
{name}`Complex.one_sub_exp_two_mul_I_mul`. -/
theorem one_add_exp_two_mul_I_mul (θ : ℂ) :
    1 + exp (2 * I * θ) = 2 * exp (I * θ) * cos θ := by
  have h := one_sub_exp_two_mul_I_mul (θ + π / 2)
  rw [show 2 * I * (θ + π / 2) = 2 * I * θ + π * I by ring, exp_add _ (π * I), exp_pi_mul_I,
    show I * (θ + π / 2) = I * θ + π / 2 * I by ring, exp_add _ (π / 2 * I),
    exp_pi_div_two_mul_I, sin_add_pi_div_two] at h
  linear_combination h - 2 * exp (I * θ) * cos θ * I_sq

/-- The sine factor $`\sin(a + z) \sin(a - z) / \sin^2 a` written through $`u = e^{2ia}`:
it is $`(1 - u e^{2iz}) (1 - u e^{-2iz}) / (1 - u)^2`. Both sides vanish where {lean}`sin a = 0`. -/
theorem sin_add_mul_sin_sub_div_sin_sq (a z : ℂ) :
    sin (a + z) * sin (a - z) / sin a ^ 2 =
      (1 - exp (2 * I * a) * exp (2 * I * z)) * (1 - exp (2 * I * a) * exp (-(2 * I * z))) /
        (1 - exp (2 * I * a)) ^ 2 := by
  rw [← exp_add, ← exp_add, show 2 * I * a + 2 * I * z = 2 * I * (a + z) by ring,
    show 2 * I * a + -(2 * I * z) = 2 * I * (a - z) by ring, one_sub_exp_two_mul_I_mul,
    one_sub_exp_two_mul_I_mul, one_sub_exp_two_mul_I_mul]
  have hc : (-2 * I) ^ 2 * exp (2 * I * a) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (by norm_num) I_ne_zero)) (exp_ne_zero _)
  have hnum : -2 * I * exp (I * (a + z)) * sin (a + z) * (-2 * I * exp (I * (a - z)) *
      sin (a - z)) = (-2 * I) ^ 2 * exp (2 * I * a) * (sin (a + z) * sin (a - z)) := by
    rw [show 2 * I * a = I * (a + z) + I * (a - z) by ring, exp_add]
    ring
  have hden : (-2 * I * exp (I * a) * sin a) ^ 2 =
      (-2 * I) ^ 2 * exp (2 * I * a) * sin a ^ 2 := by
    rw [show 2 * I * a = I * a + I * a by ring, exp_add]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- The cosine factor $`\cos(a + z) \cos(a - z) / \cos^2 a` written through $`u = e^{2ia}`:
it is $`(1 + u e^{2iz}) (1 + u e^{-2iz}) / (1 + u)^2`. Both sides vanish where {lean}`cos a = 0`. -/
theorem cos_add_mul_cos_sub_div_cos_sq (a z : ℂ) :
    cos (a + z) * cos (a - z) / cos a ^ 2 =
      (1 + exp (2 * I * a) * exp (2 * I * z)) * (1 + exp (2 * I * a) * exp (-(2 * I * z))) /
        (1 + exp (2 * I * a)) ^ 2 := by
  have h := sin_add_mul_sin_sub_div_sin_sq (a + π / 2) z
  rw [show a + π / 2 + z = a + z + π / 2 by ring, show a + π / 2 - z = a - z + π / 2 by ring,
    sin_add_pi_div_two, sin_add_pi_div_two, sin_add_pi_div_two,
    show 2 * I * (a + π / 2) = 2 * I * a + π * I by ring, exp_add _ (π * I), exp_pi_mul_I] at h
  rw [h]
  ring

/-- $`(1 - x e^{2iz}) (1 - x e^{-2iz}) = 1 - 2x \cos 2z + x^2`, since
$`e^{2iz} + e^{-2iz} = 2 \cos 2z`. -/
theorem one_sub_mul_exp_mul_one_sub_mul_exp_neg (x z : ℂ) :
    (1 - x * exp (2 * I * z)) * (1 - x * exp (-(2 * I * z))) = 1 - 2 * x * cos (2 * z) + x ^ 2 := by
  have h : exp (2 * I * z) * exp (-(2 * I * z)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [cos, show 2 * z * I = 2 * I * z by ring, show -(2 * z) * I = -(2 * I * z) by ring]
  linear_combination x ^ 2 * h

/-- $`\|x e^{2iz}\| \le \|x\| e^{2|\operatorname{Im} z|}`. -/
theorem norm_mul_exp_two_mul_I_mul_le (x z : ℂ) :
    ‖x * exp (2 * I * z)‖ ≤ ‖x‖ * Real.exp (2 * |z.im|) := by
  have h : (2 * I * z).re = -(2 * z.im) := by simp
  rw [norm_mul, norm_exp, h]
  gcongr
  linarith [neg_abs_le z.im]

/-- $`\|x e^{-2iz}\| \le \|x\| e^{2|\operatorname{Im} z|}`. -/
theorem norm_mul_exp_neg_two_mul_I_mul_le (x z : ℂ) :
    ‖x * exp (-(2 * I * z))‖ ≤ ‖x‖ * Real.exp (2 * |z.im|) := by
  have h := norm_mul_exp_two_mul_I_mul_le x (-z)
  rwa [mul_neg, neg_im, abs_neg] at h

/-- For $`\|x\| e^{2|\operatorname{Im} z|} \le 1`,
$`(1 - \|x\| e^{2|\operatorname{Im} z|})^2 \le \|1 - 2x \cos 2z + x^2\|`; in particular
$`1 - 2x \cos 2z + x^2` does not vanish when $`\|x\| e^{2|\operatorname{Im} z|} < 1`. -/
theorem sq_one_sub_le_norm_one_sub_two_mul_cos_add_sq {x z : ℂ}
    (h : ‖x‖ * Real.exp (2 * |z.im|) ≤ 1) :
    (1 - ‖x‖ * Real.exp (2 * |z.im|)) ^ 2 ≤ ‖1 - 2 * x * cos (2 * z) + x ^ 2‖ := by
  have h₁ := norm_mul_exp_two_mul_I_mul_le x z
  have h₂ := norm_mul_exp_neg_two_mul_I_mul_le x z
  have e₁ := norm_sub_norm_le (1 : ℂ) (x * exp (2 * I * z))
  have e₂ := norm_sub_norm_le (1 : ℂ) (x * exp (-(2 * I * z)))
  rw [norm_one] at e₁ e₂
  rw [← one_sub_mul_exp_mul_one_sub_mul_exp_neg, norm_mul, sq]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (norm_nonneg _)

/-- *The Fourier series of $`4x \sin 2z / (1 - 2x \cos 2z + x^2)`*: for
$`\|x\| e^{2|\operatorname{Im} z|} < 1`,
$`4x \sin 2z / (1 - 2x \cos 2z + x^2) = 4 \sum_{m \ge 1} x^m \sin 2mz`. -/
theorem hasSum_four_mul_pow_mul_sin {x z : ℂ} (h : ‖x‖ * Real.exp (2 * |z.im|) < 1) :
    HasSum (fun m : ℕ ↦ 4 * x ^ (m + 1) * sin (2 * (m + 1) * z))
      (4 * x * sin (2 * z) / (1 - 2 * x * cos (2 * z) + x ^ 2)) := by
  have h₁ := (norm_mul_exp_two_mul_I_mul_le x z).trans_lt h
  have h₂ := (norm_mul_exp_neg_two_mul_I_mul_le x z).trans_lt h
  have n₁ : 1 - x * exp (2 * I * z) ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at h₁
  have n₂ : 1 - x * exp (-(2 * I * z)) ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at h₂
  have hg := (((hasSum_geometric_of_norm_lt_one h₁).mul_left (x * exp (2 * I * z))).sub
    ((hasSum_geometric_of_norm_lt_one h₂).mul_left (x * exp (-(2 * I * z))))).mul_left (-2 * I)
  have hsin : ∀ w : ℂ, sin w = -I / 2 * (exp (w * I) - exp (-w * I)) := fun w ↦ by
    rw [sin]
    ring
  convert hg using 1
  · funext m
    rw [hsin, ← pow_succ', ← pow_succ', mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul]
    push_cast
    ring_nf
  · rw [← one_sub_mul_exp_mul_one_sub_mul_exp_neg, hsin, show 2 * z * I = 2 * I * z by ring,
      show -(2 * z) * I = -(2 * I * z) by ring]
    generalize exp (2 * I * z) = u at n₁ ⊢
    generalize exp (-(2 * I * z)) = v at n₂ ⊢
    field_simp
    ring

end Complex
