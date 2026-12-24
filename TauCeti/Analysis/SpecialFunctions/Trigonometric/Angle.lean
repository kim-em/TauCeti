/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalising a real angle into $`[0, 2\pi)`

{name}`Real.Angle` is $`\mathbb{R}` modulo $`2\pi`, and {lean}`toIcoMod Real.two_pi_pos 0` is the
section of the quotient map picking the representative in $`[0, 2\pi)`. Mathlib records one
direction of the relationship between the two, as {name}`Real.Angle.coe_toIcoMod`: normalising and
then projecting to {name}`Real.Angle` changes nothing.

This file records that the section is _injective on angles_ — the normalisations of two reals
agree exactly when the reals agree in {name}`Real.Angle`. That is the transport step behind any
computation of a normalised angle: the identity is proved in {name}`Real.Angle`, where $`2\pi` is
invisible, and then read back as an equality of representatives.

It also records how the representative $`\operatorname{toReal} \in (-\pi, \pi]` behaves on
differences of angles of the same sign, the difference counterpart of Mathlib's
{name (full := Real.Angle.toReal_add_of_sign_eq_neg_sign)}`toReal_add_of_sign_eq_neg_sign`, and on
sums of two angles that add up to a third angle plus $`\pi`.

For integers $`m \ne 0` and $`n`, the cosine of $`2 n \pi / m` is one exactly when $`m \mid n`; this
bounds the order of the rank-two rotations in the geometric representation of a Coxeter group.

Finally, it records polar coordinates with the angle in an interval of length $`2\pi`: they are
injective on $`(0, \infty) \times [a, a + 2\pi)`, and each point of the plane has such a
representation.

## Main results

* {forward}`Real.injOn_cos_sin_Ico`, {forward}`Real.injOn_mul_cos_mul_sin`:
  $`\varphi \mapsto (\cos \varphi, \sin \varphi)` is injective on an interval $`[a, b)` with
  $`b - a \le 2\pi`, and polar coordinates $`(r, \varphi) \mapsto (r \cos \varphi, r \sin \varphi)`
  are injective on $`(0, \infty) \times [a, b)`.
* {forward}`Real.exists_mem_Ico_sqrt_mul_cos_eq_and_sqrt_mul_sin_eq`: each point $`(u, v)` of the
  plane is $`\sqrt{u^2 + v^2} (\cos \varphi, \sin \varphi)` for some $`\varphi \in [a, a + 2\pi)`.
* {forward}`Real.mul_cos_ne_zero_or_mul_sin_ne_zero`: for $`r \ne 0`, $`r \cos \varphi` and
  $`r \sin \varphi` are not both zero.
* {forward}`Real.exists_int_eq_add_of_cos_sin_eq`: reals whose $`\cos` and $`\sin` at $`2\pi` times
  them agree differ by an integer.
* {forward}`Real.cos_two_mul_pi_div_eq_one_iff_dvd`: for integers $`m \ne 0` and $`n`,
  $`\cos (2 n (\pi / m)) = 1` exactly when $`m \mid n`.
* {forward}`Real.Angle.toIcoMod_eq_toIcoMod_iff_coe_eq`: two reals have the same $`[0, 2\pi)`
  representative exactly when they are equal in {name}`Real.Angle`.
* {forward}`AddCircle.coe_neg_pi`: the points $`-\pi` and $`\pi` of
  $`\operatorname{AddCircle}(2\pi)` agree.
* {forward}`Real.Angle.toReal_sub_of_sign_eq`: for angles of the same sign, the subtracted one not
  $`\pi`, {forward_lean (ns := Real.Angle)}`toReal` of the difference is the difference of the
  {forward_lean (ns := Real.Angle)}`toReal`s.
* {forward}`Real.Angle.sign_sub_pos_iff_toReal_lt_of_sign_eq`: for angles of the same nonzero sign,
  the difference has positive sign exactly when the representatives increase.
* {forward}`Real.Angle.toReal_add_toReal_eq_add_pi_or_eq_sub_pi`: if
  $`\theta_1 + \theta_2 = \theta + \pi`, then the sum of the representatives of $`\theta_1` and
  $`\theta_2` is that of $`\theta` plus or minus $`\pi`; the sign is $`+` exactly when this sum is
  positive ({forward}`Real.Angle.toReal_add_toReal_eq_add_pi_iff`) and $`-` exactly when it is
  nonpositive ({forward}`Real.Angle.toReal_add_toReal_eq_sub_pi_iff`).
* {forward}`Real.Angle.eq_two_mul_of_abs_toReal_eq`: if $`\theta + \alpha = \beta \in (0, 2\pi)`
  with $`|\theta| = \alpha`, then $`\beta = 2\alpha`.
-/

public section

/-- *Equal angles are exactly equal normalisations.* Two reals agree in {name}`Real.Angle` — that
is, differ by an integer multiple of $`2\pi` — exactly when their representatives in $`[0, 2\pi)`
agree, since the normalisation discards precisely such a multiple.

The forward direction is Mathlib's {name}`Real.Angle.coe_toIcoMod` applied on both sides; the
reverse shifts one argument by the multiple and uses {name}`toIcoMod_add_zsmul`. -/
theorem Real.Angle.toIcoMod_eq_toIcoMod_iff_coe_eq {x y : ℝ} :
    toIcoMod Real.two_pi_pos 0 x = toIcoMod Real.two_pi_pos 0 y ↔
      (x : Real.Angle) = (y : Real.Angle) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← Real.Angle.coe_toIcoMod x 0, ← Real.Angle.coe_toIcoMod y 0, h]
  · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
    have hshift : x = y + k • (2 * Real.pi) := by rw [zsmul_eq_mul]; linarith
    rw [hshift, toIcoMod_add_zsmul]

/-- The points $`-\pi` and $`\pi` of the circle $`\operatorname{AddCircle}(2\pi)` agree: this is
{name}`AddCircle.coe_neg_period_div_two` for the period $`2\pi`. -/
theorem AddCircle.coe_neg_pi : ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : ℝ) := by
  simpa using AddCircle.coe_neg_period_div_two (2 * Real.pi)

/-- The representative of a difference of two angles of the same sign is the difference of the
representatives, provided the subtracted angle is not $`\pi`. -/
theorem Real.Angle.toReal_sub_of_sign_eq {θ ψ : Real.Angle} (hψ : ψ ≠ ↑Real.pi)
    (hs : θ.sign = ψ.sign) : (θ - ψ).toReal = θ.toReal - ψ.toReal := by
  have hψ' : -ψ ≠ ↑Real.pi := fun h ↦ hψ (by rw [← neg_neg ψ, h, Real.Angle.neg_coe_pi])
  rw [sub_eq_add_neg, Real.Angle.toReal_add_of_sign_eq_neg_sign (.inr hψ')
    (by rw [Real.Angle.sign_neg, neg_neg, hs]), Real.Angle.toReal_neg_eq_neg_toReal_iff.2 hψ,
    ← sub_eq_add_neg]

/-- For two angles of the same nonzero sign, their difference has positive sign exactly when their
representatives are in increasing order. -/
theorem Real.Angle.sign_sub_pos_iff_toReal_lt_of_sign_eq {θ ψ : Real.Angle}
    (hs : θ.sign = ψ.sign) (h0 : θ.sign ≠ 0) : (ψ - θ).sign = 1 ↔ θ.toReal < ψ.toReal := by
  rw [← Real.Angle.sign_toReal (Real.Angle.sub_ne_pi_of_sign_eq_of_sign_ne_zero ψ θ hs.symm h0),
    Real.Angle.toReal_sub_of_sign_eq (Real.Angle.sign_ne_zero_iff.1 h0).2 hs.symm, sign_eq_one_iff,
    sub_pos]

/-- If two angles add up to a third one plus $`\pi`, the sum of their representatives is the
representative of the third angle plus $`\pi` exactly when this sum is positive. -/
theorem Real.Angle.toReal_add_toReal_eq_add_pi_iff {θ₁ θ₂ θ : Real.Angle}
    (h : θ₁ + θ₂ = θ + Real.pi) :
    θ₁.toReal + θ₂.toReal = θ.toReal + Real.pi ↔ 0 < θ₁.toReal + θ₂.toReal := by
  refine ⟨fun he ↦ by linarith [θ.neg_pi_lt_toReal], fun hpos ↦ ?_⟩
  have hθ : θ = ((θ₁.toReal + θ₂.toReal - Real.pi : ℝ) : Real.Angle) := by simp [h]
  rw [hθ, Real.Angle.toReal_coe_eq_self_iff.2
    ⟨by linarith, by linarith [θ₁.toReal_le_pi, θ₂.toReal_le_pi]⟩]
  ring

/-- If two angles add up to a third one plus $`\pi`, the sum of their representatives is the
representative of the third angle minus $`\pi` exactly when this sum is nonpositive. -/
theorem Real.Angle.toReal_add_toReal_eq_sub_pi_iff {θ₁ θ₂ θ : Real.Angle}
    (h : θ₁ + θ₂ = θ + Real.pi) :
    θ₁.toReal + θ₂.toReal = θ.toReal - Real.pi ↔ θ₁.toReal + θ₂.toReal ≤ 0 := by
  refine ⟨fun he ↦ by linarith [θ.toReal_le_pi], fun hnonpos ↦ ?_⟩
  have hθ : θ = ((θ₁.toReal + θ₂.toReal + Real.pi : ℝ) : Real.Angle) := by
    rw [← add_zero θ, ← Real.Angle.coe_pi_add_coe_pi, ← add_assoc, ← h]
    simp
  rw [hθ, Real.Angle.toReal_coe_eq_self_iff.2
    ⟨by linarith [θ₁.neg_pi_lt_toReal, θ₂.neg_pi_lt_toReal], by linarith⟩]
  ring

/-- If two angles add up to a third one plus $`\pi`, the sum of their representatives is the
representative of the third angle plus $`\pi` or minus $`\pi`. -/
theorem Real.Angle.toReal_add_toReal_eq_add_pi_or_eq_sub_pi {θ₁ θ₂ θ : Real.Angle}
    (h : θ₁ + θ₂ = θ + Real.pi) :
    θ₁.toReal + θ₂.toReal = θ.toReal + Real.pi ∨ θ₁.toReal + θ₂.toReal = θ.toReal - Real.pi :=
  (lt_or_ge 0 (θ₁.toReal + θ₂.toReal)).imp (Real.Angle.toReal_add_toReal_eq_add_pi_iff h).2
    (Real.Angle.toReal_add_toReal_eq_sub_pi_iff h).2

/-- If $`\cos` and $`\sin` agree at $`2\pi a` and $`2\pi b`, then {lean}`a` and {lean}`b` differ by
an integer: this is Mathlib's {name}`Real.Angle.cos_sin_inj` read through
{name}`Real.Angle.angle_eq_iff_two_pi_dvd_sub`. -/
theorem Real.exists_int_eq_add_of_cos_sin_eq {a b : ℝ}
    (hc : Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * b))
    (hs : Real.sin (2 * Real.pi * a) = Real.sin (2 * Real.pi * b)) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨n, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩

/-- The cosine of $`2 \cdot n \cdot (\pi / m)` is one, for an integer $`m \ne 0`, exactly when
{lean}`m` divides {lean}`n`. So a rotation through the angle $`2 \pi / m` has {lean}`n`-th power the
identity exactly when $`m \mid n`. -/
theorem Real.cos_two_mul_pi_div_eq_one_iff_dvd {m n : ℤ} (hm : m ≠ 0) :
    Real.cos (2 * (n : ℝ) * (Real.pi / m)) = 1 ↔ m ∣ n := by
  have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  -- `2 * n * (π / m)` is `n / m` turns of `2π`
  have hturn : 2 * (n : ℝ) * (Real.pi / m) = n / m * (2 * Real.pi) := by field_simp
  rw [hturn, Real.cos_eq_one_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, by subst hj; push_cast; field_simp⟩⟩
  have hjn : (j : ℝ) = n / m := mul_right_cancel₀ Real.two_pi_pos.ne' hj
  have hnj : (n : ℝ) = m * j := by rw [hjn]; field_simp
  exact_mod_cast hnj

/-- If the oriented angles {lean}`θ` and {lean}`α` add up to $`\beta \in (0, 2\pi)`, where
$`|\theta| = \alpha`, then $`\beta = 2\alpha`: the other possibility $`\theta = -\alpha` would force
{lean}`β` to be a multiple of $`2\pi`. -/
theorem Real.Angle.eq_two_mul_of_abs_toReal_eq {θ : Real.Angle} {α β : ℝ}
    (hθ : |θ.toReal| = α) (hβ : θ + α = β) (hβ₀ : 0 < β) (hβ2π : β < 2 * Real.pi) :
    β = 2 * α := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hα₀ : 0 ≤ α := hθ ▸ abs_nonneg _
  have hαπ : α ≤ Real.pi := hθ ▸ θ.abs_toReal_le_pi
  have hsum : ((θ.toReal + α : ℝ) : Real.Angle) = β := by
    rw [Real.Angle.coe_add, θ.coe_toReal, hβ]
  -- `β ∈ (0, 2π)` is not a multiple of `2π`, so `θ.toReal + α` is not zero
  have h0 : θ.toReal + α ≠ 0 := fun h ↦ hβ₀.ne <|
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2 * Real.pi) (a := 0) (x := 0) (y := β)
      ⟨le_rfl, by linarith⟩ ⟨hβ₀.le, by linarith⟩).1 (by rwa [h] at hsum)
  -- hence `θ.toReal = α`, and `2α ∈ (0, 2π]` and `β ∈ (0, 2π)` represent the same angle
  have hθα : θ.toReal = α := ((abs_eq hα₀).1 hθ).resolve_right fun h ↦ h0 (by linarith)
  rw [hθα] at hsum h0
  linarith [(AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * Real.pi) (a := 0) (x := α + α)
    (y := β) ⟨lt_of_le_of_ne (by linarith) h0.symm, by linarith⟩ ⟨hβ₀, by linarith⟩).1 hsum]

/-- The map $`\varphi \mapsto (\cos \varphi, \sin \varphi)` is injective on each interval $`[a, b)`
of length at most $`2\pi`. -/
theorem Real.injOn_cos_sin_Ico {a b : ℝ} (hab : b - a ≤ 2 * Real.pi) :
    Set.InjOn (fun φ ↦ (Real.cos φ, Real.sin φ)) (Set.Ico a b) := by
  intro φ hφ ψ hψ h
  simp only [Prod.mk.injEq] at h
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2 * Real.pi) (a := a)
    ⟨hφ.1, by linarith [hφ.2]⟩ ⟨hψ.1, by linarith [hψ.2]⟩).1 (Real.Angle.cos_sin_inj h.1 h.2)

/-- Polar coordinates $`(r, \varphi) \mapsto (r \cos \varphi, r \sin \varphi)` are injective on
$`(0, \infty) \times [a, b)` for each interval $`[a, b)` of length at most $`2\pi`. -/
theorem Real.injOn_mul_cos_mul_sin {a b : ℝ} (hab : b - a ≤ 2 * Real.pi) :
    Set.InjOn (fun p : ℝ × ℝ ↦ (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
      (Set.Ioi 0 ×ˢ Set.Ico a b) := by
  rintro ⟨r, φ⟩ ⟨hr, hφ⟩ ⟨r', φ'⟩ ⟨hr', hφ'⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨h0, h1⟩ := h
  have hsq : r ^ 2 = r' ^ 2 := by
    linear_combination (r * cos φ + r' * cos φ') * h0 + (r * sin φ + r' * sin φ') * h1 -
      r ^ 2 * sin_sq_add_cos_sq φ + r' ^ 2 * sin_sq_add_cos_sq φ'
  obtain rfl : r = r' := (pow_left_inj₀ (le_of_lt hr) (le_of_lt hr') two_ne_zero).1 hsq
  have hr0 : r ≠ 0 := ne_of_gt hr
  exact ⟨rfl, injOn_cos_sin_Ico hab hφ hφ'
    (Prod.ext (mul_left_cancel₀ hr0 h0) (mul_left_cancel₀ hr0 h1))⟩

/-- Polar form with the angle in $`[a, a + 2\pi)`: for all reals {lean}`a`, {lean}`u` and {lean}`v`
there is $`\varphi \in [a, a + 2\pi)` with $`\sqrt{u^2 + v^2} \cdot \cos \varphi = u` and
$`\sqrt{u^2 + v^2} \cdot \sin \varphi = v`. -/
theorem Real.exists_mem_Ico_sqrt_mul_cos_eq_and_sqrt_mul_sin_eq (a u v : ℝ) :
    ∃ φ ∈ Set.Ico a (a + 2 * Real.pi),
      √(u ^ 2 + v ^ 2) * Real.cos φ = u ∧ √(u ^ 2 + v ^ 2) * Real.sin φ = v := by
  have hper : Function.Periodic (fun t ↦ (cos t, sin t)) (2 * Real.pi) := fun t ↦ by
    simp only [cos_add_two_pi, sin_add_two_pi]
  obtain ⟨φ, hφ, h⟩ := hper.exists_mem_Ico two_pi_pos (Complex.arg ⟨u, v⟩) a
  simp only [Prod.mk.injEq] at h
  have hnorm : ‖(⟨u, v⟩ : ℂ)‖ = √(u ^ 2 + v ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [← hnorm, ← h.1, Complex.norm_mul_cos_arg]
  · rw [← hnorm, ← h.2, Complex.norm_mul_sin_arg]

/-- If $`r \ne 0`, then $`r \cos \varphi` and $`r \sin \varphi` are not both zero. -/
theorem Real.mul_cos_ne_zero_or_mul_sin_ne_zero {r : ℝ} (hr : r ≠ 0) (φ : ℝ) :
    r * Real.cos φ ≠ 0 ∨ r * Real.sin φ ≠ 0 := by
  by_contra! h
  have hc := (mul_eq_zero.1 h.1).resolve_left hr
  have hs := (mul_eq_zero.1 h.2).resolve_left hr
  simpa [hc, hs] using sin_sq_add_cos_sq φ
