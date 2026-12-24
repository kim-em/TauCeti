/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing an angle with an arccosine, and the values of {forward_lean (ns := Real)}`arccos` at
$`\pm1/2`

Mathlib's {module}`Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse` carries a complete
comparison family for {name}`Real.arcsin` — {name}`Real.arcsin_le_iff_le_sin`,
{name}`Real.le_arcsin_iff_sin_le`, {name}`Real.arcsin_lt_iff_lt_sin`,
{name}`Real.lt_arcsin_iff_sin_lt` and their primed variants — turning an inequality between an angle
and an {forward_lean (ns := Real)}`arcsin` into one between a real number and a $`\sin`. This file
supplies the counterpart for {name}`Real.arccos`, and reads it off as a description of the sublevel
and superlevel sets of {name}`Real.cos` on one period. Since {forward_lean (ns := Real)}`arccos` is
antitone, the comparisons swap sides: they have the shape
{forward_lean (ns := Real)}`arccos x ≤ y ↔ cos y ≤ x` where the {forward_lean (ns := Real)}`arcsin`
family has {forward_lean (ns := Real)}`arcsin x ≤ y ↔ x ≤ sin y`.

## Main results

* {forward}`Real.arccos_le_iff_cos_le` and {forward}`Real.lt_arccos_iff_lt_cos` — for $`-1 \le x`
  and an angle $`y \in [0, \pi]`, {forward_lean (ns := Real)}`arccos x ≤ y ↔ cos y ≤ x` and
  {forward_lean (ns := Real)}`y < arccos x ↔ x < cos y`. No upper bound on $`x` is needed: for
  $`1 \le x`, {forward_lean (ns := Real)}`arccos x = 0` and $`\cos y \le x`, so the two sides of
  each agree.
* {forward}`Real.le_arccos_iff_le_cos` and {forward}`Real.arccos_lt_iff_cos_lt` — for $`x \le 1` and
  an angle $`y \in [0, \pi]`, {forward_lean (ns := Real)}`y ≤ arccos x ↔ x ≤ cos y` and
  {forward_lean (ns := Real)}`arccos x < y ↔ cos y < x`. No lower bound on $`x` is needed: for
  $`x \le -1`, {forward_lean (ns := Real)}`arccos x = π` and $`x \le \cos y`, so the two sides of
  each agree.
* {forward}`Real.arccos_le_iff_cos_le'` and {forward}`Real.lt_arccos_iff_lt_cos'` — the same two
  comparisons with nothing assumed of $`x`, for an angle $`y \in [0, \pi)`.
* {forward}`Real.le_arccos_iff_le_cos'` and {forward}`Real.arccos_lt_iff_cos_lt'` — the same two
  comparisons with nothing assumed of $`x`, for an angle $`y \in (0, \pi]`. Exactly as for Mathlib's
  primed {forward_lean (ns := Real)}`arcsin` lemmas, the primed forms cover the remaining degenerate
  range of $`x` at the price of excluding the one endpoint of $`[0, \pi]` at which the comparison
  would then fail.
* {forward}`Real.lt_cos_iff_mem_Ioo` — since $`\cos` is even, the comparisons extend to the full
  period $`[-\pi, \pi]`: for $`-1 \le x` and $`t \in [-\pi, \pi]`,
  $`x < \cos t \leftrightarrow t \in (-\operatorname{arccos}(x), \operatorname{arccos}(x))`.
* {forward}`Real.le_cos_iff_mem_Icc` — the closed companion: for $`x \le 1` and
  $`t \in [-\pi, \pi]`, {forward_lean (ns := Real)}`x ≤ cos t ↔ t ∈ [-arccos x, arccos x]`. On one
  period centred at $`0`, the angles at which $`\cos` reaches a threshold thus form the symmetric
  interval of half-width {forward_lean (ns := Real)}`arccos x`.
* {forward}`Real.cos_lt_cos_iff_mem_Ioo` — on the period $`[0, 2\pi]`, for an angle
  $`\alpha \in [0, \pi]`,
  $`\cos \theta < \cos \alpha \leftrightarrow \theta \in (\alpha, 2\pi - \alpha)`.
* {forward}`Real.lt_iff_lt_cos_arccos`, {forward}`Real.lt_iff_cos_arccos_lt` —
  {forward_lean (ns := Real)}`arccos` clamps its argument to $`[-1, 1]`: for $`t \in [-1, 1]` other
  than {forward_lean (ns := Real)}`cos (arccos x)`, comparing $`t` with $`x` is comparing it with
  {forward_lean (ns := Real)}`cos (arccos x)`.
* {forward}`Real.lt_cos_of_mem_Icc` — the unimodality corollary: $`\cos` has no interior minimum on
  $`[-\pi, \pi]`. For $`-\pi \le a`, $`b \le \pi` and $`\theta \in [a, b]`, if $`k < \cos a` and
  $`k < \cos b` then $`k < \cos \theta`; nothing is assumed of $`k`.
* {forward}`Real.le_pi_div_arccos_iff`, {forward}`Real.le_pi_div_arccos_iff'`,
  {forward}`Real.lt_pi_div_arccos_iff`, and {forward}`Real.pi_div_arccos_lt_iff` — equivalences
  comparing {forward_lean (ns := Real)}`π / arccos x` with a threshold $`y` via comparisons between
  $`x` and $`\cos (\pi / y)`.
* {forward}`Real.arccos_one_half` and {forward}`Real.arccos_neg_one_half` — the values
  {forward_lean (ns := Real)}`arccos (1 / 2) = π / 3` and
  $`\operatorname{arccos}(-(1 / 2)) = 2\pi / 3`, the {name}`Real.arccos` counterparts of Mathlib's
  {name}`Real.cos_pi_div_three`.
* {forward}`Real.cot_arccos` — {forward_lean (ns := Real)}`cot (arccos x) = x / √(1 - x ^ 2)`, the
  counterpart of Mathlib's {name}`Real.tan_arccos`.
* {forward}`Real.cosPartialHomeomorph_apply`, {forward}`Real.cosPartialHomeomorph_symm_apply` —
  Mathlib's {name}`Real.cosPartialHomeomorph`, the cosine from $`(0, \pi)` onto $`(-1, 1)`, is
  $`\cos`, with inverse {forward_lean (ns := Real)}`arccos`.
* {forward}`TauCeti.cosIccHomeomorph` — the cosine as a homeomorphism from $`[0, \pi]` onto
  $`[-1, 1]`, with inverse the arccosine.
-/

public section

namespace Real

open Set

/-- *An arccosine is at most an angle exactly when the angle's cosine is at most the value.* For
$`-1 \le x` and an angle $`y \in [0, \pi]`, {lean}`arccos x ≤ y ↔ cos y ≤ x`. No upper bound on
{lean}`x` is needed: for $`1 \le x` both sides hold. The {name}`Real.arccos` counterpart of
Mathlib's {name}`Real.le_arcsin_iff_sin_le`, with the sides swapped because {name}`Real.arccos` is
antitone. -/
theorem arccos_le_iff_cos_le {x y : ℝ} (hx : -1 ≤ x) (hy : y ∈ Icc 0 π) :
    arccos x ≤ y ↔ cos y ≤ x := by
  rcases le_total x 1 with hx₁ | hx₁
  · rw [← strictAntiOn_cos.le_iff_ge hy ⟨arccos_nonneg x, arccos_le_pi x⟩,
      cos_arccos hx hx₁]
  · exact iff_of_true (arccos_of_one_le hx₁ ▸ hy.1) ((cos_le_one y).trans hx₁)

/-- *An arccosine is at most an angle exactly when the angle's cosine is at most the value*, with
nothing assumed of {lean}`x`. The {name}`Real.arccos` counterpart of Mathlib's
{name}`Real.le_arcsin_iff_sin_le'`.

The angle {lean}`y` is excluded from $`\pi`, and in exchange the bound $`-1 \le x` is dropped: for
$`x < -1` both sides then fail. At $`y = \pi` the left side is automatic while the right side,
$`-1 \le x`, is not; at the other endpoint $`y = 0` the statement is {name}`Real.arccos_eq_zero`. -/
theorem arccos_le_iff_cos_le' {x y : ℝ} (hy : y ∈ Ico 0 π) :
    arccos x ≤ y ↔ cos y ≤ x := by
  rcases lt_or_ge x (-1) with hx | hx
  · exact iff_of_false (arccos_of_le_neg_one hx.le ▸ hy.2.not_ge)
      (hx.trans_le (neg_one_le_cos y)).not_ge
  · exact arccos_le_iff_cos_le hx (mem_Icc_of_Ico hy)

/-- *An angle is at most an arccosine exactly when the value is at most the angle's cosine.* For
$`x \le 1` and an angle $`y \in [0, \pi]`, {lean}`y ≤ arccos x ↔ x ≤ cos y`. No lower bound on
{lean}`x` is needed: for $`x \le -1` both sides hold. The {name}`Real.arccos` counterpart of
Mathlib's {name}`Real.arcsin_le_iff_le_sin`. -/
theorem le_arccos_iff_le_cos {x y : ℝ} (hx : x ≤ 1) (hy : y ∈ Icc 0 π) :
    y ≤ arccos x ↔ x ≤ cos y := by
  rcases le_total (-1) x with hx₁ | hx₁
  · rw [← strictAntiOn_cos.le_iff_ge ⟨arccos_nonneg x, arccos_le_pi x⟩ hy,
      cos_arccos hx₁ hx]
  · exact iff_of_true (arccos_of_le_neg_one hx₁ ▸ hy.2) (hx₁.trans (neg_one_le_cos y))

/-- *An angle is at most an arccosine exactly when the value is at most the angle's cosine*, with
nothing assumed of {lean}`x`. The {name}`Real.arccos` counterpart of Mathlib's
{name}`Real.arcsin_le_iff_le_sin'`.

The angle {lean}`y` is excluded from $`0`, and in exchange the bound $`x \le 1` is dropped: for
$`1 < x` both sides then fail. At $`y = 0` the left side is automatic while the right side,
$`x \le 1`, is not; at the other endpoint $`y = \pi` the statement is {name}`Real.arccos_eq_pi`. -/
theorem le_arccos_iff_le_cos' {x y : ℝ} (hy : y ∈ Ioc 0 π) :
    y ≤ arccos x ↔ x ≤ cos y := by
  rcases le_or_gt x 1 with hx | hx
  · exact le_arccos_iff_le_cos hx (mem_Icc_of_Ioc hy)
  · exact iff_of_false (arccos_of_one_le hx.le ▸ hy.1.not_ge)
      ((cos_le_one y).trans_lt hx).not_ge

/-- *An arccosine is below an angle exactly when the angle's cosine is below the value.* The strict
form of {name}`Real.arccos_le_iff_cos_le`, for $`x \le 1` and an angle $`y \in [0, \pi]`; it is the
negation of {name}`Real.le_arccos_iff_le_cos`. -/
theorem arccos_lt_iff_cos_lt {x y : ℝ} (hx : x ≤ 1) (hy : y ∈ Icc 0 π) :
    arccos x < y ↔ cos y < x :=
  not_le.symm.trans <| (not_congr (le_arccos_iff_le_cos hx hy)).trans not_le

/-- *An arccosine is below an angle exactly when the angle's cosine is below the value*, with
nothing assumed of {lean}`x`. The strict form of {name}`Real.arccos_le_iff_cos_le'`; as in
{name}`Real.le_arccos_iff_le_cos'`, whose negation it is, the angle {lean}`y` runs over
{lean}`Ioc 0 π`. -/
theorem arccos_lt_iff_cos_lt' {x y : ℝ} (hy : y ∈ Ioc 0 π) :
    arccos x < y ↔ cos y < x :=
  not_le.symm.trans <| (not_congr (le_arccos_iff_le_cos' hy)).trans not_le

/-- *An angle is below an arccosine exactly when the value is below the angle's cosine.* The strict
form of {name}`Real.le_arccos_iff_le_cos`, for $`-1 \le x` and an angle $`y \in [0, \pi]`; it is the
negation of {name}`Real.arccos_le_iff_cos_le`. -/
theorem lt_arccos_iff_lt_cos {x y : ℝ} (hx : -1 ≤ x) (hy : y ∈ Icc 0 π) :
    y < arccos x ↔ x < cos y :=
  not_le.symm.trans <| (not_congr (arccos_le_iff_cos_le hx hy)).trans not_le

/-- *An angle is below an arccosine exactly when the value is below the angle's cosine*, with
nothing assumed of {lean}`x`. The strict form of {name}`Real.le_arccos_iff_le_cos'`; as in
{name}`Real.arccos_le_iff_cos_le'`, whose negation it is, the angle {lean}`y` runs over
{lean}`Ico 0 π`. -/
theorem lt_arccos_iff_lt_cos' {x y : ℝ} (hy : y ∈ Ico 0 π) :
    y < arccos x ↔ x < cos y :=
  not_le.symm.trans <| (not_congr (arccos_le_iff_cos_le' hy)).trans not_le

/-- *The cosine exceeds a threshold on a symmetric interval.* For $`-1 \le x`, the angles of the
period $`[-\pi, \pi]` at which {name}`Real.cos` exceeds {lean}`x` are exactly those of
{lean}`(-arccos x, arccos x)`. -/
theorem lt_cos_iff_mem_Ioo {x t : ℝ} (hx : -1 ≤ x) (ht : t ∈ Icc (-π) π) :
    x < cos t ↔ t ∈ Ioo (-arccos x) (arccos x) := by
  rw [← cos_abs, ← lt_arccos_iff_lt_cos hx ⟨abs_nonneg t, abs_le.mpr ⟨ht.1, ht.2⟩⟩,
    abs_lt, mem_Ioo]

/-- *The cosine reaches a threshold on a symmetric closed interval.* For $`x \le 1`, the angles of
the period $`[-\pi, \pi]` at which {name}`Real.cos` is at least {lean}`x` are exactly those of
{lean}`[-arccos x, arccos x]`. The weak companion of {name}`Real.lt_cos_iff_mem_Ioo`. -/
theorem le_cos_iff_mem_Icc {x t : ℝ} (hx : x ≤ 1) (ht : t ∈ Icc (-π) π) :
    x ≤ cos t ↔ t ∈ Icc (-arccos x) (arccos x) := by
  rw [← cos_abs, ← le_arccos_iff_le_cos hx ⟨abs_nonneg t, abs_le.mpr ⟨ht.1, ht.2⟩⟩,
    abs_le, mem_Icc]

/-- *The cosine is below {lean}`cos α` on an arc.* For $`\alpha \in [0, \pi]`, the angles of the
period $`[0, 2\pi]` at which {name}`Real.cos` is below {lean}`cos α` are exactly those of
$`(\alpha, 2\pi - \alpha)`. -/
theorem cos_lt_cos_iff_mem_Ioo {α θ : ℝ} (hα : α ∈ Icc 0 π) (hθ : θ ∈ Icc 0 (2 * π)) :
    cos θ < cos α ↔ θ ∈ Ioo α (2 * π - α) := by
  obtain ⟨hθ₀, hθ₂⟩ := hθ
  rcases le_or_gt θ π with h | h
  · rw [strictAntiOn_cos.lt_iff_gt ⟨hθ₀, h⟩ hα]
    exact ⟨fun h' => ⟨h', by linarith [hα.2]⟩, fun h' => h'.1⟩
  · rw [← cos_two_pi_sub θ, strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ hα]
    exact ⟨fun h' => ⟨by linarith [hα.2], by linarith⟩, fun h' => by linarith [h'.2]⟩

/-- *{name}`arccos` clamps its argument to $`[-1, 1]`.* For $`t \in [-1, 1]` other than
{lean}`cos (arccos x)`, $`t < x` if and only if {lean}`t < cos (arccos x)`, where
{lean}`cos (arccos x)` is {lean}`x` clamped to $`[-1, 1]`. -/
theorem lt_iff_lt_cos_arccos {x t : ℝ} (ht : t ∈ Icc (-1) 1) (hne : t ≠ cos (arccos x)) :
    t < x ↔ t < cos (arccos x) := by
  rcases lt_or_ge x (-1) with h | h
  · rw [arccos_of_le_neg_one h.le, cos_pi] at hne ⊢
    have := lt_of_le_of_ne ht.1 (Ne.symm hne)
    constructor <;> intro <;> linarith
  rcases le_or_gt x 1 with h' | h'
  · rw [cos_arccos h h']
  · rw [arccos_of_one_le h'.le, cos_zero] at hne ⊢
    have := lt_of_le_of_ne ht.2 hne
    constructor <;> intro <;> linarith

/-- *{name}`arccos` clamps its argument to $`[-1, 1]`.* For $`t \in [-1, 1]` other than
{lean}`cos (arccos x)`, $`x < t` if and only if {lean}`cos (arccos x) < t`, where
{lean}`cos (arccos x)` is {lean}`x` clamped to $`[-1, 1]`. -/
theorem lt_iff_cos_arccos_lt {x t : ℝ} (ht : t ∈ Icc (-1) 1) (hne : t ≠ cos (arccos x)) :
    x < t ↔ cos (arccos x) < t := by
  have htx : t ≠ x := by
    rintro rfl
    exact hne (cos_arccos ht.1 ht.2).symm
  rw [← not_le, ← not_le, htx.le_iff_lt, hne.le_iff_lt, lt_iff_lt_cos_arccos ht hne]

/-- *The cosine has no interior minimum on $`[-\pi, \pi]`.* If {lean}`k < cos a` and
{lean}`k < cos b`, with $`-\pi \le a` and $`b \le \pi`, then {lean}`k < cos θ` for every
$`\theta \in [a, b]`.

This is {name}`Real.lt_cos_iff_mem_Ioo` read as unimodality: below $`-1` the bound is vacuous, and
above it the angles admitted form an interval, which therefore contains $`[a, b]` as soon as it
contains both endpoints. -/
theorem lt_cos_of_mem_Icc {k a b θ : ℝ} (ha : -π ≤ a) (hb : b ≤ π) (hθ : θ ∈ Icc a b)
    (hka : k < cos a) (hkb : k < cos b) : k < cos θ := by
  rcases lt_or_ge k (-1) with hk | hk
  · exact hk.trans_le (neg_one_le_cos θ)
  have hab : a ≤ b := hθ.1.trans hθ.2
  rw [lt_cos_iff_mem_Ioo hk ⟨ha, hab.trans hb⟩] at hka
  rw [lt_cos_iff_mem_Ioo hk ⟨ha.trans hab, hb⟩] at hkb
  rw [lt_cos_iff_mem_Ioo hk ⟨ha.trans hθ.1, hθ.2.trans hb⟩]
  exact ordConnected_Ioo.out hka hkb hθ

/-- For $`x \in [-1, 1)` and $`1 \le y`, {lean}`y ≤ π / arccos x` holds exactly when
{lean}`cos (π / y) ≤ x`. -/
theorem le_pi_div_arccos_iff {x y : ℝ} (hx₀ : -1 ≤ x) (hx₁ : x < 1) (hy : 1 ≤ y) :
    y ≤ π / arccos x ↔ cos (π / y) ≤ x := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  rw [le_div_iff₀ (arccos_pos.2 hx₁), ← le_div_iff₀' hy₀,
    arccos_le_iff_cos_le hx₀ ⟨(div_pos pi_pos hy₀).le, div_le_self pi_pos.le hy⟩]

/-- For $`1 < y` and arbitrary $`x : \mathbb{R}`, {lean}`y ≤ π / arccos x` holds exactly when
{lean}`cos (π / y) ≤ x` and $`x < 1`. Excluding $`y = 1` drops the lower bound $`-1 \le x` (at
$`y = 1` and $`x < -1`, {lean}`π / arccos x = 1` whereas $`\cos \pi = -1 > x`), while $`x < 1`
excludes {lean}`arccos x = 0`. -/
theorem le_pi_div_arccos_iff' {x y : ℝ} (hy : 1 < y) :
    y ≤ π / arccos x ↔ cos (π / y) ≤ x ∧ x < 1 := by
  have hy₀ : 0 < y := zero_lt_one.trans hy
  rcases lt_or_ge x 1 with hx₁ | hx₁
  · rw [le_div_iff₀ (arccos_pos.2 hx₁), ← le_div_iff₀' hy₀,
      arccos_le_iff_cos_le' ⟨(div_pos pi_pos hy₀).le, div_lt_self pi_pos hy⟩]
    exact (and_iff_left hx₁).symm
  · exact iff_of_false (by rw [arccos_of_one_le hx₁, div_zero]; exact hy₀.not_ge)
      fun h ↦ h.2.not_ge hx₁

/-- For $`1 \le y` and arbitrary $`x : \mathbb{R}`, {lean}`y < π / arccos x` holds exactly when
{lean}`cos (π / y) < x` and $`x < 1`. -/
theorem lt_pi_div_arccos_iff {x y : ℝ} (hy : 1 ≤ y) :
    y < π / arccos x ↔ cos (π / y) < x ∧ x < 1 := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  rcases lt_or_ge x 1 with hx₁ | hx₁
  · rw [lt_div_iff₀ (arccos_pos.2 hx₁), ← lt_div_iff₀' hy₀,
      arccos_lt_iff_cos_lt' ⟨div_pos pi_pos hy₀, div_le_self pi_pos.le hy⟩]
    exact (and_iff_left hx₁).symm
  · exact iff_of_false (by rw [arccos_of_one_le hx₁, div_zero]; exact hy₀.le.not_gt)
      fun h ↦ h.2.not_ge hx₁

/-- For $`x < 1` and $`1 < y`, {lean}`π / arccos x < y` holds exactly when {lean}`x < cos (π / y)`;
no lower bound on {lean}`x` is required. -/
theorem pi_div_arccos_lt_iff {x y : ℝ} (hx : x < 1) (hy : 1 < y) :
    π / arccos x < y ↔ x < cos (π / y) := by
  have hy₀ : 0 < y := zero_lt_one.trans hy
  rw [div_lt_iff₀ (arccos_pos.2 hx), ← div_lt_iff₀' hy₀,
    lt_arccos_iff_lt_cos' ⟨(div_pos pi_pos hy₀).le, div_lt_self pi_pos hy⟩]

/-- {lean}`arccos (1 / 2) = π / 3`. -/
theorem arccos_one_half : arccos (1 / 2) = π / 3 := by
  rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]

/-- $`\operatorname{arccos}(-(1 / 2)) = 2\pi / 3`. -/
theorem arccos_neg_one_half : arccos (-(1 / 2)) = 2 * π / 3 := by
  rw [arccos_neg, arccos_one_half]
  ring

/-- {lean}`cot (arccos x) = x / √(1 - x ^ 2)`, the counterpart of Mathlib's {name}`Real.tan_arccos`.
No hypothesis on {lean}`x` is needed: for $`|x| > 1` both sides are $`0`. -/
theorem cot_arccos (x : ℝ) : cot (arccos x) = x / √(1 - x ^ 2) := by
  rw [← inv_inv (cot _), cot_inv_eq_tan, tan_arccos, inv_div]

/-- Mathlib's {name}`Real.cosPartialHomeomorph` is the cosine. -/
theorem cosPartialHomeomorph_apply (δ : ℝ) : cosPartialHomeomorph δ = cos δ :=
  (rfl)

/-- The inverse of Mathlib's {name}`Real.cosPartialHomeomorph` is the arccosine. -/
theorem cosPartialHomeomorph_symm_apply (v : ℝ) : cosPartialHomeomorph.symm v = arccos v :=
  (rfl)

end Real

namespace TauCeti

/-- The cosine as a homeomorphism from $`[0, \pi]` onto $`[-1, 1]`, with inverse the arccosine. -/
noncomputable def cosIccHomeomorph : Set.Icc 0 Real.pi ≃ₜ Set.Icc (-1 : ℝ) 1 where
  toFun δ := ⟨Real.cos δ, Real.neg_one_le_cos _, Real.cos_le_one _⟩
  invFun v := ⟨Real.arccos v, Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  left_inv δ := Subtype.ext (Real.arccos_cos δ.property.1 δ.property.2)
  right_inv v := Subtype.ext (Real.cos_arccos v.property.1 v.property.2)
  continuous_toFun := (Real.continuous_cos.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (Real.continuous_arccos.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_cosIccHomeomorph_apply (δ : Set.Icc 0 Real.pi) :
    (cosIccHomeomorph δ : ℝ) = Real.cos δ :=
  (rfl)

@[simp]
theorem coe_cosIccHomeomorph_symm_apply (v : Set.Icc (-1 : ℝ) 1) :
    (cosIccHomeomorph.symm v : ℝ) = Real.arccos v :=
  (rfl)

end TauCeti
