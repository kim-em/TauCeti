/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Normed.Group.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz maps and multiples of small points of the circle

On {forward_lean}`AddCircle (p : ℝ)` the norm is the distance to the nearest multiple of the period,
so it is at most $`|p| / 2`. Multiplying a point $`x` by $`n` multiplies its norm by $`n` as long as
$`n \cdot \|x\|` stays at most $`|p| / 2`. Consequently, if $`x \ne 0` and $`2^n \cdot x = 0`, the
repeated doublings of $`x` cannot all stay small: some $`2^k \cdot x` with $`k < n` has norm at
least $`|p| / 4`. This is the expansion estimate behind the topological entropy of the doubling map.
Conversely, every point $`x` is $`n` times a point of norm $`\|x\| / n`, so a step of length at most
$`n t` on the circle is $`n` times a step of length at most $`t`. The norm lifts to a $`1`-Lipschitz
function on $`\mathbb{R}`.

## Main results

* {forward}`AddCircle.exists_coe_eq_and_abs_eq_norm`: every point has a real representative whose
  absolute value equals the circle norm, by Mathlib's {name}`AddCircle.norm_eq`.
* {forward}`AddCircle.lipschitzWith_of_lift`: a Lipschitz lift gives a map between additive circles
  with the same Lipschitz constant.
* {forward}`AddCircle.lipschitzWith_norm_coe`:
  {forward_lean}`fun x : ℝ => ‖(x : AddCircle (p : ℝ))‖` is $`1`-Lipschitz on $`\mathbb{R}`.
* {forward}`AddCircle.exists_nsmul_eq_and_norm_eq_div`: every point $`x` is $`n \cdot y` with
  $`\|y\| = \|x\| / n`.
* {forward}`AddCircle.exists_abs_lt_and_eq_add_of_dist_lt`: a point within distance $`\varepsilon`
  of $`y` is $`y + e` for a real $`e` with $`|e| < \varepsilon`.
* {forward}`AddCircle.norm_nsmul_of_mul_norm_le`: $`\|n \cdot x\| = n \cdot \|x\|` when
  $`n \cdot \|x\| \le |p| / 2`.
* {forward}`AddCircle.exists_le_norm_two_pow_nsmul`: a nonzero point killed by $`2^n` has a multiple
  $`2^k \cdot x`, $`k < n`, of norm at least $`|p| / 4`.
-/

public section

namespace AddCircle

variable {p : ℝ}

/-- Every point on the circle has a real representative of minimal absolute value. -/
theorem exists_coe_eq_and_abs_eq_norm (x : AddCircle p) :
    ∃ t : ℝ, (t : AddCircle p) = x ∧ |t| = ‖x‖ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨y - round (p⁻¹ * y) * p, ?_, (norm_eq p).symm⟩
  rw [coe_sub, sub_eq_self, coe_eq_zero_iff]
  exact ⟨round (p⁻¹ * y), zsmul_eq_mul _ _⟩

/-- A map between additive circles with a {lean}`C`-Lipschitz lift is {lean}`C`-Lipschitz for the
quotient metrics. The source and target periods may differ or vanish. -/
theorem lipschitzWith_of_lift {q : ℝ} {φ : AddCircle p → AddCircle q} {F : ℝ → ℝ} {C : NNReal}
    (hL : LipschitzWith C F) (hφ : ∀ x : ℝ, φ x = F x) : LipschitzWith C φ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  -- Lift the difference by a shortest representative, so the distance is preserved.
  obtain ⟨t, ht, hnorm⟩ := (x - (y : AddCircle p)).exists_coe_eq_and_abs_eq_norm
  have hx : ((t + y : ℝ) : AddCircle p) = x := by rw [coe_add, ht, sub_add_cancel]
  rw [dist_eq_norm x, ← hnorm, ← hx, hφ, hφ, dist_eq_norm, ← coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  simpa only [dist_eq_norm, add_sub_cancel_right, Real.norm_eq_abs] using hL.dist_le_mul (t + y) y

/-- The norm of {lean}`AddCircle p` lifts to a $`1`-Lipschitz function on $`\mathbb{R}`. -/
theorem lipschitzWith_norm_coe : LipschitzWith 1 fun x : ℝ ↦ ‖(x : AddCircle p)‖ := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

/-- A point of the circle within distance {lean}`ε` of {lean}`y` is $`y + e` for a real $`e` with
$`|e| < \varepsilon`. -/
theorem exists_abs_lt_and_eq_add_of_dist_lt {x y : AddCircle p} {ε : ℝ} (h : dist x y < ε) :
    ∃ e : ℝ, |e| < ε ∧ x = y + e := by
  obtain ⟨e, he, hn⟩ := (x - y).exists_coe_eq_and_abs_eq_norm
  exact ⟨e, by rwa [hn, ← dist_eq_norm], by rw [he, add_sub_cancel]⟩

/-- Every point {lean}`x` of the circle is {lean}`n` times a point of norm $`\|x\| / n`, for
$`n \ne 0`: divide a representative of minimal absolute value by {lean}`n`. -/
theorem exists_nsmul_eq_and_norm_eq_div (x : AddCircle p) {n : ℕ} (hn : n ≠ 0) :
    ∃ y : AddCircle p, n • y = x ∧ ‖y‖ = ‖x‖ / n := by
  obtain ⟨t, rfl, ht⟩ := x.exists_coe_eq_and_abs_eq_norm
  have hmul : n • ((t / n : ℝ) : AddCircle p) = t := by
    rw [← coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]
  refine ⟨_, hmul, le_antisymm ?_ (TauCeti.norm_div_le_of_nsmul_eq hmul)⟩
  refine QuotientAddGroup.norm_mk_le_norm.trans_eq ?_
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, ht]

/-- Multiplying a point {lean}`x` of the circle by {lean}`n` multiplies its norm by {lean}`n`, as
long as $`n \cdot \|x\|` is at most half the period. -/
theorem norm_nsmul_of_mul_norm_le {x : AddCircle p} {n : ℕ} (h : n * ‖x‖ ≤ |p| / 2) :
    ‖n • x‖ = n * ‖x‖ := by
  obtain ⟨s, hs, hnorm⟩ := x.exists_coe_eq_and_abs_eq_norm
  have habs : |(n : ℝ) * s| = n * |s| := by rw [abs_mul, Nat.abs_cast]
  rw [← hnorm, ← habs] at h
  rw [← hnorm, ← habs, ← hs, ← coe_nsmul, nsmul_eq_mul]
  rcases eq_or_ne p 0 with rfl | hp
  · exact norm_eq_of_zero
  · exact (norm_coe_eq_abs_iff p hp).mpr h

/-- If $`x \ne 0` and $`2^n \cdot x = 0`, then some $`2^k \cdot x` with $`k < n` has norm at least a
quarter of the period. -/
theorem exists_le_norm_two_pow_nsmul {x : AddCircle p} (hx : x ≠ 0) {n : ℕ}
    (hn : 2 ^ n • x = 0) : ∃ k < n, |p| / 4 ≤ ‖2 ^ k • x‖ := by
  by_contra! h
  have key : ∀ k ≤ n, ‖2 ^ k • x‖ = 2 ^ k * ‖x‖ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_nsmul, norm_nsmul_of_mul_norm_le (by push_cast; linarith [h k (by omega)]),
        ih (by omega)]
      push_cast
      ring
  have := key n le_rfl
  rw [hn, norm_zero] at this
  exact hx (norm_eq_zero.mp
    ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero n two_ne_zero)))

end AddCircle
