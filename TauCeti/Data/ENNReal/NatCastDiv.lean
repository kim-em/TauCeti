/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Basic.ENNReal.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiples and quotients of natural numbers in $`\mathbb{R}\ge0\infty`

* {forward}`ENNReal.natCast_div_natCast_lt_ofReal_iff`: for a positive natural number $`n`, the
  quotient $`m / n` in $`\mathbb{R}\ge0\infty` is below {forward_lean}`ENNReal.ofReal ε` exactly
  when $`m < \varepsilon \cdot n` in $`\mathbb{R}`.
* {forward}`ENNReal.sum_natCast_div_natCast_le_ofReal_iff`: for positive natural denominators
  $`d(h)`, a finite sum of quotients $`a(h) / d(h)` in $`\mathbb{R}\ge0\infty` is at most
  $`\operatorname{ofReal}(\theta)`, for $`\theta \ge 0`, exactly when the same sum in $`\mathbb{R}`
  is at most $`\theta`. This reads a weighted order computed in $`\mathbb{R}\ge0\infty` back in
  $`\mathbb{R}`.
* {forward}`ENNReal.natCast_mul_ofReal_le_ofReal_iff`: for $`b \ge 0`, the multiple
  $`n \cdot \operatorname{ofReal}(a)` in $`\mathbb{R}\ge0\infty` is at most
  $`\operatorname{ofReal}(b)` exactly when $`n \cdot a \le b` in $`\mathbb{R}`. This reads a bound
  $`\#Z \cdot \delta \le E` on a number of points carrying a quantum $`\delta` of energy back in
  $`\mathbb{R}`.
* {forward}`ENNReal.natCast_mul_inv_pow_le_one`: if $`a \le d^n`, then $`a \cdot {d^{-1}}^n \le 1`
  in $`\mathbb{R}\ge0\infty`. This bounds the total weight of the labels at one depth.
* {forward}`ENNReal.pow_sub_mul_inv_pow`: for $`a \ne 0, \infty` and $`j \le K`,
  $`a^{K - j} \cdot {a^{-1}}^K = {a^{-1}}^j`.
* {forward}`ENNReal.le_and_eq_two_pow_sub_of_natCast_mul_inv_two_pow_eq`: if
  $`N \cdot {2^{-1}}^b = {2^{-1}}^a` for a natural number $`N`, then $`a \le b` and
  $`N = 2^{b - a}`. This counts the cells of a dyadic partition that make up a cell of a coarser
  one.
* {forward}`Set.finite_of_forall_finset_card_mul_le`: a set all of whose finite subsets $`T` satisfy
  $`\#T \cdot \delta \le E` in $`\mathbb{R}\ge0\infty`, for $`\delta \ne 0` and $`E \ne \infty`, is
  finite. This is how a set of points each carrying a fixed quantum $`\delta` of a total energy $`E`
  is shown to be finite.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- If a natural number is bounded by a power, its product with the
corresponding power of the reciprocal is at most one. -/
theorem natCast_mul_inv_pow_le_one {a d n : ℕ} (h : a ≤ d ^ n) :
    (a : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ ^ n ≤ 1 := by
  rw [← ENNReal.inv_pow]
  refine le_trans (mul_le_mul_left ?_ _) (ENNReal.mul_inv_le_one _)
  exact_mod_cast h

/-- For a positive natural number {lean}`n`, the quotient $`m / n` in $`\mathbb{R}\ge0\infty` is
below {lean}`ENNReal.ofReal ε` exactly when $`m < \varepsilon \cdot n` in $`\mathbb{R}`. -/
theorem natCast_div_natCast_lt_ofReal_iff {m n : ℕ} (hn : 0 < n) {ε : ℝ} :
    (m : ℝ≥0∞) / n < ENNReal.ofReal ε ↔ (m : ℝ) < ε * n := by
  -- Clear the denominator in `ℝ≥0∞`, then compare a natural number with a real.
  rw [ENNReal.div_lt_iff (by simp [hn.ne']) (by simp), ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
  exact ENNReal.natCast_lt_ofReal

/-- For positive natural denominators $`d(h)` and $`\theta \ge 0`, a finite sum of quotients
$`a(h) / d(h)` of natural numbers is at most $`\operatorname{ofReal}(\theta)` in
$`\mathbb{R}\ge0\infty` exactly when it is at most {lean}`θ` in $`\mathbb{R}`. -/
theorem sum_natCast_div_natCast_le_ofReal_iff {κ : Type*} {s : Finset κ} {a d : κ → ℕ}
    (hd : ∀ h ∈ s, 0 < d h) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ h ∈ s, (a h : ℝ≥0∞) / d h ≤ ENNReal.ofReal θ ↔ ∑ h ∈ s, (a h : ℝ) / d h ≤ θ := by
  have hq (h : κ) (hh : h ∈ s) : ENNReal.ofReal ((a h : ℝ) / d h) = (a h : ℝ≥0∞) / d h := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hd h hh)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_le_ofReal_iff hθ, ENNReal.ofReal_sum_of_nonneg fun h _ ↦ by positivity,
    Finset.sum_congr rfl hq]

/-- For $`b \ge 0`, the multiple $`n \cdot \operatorname{ofReal}(a)` in $`\mathbb{R}\ge0\infty` is
at most $`\operatorname{ofReal}(b)` exactly when $`n \cdot a \le b` in $`\mathbb{R}`. -/
theorem natCast_mul_ofReal_le_ofReal_iff {n : ℕ} {a b : ℝ} (hb : 0 ≤ b) :
    (n : ℝ≥0∞) * ENNReal.ofReal a ≤ ENNReal.ofReal b ↔ n * a ≤ b := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hb]

/-- For $`a \ne 0, \infty` and $`j \le K`, the $`a^{K - j}` cells of mass $`{a^{-1}}^K` have total
mass $`{a^{-1}}^j`. -/
theorem pow_sub_mul_inv_pow {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞) {j K : ℕ} (h : j ≤ K) :
    a ^ (K - j) * a⁻¹ ^ K = a⁻¹ ^ j := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, eq_comm, ← one_div,
    ENNReal.eq_div_iff (pow_ne_zero _ ha) (pow_ne_top ha'), ← pow_sub_mul_pow a h,
    mul_assoc, ENNReal.mul_div_cancel (pow_ne_zero _ ha) (pow_ne_top ha'), mul_one]

/-- If {lean}`N` cells of mass $`{2^{-1}}^b` have total mass $`{2^{-1}}^a`, then $`a \le b` and
$`N = 2^{b - a}`. -/
theorem le_and_eq_two_pow_sub_of_natCast_mul_inv_two_pow_eq {N a b : ℕ}
    (h : (N : ℝ≥0∞) * 2⁻¹ ^ b = 2⁻¹ ^ a) : a ≤ b ∧ N = 2 ^ (b - a) := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ← one_div,
    ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp), mul_one] at h
  have h' : 2 ^ a * N = 2 ^ b := by exact_mod_cast h
  have hab : a ≤ b := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (Dvd.intro _ h')
  refine ⟨hab, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) ?_⟩
  rw [h', ← pow_add, Nat.add_sub_cancel' hab]

end ENNReal

/-- A set all of whose finite subsets $`T` satisfy $`\#T \cdot \delta \le E`, for $`\delta \ne 0`
and $`E \ne \infty`, is finite. -/
theorem Set.finite_of_forall_finset_card_mul_le {α : Type*} {Z : Set α} {δ E : ℝ≥0∞}
    (hδ : δ ≠ 0) (hE : E ≠ ∞) (h : ∀ T : Finset α, ↑T ⊆ Z → T.card * δ ≤ E) : Z.Finite := by
  by_contra hinf
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hδ hE
  obtain ⟨T, hTZ, hTk⟩ := Set.Infinite.exists_subset_card_eq hinf k
  exact (h T hTZ).not_gt (hTk ▸ hk)
