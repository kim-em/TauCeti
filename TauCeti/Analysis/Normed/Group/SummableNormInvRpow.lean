/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Families with summable inverse powers

Let $`a : \iota \to E` be a family in a normed group and $`0 \le \tau` with
$`\sum_{i} (\|a(i)\|^{-1})^{\tau} < \infty`, as for the zeros of an entire function of finite order
below $`\tau`. Then only finitely many nonzero $`a(i)` lie in each ball $`\|a i\| \le R`, and any
finite set of them numbers at most {forward_lean}`R ^ (τ : ℝ) * ∑' i, ‖(a : ℕ → ℂ) i‖⁻¹ ^ τ`.

With natural weights $`m`, summability of
{forward_lean}`∑' i, (m : ℕ → ℕ) i * ‖(a : ℕ → ℂ) i‖⁻¹ ^ (τ : ℝ)` passes to every larger exponent,
since only finitely many terms have $`\|a i\| < 1`. At an exponent $`p + 1 \ge \tau` it gives the
hypothesis $`\sum_{i} m(i) \cdot (R / \|a(i)\|)^{p + 1} < \infty` of the genus-$`p` primary product.

## Main results

* {forward}`Summable.finite_setOf_ne_zero_norm_le`:
  {forward_lean}`{i | (a : ℕ → ℂ) i ≠ 0 ∧ ‖a i‖ ≤ (R : ℝ)}` is finite.
* {forward}`Summable.card_le_rpow_mul_tsum`: for $`0 \le R`, a finite set of indices with
  $`a i \ne 0` and $`\|a i\| \le R` has at most
  {forward_lean}`R ^ (τ : ℝ) * ∑' i, ‖(a : ℕ → ℂ) i‖⁻¹ ^ τ` elements.
* {forward}`Summable.natCast_mul_inv_rpow_of_le`: with natural weights, summability of
  {forward_lean}`((m : ℕ → ℕ) i : ℝ) * ‖(a : ℕ → ℂ) i‖⁻¹ ^ (τ : ℝ)` passes from $`\tau` to every
  $`\sigma \ge \tau`.
* {forward}`Summable.natCast_mul_div_pow_succ`: for $`\tau \le p + 1`, it gives summability of
  {forward_lean}`((m : ℕ → ℕ) i : ℝ) * ((R : ℝ) / ‖(a : ℕ → ℂ) i‖) ^ ((p : ℕ) + 1)` for every $`R`.
-/

public section

open Filter

namespace Summable

variable {ι E : Type*} [NormedAddCommGroup E] {τ : ℝ} {a : ι → E}

/-- If {lean}`∑' i, ‖a i‖⁻¹ ^ τ` converges with $`0 \le \tau`, only finitely many nonzero $`a(i)`
have norm at most {lean}`R`. -/
theorem finite_setOf_ne_zero_norm_le (ha : Summable fun i ↦ ‖a i‖⁻¹ ^ τ) (hτ : 0 ≤ τ) (R : ℝ) :
    {i | a i ≠ 0 ∧ ‖a i‖ ≤ R}.Finite := by
  rcases le_or_gt R 0 with hR | hR
  · exact Set.finite_empty.subset fun i hi ↦ (norm_pos_iff.mpr hi.1).not_ge (hi.2.trans hR)
  have hε : 0 < R⁻¹ ^ τ := Real.rpow_pos_of_pos (inv_pos.mpr hR) τ
  refine (eventually_cofinite.mp (ha.tendsto_cofinite_zero.eventually (gt_mem_nhds hε))).subset
    fun i hi ↦ not_lt.mpr ?_
  exact Real.rpow_le_rpow (inv_nonneg.mpr hR.le) (inv_anti₀ (norm_pos_iff.mpr hi.1) hi.2) hτ

/-- If {lean}`∑' i, ‖a i‖⁻¹ ^ τ` converges with $`0 \le \tau`, a finite set of indices with
$`a i \ne 0` and $`\|a i\| \le R`, $`0 \le R`, has at most {lean}`R ^ τ * ∑' i, ‖a i‖⁻¹ ^ τ`
elements. -/
theorem card_le_rpow_mul_tsum (ha : Summable fun i ↦ ‖a i‖⁻¹ ^ τ) (hτ : 0 ≤ τ) {R : ℝ}
    (hR : 0 ≤ R) {s : Finset ι} (hs : ∀ i ∈ s, a i ≠ 0 ∧ ‖a i‖ ≤ R) :
    (s.card : ℝ) ≤ R ^ τ * ∑' i, ‖a i‖⁻¹ ^ τ := by
  calc
    (s.card : ℝ) = ∑ i ∈ s, 1 := by simp
    _ ≤ ∑ i ∈ s, R ^ τ * ‖a i‖⁻¹ ^ τ := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr (hs i hi).1
      rw [← Real.mul_rpow hR (by positivity), ← div_eq_mul_inv]
      exact Real.one_le_rpow ((one_le_div hpos).mpr (hs i hi).2) hτ
    _ ≤ R ^ τ * ∑' i, ‖a i‖⁻¹ ^ τ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ha.sum_le_tsum s fun i _ ↦ by positivity)
        (Real.rpow_nonneg hR τ)

/-- If {lean}`∑' i, m i * ‖a i‖⁻¹ ^ τ` converges for natural weights {lean}`m` and $`0 \le \tau`,
then so does {lean}`∑' i, m i * ‖a i‖⁻¹ ^ σ` for every $`\sigma \ge \tau`. -/
theorem natCast_mul_inv_rpow_of_le {m : ι → ℕ} (ha : Summable fun i ↦ (m i : ℝ) * ‖a i‖⁻¹ ^ τ)
    (hτ : 0 ≤ τ) {σ : ℝ} (hτσ : τ ≤ σ) : Summable fun i ↦ (m i : ℝ) * ‖a i‖⁻¹ ^ σ := by
  refine ha.of_norm_bounded_eventually ?_
  filter_upwards [ha.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)] with i hi
  rw [Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos (m i) with hm | hm
  · simp [hm]
  have hm1 : (1 : ℝ) ≤ m i := by exact_mod_cast hm
  have hx1 : ‖a i‖⁻¹ ≤ 1 := by
    by_contra! hx
    nlinarith [Real.one_le_rpow hx.le hτ]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' (by positivity) hx1 hτ hτσ) (Nat.cast_nonneg _)

/-- If {lean}`∑' i, m i * ‖a i‖⁻¹ ^ τ` converges for natural weights {lean}`m` and
$`0 \le \tau \le p + 1`, then so does {lean}`∑' i, m i * (R / ‖a i‖) ^ (p + 1)` for every {lean}`R`:
the summability hypothesis of the genus-{lean}`p` primary product. -/
theorem natCast_mul_div_pow_succ {m : ι → ℕ} (ha : Summable fun i ↦ (m i : ℝ) * ‖a i‖⁻¹ ^ τ)
    (hτ : 0 ≤ τ) {p : ℕ} (hτp : τ ≤ p + 1) (R : ℝ) :
    Summable fun i ↦ (m i : ℝ) * (R / ‖a i‖) ^ (p + 1) := by
  refine ((ha.natCast_mul_inv_rpow_of_le hτ (σ := ((p + 1 : ℕ) : ℝ))
    (by push_cast; exact hτp)).mul_left (R ^ (p + 1))).congr fun i ↦ ?_
  rw [Real.rpow_natCast, div_eq_mul_inv, mul_pow]
  ring

end Summable
