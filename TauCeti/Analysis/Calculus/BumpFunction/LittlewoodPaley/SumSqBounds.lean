/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
import TauCeti.Analysis.Normed.Module.Ball
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of squares of Littlewood–Paley cutoffs for a narrow bump function

Let $`\varphi` be a bump function with
$`\operatorname{rOut}(\varphi) \le 2 \operatorname{rIn}(\varphi)`, such as a radial bump equal to
$`1` on the unit ball and supported in the ball of radius $`2`. Then at each point $`\xi \ne 0` at
most two consecutive Littlewood–Paley cutoffs
$`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)` are nonzero: if
$`2^j \operatorname{rIn}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rIn}(\varphi)`, then
$`\psi_j \xi = \varphi (2^{-j} \xi)` and $`\psi_{j+1} \xi = 1 - \varphi (2^{-j} \xi)`. Both are
nonnegative and they sum to $`1`, so the sum of squares $`\Psi(\xi) = \sum_j \psi_j(\xi)^2`
({name}`ContDiffBump.sumSqLittlewoodPaley`) satisfies

$`1/2 \le \Psi \xi \le 1`

({forward}`ContDiffBump.inv_two_le_sumSqLittlewoodPaley`,
{forward}`ContDiffBump.sumSqLittlewoodPaley_le_one`), and both bounds are attained: $`\Psi = 1` on
the spheres of radius $`2^j \operatorname{rIn}(\varphi)`
({forward}`ContDiffBump.sumSqLittlewoodPaley_eq_one_of_norm_eq`), and $`\Psi = 1/2` where
$`\varphi = 1/2` ({forward}`ContDiffBump.exists_rIn_lt_norm_and_sumSqLittlewoodPaley_eq_inv_two`).
The same bounds hold for the inhomogeneous partition $`\psi_0 = \varphi, \psi_1, \psi_2, \ldots`,
whose sum of squares is $`1` on the closed ball of radius $`\operatorname{rIn}(\varphi)` and agrees
with $`\Psi` outside it
({forward}`ContDiffBump.tsum_inhomogeneousLittlewoodPaley_sq_eq_sumSqLittlewoodPaley`).

By Plancherel's theorem, $`1/2` and $`1` are then the optimal constants in the $`L^2`
Littlewood–Paley inequality $`\|f\|_2^2 / 2 \le \sum_j \|P_j f\|_2^2 \le \|f\|_2^2`
({module -checked}`TauCeti.Analysis.Fourier.LittlewoodPaley.L2SquareFunction`): the cutoffs sum to
$`1`, but their squares do not. Without
$`\operatorname{rOut}(\varphi) \le 2 \operatorname{rIn}(\varphi)` more than two cutoffs may overlap,
and a cutoff may take negative values.

## References

* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Section 6.1.
* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2.
-/

public section

open Metric Set TauCeti

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  (φ : ContDiffBump (0 : E))

omit [NormedSpace ℝ E] [HasContDiffBump E] in
/-- If {lean}`φ.rOut ≤ 2 * φ.rIn`, the outer radius of the cutoff at scale $`j - 1` is at most the
inner radius at scale {lean}`j`: {lean}`(2 : ℝ) ^ (j - 1) * φ.rOut ≤ 2 ^ j * φ.rIn`. -/
private theorem two_zpow_sub_one_mul_rOut_le (hφ : φ.rOut ≤ 2 * φ.rIn) (j : ℤ) :
    (2 : ℝ) ^ (j - 1) * φ.rOut ≤ 2 ^ j * φ.rIn := by
  calc (2 : ℝ) ^ (j - 1) * φ.rOut ≤ 2 ^ (j - 1) * (2 * φ.rIn) := by gcongr
    _ = 2 ^ j * φ.rIn := by rw [← mul_assoc, ← zpow_add_one₀ two_ne_zero, sub_add_cancel]

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn`, every cutoff
$`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)` is nonnegative: where
$`\varphi (2^{1-j} \xi) \ne 0`, the point $`2^{-j} \xi` lies in the closed ball of radius
{lean}`φ.rIn`, on which $`\varphi = 1`. -/
theorem littlewoodPaley_nonneg (hφ : φ.rOut ≤ 2 * φ.rIn) (j : ℤ) (ξ : E) :
    0 ≤ φ.littlewoodPaley j ξ := by
  rw [littlewoodPaley_apply, sub_nonneg]
  rcases le_or_gt (2 ^ (j - 1) * φ.rOut) ‖ξ‖ with h | h
  · rw [φ.zero_of_le_dist (by
      rw [dist_zero_right]; exact (le_norm_inv_smul_iff (zpow_pos two_pos _)).2 h)]
    exact φ.nonneg
  · rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      ((norm_inv_smul_le_iff (zpow_pos two_pos _)).2
        (h.le.trans (φ.two_zpow_sub_one_mul_rOut_le hφ j))))]
    exact φ.le_one

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn` and {lean}`2 ^ j * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn`, then
$`\psi_j \xi = \varphi (2^{-j} \xi)` and $`\psi_{j+1} \xi = 1 - \varphi (2^{-j} \xi)`: the outer
terms $`\varphi (2^{1-j} \xi)` and $`\varphi (2^{-j-1} \xi)` are $`0` and $`1`. -/
private theorem littlewoodPaley_eq_and_littlewoodPaley_add_one_eq (hφ : φ.rOut ≤ 2 * φ.rIn)
    {j : ℤ} {ξ : E} (h₁ : 2 ^ j * φ.rIn ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) :
    φ.littlewoodPaley j ξ = φ (((2 : ℝ) ^ j)⁻¹ • ξ) ∧
      φ.littlewoodPaley (j + 1) ξ = 1 - φ (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  have hout : φ (((2 : ℝ) ^ (j - 1))⁻¹ • ξ) = 0 := φ.zero_of_le_dist (by
    rw [dist_zero_right]
    exact (le_norm_inv_smul_iff (zpow_pos two_pos _)).2
      ((φ.two_zpow_sub_one_mul_rOut_le hφ j).trans h₁))
  have hin : φ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) = 1 :=
    φ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 ((norm_inv_smul_le_iff (zpow_pos two_pos _)).2 h₂))
  refine ⟨by rw [littlewoodPaley_apply, hout, sub_zero], ?_⟩
  rw [littlewoodPaley_apply, add_sub_cancel_right, hin]

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn` and {lean}`2 ^ j * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn`, then
only the cutoffs $`\psi_j` and $`\psi_{j+1}` can be nonzero at {lean}`ξ`. -/
theorem littlewoodPaley_eq_zero_of_ne_of_ne_add_one (hφ : φ.rOut ≤ 2 * φ.rIn) {j k : ℤ} {ξ : E}
    (h₁ : 2 ^ j * φ.rIn ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) (hk : k ≠ j)
    (hk' : k ≠ j + 1) : φ.littlewoodPaley k ξ = 0 := by
  refine φ.littlewoodPaley_eq_zero_of_notMem_Ioc (a := j - 1)
    ((φ.two_zpow_sub_one_mul_rOut_le hφ j).trans h₁) h₂ ?_
  rw [Finset.mem_Ioc]
  omega

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn` and {lean}`2 ^ j * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn`, the
two cutoffs $`\psi_j` and $`\psi_{j+1}` that can be nonzero at {lean}`ξ` sum to $`1` there. -/
theorem littlewoodPaley_add_littlewoodPaley_add_one (hφ : φ.rOut ≤ 2 * φ.rIn) {j : ℤ} {ξ : E}
    (h₁ : 2 ^ j * φ.rIn ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) :
    φ.littlewoodPaley j ξ + φ.littlewoodPaley (j + 1) ξ = 1 := by
  obtain ⟨hj, hj'⟩ := φ.littlewoodPaley_eq_and_littlewoodPaley_add_one_eq hφ h₁ h₂
  rw [hj, hj', add_sub_cancel]

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn` and {lean}`2 ^ j * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn`, the
sum of squares of the cutoffs at {lean}`ξ` has the two terms $`\psi_j(\xi)^2` and
$`\psi_{j+1}(\xi)^2`. -/
theorem sumSqLittlewoodPaley_eq_sq_add_sq (hφ : φ.rOut ≤ 2 * φ.rIn) {j : ℤ} {ξ : E}
    (h₁ : 2 ^ j * φ.rIn ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) :
    φ.sumSqLittlewoodPaley ξ = φ.littlewoodPaley j ξ ^ 2 + φ.littlewoodPaley (j + 1) ξ ^ 2 := by
  rw [φ.sumSqLittlewoodPaley_eq_sum (s := {j, j + 1}) fun k hk ↦
      φ.littlewoodPaley_eq_zero_of_ne_of_ne_add_one hφ h₁ h₂ (by simp_all) (by simp_all),
    Finset.sum_pair (by omega)]

omit [NormedSpace ℝ E] [HasContDiffBump E] in
/-- Some $`j` has
$`2^j \operatorname{rIn}(\varphi) \le \|\xi\| < 2^{j+1} \operatorname{rIn}(\varphi)`, for
$`\xi \ne 0`. -/
private theorem exists_two_zpow_mul_rIn_le_norm {ξ : E} (hξ : ξ ≠ 0) :
    ∃ j : ℤ, 2 ^ j * φ.rIn ≤ ‖ξ‖ ∧ ‖ξ‖ < 2 ^ (j + 1) * φ.rIn := by
  obtain ⟨j, hj₁, hj₂⟩ := exists_mem_Ico_zpow (div_pos (norm_pos_iff.2 hξ) φ.rIn_pos)
    (one_lt_two (α := ℝ))
  exact ⟨j, (le_div_iff₀ φ.rIn_pos).1 hj₁, (div_lt_iff₀ φ.rIn_pos).1 hj₂⟩

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn`, the sum of squares of the cutoffs is at most $`1`: at each point
at most two of them are nonzero, both nonnegative and summing to $`1`. -/
theorem sumSqLittlewoodPaley_le_one (hφ : φ.rOut ≤ 2 * φ.rIn) (ξ : E) :
    φ.sumSqLittlewoodPaley ξ ≤ 1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [φ.sumSqLittlewoodPaley_eq_sum (s := ∅) fun j _ ↦ φ.littlewoodPaley_apply_zero j,
      Finset.sum_empty]
    exact zero_le_one
  obtain ⟨j, h₁, h₂⟩ := φ.exists_two_zpow_mul_rIn_le_norm hξ
  replace h₂ := h₂.le
  have := φ.littlewoodPaley_add_littlewoodPaley_add_one hφ h₁ h₂
  have := φ.littlewoodPaley_nonneg hφ j ξ
  have := φ.littlewoodPaley_nonneg hφ (j + 1) ξ
  rw [φ.sumSqLittlewoodPaley_eq_sq_add_sq hφ h₁ h₂]
  nlinarith

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn`, the sum of squares of the cutoffs is at least $`1/2` away from
the origin: at each point at most two of them are nonzero, and they sum to $`1`. -/
theorem inv_two_le_sumSqLittlewoodPaley (hφ : φ.rOut ≤ 2 * φ.rIn) {ξ : E} (hξ : ξ ≠ 0) :
    2⁻¹ ≤ φ.sumSqLittlewoodPaley ξ := by
  obtain ⟨j, h₁, h₂⟩ := φ.exists_two_zpow_mul_rIn_le_norm hξ
  replace h₂ := h₂.le
  have := φ.littlewoodPaley_add_littlewoodPaley_add_one hφ h₁ h₂
  rw [φ.sumSqLittlewoodPaley_eq_sq_add_sq hφ h₁ h₂]
  nlinarith [sq_nonneg (φ.littlewoodPaley j ξ - φ.littlewoodPaley (j + 1) ξ)]

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn`, the sum of squares of the cutoffs is $`1` on each sphere of
radius {lean}`2 ^ j * φ.rIn`, where $`\psi_j = 1` is the only nonzero cutoff. -/
theorem sumSqLittlewoodPaley_eq_one_of_norm_eq (hφ : φ.rOut ≤ 2 * φ.rIn) {j : ℤ} {ξ : E}
    (hξ : ‖ξ‖ = 2 ^ j * φ.rIn) : φ.sumSqLittlewoodPaley ξ = 1 := by
  have h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn := by
    rw [hξ, zpow_add_one₀ two_ne_zero]
    nlinarith [zpow_pos (two_pos (α := ℝ)) j, φ.rIn_pos]
  have hone : φ (((2 : ℝ) ^ j)⁻¹ • ξ) = 1 :=
    φ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 ((norm_inv_smul_le_iff (zpow_pos two_pos _)).2 hξ.le))
  obtain ⟨hj, hj'⟩ := φ.littlewoodPaley_eq_and_littlewoodPaley_add_one_eq hφ hξ.ge h₂
  rw [φ.sumSqLittlewoodPaley_eq_sq_add_sq hφ hξ.ge h₂, hj, hj', hone]
  norm_num

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn`, on a nontrivial space the sum of squares of the cutoffs takes the
value $`1/2`, at a point of norm greater than {lean}`φ.rIn`: where $`\varphi = 1/2`, on the annulus
$`\operatorname{rIn}(\varphi) < \|\xi\| < \operatorname{rOut}(\varphi)`, the two nonzero cutoffs are
both $`1/2`. -/
theorem exists_rIn_lt_norm_and_sumSqLittlewoodPaley_eq_inv_two [Nontrivial E]
    (hφ : φ.rOut ≤ 2 * φ.rIn) : ∃ ξ : E, φ.rIn < ‖ξ‖ ∧ φ.sumSqLittlewoodPaley ξ = 2⁻¹ := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖t • v‖ = t := fun t ht ↦ by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht]
  have hφrIn : φ (φ.rIn • v) = 1 :=
    φ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, hnorm _ φ.rIn_pos.le])
  -- Along the ray through `v`, `φ` passes from `1` at `φ.rIn` to `0` at `φ.rOut`.
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ : ∃ t ∈ Icc φ.rIn φ.rOut, φ (t • v) = 2⁻¹ := by
    refine intermediate_value_Icc' (f := fun t : ℝ ↦ φ (t • v)) φ.rIn_lt_rOut.le
      (φ.continuous.comp (continuous_id.smul continuous_const)).continuousOn ⟨?_, ?_⟩
    · rw [φ.zero_of_le_dist (by rw [dist_zero_right, hnorm _ φ.rOut_pos.le])]
      norm_num
    · rw [hφrIn]
      norm_num
  have ht₀ : 0 ≤ t := φ.rIn_pos.le.trans ht₁
  have hlt : φ.rIn < t := lt_of_le_of_ne ht₁ fun h ↦ by
    rw [← h, hφrIn] at ht
    norm_num at ht
  have h₁ : 2 ^ (0 : ℤ) * φ.rIn ≤ ‖t • v‖ := by
    rw [hnorm t ht₀, zpow_zero, one_mul]
    exact ht₁
  have h₂ : ‖t • v‖ ≤ 2 ^ ((0 : ℤ) + 1) * φ.rIn := by
    rw [hnorm t ht₀, zero_add, zpow_one]
    exact ht₂.trans hφ
  obtain ⟨h0, h1⟩ := φ.littlewoodPaley_eq_and_littlewoodPaley_add_one_eq hφ h₁ h₂
  rw [zpow_zero, inv_one, one_smul, ht] at h0 h1
  refine ⟨t • v, by rwa [hnorm t ht₀], ?_⟩
  rw [φ.sumSqLittlewoodPaley_eq_sq_add_sq hφ h₁ h₂, h0, h1]
  norm_num

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn` and {lean}`φ.rIn ≤ ‖ξ‖`, the squares of the pieces of the
inhomogeneous partition sum at {lean}`ξ` to the sum of squares $`\Psi \xi` of the homogeneous
cutoffs: the low-frequency piece {lean}`φ` agrees there with $`\psi_0`, and the cutoffs $`\psi_j`
with $`j < 0` vanish. -/
theorem tsum_inhomogeneousLittlewoodPaley_sq_eq_sumSqLittlewoodPaley (hφ : φ.rOut ≤ 2 * φ.rIn)
    {ξ : E} (hξ : φ.rIn ≤ ‖ξ‖) :
    ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 = φ.sumSqLittlewoodPaley ξ := by
  obtain ⟨j, h₁, h₂⟩ := φ.exists_two_zpow_mul_rIn_le_norm (norm_pos_iff.1 (φ.rIn_pos.trans_le hξ))
  -- The scale `j` is nonnegative, since `2^{j+1} φ.rIn ≥ ‖ξ‖ ≥ φ.rIn`.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := by
    refine Int.eq_ofNat_of_zero_le ?_
    by_contra! hj
    have : (2 : ℝ) ^ (j + 1) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
    nlinarith [φ.rIn_pos]
  replace h₂ := h₂.le
  obtain ⟨hn, -⟩ := φ.littlewoodPaley_eq_and_littlewoodPaley_add_one_eq hφ h₁ h₂
  -- Only the pieces of indices `n` and `n + 1` can be nonzero, and they are `ψₙ` and `ψ_{n+1}`.
  have hpiece : φ.inhomogeneousLittlewoodPaley n ξ = φ.littlewoodPaley n ξ := by
    rcases n with _ | n
    · rw [inhomogeneousLittlewoodPaley_zero, hn]
      simp
    · rw [inhomogeneousLittlewoodPaley_succ]
  have hzero : ∀ k ∉ ({n, n + 1} : Finset ℕ), φ.inhomogeneousLittlewoodPaley k ξ = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases k with _ | k
    · -- Here `n ≥ 1`, so `‖ξ‖ ≥ 2 φ.rIn ≥ φ.rOut`, where `φ` vanishes.
      have h2n : (2 : ℝ) ≤ 2 ^ (n : ℤ) := by
        rw [zpow_natCast]
        exact le_self_pow₀ one_le_two (by omega)
      refine φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (j := 0) ?_
      rw [pow_zero, one_mul]
      nlinarith [φ.rIn_pos]
    · rw [inhomogeneousLittlewoodPaley_succ]
      exact φ.littlewoodPaley_eq_zero_of_ne_of_ne_add_one hφ h₁ h₂ (by omega) (by omega)
  rw [tsum_eq_sum (s := {n, n + 1}) fun k hk ↦ by rw [hzero k hk, sq, zero_mul],
    Finset.sum_pair (by omega), hpiece, inhomogeneousLittlewoodPaley_succ,
    φ.sumSqLittlewoodPaley_eq_sq_add_sq hφ h₁ h₂, Nat.cast_add, Nat.cast_one]

/-- On the closed ball of radius {lean}`φ.rIn` the squares of the pieces of the inhomogeneous
partition sum to $`1`: there the low-frequency piece {lean}`φ` is $`1` and every other piece
vanishes. -/
theorem tsum_inhomogeneousLittlewoodPaley_sq_eq_one {ξ : E} (hξ : ‖ξ‖ ≤ φ.rIn) :
    ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 = 1 := by
  rw [tsum_eq_single 0 fun j hj ↦ by
      rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_lt_of_norm_le (N := 0) (by omega)
        (by simpa using hξ), sq, zero_mul],
    inhomogeneousLittlewoodPaley_zero, φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hξ),
    one_pow]

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn`, the squares of the pieces of the inhomogeneous partition sum to
at most $`1` at every point. -/
theorem tsum_inhomogeneousLittlewoodPaley_sq_le_one (hφ : φ.rOut ≤ 2 * φ.rIn) (ξ : E) :
    ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 ≤ 1 := by
  rcases le_total ‖ξ‖ φ.rIn with hξ | hξ
  · exact (φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_one hξ).le
  · rw [φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_sumSqLittlewoodPaley hφ hξ]
    exact φ.sumSqLittlewoodPaley_le_one hφ ξ

/-- If {lean}`φ.rOut ≤ 2 * φ.rIn`, the squares of the pieces of the inhomogeneous partition sum to
at least $`1/2` at every point. -/
theorem inv_two_le_tsum_inhomogeneousLittlewoodPaley_sq (hφ : φ.rOut ≤ 2 * φ.rIn) (ξ : E) :
    2⁻¹ ≤ ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2 := by
  rcases le_total ‖ξ‖ φ.rIn with hξ | hξ
  · rw [φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_one hξ]
    norm_num
  · rw [φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_sumSqLittlewoodPaley hφ hξ]
    exact φ.inv_two_le_sumSqLittlewoodPaley hφ (norm_pos_iff.1 (φ.rIn_pos.trans_le hξ))

end ContDiffBump
