/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
public import TauCeti.Analysis.Distribution.TemperedDistribution.PlaneWave

import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the Littlewood–Paley reconstruction with enlarged cutoffs

Let $`\chi` be the bump function on $`\mathbb{R}` with $`\chi = 1` on $`|\xi| \le 1` and $`\chi = 0`
on $`|\xi| \ge 2` ({forward}`TauCeti.ReconstructionMultiplierExample.bump`), and $`\psi_0 = \chi`,
$`\psi_k(\xi) = \chi(2^{-k} \xi) - \chi(2^{1-k} \xi)` for $`k \ge 1` its inhomogeneous
Littlewood–Paley partition, with blocks $`\Delta_k`
({name}`TemperedDistribution.littlewoodPaleyBlock`). An operator $`T` is estimated on Besov spaces
through the analysis/synthesis identity

$`\Delta_j (T u) = \sum_k (\Delta_j T \Theta_k) (\Delta_k u)`,

where $`\Theta_k` are the Fourier multipliers by _enlarged cutoffs_ $`\theta_k`, smooth functions
with $`\theta_k \psi_k = \psi_k`, so that $`\Theta_k \Delta_k = \Delta_k`
({forward}`TauCeti.ReconstructionMultiplierExample.enlargedBlock_littlewoodPaleyBlock`). The
enlarged cutoffs need not sum to $`1`. This file computes the identity for {forward_lean}`T = Id` on
the plane wave $`u(x) = \exp(6\pi i x)`, the tempered distribution $`\mathcal{F}^- \delta_3`, whose
blocks are $`\Delta_k u = \psi_k(3) u`.

* *The pieces at $`\xi = 3`.* Only $`\psi_1` and $`\psi_2` are nonzero at $`3`: with
  $`c = \chi(3/2)`, $`\psi_1(3) = c` and $`\psi_2(3) = 1 - c`
  ({forward}`TauCeti.ReconstructionMultiplierExample.inhomogeneousLittlewoodPaley_three`), and
  $`0 < c \le 1` ({forward}`TauCeti.ReconstructionMultiplierExample.bump_three_halves_pos`,
  {name}`ContDiffBump.le_one`). For a cutoff with $`\chi(3/2) = 1/2`, both pieces are $`1/2`. The
  values of $`\chi` strictly between radii $`1` and $`2` are not determined by Mathlib's
  construction of bump functions, so the statements below are given in terms of $`c`.
* *Enlarged cutoffs.* The cutoffs $`\theta_0`, equal to $`1` on $`|\xi| \le 2` and $`0` on
  $`|\xi| \ge 3`, and $`\theta_k`, $`k \ge 1`, equal to $`1` on $`2^{k-1} \le |\xi| \le 2^{k+1}` and
  $`0` on $`|\xi| \le 3 \cdot 2^{k-3}` and on $`|\xi| \ge 2^{k+2}`
  ({forward}`TauCeti.ReconstructionMultiplierExample.enlargedCutoff`), satisfy
  $`\theta_k \psi_k = \psi_k`
  ({forward}`TauCeti.ReconstructionMultiplierExample.enlargedCutoff_mul_inhomogeneousLittlewoodPaley`).
  At $`3` only $`\theta_1` and $`\theta_2` are nonzero, both equal to $`1`
  ({forward}`TauCeti.ReconstructionMultiplierExample.enlargedCutoff_three`), so the enlarged cutoffs
  sum to $`2` there
  ({forward}`TauCeti.ReconstructionMultiplierExample.hasSum_enlargedCutoff_three`).
* *The reconstruction multiplier.* The $`j = 1` reconstruction multiplier at $`3` is
  $`\psi_1(3) (\theta_1(3) \psi_1(3) + \theta_2(3) \psi_2(3)) = c (c + (1 - c)) = c`, which is
  $`1/2` when $`c = 1/2`, and $`\sum_k \Delta_1 \Theta_k \Delta_k u = c u = \Delta_1 u`
  ({forward (full := TauCeti.ReconstructionMultiplierExample.hasSum_littlewoodPaleyBlock_enlargedBlock_littlewoodPaleyBlock)}`hasSum_littlewoodPaleyBlock_enlargedBlock_littlewoodPaleyBlock`
  in the namespace TauCeti.ReconstructionMultiplierExample). Omitting $`\Delta_k u` gives instead
  $`\sum_k \Delta_1 \Theta_k u = 2 c u`, which is $`u` when $`c = 1/2`, and differs from
  $`\Delta_1 u`
  ({forward}`TauCeti.ReconstructionMultiplierExample.hasSum_littlewoodPaleyBlock_enlargedBlock`,
  {forward}`TauCeti.ReconstructionMultiplierExample.littlewoodPaleyBlock_ne_two_mul_smul`).

## References

* J. Bergh and J. Löfström, _Interpolation Spaces: An Introduction_, Springer, 1976, §6.4,
  equations (1)–(2) (the decomposition of an operator through enlarged Littlewood–Paley
  cutoffs).
-/

public section

noncomputable section

open Metric TemperedDistribution
open scoped SchwartzMap FourierTransform ContDiff

namespace TauCeti.ReconstructionMultiplierExample

/-! ### The Littlewood–Paley pieces at $`\xi = 3` -/

/-- The bump function on $`\mathbb{R}` with {name (full := ContDiffBump.rIn)}`rIn` $`= 1` and
{name (full := ContDiffBump.rOut)}`rOut` $`= 2`: it is $`1` on $`|\xi| \le 1` and $`0` on
$`|\xi| \ge 2`. -/
def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

@[simp]
theorem rIn_bump : bump.rIn = 1 :=
  (rfl)

@[simp]
theorem rOut_bump : bump.rOut = 2 :=
  (rfl)

/-- The value $`c = \chi(3/2)` is positive. -/
theorem bump_three_halves_pos : 0 < bump (3 / 2) :=
  bump.pos_of_mem_ball (by rw [mem_ball, Real.dist_eq, rOut_bump]; norm_num [abs_of_pos])

/-- *The Littlewood–Paley pieces at $`3`.* With $`c = \chi(3/2)`, $`\psi_1(3) = c`,
$`\psi_2(3) = 1 - c`, and all other pieces vanish at $`3`. -/
theorem inhomogeneousLittlewoodPaley_three (k : ℕ) :
    bump.inhomogeneousLittlewoodPaley k 3 =
      if k = 1 then bump (3 / 2) else if k = 2 then 1 - bump (3 / 2) else 0 := by
  rcases k with _ | _ | _ | k
  · -- `ψ₀(3) = χ(3) = 0`.
    simpa using bump.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (j := 0) (ξ := 3)
      (by norm_num [Real.norm_eq_abs])
  · -- `ψ₁(3) = χ(3/2) - χ(3)`.
    rw [bump.inhomogeneousLittlewoodPaley_succ_apply 0,
      bump.zero_of_le_dist (x := ((2 : ℝ) ^ 0)⁻¹ • 3) (by norm_num [Real.dist_eq])]
    norm_num
  · -- `ψ₂(3) = χ(3/4) - χ(3/2)`.
    rw [bump.inhomogeneousLittlewoodPaley_succ_apply 1,
      bump.one_of_mem_closedBall (x := ((2 : ℝ) ^ (1 + 1))⁻¹ • 3)
        (by rw [mem_closedBall, Real.dist_eq, rIn_bump]; norm_num [abs_of_pos])]
    norm_num
  · -- `ψₖ(3) = 0` for `k ≥ 3`, since `|3| ≤ 2^{k-1}`.
    rw [bump.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (j := k + 2) (ξ := 3)
      (by
        rw [rIn_bump, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ one_le_two (by omega))]
    simp

/-! ### Enlarged cutoffs -/

/-- The low-frequency enlarged cutoff, equal to $`1` on $`|\xi| \le 2` and $`0` on $`|\xi| \ge 3`.
-/
def lowBump : ContDiffBump (0 : ℝ) :=
  ⟨2, 3, two_pos, by norm_num⟩

/-- The outer bump of the enlarged cutoff of index $`k + 1`, equal to $`1` on $`|\xi| \le 2^{k+2}`
and $`0` on $`|\xi| \ge 2^{k+3}`. -/
def outerBump (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨2 ^ (k + 2), 2 ^ (k + 3), by positivity, pow_lt_pow_right₀ one_lt_two (by omega)⟩

/-- The inner bump of the enlarged cutoff of index $`k + 1`, equal to $`1` on
$`|\xi| \le 3 \cdot 2^k / 4` and $`0` on $`|\xi| \ge 2^k`. -/
def innerBump (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨3 * 2 ^ k / 4, 2 ^ k, by positivity, by linarith [show (0 : ℝ) < 2 ^ k by positivity]⟩

@[simp]
theorem rIn_lowBump : lowBump.rIn = 2 :=
  (rfl)

@[simp]
theorem rOut_lowBump : lowBump.rOut = 3 :=
  (rfl)

@[simp]
theorem rIn_outerBump (k : ℕ) : (outerBump k).rIn = 2 ^ (k + 2) :=
  (rfl)

@[simp]
theorem rOut_outerBump (k : ℕ) : (outerBump k).rOut = 2 ^ (k + 3) :=
  (rfl)

@[simp]
theorem rIn_innerBump (k : ℕ) : (innerBump k).rIn = 3 * 2 ^ k / 4 :=
  (rfl)

@[simp]
theorem rOut_innerBump (k : ℕ) : (innerBump k).rOut = 2 ^ k :=
  (rfl)

/-- The *enlarged cutoffs* $`\theta_k`: $`\theta_0` is $`1` on $`|\xi| \le 2` and $`0` on
$`|\xi| \ge 3`, and for $`k \ge 1`, $`\theta_k` is $`1` on $`2^{k-1} \le |\xi| \le 2^{k+1}` and $`0`
on $`|\xi| \le 3 \cdot 2^{k-3}` and on $`|\xi| \ge 2^{k+2}`. -/
def enlargedCutoff : ℕ → ℝ → ℝ
  | 0 => lowBump
  | k + 1 => fun ξ ↦ outerBump k ξ - innerBump k ξ

theorem enlargedCutoff_zero : enlargedCutoff 0 = lowBump :=
  (rfl)

theorem enlargedCutoff_succ (k : ℕ) (ξ : ℝ) :
    enlargedCutoff (k + 1) ξ = outerBump k ξ - innerBump k ξ :=
  (rfl)

/-- The enlarged cutoffs are smooth. -/
theorem contDiff_enlargedCutoff (k : ℕ) : ContDiff ℝ ∞ (enlargedCutoff k) := by
  rcases k with _ | k
  · exact lowBump.contDiff
  · exact (outerBump k).contDiff.sub (innerBump k).contDiff

/-- The enlarged cutoffs have compact support. -/
theorem hasCompactSupport_enlargedCutoff (k : ℕ) : HasCompactSupport (enlargedCutoff k) := by
  rcases k with _ | k
  · exact lowBump.hasCompactSupport
  · exact (outerBump k).hasCompactSupport.sub (innerBump k).hasCompactSupport

/-- The enlarged cutoffs, viewed as complex-valued symbols, have temperate growth, so they are
Fourier multipliers on tempered distributions. -/
theorem hasTemperateGrowth_ofReal_enlargedCutoff (k : ℕ) :
    (fun ξ ↦ (enlargedCutoff k ξ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    ((hasCompactSupport_enlargedCutoff k).hasTemperateGrowth (contDiff_enlargedCutoff k))

/-- *The enlarged cutoffs enlarge the pieces*: $`\theta_k \psi_k = \psi_k`, since $`\theta_k = 1` on
the support of $`\psi_k`. -/
theorem enlargedCutoff_mul_inhomogeneousLittlewoodPaley (k : ℕ) (ξ : ℝ) :
    enlargedCutoff k ξ * bump.inhomogeneousLittlewoodPaley k ξ =
      bump.inhomogeneousLittlewoodPaley k ξ := by
  rcases k with _ | k
  · -- `ψ₀ = χ` vanishes on `|ξ| ≥ 2`, and `θ₀ = 1` on `|ξ| ≤ 2`.
    rcases le_total 2 ‖ξ‖ with h | h
    · rw [bump.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (j := 0) (by simpa using h),
        mul_zero]
    · rw [enlargedCutoff_zero,
        lowBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h), one_mul]
  · -- `ψₖ₊₁` vanishes on `|ξ| ≤ 2^k` and on `|ξ| ≥ 2^{k+2}`, and `θₖ₊₁ = 1` in between.
    rcases le_total ‖ξ‖ (2 ^ k) with h | h
    · rw [bump.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (by simpa using h), mul_zero]
    rcases le_total (2 ^ (k + 2)) ‖ξ‖ with h' | h'
    · rw [bump.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
        (by rw [rOut_bump, ← pow_succ]; exact h'), mul_zero]
    rw [enlargedCutoff_succ, (outerBump k).one_of_mem_closedBall (mem_closedBall_zero_iff.2 h'),
      (innerBump k).zero_of_le_dist (by rwa [dist_zero_right]), sub_zero, one_mul]

/-- *The enlarged cutoffs at $`3`.* Only $`\theta_1` and $`\theta_2` are nonzero at $`3`, and both
are $`1`. -/
theorem enlargedCutoff_three (k : ℕ) : enlargedCutoff k 3 = if k = 1 ∨ k = 2 then 1 else 0 := by
  have h3 : ‖(3 : ℝ)‖ = 3 := by norm_num [Real.norm_eq_abs]
  rcases k with _ | k
  · exact lowBump.zero_of_le_dist (by rw [dist_zero_right, h3, rOut_lowBump])
  · have hout : outerBump k 3 = 1 := (outerBump k).one_of_mem_closedBall <| by
      rw [mem_closedBall_zero_iff, h3, rIn_outerBump]
      calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ one_le_two (by omega)
    rw [enlargedCutoff_succ, hout]
    rcases k with _ | _ | k
    · rw [(innerBump 0).zero_of_le_dist (by rw [dist_zero_right, h3, rOut_innerBump]; norm_num)]
      norm_num
    · rw [(innerBump 1).zero_of_le_dist (by rw [dist_zero_right, h3, rOut_innerBump]; norm_num)]
      norm_num
    · have h : (3 : ℝ) ≤ 3 * 2 ^ (k + 2) / 4 := by
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
        rw [pow_add]
        linarith
      rw [(innerBump (k + 2)).one_of_mem_closedBall <| by
        rwa [mem_closedBall_zero_iff, h3, rIn_innerBump]]
      simp

/-- *The enlarged cutoffs do not sum to $`1`*: at $`3` their sum is $`2`. -/
theorem hasSum_enlargedCutoff_three : HasSum (fun k ↦ enlargedCutoff k 3) 2 := by
  rw [show (2 : ℝ) = ∑ k ∈ ({1, 2} : Finset ℕ), enlargedCutoff k 3 by
    rw [Finset.sum_pair (by norm_num), enlargedCutoff_three, enlargedCutoff_three]
    norm_num]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rw [enlargedCutoff_three, ite_eq_right_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact fun h ↦ absurd h hk

/-! ### The reconstruction on the plane wave $`\exp(6\pi i x)` -/

/-- The enlarged block $`\Theta_k`, the Fourier multiplier by the enlarged cutoff $`\theta_k`. -/
def enlargedBlock (k : ℕ) : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  fourierMultiplierCLM ℂ fun ξ ↦ (enlargedCutoff k ξ : ℂ)

theorem enlargedBlock_apply (k : ℕ) (u : 𝓢'(ℝ, ℂ)) :
    enlargedBlock k u = fourierMultiplierCLM ℂ (fun ξ ↦ (enlargedCutoff k ξ : ℂ)) u :=
  (rfl)

/-- *The enlarged block fixes the block*: $`\Theta_k \Delta_k = \Delta_k`, since
$`\theta_k \psi_k = \psi_k`. -/
@[simp]
theorem enlargedBlock_littlewoodPaleyBlock (k : ℕ) (v : 𝓢'(ℝ, ℂ)) :
    enlargedBlock k (littlewoodPaleyBlock ℂ bump k v) = littlewoodPaleyBlock ℂ bump k v := by
  rw [enlargedBlock_apply, littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
    (bump.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k)
    (hasTemperateGrowth_ofReal_enlargedCutoff k)]
  congr 2
  funext ξ
  rw [Pi.mul_apply, ← Complex.ofReal_mul, mul_comm,
    enlargedCutoff_mul_inhomogeneousLittlewoodPaley]

/-- The enlarged block multiplies the plane wave $`\mathcal{F}^- \delta_3` by $`\theta_k(3)`. -/
@[simp]
theorem enlargedBlock_fourierInv_delta (k : ℕ) :
    enlargedBlock k (𝓕⁻ (delta (3 : ℝ))) = (enlargedCutoff k 3 : ℂ) • 𝓕⁻ (delta (3 : ℝ)) :=
  fourierMultiplierCLM_fourierInv_delta (hasTemperateGrowth_ofReal_enlargedCutoff k) 3

/-- The block $`\Delta_1` of the plane wave $`\mathcal{F}^- \delta_3` is
$`c \mathcal{F}^- \delta_3`, with $`c = \chi(3/2)`. -/
theorem littlewoodPaleyBlock_one_fourierInv_delta :
    littlewoodPaleyBlock ℂ bump 1 (𝓕⁻ (delta (3 : ℝ))) =
      (bump (3 / 2) : ℂ) • 𝓕⁻ (delta (3 : ℝ)) := by
  rw [littlewoodPaleyBlock_fourierInv_delta, inhomogeneousLittlewoodPaley_three]
  simp

/-- *The reconstruction recovers $`\Delta_1 u`.* For the plane wave $`u = \mathcal{F}^- \delta_3`,
the series $`\sum_k \Delta_1 \Theta_k \Delta_k u` of the analysis/synthesis identity with
{forward_lean}`T = Id` has sum $`\Delta_1 u = c u`: its terms are
$`\psi_1(3) \theta_k(3) \psi_k(3) u`, and only $`k = 1, 2` contribute $`c (c + (1 - c)) u = c u`. -/
theorem hasSum_littlewoodPaleyBlock_enlargedBlock_littlewoodPaleyBlock :
    HasSum (fun k ↦ littlewoodPaleyBlock ℂ bump 1
        (enlargedBlock k (littlewoodPaleyBlock ℂ bump k (𝓕⁻ (delta (3 : ℝ))))))
      (littlewoodPaleyBlock ℂ bump 1 (𝓕⁻ (delta (3 : ℝ)))) := by
  -- The terms are `(ψₖ(3) ψ₁(3)) u`, and the pieces `ψₖ(3)` sum to `1`.
  simp_rw [enlargedBlock_littlewoodPaleyBlock, littlewoodPaleyBlock_fourierInv_delta, map_smul,
    littlewoodPaleyBlock_fourierInv_delta, smul_smul, ← Complex.ofReal_mul]
  have h := (Complex.hasSum_ofReal.2
    ((bump.hasSum_inhomogeneousLittlewoodPaley 3).mul_right
      (bump.inhomogeneousLittlewoodPaley 1 3))).smul_const (𝓕⁻ (delta (3 : ℝ)))
  rwa [one_mul] at h

/-- *Omitting $`\Delta_k u`.* For the plane wave $`u = \mathcal{F}^- \delta_3`, the series
$`\sum_k \Delta_1 \Theta_k u` has sum $`2 c u`: the enlarged cutoffs sum to $`2` at $`3`. -/
theorem hasSum_littlewoodPaleyBlock_enlargedBlock :
    HasSum (fun k ↦ littlewoodPaleyBlock ℂ bump 1 (enlargedBlock k (𝓕⁻ (delta (3 : ℝ)))))
      (((2 * bump (3 / 2) : ℝ) : ℂ) • 𝓕⁻ (delta (3 : ℝ))) := by
  -- The terms are `(θₖ(3) c) u`, and the enlarged cutoffs sum to `2` at `3`.
  simp_rw [enlargedBlock_fourierInv_delta, map_smul, littlewoodPaleyBlock_one_fourierInv_delta,
    smul_smul, ← Complex.ofReal_mul]
  exact (Complex.hasSum_ofReal.2 (hasSum_enlargedCutoff_three.mul_right (bump (3 / 2)))).smul_const
    (𝓕⁻ (delta (3 : ℝ)))

/-- *Omitting $`\Delta_k u` gives the wrong block.* The sum $`2 c u` of
$`\sum_k \Delta_1 \Theta_k u` differs from $`\Delta_1 u = c u`, since $`c > 0` and $`u \ne 0`. -/
theorem littlewoodPaleyBlock_ne_two_mul_smul :
    littlewoodPaleyBlock ℂ bump 1 (𝓕⁻ (delta (3 : ℝ))) ≠
      ((2 * bump (3 / 2) : ℝ) : ℂ) • 𝓕⁻ (delta (3 : ℝ)) := by
  rw [littlewoodPaleyBlock_one_fourierInv_delta]
  intro h
  have hc : (bump (3 / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 bump_three_halves_pos.ne'
  -- `c u = 2 c u` forces `c u = 0`, hence `u = 0`.
  have h0 : (bump (3 / 2) : ℂ) • (𝓕⁻ (delta (3 : ℝ)) : 𝓢'(ℝ, ℂ)) = 0 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, two_mul] at h
    exact left_eq_add.1 (h.trans (add_smul _ _ _))
  exact fourierInv_delta_ne_zero (3 : ℝ) ((smul_eq_zero.1 h0).resolve_left hc)

end TauCeti.ReconstructionMultiplierExample
