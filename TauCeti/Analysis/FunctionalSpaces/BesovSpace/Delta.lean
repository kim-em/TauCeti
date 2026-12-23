/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import scripts.DocRoles

set_option doc.verso true

/-!
# The Besov regularity of the Dirac mass

Let $`\varphi` be a smooth bump function on a real inner product space $`E` of finite dimension
$`n`, with inhomogeneous Littlewood–Paley partition $`\psi_0 = \varphi, \psi_1, \psi_2, \ldots` and
blocks $`\Delta_j`. The Fourier transform of the Dirac mass $`\delta_0` is the constant $`1`, so its
blocks are the kernels themselves: $`\Delta_j \delta_0 = \mathcal{F}^- \psi_j`, a Schwartz function
({name}`TemperedDistribution.littlewoodPaleyBlock_delta_zero`). Since
$`\psi_{j+1} = \psi_1 (2^{-j} \cdot)`, the kernel $`\mathcal{F}^- \psi_{j+1}` is the
$`L^1`-normalised dilate $`2^{jn} \mathcal{F}^- \psi_1 (2^j \cdot)`, whose $`L^p` norm is
$`2^{jn/p'}` times that of $`\mathcal{F}^- \psi_1`, where $`1/p + 1/p' = 1`. The weighted block
norms $`2^{js} \|\Delta_j \delta_0\|_p` therefore form, from $`j = 1` on, the geometric sequence
$`C 2^{j (s + n/p')}` with $`C > 0` once $`n \ge 1`. This gives the exact Besov regularity of
$`\delta_0`: for every $`1 \le p \le \infty` and $`q \ne 0`,

$`\delta_0 \in B^s_{p,q}` if and only if $`s < -n/p'`, or $`s = -n/p'` and $`q = \infty`.

In particular $`\delta_0 \in B^{-n/p'}_{p,\infty}`, and $`\delta_0` lies in the Hölder–Zygmund space
$`\mathcal{C}^{-n}`, the case $`p = \infty`. The exponent $`-n/p'` is sharp, so the negative
regularity of a point mass is not $`0`; at $`p = 1` it is $`0` only in the weakest space
$`B^0_{1,\infty}`.

## Main declarations

* {forward}`TemperedDistribution.memBesov_delta_zero_iff`: the exact Besov regularity of
  $`\delta_0`.
* {forward}`TemperedDistribution.memBesov_delta_zero`: $`\delta_0 \in B^{-n/p'}_{p,\infty}`, in
  every dimension; at $`p = \infty` this is
  $`\delta_0 \in \mathcal{C}^{-n} = B^{-n}_{\infty,\infty}`.
* {forward}`TemperedDistribution.not_tendsto_rpow_mul_norm_block_delta_zero`: in
  $`B^{-n/p'}_{p,\infty}` the weighted blocks of $`\delta_0` do not tend to $`0`, so $`\delta_0` is
  not in the little Besov space.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.7.
* H. Triebel, _Theory of Function Spaces_, Section 2.3.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Module
open scoped ENNReal SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TemperedDistribution

variable (φ : ContDiffBump (0 : E))

/-- *The exact Besov regularity of the Dirac mass.* On a real inner product space of dimension
$`n \ge 1`, for $`1 \le p \le \infty` with conjugate exponent $`p'` and $`q \ne 0`, the Dirac mass
$`\delta_0` lies in the Besov space $`B^s_{p,q}` exactly when $`s < -n/p'`, or $`s = -n/p'` and
$`q = \infty`. Here $`n/p' = n(1 - 1/p)` with $`1/\infty = 0`. -/
theorem memBesov_delta_zero_iff [Nontrivial E] {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq : q ≠ 0) :
    (delta (0 : E)).MemBesov φ s p q ↔
      s < -(finrank ℝ E * (1 - p.toReal⁻¹)) ∨ s = -(finrank ℝ E * (1 - p.toReal⁻¹)) ∧ q = ∞ := by
  have hc : 0 < ‖(𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz 1)).toLp p (volume : Measure E)‖ :=
    φ.norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_pos 1
      (zero_lt_one.trans_le Fact.out).ne'
  rw [memBesov_iff_memℓp (littlewoodPaleyBlock_delta_zero_eq_toLp φ · p),
    ← TauCeti.memℓp_nat_add_iff 1]
  simp_rw [φ.rpow_mul_norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_succ]
  rw [TauCeti.memℓp_const_mul_two_rpow_pow_iff (by positivity) hq, ← lt_neg_iff_add_neg,
    ← eq_neg_iff_add_eq_zero]

/-- *The Dirac mass lies in $`B^{-n/p'}_{p,\infty}`.* On a real inner product space of dimension
$`n`, for $`1 \le p \le \infty` with conjugate exponent $`p'`, the Dirac mass lies in
$`B^{-n/p'}_{p,\infty}`, where $`n/p' = n(1 - 1/p)` with $`1/\infty = 0`. For $`p = \infty` this is
$`\delta_0 \in \mathcal{C}^{-n} = B^{-n}_{\infty,\infty}`. -/
theorem memBesov_delta_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (delta (0 : E)).MemBesov φ (-(finrank ℝ E * (1 - p.toReal⁻¹))) p ∞ := by
  rw [memBesov_iff_memℓp (littlewoodPaleyBlock_delta_zero_eq_toLp φ · p),
    ← TauCeti.memℓp_nat_add_iff 1]
  simp_rw [φ.rpow_mul_norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_succ,
    neg_add_cancel, Real.rpow_zero, one_pow, mul_one]
  exact memℓp_infty (by rw [Set.range_const]; exact bddAbove_singleton)

open Filter Topology in
/-- *At the critical order the weighted blocks of $`\delta_0` do not vanish at high frequency.* On a
real inner product space of dimension $`n \ge 1`, for $`1 \le p \le \infty`, the weighted block
norms $`2^{-jn/p'} \|\Delta_j \delta_0\|_p` of $`\delta_0 \in B^{-n/p'}_{p,\infty}` are a positive
constant for $`j \ge 1`, so they do not tend to $`0`. Hence $`\delta_0` does not lie in the little
Besov space $`b^{-n/p'}_{p,\infty}`. -/
theorem not_tendsto_rpow_mul_norm_block_delta_zero [Nontrivial E] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬Tendsto (fun j : ℕ ↦ 2 ^ (-(finrank ℝ E * (1 - p.toReal⁻¹)) * j) *
      ‖(memBesov_delta_zero φ p).toBesovSpace.block j‖) atTop (𝓝 0) := by
  set f : ℕ → Lp ℂ p (volume : Measure E) :=
    fun j ↦ (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j)).toLp p
  have hb (j : ℕ) : (memBesov_delta_zero φ p).toBesovSpace.block j = f j :=
    Lp.toTemperedDistribution_injective <| by
      simp only [TauCeti.BesovSpace.coe_block, MemBesov.toDistr_toBesovSpace]
      exact littlewoodPaleyBlock_delta_zero_eq_toLp φ j p
  have hc : 0 < ‖f 1‖ :=
    φ.norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_pos 1
      (zero_lt_one.trans_le Fact.out).ne'
  -- From `j = 1` on, the weighted block norms are the positive constant `2^{-n/p'} ‖Δ₁ δ₀‖_p`.
  have hconst (j : ℕ) : (2 : ℝ) ^ (-(finrank ℝ E * (1 - p.toReal⁻¹)) * (j + 1 : ℕ)) *
      ‖(memBesov_delta_zero φ p).toBesovSpace.block (j + 1)‖ =
        2 ^ (-(finrank ℝ E * (1 - p.toReal⁻¹))) * ‖f 1‖ := by
    rw [hb, φ.rpow_mul_norm_toLp_fourierInv_inhomogeneousLittlewoodPaleySchwartz_succ,
      neg_add_cancel, Real.rpow_zero, one_pow, mul_one]
  intro h
  rw [← tendsto_add_atTop_iff_nat 1] at h
  simp only [hconst] at h
  exact (mul_pos (Real.rpow_pos_of_pos two_pos _) hc).ne' (tendsto_nhds_unique tendsto_const_nhds h)

end TemperedDistribution
