/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional

set_option doc.verso true

/-!
# Littlewood–Paley reconstruction in $`L^2`

The partial sums of the inhomogeneous Littlewood–Paley blocks converge to the identity in
$`L^2`. The homogeneous blocks have the same limit on a nontrivial space, since their symbols
sum to one off the origin and the origin has measure zero. On the zero-dimensional space every
homogeneous block vanishes.

Both reconstruction theorems apply
{name}`MeasureTheory.Lp.tendsto_sum_fourierMultiplierCLM_of_tendsto` to the telescoping sums of the
cutoff symbols. Lower semicontinuity then bounds the $`L^r` norm of a bounded operator applied to a
function by the sum of the $`L^r` norms of its images of the homogeneous blocks for
$`1 \le r \le \infty`.
-/

public section

open scoped ENNReal Topology
open MeasureTheory Filter

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- *Littlewood–Paley reconstruction in $`L^2`.* The partial sums $`\sum_{j < N} \Delta_j f` of the
Littlewood–Paley blocks of $`f \in L^2(V, F)` converge to {lean}`f` in $`L^2`. Each symbol enters as
any element of $`L^{\infty}` almost everywhere equal to the piece $`\psi_j` of the inhomogeneous
partition. -/
theorem tendsto_sum_fourierMultiplierCLM_inhomogeneousLittlewoodPaley
    (φ : ContDiffBump (0 : V)) {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, fourierMultiplierCLM F (m j) f) atTop (𝓝 f) := by
  -- The partial sums of the symbols are `∑_{j < N} ψⱼ = φ (2^{1-N} ·)`, with values in `[0, 1]`,
  -- and tend to `1` at every frequency.
  refine tendsto_sum_fourierMultiplierCLM_of_tendsto hm _ (C := 1) (fun N ξ ↦ ?_)
    (.of_forall fun ξ ↦ ?_) f
  · rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    rcases N with _ | N
    · simp
    · rw [φ.sum_inhomogeneousLittlewoodPaley_range, abs_of_nonneg φ.nonneg]
      exact φ.le_one
  · simpa only [Function.comp_def, Complex.ofReal_sum, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp
        (φ.hasSum_inhomogeneousLittlewoodPaley ξ).tendsto_sum_nat

end MeasureTheory.Lp

namespace ContDiffBump

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- On the zero space every homogeneous Littlewood–Paley cutoff $`\psi_j` vanishes, and so does the
block $`P_j`: the $`L^2` Fourier multiplier with any symbol in $`L^{\infty}` almost everywhere equal
to $`\psi_j` is $`0`. -/
theorem fourierMultiplierCLM_littlewoodPaley_eq_zero [Subsingleton V] {φ : ContDiffBump (0 : V)}
    {j : ℤ} {m : Lp ℂ ∞ (volume : Measure V)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    Lp.fourierMultiplierCLM F m = 0 := by
  rw [Lp.fourierMultiplierCLM_of_ae_eq_const (F := F) (c := 0)]
  · exact zero_smul ℂ (ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure V)))
  filter_upwards [hm] with ξ h
  rw [h, Subsingleton.elim ξ 0, φ.littlewoodPaley_apply_zero, Complex.ofReal_zero]

/-- *Homogeneous Littlewood–Paley reconstruction in $`L^2`.* On a nontrivial space, the partial sums
$`\sum_{-N < j \le N} P_j f` of the homogeneous Littlewood–Paley blocks of $`f \in L^2(V, F)`
converge to {lean}`f` in $`L^2`. Each symbol enters as any element of $`L^{\infty}` almost
everywhere equal to $`\psi_j`. The cutoffs sum to $`1` only away from the origin, a null set on a
nontrivial space; on the zero space every block vanishes. -/
theorem tendsto_sum_fourierMultiplierCLM_littlewoodPaley [Nontrivial V]
    (φ : ContDiffBump (0 : V)) {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ioc (-(N : ℤ)) N, Lp.fourierMultiplierCLM F (m j) f)
      atTop (𝓝 f) := by
  -- The partial sums of the symbols telescope to `φ (2^{-N} ·) - φ (2^N ·)`, with values in
  -- `[-1, 1]`, and tend to `1` away from the origin, which is a null set.
  refine Lp.tendsto_sum_fourierMultiplierCLM_of_tendsto hm _ (C := 1) (fun N ξ ↦ ?_) ?_ f
  · rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      φ.sum_littlewoodPaley_Ioc (by omega)]
    exact abs_sub_le_of_nonneg_of_le φ.nonneg φ.le_one φ.nonneg φ.le_one
  · filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    simpa only [Function.comp_def, Complex.ofReal_sum, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp
        ((φ.hasSum_littlewoodPaley hξ).comp (Finset.tendsto_Ioc_neg (R := ℤ)))

/-- *The $`L^r` norm is at most the sum of the $`L^r` norms of the blocks.* On a nontrivial space,
for a bounded operator {lean}`A` on $`L^2(V, F)`, every $`f \in L^2` and every
$`1 \le r \le \infty`, $`\|A f\|_r \le \sum_j \|A P_j f\|_r`, where $`P_j` is the $`L^2` Fourier
multiplier with symbol $`\psi_j`: the partial sums of the blocks converge to {lean}`f` in $`L^2`,
and the $`L^r` seminorm is lower semicontinuous on $`L^2`. Neither side is assumed finite. -/
theorem eLpNorm_apply_le_tsum_eLpNorm_apply_fourierMultiplierCLM [Nontrivial V]
    (φ : ContDiffBump (0 : V)) {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (A : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
    (f : Lp F 2 (volume : Measure V)) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (A f) r volume ≤ ∑' j, eLpNorm (A (Lp.fourierMultiplierCLM F (m j) f)) r volume := by
  by_contra! h
  have hlim := (A.continuous.tendsto f).comp
    (φ.tendsto_sum_fourierMultiplierCLM_littlewoodPaley hm f)
  obtain ⟨N, hN⟩ := (hlim.eventually (TauCeti.lowerSemicontinuous_eLpNorm_Lp
    (Measure.AbsolutelyContinuous.refl volume) r (A f) _ h)).exists
  rw [Function.comp_apply, map_sum] at hN
  dsimp only at hN
  rw [eLpNorm_congr_ae (Lp.coeFn_finsetSum _ _)] at hN
  exact (hN.trans_le ((eLpNorm_sum_le hr).trans (sum_le_tsum _))).false

end ContDiffBump
