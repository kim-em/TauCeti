/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
import scripts.DocRoles

set_option doc.verso true

/-!
# Tempered distributions vanishing at low frequencies

Let $`\varphi : E \to \mathbb{R}` be a smooth bump function and
$`S_a u = \mathcal{F}^- (\varphi (2^{-a} \cdot) \cdot \mathcal{F} u)` the low-pass truncation at
frequency $`2^a`. The space $`\mathcal{S}'_h` consists of the tempered distributions $`u` with
$`S_a u \to 0` in $`\mathcal{S}'` as $`a \to -\infty`
({forward}`TemperedDistribution.vanishingAtLowFrequencies`). These are exactly the distributions
that are the sum $`\sum_{j \in \mathbb{Z}} P_j u` of their homogeneous Littlewood–Paley blocks
({name}`TemperedDistribution.tendsto_sum_homogeneousLittlewoodPaleyBlock_iff`).

This is the variant of the space $`\mathcal{S}'_h` of Bahouri–Chemin–Danchin defined by convergence
in $`\mathcal{S}'`. Their Definition 1.26 asks for the stronger convergence
$`\|\theta(\lambda D) u\|_{L^\infty} \to 0` as $`\lambda \to \infty` for every test function
$`\theta`, so their space is contained in the one defined here.

A distribution in $`\mathcal{S}'_h` whose Fourier transform vanishes on $`E \setminus \{0\}` is
zero: all its blocks vanish, so it is the sum of zero blocks. Hence $`\mathcal{S}'_h` meets each
class modulo distributions with spectrum at the origin, such as polynomials, at most once
({forward}`TemperedDistribution.eq_of_mem_vanishingAtLowFrequencies`). A constant function, whose
truncations are all equal to itself, does not lie in $`\mathcal{S}'_h`.

## Main declarations

* {forward}`TemperedDistribution.vanishingAtLowFrequencies` (for the bump function
  $`\varphi`): the subspace $`\mathcal{S}'_h` of $`\mathcal{S}'(E, F)`.
* {forward}`TemperedDistribution.mem_vanishingAtLowFrequencies_iff_tendsto_sum`: the elements of
  $`\mathcal{S}'_h` are the sums of their homogeneous blocks.
* {forward}`TemperedDistribution.eq_zero_of_mem_vanishingAtLowFrequencies`: an element of
  $`\mathcal{S}'_h` with spectrum at the origin is zero.
* {forward}`TemperedDistribution.eq_of_forall_homogeneousLittlewoodPaleyBlock_eq`: two elements of
  $`\mathcal{S}'_h` with the same homogeneous blocks are equal.
* {forward}`TemperedDistribution.mem_vanishingAtLowFrequencies_of_isVanishingOn_ball`: a
  distribution whose Fourier transform vanishes near the origin lies in $`\mathcal{S}'_h`; so do the
  blocks $`P_j u`
  ({forward}`TemperedDistribution.homogeneousLittlewoodPaleyBlock_mem_vanishingAtLowFrequencies`).
* {forward}`TemperedDistribution.mem_vanishingAtLowFrequencies_of_tendsto_sum`: a limit of the
  partial sums of the homogeneous blocks of a distribution lies in $`\mathcal{S}'_h`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Definition 1.26
  (the space $`\mathcal{S}'_h` with convergence in $`L^{\infty}`, of which the space here is the
  weaker $`\mathcal{S}'` variant).
-/

public section

open Filter Topology
open FourierTransform Distribution
open scoped SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (F) in
/-- The space $`\mathcal{S}'_h` of tempered distributions *vanishing at low frequencies*: the $`u`
whose low-pass truncations $`\mathcal{F}^- (\varphi (2^{-a} \cdot) \cdot \mathcal{F} u)` tend to
$`0` in $`\mathcal{S}'` as $`a \to -\infty`. This is the $`\mathcal{S}'`-convergence variant of the
space of Bahouri–Chemin–Danchin (Definition 1.26), who ask for convergence in $`L^{\infty}`; it
contains their space. -/
noncomputable def vanishingAtLowFrequencies (φ : ContDiffBump (0 : E)) :
    Submodule ℂ 𝓢'(E, F) where
  carrier := {u | Tendsto
    (fun a : ℤ ↦ fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u) atBot (𝓝 0)}
  add_mem' {u v} hu hv := by
    simpa only [Set.mem_ofPred_eq, map_add, add_zero] using hu.add hv
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using tendsto_const_nhds
  smul_mem' c u hu := by
    simpa only [Set.mem_ofPred_eq, map_smul, smul_zero] using hu.const_smul c

variable (φ : ContDiffBump (0 : E))

/-- Membership in $`\mathcal{S}'_h`: the low-pass truncations tend to $`0` as $`a \to -\infty`. -/
theorem mem_vanishingAtLowFrequencies_iff {u : 𝓢'(E, F)} :
    u ∈ vanishingAtLowFrequencies F φ ↔ Tendsto
      (fun a : ℤ ↦ fourierMultiplierCLM F (fun ξ ↦ (φ (((2 : ℝ) ^ a)⁻¹ • ξ) : ℂ)) u) atBot
        (𝓝 0) :=
  Iff.rfl

/-- A tempered distribution lies in $`\mathcal{S}'_h` exactly when it is the sum
$`\sum_{j \in \mathbb{Z}} P_j u` of its homogeneous blocks, as the limit of the two-sided partial
sums. -/
theorem mem_vanishingAtLowFrequencies_iff_tendsto_sum {u : 𝓢'(E, F)} :
    u ∈ vanishingAtLowFrequencies F φ ↔ Tendsto (fun ab : ℤ × ℤ ↦
      ∑ j ∈ Finset.Ioc ab.1 ab.2, homogeneousLittlewoodPaleyBlock F φ j u)
        (atBot ×ˢ atTop) (𝓝 u) :=
  (tendsto_sum_homogeneousLittlewoodPaleyBlock_iff φ u).symm

/-- *No spectrum at the origin in $`\mathcal{S}'_h`.* An element of $`\mathcal{S}'_h` whose Fourier
transform vanishes on $`E \setminus \{0\}`, such as a polynomial, is zero. -/
theorem eq_zero_of_mem_vanishingAtLowFrequencies {u : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (h : IsVanishingOn (𝓕 u : 𝓢'(E, F)) {0}ᶜ) :
    u = 0 := by
  have hlim := (mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1 hu
  simp only [homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ h,
    Finset.sum_const_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- *Uniqueness of representatives in $`\mathcal{S}'_h`.* Two elements of $`\mathcal{S}'_h` that
differ by a distribution with spectrum at the origin, such as a polynomial, are equal. -/
theorem eq_of_mem_vanishingAtLowFrequencies {u v : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (hv : v ∈ vanishingAtLowFrequencies F φ)
    (h : IsVanishingOn (𝓕 (u - v) : 𝓢'(E, F)) {0}ᶜ) : u = v :=
  sub_eq_zero.1 (eq_zero_of_mem_vanishingAtLowFrequencies φ (sub_mem hu hv) h)

/-- *Distributions without low frequencies lie in $`\mathcal{S}'_h`.* If the Fourier transform of
{lean}`u` vanishes on a ball of positive radius about the origin, then $`u \in \mathcal{S}'_h`: its
low-pass truncations vanish at low enough frequency. -/
theorem mem_vanishingAtLowFrequencies_of_isVanishingOn_ball {u : 𝓢'(E, F)} {r : ℝ} (hr : 0 < r)
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 r)) :
    u ∈ vanishingAtLowFrequencies F φ :=
  (mem_vanishingAtLowFrequencies_iff φ).2
    (tendsto_fourierMultiplierCLM_two_zpow_atBot_of_isVanishingOn_ball φ hr hu)

/-- *The blocks vanish at low frequencies.* For every tempered distribution {lean}`u`,
$`P_j u \in \mathcal{S}'_h`. -/
theorem homogeneousLittlewoodPaleyBlock_mem_vanishingAtLowFrequencies (j : ℤ) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ j u ∈ vanishingAtLowFrequencies F φ :=
  mem_vanishingAtLowFrequencies_of_isVanishingOn_ball φ
    (mul_pos (zpow_pos two_pos (j - 1)) φ.rIn_pos)
    ((isVanishingOn_fourier_homogeneousLittlewoodPaleyBlock φ j u).mono Set.subset_union_left)

/-- *Elements of $`\mathcal{S}'_h` are determined by their blocks.* Two elements of
$`\mathcal{S}'_h` with the same homogeneous blocks $`P_j`, $`j \in \mathbb{Z}`, are equal, since
each is the sum of its blocks. -/
theorem eq_of_forall_homogeneousLittlewoodPaleyBlock_eq {u v : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (hv : v ∈ vanishingAtLowFrequencies F φ)
    (h : ∀ j, homogeneousLittlewoodPaleyBlock F φ j u = homogeneousLittlewoodPaleyBlock F φ j v) :
    u = v := by
  have hu' := (mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1 hu
  simp only [h] at hu'
  exact tendsto_nhds_unique hu' ((mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1 hv)

/-- *Sums of blocks lie in $`\mathcal{S}'_h`.* If the two-sided partial sums
$`\sum_{a < j \le b} P_j u` converge to {lean}`v`, then $`v \in \mathcal{S}'_h`: {lean}`v` has the
same blocks as {lean}`u`, so it is the sum of its own blocks. -/
theorem mem_vanishingAtLowFrequencies_of_tendsto_sum {u v : 𝓢'(E, F)}
    (h : Tendsto (fun ab : ℤ × ℤ ↦
      ∑ j ∈ Finset.Ioc ab.1 ab.2, homogeneousLittlewoodPaleyBlock F φ j u)
        (atBot ×ˢ atTop) (𝓝 v)) :
    v ∈ vanishingAtLowFrequencies F φ := by
  have hb := homogeneousLittlewoodPaleyBlock_eq_of_isVanishingOn_fourier_sub φ
    (isVanishingOn_fourier_sub_of_tendsto_sum_homogeneousLittlewoodPaleyBlock φ h)
  rw [mem_vanishingAtLowFrequencies_iff_tendsto_sum]
  simpa only [hb] using h

end TemperedDistribution
