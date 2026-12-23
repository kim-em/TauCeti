/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Homogeneous
public import TauCeti.Analysis.Distribution.TemperedDistribution.VanishingAtLowFrequencies
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import scripts.DocRoles

set_option doc.verso true

/-!
# Riesz derivatives of the homogeneous Littlewood–Paley blocks

Let $`\varphi` be a bump function on a finite-dimensional real inner product space $`E`, with
homogeneous Littlewood–Paley cutoffs $`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)`,
$`j \in \mathbb{Z}`, and blocks $`P_j u = \mathcal{F}^- (\psi_j \cdot \mathcal{F} u)`
({name}`TemperedDistribution.homogeneousLittlewoodPaleyBlock`). The Riesz derivative
$`|D|^s = (-\Delta)^{s/2}` of real order $`s` is the Fourier multiplier by $`(2\pi\|\xi\|)^s`, which
is not smooth at the origin unless $`s` is an even natural number, so it does not act on all
tempered distributions. Its composition with a block does: the symbol

$`(2\pi\|\xi\|)^s \psi_j \xi`

is a Schwartz function: the Riesz symbol is smooth away from the origin
({name}`TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow`) and $`\psi_j` vanishes near it, so the
product is the Littlewood–Paley piece {name}`ContDiffBump.littlewoodPaleyPiece` of the Riesz symbol.
The resulting operator $`|D|^s P_j` on $`\mathcal{S}'(E, F)` is
{forward}`TemperedDistribution.rieszDerivBlock`, applied to $`F`, $`\varphi`, $`s` and $`j`.
These operators are how the realised homogeneous Sobolev spaces $`\dot W^{s,p}` are defined
({name (scope := "TauCeti.Analysis.Sobolev.Homogeneous.Realized")}`TauCeti.HomogeneousSobolevSpace`):
a distribution $`u` vanishing at low frequencies has Riesz derivative $`g` when
$`P_j g = |D|^s P_j u` for every $`j`.

On the Fourier side the symbols multiply, and
$`(2\pi\|\xi\|)^t (2\pi\|\xi\|)^s = (2\pi\|\xi\|)^{s + t}` off the origin, where the cutoffs vanish
anyway. So $`|D|^t P_i (|D|^s P_j u) = |D|^{s + t} P_i (P_j u)`
({forward}`TemperedDistribution.rieszDerivBlock_rieszDerivBlock`). In particular $`|D|^{-s} P_i`
undoes $`|D|^s P_j` up to the blocks $`P_i P_j`, and a distribution vanishing at low frequencies is
determined by its Riesz derivative blocks of any one order
({forward}`TemperedDistribution.eq_of_forall_rieszDerivBlock_eq`).

## Main declarations

* {forward}`TemperedDistribution.rieszDerivBlock` (applied to $`F`, $`\varphi`, $`s` and $`j`):
  the operator $`|D|^s P_j` on $`\mathcal{S}'(E, F)`.
* {forward}`TemperedDistribution.rieszDerivBlock_zero_left`: $`|D|^0 P_j = P_j`.
* {forward}`TemperedDistribution.rieszDerivBlock_rieszDerivBlock`:
  $`|D|^t P_i (|D|^s P_j u) = |D|^{s + t} P_i (P_j u)`.
* {forward}`TemperedDistribution.rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm`: $`|D|^s P_i`
  commutes with the blocks $`P_j`.
* {forward}`TemperedDistribution.rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq`:
  $`|D|^s P_i (P_j u) = |D|^s P_j (P_i u)`.
* {forward}`TemperedDistribution.rieszDerivBlock_mem_vanishingAtLowFrequencies`:
  $`|D|^s P_j u \in \mathcal{S}'_h`.
* {forward}`TemperedDistribution.exists_rieszDerivBlock_eq_and_norm_le`: $`|D|^s P_j` is bounded on
  every $`L^p`, $`1 \le p \le \infty`, with norm at most $`C 2^{js}`.
* {forward}`TemperedDistribution.eq_of_forall_rieszDerivBlock_eq`: two distributions vanishing at
  low frequencies with the same blocks $`|D|^s P_j`, $`j \in \mathbb{Z}`, are equal.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2
  (the homogeneous Littlewood–Paley decomposition).
-/

public section

open FourierTransform Distribution
open scoped SchwartzMap ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (F) in
/-- The *Riesz derivative of a homogeneous block*,
$`|D|^s P_j u = \mathcal{F}^- ((2\pi\|\xi\|)^s \psi_j \cdot \mathcal{F} u)`: the Fourier multiplier
by the Riesz symbol $`(2\pi\|\xi\|)^s` of order $`s \in \mathbb{R}` times the dyadic cutoff
$`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)`. The product is a smooth compactly
supported symbol, so $`|D|^s P_j` acts on every tempered distribution. -/
noncomputable def rieszDerivBlock (φ : ContDiffBump (0 : E)) (s : ℝ) (j : ℤ) :
    𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F
    (φ.littlewoodPaleyPiece (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow s) j)

variable (φ : ContDiffBump (0 : E))

/-- {name}`TemperedDistribution.rieszDerivBlock` is the Fourier multiplier by the Littlewood–Paley
piece of the Riesz symbol $`(2\pi\|\xi\|)^s`. -/
theorem rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece (s : ℝ) (j : ℤ) :
    rieszDerivBlock F φ s j = fourierMultiplierCLM F
      (φ.littlewoodPaleyPiece (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow s) j) :=
  (rfl)

/-- Unfolding {name}`TemperedDistribution.rieszDerivBlock`. -/
theorem rieszDerivBlock_eq_fourierMultiplierCLM (s : ℝ) (j : ℤ) :
    rieszDerivBlock F φ s j = fourierMultiplierCLM F
      fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley j ξ : ℝ) : ℂ) := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece, φ.coe_littlewoodPaleyPiece]
  congr 1
  funext ξ
  rw [Complex.real_smul, ← Complex.ofReal_mul, mul_comm]

/-- At order $`0` the Riesz derivative of a block is the block itself: $`|D|^0 P_j = P_j`. -/
@[simp]
theorem rieszDerivBlock_zero_left (j : ℤ) :
    rieszDerivBlock F φ 0 j = homogeneousLittlewoodPaleyBlock F φ j := by
  simp [rieszDerivBlock_eq_fourierMultiplierCLM,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]

/-- *Composition of Riesz derivatives of blocks.* The orders add and the blocks multiply:
$`|D|^t P_i (|D|^s P_j u) = |D|^{s + t} P_i (P_j u)`. -/
theorem rieszDerivBlock_rieszDerivBlock (s t : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ t i (rieszDerivBlock F φ s j u) =
      rieszDerivBlock F φ (s + t) i (homogeneousLittlewoodPaleyBlock F φ j u) := by
  simp only [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (SchwartzMap.hasTemperateGrowth _)
      (SchwartzMap.hasTemperateGrowth _),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (SchwartzMap.hasTemperateGrowth _)]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, φ.littlewoodPaleyPiece_apply, Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  linear_combination φ.rpow_mul_littlewoodPaley_mul_rpow_mul_littlewoodPaley s t i j ξ

/-- *$`|D|^{-s}` undoes $`|D|^s` on blocks:* $`|D|^{-s} P_i (|D|^s P_j u) = P_i (P_j u)`. -/
theorem rieszDerivBlock_neg_rieszDerivBlock (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ (-s) i (rieszDerivBlock F φ s j u) =
      homogeneousLittlewoodPaleyBlock F φ i (homogeneousLittlewoodPaleyBlock F φ j u) := by
  rw [rieszDerivBlock_rieszDerivBlock, add_neg_cancel, rieszDerivBlock_zero_left]

/-- The Riesz derivatives of blocks commute with the blocks:
$`|D|^s P_i (P_j u) = P_j (|D|^s P_i u)`. -/
theorem rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ j u) =
      homogeneousLittlewoodPaleyBlock F φ j (rieszDerivBlock F φ s i u) := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j)
      (SchwartzMap.hasTemperateGrowth _),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (SchwartzMap.hasTemperateGrowth _)
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j), mul_comm]

/-- *The block weight can be moved between the indices:* $`|D|^s P_i (P_j u) = |D|^s P_j (P_i u)`,
both being the Fourier multiplier by $`(2\pi\|\xi\|)^s \psi_i \xi \psi_j \xi`. -/
theorem rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq (s : ℝ) (i j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s i (homogeneousLittlewoodPaleyBlock F φ j u) =
      rieszDerivBlock F φ s j (homogeneousLittlewoodPaleyBlock F φ i u) := by
  simp only [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) (SchwartzMap.hasTemperateGrowth _),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley i)
      (SchwartzMap.hasTemperateGrowth _)]
  congr 2
  funext ξ
  simp only [Pi.mul_apply, φ.littlewoodPaleyPiece_apply, Complex.real_smul]
  ring

/-- *The Riesz derivatives of blocks vanish at low frequencies.* For every tempered distribution
{lean}`u`, $`|D|^s P_j u \in \mathcal{S}'_h`. -/
theorem rieszDerivBlock_mem_vanishingAtLowFrequencies (s : ℝ) (j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s j u ∈ vanishingAtLowFrequencies F φ := by
  rw [rieszDerivBlock_eq_fourierMultiplierCLM]
  refine mem_vanishingAtLowFrequencies_of_isVanishingOn_ball φ
    (mul_pos (zpow_pos two_pos (j - 1)) φ.rIn_pos)
    (isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u)
  rw [Metric.mem_ball, dist_zero_right] at hξ
  rw [φ.littlewoodPaley_eq_zero_of_norm_le hξ.le, mul_zero, Complex.ofReal_zero]

section Lp

open MeasureTheory

variable [CompleteSpace F]

/-- *The Riesz derivatives of the blocks are bounded on $`L^p`.* There is $`C`, depending only on
{lean}`φ` and {lean}`s`, such that for every $`1 \le p \le \infty`, every $`j \in \mathbb{Z}` and
every $`f \in L^p`, $`|D|^s P_j f` is an $`L^p` function with
$`\||D|^s P_j f\|_p \le C 2^{js} \|f\|_p`. Its kernel is $`2^{js}` times the $`L^1`-normalised
dilate of the kernel of $`|D|^s P_0`, so one can take
$`C = \|\mathcal{F}^{-1}((2\pi\|\cdot\|)^s \psi_0)\|_1`. -/
theorem exists_rieszDerivBlock_eq_and_norm_le (s : ℝ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        rieszDerivBlock F φ s j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * 2 ^ (s * j) * ‖f‖ := by
  set m : E → ℂ := fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s * φ.littlewoodPaley 0 ξ : ℝ) : ℂ)
  refine ⟨∫ x, ‖𝓕⁻ m x‖, fun {p} _ j f ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le
    (φ.littlewoodPaleyPiece (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow s) j) f
  rw [← rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece] at hg
  refine ⟨g, hg, hgf.trans_eq ?_⟩
  rw [φ.coe_littlewoodPaleyPiece]
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  -- The symbol at scale `2^j` is `(2^j)^s` times the dilate of the symbol `m` at scale `1`.
  have hsymb : (fun ξ ↦ φ.littlewoodPaley j ξ • (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ)) =
      ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) • fun ξ ↦ m (((2 : ℝ) ^ j)⁻¹ • ξ) := by
    funext ξ
    have h := congrArg ((↑) : ℝ → ℂ)
      (φ.rpow_mul_littlewoodPaley_eq_rpow_mul_littlewoodPaley_zero s j ξ)
    simp only [m, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast at h ⊢
    linear_combination h
  rw [hsymb, Real.fourierInv_const_smul]
  simp only [Pi.smul_apply, norm_smul, integral_const_mul]
  rw [TauCeti.integral_norm_fourierInv_comp_smul m (inv_ne_zero h2.ne'),
    ← Real.rpow_intCast_mul zero_le_two, mul_comm (j : ℝ) s, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  ring

end Lp

/-- *A distribution in $`\mathcal{S}'_h` with vanishing Riesz derivative blocks is zero.* If
$`u \in \mathcal{S}'_h` and $`|D|^s P_j u = 0` for every $`j \in \mathbb{Z}`, then $`u = 0`. -/
theorem eq_zero_of_forall_rieszDerivBlock_eq_zero {u : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) {s : ℝ} (h : ∀ j, rieszDerivBlock F φ s j u = 0) :
    u = 0 := by
  obtain ⟨L, hL⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_sum_Ico (F := F) φ φ
  refine eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ hu (zero_mem _) fun i ↦ ?_
  -- Each block `Pᵢ u = ∑ⱼ Pᵢ Pⱼ u = ∑ⱼ |D|^{-s} Pᵢ (|D|^s Pⱼ u)` vanishes.
  rw [map_zero, hL i u]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← rieszDerivBlock_neg_rieszDerivBlock φ s, h j, map_zero]

/-- *A distribution in $`\mathcal{S}'_h` is determined by its Riesz derivative blocks.* If
$`u, v \in \mathcal{S}'_h` and $`|D|^s P_j u = |D|^s P_j v` for every $`j \in \mathbb{Z}`, then
$`u = v`. -/
theorem eq_of_forall_rieszDerivBlock_eq {u v : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (hv : v ∈ vanishingAtLowFrequencies F φ) {s : ℝ}
    (h : ∀ j, rieszDerivBlock F φ s j u = rieszDerivBlock F φ s j v) : u = v :=
  sub_eq_zero.1 <| eq_zero_of_forall_rieszDerivBlock_eq_zero φ (sub_mem hu hv) fun j ↦ by
    rw [map_sub, h j, sub_self]

end TemperedDistribution
