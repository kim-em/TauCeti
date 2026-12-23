/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.SumSqBounds
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.SquareSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The optimal constants of the $`L^2` Littlewood–Paley inequality

Let $`\varphi` be a bump function on a finite-dimensional real inner product space $`V`, and let
$`P_j` be the $`L^2` Fourier multipliers whose symbols are the homogeneous Littlewood–Paley cutoffs
$`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)`, $`j \in \mathbb{Z}`, or the pieces
$`\psi_0 = \varphi, \psi_1, \psi_2, \ldots` of the inhomogeneous partition. By Plancherel's theorem
the square function of $`f \in L^2(V, F)` has squared norm

$`\sum_j \|P_j f\|_2^2 = \int \left(\sum_j \psi_j(\xi)^2\right) \|\mathcal{F} f(\xi)\|^2 \, d\xi`

({forward}`ContDiffBump.hasSum_norm_fourierMultiplierCLM_littlewoodPaley_sq`,
{forward}`ContDiffBump.hasSum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq`).

When $`r_{\mathrm{out}} \le 2 r_{\mathrm{in}}` for the radii {name}`ContDiffBump.rOut` and
{name}`ContDiffBump.rIn` of $`\varphi`, as for a bump equal to $`1` on the unit ball and supported
in the ball of radius $`2`, the sum of squares $`\sum_j \psi_j(\xi)^2` lies between $`1/2` and $`1`,
away from the origin for the homogeneous cutoffs and everywhere for the inhomogeneous partition, and
takes both values, at points where it is continuous
({name}`ContDiffBump.inv_two_le_sumSqLittlewoodPaley`,
{name}`ContDiffBump.sumSqLittlewoodPaley_le_one`). So if $`V` and the Hilbert space $`F` are both
nonzero,

$`\|f\|_2^2 / 2 \le \sum_j \|P_j f\|_2^2 \le \|f\|_2^2`

for all $`f \in L^2(V, F)`, and neither constant can be improved: $`1/2` is the greatest lower
constant and $`1` the least upper constant, for both partitions
({forward}`ContDiffBump.isGreatest_mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_littlewoodPaley_sq`,
{forward}`ContDiffBump.isLeast_tsum_norm_fourierMultiplierCLM_littlewoodPaley_sq_le_mul_norm_sq` and
their inhomogeneous versions). Since $`1/2 < 1`, the identity $`\sum_j \|P_j f\|_2^2 = \|f\|_2^2`
fails for some $`f`: the cutoffs sum to $`1`, but their squares do not.

The same holds for the pointwise square function $`S f = \left(\sum_j \|P_j f\|^2\right)^{1/2}`, the
function whose $`L^p` norm the Littlewood–Paley inequality of
{module -checked}`TauCeti.Analysis.Fourier.LittlewoodPaley` controls. By Tonelli's theorem
$`\|S f\|_2^2 = \sum_j \|P_j f\|_2^2` ({name}`MeasureTheory.Lp.eLpNorm_two_tsum_eNorm_sq_rpow`), so
$`\|S f\|_2^2 = \int \left(\sum_j \psi_j(\xi)^2\right) \|\mathcal{F} f(\xi)\|^2 \, d\xi`
({forward}`ContDiffBump.eLpNorm_two_tsum_eNorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow` and its
inhomogeneous version), and $`\|f\|_2^2 / 2 \le \|S f\|_2^2 \le \|f\|_2^2` with optimal constants:
on the $`L^2` norms themselves the optimal constants are $`1/\sqrt{2}` and $`1`
({forward}`ContDiffBump.isGreatest_mul_norm_sq_le_toReal_eLpNorm_tsum_eNorm_littlewoodPaley_sq_rpow_sq`,
{forward}`ContDiffBump.isLeast_toReal_eLpNorm_tsum_eNorm_littlewoodPaley_sq_rpow_sq_le_mul_norm_sq`
and their inhomogeneous versions).

## References

* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Section 6.1.
* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2.
-/

public section

open MeasureTheory Filter
open scoped FourierTransform ENNReal

namespace ContDiffBump

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] (φ : ContDiffBump (0 : V))

/-! ### The homogeneous partition -/

omit [MeasurableSpace V] [BorelSpace V] in
/-- The squared moduli of the cutoffs $`\psi_j`, as complex symbols, sum to
$`\Psi = \sum_j \psi_j^2`. -/
private theorem hasSum_norm_ofReal_littlewoodPaley_sq (ξ : V) :
    HasSum (fun j ↦ ‖(φ.littlewoodPaley j ξ : ℂ)‖ ^ 2) (φ.sumSqLittlewoodPaley ξ) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using φ.hasSum_sq_littlewoodPaley ξ

/-- *Plancherel's identity for the homogeneous Littlewood–Paley blocks.* For every
$`f \in L^2(V, F)`, $`\sum_j \|P_j f\|_2^2 = \int \Psi(\xi) \|\mathcal{F} f(\xi)\|^2 \, d\xi`, where
$`\Psi = \sum_j \psi_j^2` is the sum of squares of the cutoffs and $`P_j` is the $`L^2` Fourier
multiplier with any symbol in $`L^{\infty}` almost everywhere equal to $`\psi_j`. -/
theorem hasSum_norm_fourierMultiplierCLM_littlewoodPaley_sq
    {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    HasSum (fun j ↦ ‖Lp.fourierMultiplierCLM F (m j) f‖ ^ 2)
      (∫ ξ, φ.sumSqLittlewoodPaley ξ * ‖(𝓕 f : Lp F 2 (volume : Measure V)) ξ‖ ^ 2) := by
  -- `Ψ` is bounded, since its finite partial sums are.
  obtain ⟨L, hL⟩ := φ.exists_sum_sq_littlewoodPaley_le
  exact Lp.hasSum_norm_fourierMultiplierCLM_sq (C := L) hm
    (.of_forall φ.hasSum_norm_ofReal_littlewoodPaley_sq) (.of_forall fun ξ ↦
      (φ.hasSum_sq_littlewoodPaley ξ).tsum_eq ▸
        Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ hL s ξ) f

/-- *The optimal lower constant of the $`L^2` Littlewood–Paley inequality is $`1/2`.* If
{lean}`φ.rOut ≤ 2 * φ.rIn`, then $`\|f\|_2^2 / 2 \le \sum_j \|P_j f\|_2^2` for every
$`f \in L^2(V, F)`, and no larger constant works. Here $`P_j` is the $`L^2` Fourier multiplier with
any symbol in $`L^{\infty}` almost everywhere equal to the homogeneous cutoff $`\psi_j`. -/
theorem isGreatest_mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_littlewoodPaley_sq
    [Nontrivial V] [Nontrivial F] (hφ : φ.rOut ≤ 2 * φ.rIn) {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    IsGreatest {c : ℝ | ∀ f : Lp F 2 (volume : Measure V),
      c * ‖f‖ ^ 2 ≤ ∑' j, ‖Lp.fourierMultiplierCLM F (m j) f‖ ^ 2} 2⁻¹ := by
  have hS := Filter.Eventually.of_forall (f := ae (volume : Measure V))
    φ.hasSum_norm_ofReal_littlewoodPaley_sq
  have hSC := Filter.Eventually.of_forall (f := ae (volume : Measure V))
    (φ.sumSqLittlewoodPaley_le_one hφ)
  -- On a nontrivial space the origin is a null set, off which `1/2 ≤ Ψ`.
  have hΨ₀ : ∀ᵐ ξ ∂(volume : Measure V), 2⁻¹ ≤ φ.sumSqLittlewoodPaley ξ :=
    (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : V))).mono fun ξ hξ ↦
      φ.inv_two_le_sumSqLittlewoodPaley hφ hξ
  refine ⟨fun f ↦ Lp.mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_sq hm hS hSC hΨ₀ f,
    fun c hc ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀, hΨ⟩ := φ.exists_rIn_lt_norm_and_sumSqLittlewoodPaley_eq_inv_two hφ
  have hξ₀' : ξ₀ ≠ 0 := norm_pos_iff.1 (φ.rIn_pos.trans hξ₀)
  rw [← hΨ]
  exact Lp.le_of_forall_mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_sq hm hS hSC
    (φ.contDiffAt_sumSqLittlewoodPaley (n := 0) hξ₀').continuousAt hc

/-- *The optimal upper constant of the $`L^2` Littlewood–Paley inequality is $`1`.* If
{lean}`φ.rOut ≤ 2 * φ.rIn`, then $`\sum_j \|P_j f\|_2^2 \le \|f\|_2^2` for every $`f \in L^2(V, F)`,
and no smaller constant works. Here $`P_j` is the $`L^2` Fourier multiplier with any symbol in
$`L^{\infty}` almost everywhere equal to the homogeneous cutoff $`\psi_j`. -/
theorem isLeast_tsum_norm_fourierMultiplierCLM_littlewoodPaley_sq_le_mul_norm_sq
    [Nontrivial V] [Nontrivial F] (hφ : φ.rOut ≤ 2 * φ.rIn) {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    IsLeast {C : ℝ | ∀ f : Lp F 2 (volume : Measure V),
      ∑' j, ‖Lp.fourierMultiplierCLM F (m j) f‖ ^ 2 ≤ C * ‖f‖ ^ 2} 1 := by
  have hS := Filter.Eventually.of_forall (f := ae (volume : Measure V))
    φ.hasSum_norm_ofReal_littlewoodPaley_sq
  have hSC := Filter.Eventually.of_forall (f := ae (volume : Measure V))
    (φ.sumSqLittlewoodPaley_le_one hφ)
  refine ⟨Lp.tsum_norm_fourierMultiplierCLM_sq_le_mul_norm_sq hm hS hSC, fun C hC ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀⟩ := exists_norm_eq V φ.rIn_pos.le
  have hξ₀' : ξ₀ ≠ 0 := norm_pos_iff.1 (hξ₀ ▸ φ.rIn_pos)
  rw [← φ.sumSqLittlewoodPaley_eq_one_of_norm_eq hφ (j := 0) (by rw [hξ₀, zpow_zero, one_mul])]
  exact Lp.le_of_forall_tsum_norm_fourierMultiplierCLM_sq_le_mul_norm_sq hm hS hSC
    (φ.contDiffAt_sumSqLittlewoodPaley (n := 0) hξ₀').continuousAt hC

/-! ### The inhomogeneous partition -/

omit [MeasurableSpace V] [BorelSpace V] in
/-- The squared moduli of the pieces of the inhomogeneous partition, as complex symbols, sum to
$`\sum_j \psi_j^2`. -/
private theorem hasSum_norm_ofReal_inhomogeneousLittlewoodPaley_sq (ξ : V) :
    HasSum (fun j ↦ ‖(φ.inhomogeneousLittlewoodPaley j ξ : ℂ)‖ ^ 2)
      (∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (φ.summable_inhomogeneousLittlewoodPaley_sq ξ).hasSum

/-- *Plancherel's identity for the inhomogeneous Littlewood–Paley blocks.* For every
$`f \in L^2(V, F)`,
$`\sum_j \|P_j f\|_2^2 = \int \left(\sum_j \psi_j(\xi)^2\right) \|\mathcal{F} f(\xi)\|^2 \, d\xi`,
where $`\psi_j` are the pieces of the inhomogeneous partition and $`P_j` is the $`L^2` Fourier
multiplier with any symbol in $`L^{\infty}` almost everywhere equal to $`\psi_j`. -/
theorem hasSum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq
    {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    HasSum (fun j ↦ ‖Lp.fourierMultiplierCLM F (m j) f‖ ^ 2)
      (∫ ξ, (∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure V)) ξ‖ ^ 2) := by
  obtain ⟨L, hL⟩ := φ.exists_tsum_inhomogeneousLittlewoodPaley_sq_le
  exact Lp.hasSum_norm_fourierMultiplierCLM_sq hm
    (.of_forall φ.hasSum_norm_ofReal_inhomogeneousLittlewoodPaley_sq) (.of_forall hL) f

/-- *The optimal lower constant of the inhomogeneous $`L^2` Littlewood–Paley inequality is $`1/2`.*
If {lean}`φ.rOut ≤ 2 * φ.rIn`, then $`\|f\|_2^2 / 2 \le \sum_j \|P_j f\|_2^2` for every
$`f \in L^2(V, F)`, and no larger constant works. Here $`P_j` is the $`L^2` Fourier multiplier with
any symbol in $`L^{\infty}` almost everywhere equal to the piece $`\psi_j` of the inhomogeneous
partition. -/
theorem isGreatest_mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq
    [Nontrivial V] [Nontrivial F] (hφ : φ.rOut ≤ 2 * φ.rIn) {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :
    IsGreatest {c : ℝ | ∀ f : Lp F 2 (volume : Measure V),
      c * ‖f‖ ^ 2 ≤ ∑' j, ‖Lp.fourierMultiplierCLM F (m j) f‖ ^ 2} 2⁻¹ := by
  have hS := Filter.Eventually.of_forall (f := ae (volume : Measure V))
    φ.hasSum_norm_ofReal_inhomogeneousLittlewoodPaley_sq
  have hSC := Filter.Eventually.of_forall (f := ae (volume : Measure V))
    (φ.tsum_inhomogeneousLittlewoodPaley_sq_le_one hφ)
  refine ⟨fun f ↦ Lp.mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_sq hm hS hSC
    (.of_forall (φ.inv_two_le_tsum_inhomogeneousLittlewoodPaley_sq hφ)) f, fun c hc ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀, hΨ⟩ := φ.exists_rIn_lt_norm_and_sumSqLittlewoodPaley_eq_inv_two hφ
  -- Outside the closed ball of radius `φ.rIn` the sum of squares is `Ψ`, smooth away from `0`.
  have hcont : ContinuousAt (fun ξ ↦ ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2) ξ₀ := by
    refine (φ.contDiffAt_sumSqLittlewoodPaley (n := 0)
      (norm_pos_iff.1 (φ.rIn_pos.trans hξ₀))).continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ₀] with ξ hξ
    exact (φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_sumSqLittlewoodPaley hφ hξ.le).symm
  rw [← hΨ, ← φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_sumSqLittlewoodPaley hφ hξ₀.le]
  exact Lp.le_of_forall_mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_sq hm hS hSC hcont hc

/-- *The optimal upper constant of the inhomogeneous $`L^2` Littlewood–Paley inequality is $`1`.* If
{lean}`φ.rOut ≤ 2 * φ.rIn`, then $`\sum_j \|P_j f\|_2^2 \le \|f\|_2^2` for every $`f \in L^2(V, F)`,
and no smaller constant works. Here $`P_j` is the $`L^2` Fourier multiplier with any symbol in
$`L^{\infty}` almost everywhere equal to the piece $`\psi_j` of the inhomogeneous partition. -/
theorem isLeast_tsum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq_le_mul_norm_sq
    [Nontrivial F] (hφ : φ.rOut ≤ 2 * φ.rIn) {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :
    IsLeast {C : ℝ | ∀ f : Lp F 2 (volume : Measure V),
      ∑' j, ‖Lp.fourierMultiplierCLM F (m j) f‖ ^ 2 ≤ C * ‖f‖ ^ 2} 1 := by
  have hS := Filter.Eventually.of_forall (f := ae (volume : Measure V))
    φ.hasSum_norm_ofReal_inhomogeneousLittlewoodPaley_sq
  have hSC := Filter.Eventually.of_forall (f := ae (volume : Measure V))
    (φ.tsum_inhomogeneousLittlewoodPaley_sq_le_one hφ)
  refine ⟨Lp.tsum_norm_fourierMultiplierCLM_sq_le_mul_norm_sq hm hS hSC, fun C hC ↦ ?_⟩
  -- On the open ball of radius `φ.rIn` the sum of squares is constantly `1`.
  have hcont : ContinuousAt (fun ξ ↦ ∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2) 0 := by
    refine (continuousAt_const : ContinuousAt (fun _ : V ↦ (1 : ℝ)) 0).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : V) φ.rIn_pos] with ξ hξ
    exact (φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_one
      (mem_ball_zero_iff.1 hξ).le).symm
  rw [← φ.tsum_inhomogeneousLittlewoodPaley_sq_eq_one (ξ := 0) (by simpa using φ.rIn_pos.le)]
  exact Lp.le_of_forall_tsum_norm_fourierMultiplierCLM_sq_le_mul_norm_sq hm hS hSC hcont hC

/-! ### The pointwise square function -/

/-- *Plancherel's identity for the homogeneous Littlewood–Paley square function.* The pointwise
square function $`S f = \left(\sum_j \|P_j f\|^2\right)^{1/2}` of $`f \in L^2(V, F)` has
$`\|S f\|_2 = \left(\int \Psi(\xi) \|\mathcal{F} f(\xi)\|^2 \, d\xi\right)^{1/2}`, where
$`\Psi = \sum_j \psi_j^2` is the sum of squares of the homogeneous cutoffs and $`P_j` is the $`L^2`
Fourier multiplier with any symbol in $`L^{\infty}` almost everywhere equal to $`\psi_j`. In
particular $`S f \in L^2`. -/
theorem eLpNorm_two_tsum_eNorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow
    {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 2 volume =
      ENNReal.ofReal (∫ ξ, φ.sumSqLittlewoodPaley ξ *
        ‖(𝓕 f : Lp F 2 (volume : Measure V)) ξ‖ ^ 2) ^ (2⁻¹ : ℝ) :=
  Lp.eLpNorm_two_tsum_eNorm_sq_rpow_of_hasSum
    (φ.hasSum_norm_fourierMultiplierCLM_littlewoodPaley_sq hm f)

/-- *Plancherel's identity for the inhomogeneous Littlewood–Paley square function.* The pointwise
square function $`S f = \left(\sum_j \|P_j f\|^2\right)^{1/2}` of $`f \in L^2(V, F)` has
$`\|S f\|_2 = \left(\int \left(\sum_j \psi_j(\xi)^2\right) \|\mathcal{F} f(\xi)\|^2 \, d\xi\right)^{1/2}`,
where $`\psi_j` are the pieces of the inhomogeneous partition and $`P_j` is the $`L^2` Fourier
multiplier with any symbol in $`L^{\infty}` almost everywhere equal to $`\psi_j`. In particular
$`S f \in L^2`. -/
theorem eLpNorm_two_tsum_eNorm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq_rpow
    {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 2 volume =
      ENNReal.ofReal (∫ ξ, (∑' j, φ.inhomogeneousLittlewoodPaley j ξ ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure V)) ξ‖ ^ 2) ^ (2⁻¹ : ℝ) :=
  Lp.eLpNorm_two_tsum_eNorm_sq_rpow_of_hasSum
    (φ.hasSum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq hm f)

/-- *The optimal lower constant of the homogeneous $`L^2` square function is $`1/\sqrt{2}`.* If
{lean}`φ.rOut ≤ 2 * φ.rIn`, the pointwise square function
$`S f = \left(\sum_j \|P_j f\|^2\right)^{1/2}` satisfies $`\|f\|_2^2 / 2 \le \|S f\|_2^2` for every
$`f \in L^2(V, F)`, and no larger constant works. Here $`P_j` is the $`L^2` Fourier multiplier with
any symbol in $`L^{\infty}` almost everywhere equal to the homogeneous cutoff $`\psi_j`. -/
theorem isGreatest_mul_norm_sq_le_toReal_eLpNorm_tsum_eNorm_littlewoodPaley_sq_rpow_sq
    [Nontrivial V] [Nontrivial F] (hφ : φ.rOut ≤ 2 * φ.rIn) {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    IsGreatest {c : ℝ | ∀ f : Lp F 2 (volume : Measure V), c * ‖f‖ ^ 2 ≤
      (eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 2
        volume).toReal ^ 2} 2⁻¹ := by
  simpa only [Lp.toReal_eLpNorm_two_tsum_eNorm_sq_rpow_sq] using
    φ.isGreatest_mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_littlewoodPaley_sq hφ hm

/-- *The optimal upper constant of the homogeneous $`L^2` square function is $`1`.* If
{lean}`φ.rOut ≤ 2 * φ.rIn`, the pointwise square function
$`S f = \left(\sum_j \|P_j f\|^2\right)^{1/2}` satisfies $`\|S f\|_2^2 \le \|f\|_2^2` for every
$`f \in L^2(V, F)`, and no smaller constant works. Here $`P_j` is the $`L^2` Fourier multiplier with
any symbol in $`L^{\infty}` almost everywhere equal to the homogeneous cutoff $`\psi_j`. -/
theorem isLeast_toReal_eLpNorm_tsum_eNorm_littlewoodPaley_sq_rpow_sq_le_mul_norm_sq
    [Nontrivial V] [Nontrivial F] (hφ : φ.rOut ≤ 2 * φ.rIn) {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    IsLeast {C : ℝ | ∀ f : Lp F 2 (volume : Measure V),
      (eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 2
        volume).toReal ^ 2 ≤ C * ‖f‖ ^ 2} 1 := by
  simpa only [Lp.toReal_eLpNorm_two_tsum_eNorm_sq_rpow_sq] using
    φ.isLeast_tsum_norm_fourierMultiplierCLM_littlewoodPaley_sq_le_mul_norm_sq hφ hm

/-- *The optimal lower constant of the inhomogeneous $`L^2` square function is $`1/\sqrt{2}`.* If
{lean}`φ.rOut ≤ 2 * φ.rIn`, the pointwise square function
$`S f = \left(\sum_j \|P_j f\|^2\right)^{1/2}` satisfies $`\|f\|_2^2 / 2 \le \|S f\|_2^2` for every
$`f \in L^2(V, F)`, and no larger constant works. Here $`P_j` is the $`L^2` Fourier multiplier with
any symbol in $`L^{\infty}` almost everywhere equal to the piece $`\psi_j` of the inhomogeneous
partition. -/
theorem isGreatest_mul_norm_sq_le_toReal_eLpNorm_tsum_eNorm_inhomogeneousLittlewoodPaley_sq_rpow_sq
    [Nontrivial V] [Nontrivial F] (hφ : φ.rOut ≤ 2 * φ.rIn) {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :
    IsGreatest {c : ℝ | ∀ f : Lp F 2 (volume : Measure V), c * ‖f‖ ^ 2 ≤
      (eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 2
        volume).toReal ^ 2} 2⁻¹ := by
  simpa only [Lp.toReal_eLpNorm_two_tsum_eNorm_sq_rpow_sq] using
    φ.isGreatest_mul_norm_sq_le_tsum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq hφ hm

/-- *The optimal upper constant of the inhomogeneous $`L^2` square function is $`1`.* If
{lean}`φ.rOut ≤ 2 * φ.rIn`, the pointwise square function
$`S f = \left(\sum_j \|P_j f\|^2\right)^{1/2}` satisfies $`\|S f\|_2^2 \le \|f\|_2^2` for every
$`f \in L^2(V, F)`, and no smaller constant works. Here $`P_j` is the $`L^2` Fourier multiplier with
any symbol in $`L^{\infty}` almost everywhere equal to the piece $`\psi_j` of the inhomogeneous
partition. -/
theorem isLeast_toReal_eLpNorm_tsum_eNorm_inhomogeneousLittlewoodPaley_sq_rpow_sq_le_mul_norm_sq
    [Nontrivial F] (hφ : φ.rOut ≤ 2 * φ.rIn) {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :
    IsLeast {C : ℝ | ∀ f : Lp F 2 (volume : Measure V),
      (eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 2
        volume).toReal ^ 2 ≤ C * ‖f‖ ^ 2} 1 := by
  simpa only [Lp.toReal_eLpNorm_two_tsum_eNorm_sq_rpow_sq] using
    φ.isLeast_tsum_norm_fourierMultiplierCLM_inhomogeneousLittlewoodPaley_sq_le_mul_norm_sq hφ hm

end ContDiffBump
