/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Postcomposition
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.SquareFunction.LowerBound
import scripts.DocRoles

set_option doc.verso true

/-!
# The Littlewood–Paley square function inequality fails at $`p = 1`

Let $`\varphi` be a smooth bump function on a nonzero finite-dimensional real inner product space
$`V`, and let $`P_j` be the $`L^2` Fourier multipliers whose symbols are the homogeneous
Littlewood–Paley cutoffs $`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)`,
$`j \in \mathbb{Z}`, or the pieces $`\psi_0 = \varphi, \psi_1, \psi_2, \ldots` of the inhomogeneous
partition. For $`1 < p < \infty` the square function $`S f = (\sum_j \|P_j f\|^2)^{1/2}` satisfies
$`\|S f\|_p \le C \|f\|_p`
({name}`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le` and
{name}`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_le`). This
file shows that the inequality fails at $`p = 1`, for both partitions and for functions with values
in any nonzero complex Hilbert space $`F`. In the {name}`ContDiffBump` namespace:

* for the homogeneous cutoffs, some $`f \in L^2(V, F)` with $`\|f\|_1 < \infty` has
  $`\|S f\|_1 = \infty`
  ({forward (full := ContDiffBump.exists_eLpNorm_one_ne_top_and_eLpNorm_one_tsum_enorm_littlewoodPaley_sq_rpow_eq_top)}`exists_eLpNorm_one_ne_top_and_eLpNorm_one_tsum_enorm_littlewoodPaley_sq_rpow_eq_top`),
  so no constant works
  ({forward (full := ContDiffBump.not_exists_eLpNorm_one_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_le)}`not_exists_eLpNorm_one_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_le`);
* for the inhomogeneous partition, no constant $`C` has $`\|S f\|_1 \le C \|f\|_1` for every
  $`f \in L^2(V, F)`
  ({forward (full := ContDiffBump.not_exists_eLpNorm_one_tsum_enorm_fourierMultiplierCLM_sq_rpow_le)}`not_exists_eLpNorm_one_tsum_enorm_fourierMultiplierCLM_sq_rpow_le`).

Both hypotheses on the dimensions are needed: if $`F = 0` both sides vanish, and if $`V = 0` every
homogeneous cutoff vanishes, while the inhomogeneous partition is $`\psi_0 = 1`, $`\psi_j = 0` for
$`j \ge 1`, so that $`S f = \|f\|`.

## The argument

If $`n^2` of the blocks $`P_j f` each have $`L^1` norm at least $`c`, then $`\|S f\|_1 \ge n c`
({name}`TauCeti.nat_mul_le_eLpNorm_one_tsum_enorm_sq_rpow`), by the Cauchy–Schwarz inequality. Such
functions are easy to write down on the Fourier side. Let $`f` be the function whose Fourier
transform is $`\varphi (2^{-N} \cdot)`, which is $`1` on the ball of radius
$`2^N r_{\mathrm{in}}`, where $`r_{\mathrm{in}}` is the inner radius of $`\varphi`. Every cutoff
$`\psi_j` supported in that ball satisfies $`\psi_j \varphi (2^{-N} \cdot) = \psi_j`, so
$`P_j f = \mathcal{F}^- \psi_j` exactly, and each homogeneous cutoff $`\psi_j` is a dilate of
$`\psi = \varphi - \varphi (2 \cdot)`, so $`\mathcal{F}^- \psi_j` is an $`L^1`-normalized dilate of
$`\mathcal{F}^- \psi`, whose $`L^1` norm $`c` is positive. Meanwhile $`f` is an $`L^1`-normalized
dilate of $`\mathcal{F}^- \varphi`, so $`\|f\|_1` does not depend on $`N`.

For the homogeneous cutoffs infinitely many $`\psi_j`, all those with $`2^j` times the outer radius
{name}`ContDiffBump.rOut` of $`\varphi` is at most its inner radius {name}`ContDiffBump.rIn`, are
supported in the ball of radius $`r_{\mathrm{in}}`, and already $`N = 0` gives
$`\|S f\|_1 = \infty`. For the inhomogeneous partition the blocks $`\psi_1, \ldots, \psi_{n^2}` are
supported in the ball once $`N` is $`n^2` plus a constant depending on $`\varphi`, and
$`\|S f\|_1 \ge n c` while $`\|f\|_1` stays fixed.

Scalar functions are carried to $`F` by $`z \mapsto z \cdot v` for a unit vector $`v`, which
commutes with the blocks and preserves pointwise norms.

## References

* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Section 6.1 (the Littlewood–Paley theorem
  for $`1 < p < \infty`).
-/

public section

noncomputable section

open MeasureTheory
open scoped FourierTransform ENNReal NNReal SchwartzMap

namespace ContDiffBump

/-! ### Blocks of a band-limited function -/

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
/-- A Schwartz function carried to {lean}`F` along a unit vector keeps its $`L^q` seminorms. -/
private theorem eLpNorm_toSpanSingleton_compLp_toLp (f : 𝓢(V, ℂ)) {v : F} (hv : ‖v‖ = 1)
    (q : ℝ≥0∞) :
    eLpNorm ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp (f.toLp 2 : Lp ℂ 2 volume)) q
      volume = eLpNorm f q volume := by
  simp [Lp.eLpNorm_toSpanSingleton_compLp, eLpNorm_congr_ae (f.coeFn_toLp two_ne_zero volume),
    ← ofReal_norm, hv]

/-- *A block of a band-limited function.* If {lean}`σ` is $`1` on the support of the cutoff
{lean}`τ`, so that $`\tau \sigma = \tau`, then the multiplier with symbol {lean}`τ` sends the
function $`\mathcal{F}^- \sigma`, carried to {lean}`F` along a unit vector, to $`\mathcal{F}^- \tau`
carried along the same vector; in particular its $`L^1` norm is that of $`\mathcal{F}^- \tau`. -/
private theorem eLpNorm_one_fourierMultiplierCLM_compLp_eq {m : Lp ℂ ∞ (volume : Measure V)}
    {σ τ : 𝓢(V, ℂ)} (hm : m =ᵐ[volume] ⇑τ) (hστ : ∀ ξ, τ ξ * σ ξ = τ ξ) {v : F}
    (hv : ‖v‖ = 1) :
    eLpNorm (Lp.fourierMultiplierCLM F m
        ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2 : Lp ℂ 2 volume))) 1
      volume = eLpNorm (𝓕⁻ (τ : V → ℂ)) 1 volume := by
  have h : (𝓕⁻ τ).toLp 2 = Lp.fourierMultiplierCLM ℂ m ((𝓕⁻ σ).toLp 2 : Lp ℂ 2 volume) :=
    SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul m hm fun ξ ↦ by
      simp [FourierTransform.fourier_fourierInv_eq, hστ]
  rw [Lp.fourierMultiplierCLM_compLp, ← h, eLpNorm_toSpanSingleton_compLp_toLp _ hv,
    SchwartzMap.fourierInv_coe]

/-- The $`L^1` norm of the block $`P_j` applied to a band-limited function whose Fourier transform
is $`1` on the support of $`\psi_j` is the $`L^1` norm of $`\mathcal{F}^- \psi`, for
$`\psi = \varphi - \varphi (2 \cdot)`. -/
private theorem eLpNorm_one_fourierMultiplierCLM_littlewoodPaley_eq (φ : ContDiffBump (0 : V))
    {j : ℤ} {m : Lp ℂ ∞ (volume : Measure V)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) {σ : 𝓢(V, ℂ)}
    (hσ : ∀ ξ, ‖ξ‖ < 2 ^ j * φ.rOut → σ ξ = 1) {v : F} (hv : ‖v‖ = 1) :
    eLpNorm (Lp.fourierMultiplierCLM F m
        ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2 : Lp ℂ 2 volume))) 1
      volume = eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume := by
  have hm' : m =ᵐ[volume] ⇑(φ.littlewoodPaleySchwartz j) := by
    rw [coe_littlewoodPaleySchwartz]
    exact hm
  rw [eLpNorm_one_fourierMultiplierCLM_compLp_eq hm' (fun ξ ↦ ?_) hv, coe_littlewoodPaleySchwartz]
  · exact φ.eLpNorm_one_fourierInv_littlewoodPaley_eq j
  · rcases lt_or_ge ‖ξ‖ (2 ^ j * φ.rOut) with hξ | hξ
    · rw [hσ ξ hξ, mul_one]
    · rw [littlewoodPaleySchwartz_apply, φ.littlewoodPaley_eq_zero_of_le_norm hξ,
        Complex.ofReal_zero, zero_mul]

/-! ### The failure at $`p = 1` -/

/-- *The homogeneous Littlewood–Paley square function is not integrable for some integrable
function.* Let {lean}`V` and the complex Hilbert space {lean}`F` be nonzero, let {lean}`φ` be a
smooth bump function on {lean}`V`, and let $`P_j`, $`j \in \mathbb{Z}`, be the $`L^2` Fourier
multipliers with the homogeneous cutoffs
$`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)` as symbols. Some $`f \in L^2(V, F)`
with $`\|f\|_1 < \infty` has

$`\|(\sum_{j \in \mathbb{Z}} \|P_j f\|^2)^{1/2}\|_1 = \infty`.

One such $`f` is the inverse Fourier transform of {lean}`φ`, times a unit vector of {lean}`F`. Each
symbol enters as any element of $`L^{\infty}` almost everywhere equal to $`\psi_j`. -/
theorem exists_eLpNorm_one_ne_top_and_eLpNorm_one_tsum_enorm_littlewoodPaley_sq_rpow_eq_top
    [Nontrivial V] [Nontrivial F] (φ : ContDiffBump (0 : V))
    {m : ℤ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    ∃ f : Lp F 2 (volume : Measure V), eLpNorm f 1 volume ≠ ∞ ∧
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 1
        volume = ∞ := by
  obtain ⟨v, hv⟩ : ∃ v : F, ‖v‖ = 1 := exists_norm_eq F zero_le_one
  obtain ⟨k, hk⟩ := φ.exists_rOut_lt_two_pow_mul_rIn
  set σ := φ.inhomogeneousLittlewoodPaleySchwartz 0
  refine ⟨(ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2), ?_, ?_⟩
  · rw [eLpNorm_toSpanSingleton_compLp_toLp _ hv]
    exact ((𝓕⁻ σ).memLp 1 one_ne_zero volume).eLpNorm_ne_top
  -- Every cutoff `ψⱼ` with `j ≤ -k` is supported in the ball of radius `φ.rIn`, where `φ = 1`.
  have hblock (j : ℤ) (hj : j ≤ -k) :
      eLpNorm (Lp.fourierMultiplierCLM F (m j)
          ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2))) 1 volume =
        eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume := by
    refine eLpNorm_one_fourierMultiplierCLM_littlewoodPaley_eq φ (hm j) (fun ξ hξ ↦ ?_) hv
    have hle : (2 : ℝ) ^ j * φ.rOut ≤ φ.rIn := by
      calc (2 : ℝ) ^ j * φ.rOut ≤ 2 ^ (-(k : ℤ)) * (2 ^ k * φ.rIn) :=
            mul_le_mul (zpow_le_zpow_right₀ one_le_two hj) hk.le φ.rOut_pos.le
              (zpow_nonneg zero_le_two _)
          _ = φ.rIn := by
            rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
            simp
    simp [σ, φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hξ.le.trans hle))]
  -- The `n²` blocks with `-k - n² < j ≤ -k` give `‖S f‖₁ ≥ n ‖𝓕⁻ ψ‖₁`, `ψ = φ - φ (2 ·)`.
  have hlow (n : ℕ) : n * eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume ≤
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j)
        ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2)) x‖ₑ ^ 2) ^
          (2⁻¹ : ℝ)) 1 volume := by
    exact TauCeti.nat_mul_le_eLpNorm_one_tsum_enorm_sq_rpow
      (Finset.Ioc (-(k : ℤ) - n ^ 2) (-k)) (by simp; norm_cast)
      (fun j _ ↦ Lp.aestronglyMeasurable _) fun j hj ↦ (hblock j (Finset.mem_Ioc.1 hj).2).ge
  by_contra h
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt
    (φ.eLpNorm_fourierInv_littlewoodPaley_ne_zero 0 one_ne_zero) h
  exact (hlow n).not_gt hn

/-- *The homogeneous Littlewood–Paley inequality fails at $`p = 1`.* Let {lean}`V` and the complex
Hilbert space {lean}`F` be nonzero, let {lean}`φ` be a smooth bump function on {lean}`V`, and let
$`P_j`, $`j \in \mathbb{Z}`, be the $`L^2` Fourier multipliers with the homogeneous cutoffs
$`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)` as symbols. No constant $`C` satisfies

$`\|(\sum_{j \in \mathbb{Z}} \|P_j f\|^2)^{1/2}\|_1 \le C \|f\|_1`

for every $`f \in L^2(V, F)`, unlike every exponent $`1 < p < \infty`
({name}`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_le`). Each
symbol enters as any element of $`L^{\infty}` almost everywhere equal to $`\psi_j`. -/
theorem not_exists_eLpNorm_one_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_le
    [Nontrivial V] [Nontrivial F] (φ : ContDiffBump (0 : V))
    {m : ℤ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure V),
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 1
        volume ≤ C * eLpNorm f 1 volume := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf, hSf⟩ :=
    exists_eLpNorm_one_ne_top_and_eLpNorm_one_tsum_enorm_littlewoodPaley_sq_rpow_eq_top (F := F)
      φ hm
  have h := hC f
  rw [hSf, top_le_iff] at h
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hf h

/-- The inhomogeneous witnesses: for every {lean}`n`, the function $`f` whose Fourier transform is
$`\varphi (2^{-N} \cdot)` for a suitable $`N`, carried to {lean}`F` along a unit vector, has
$`\|f\|_1 = \|\mathcal{F}^- \varphi\|_1`, while its blocks $`\Delta_1 f, \ldots, \Delta_{n^2} f` are
the kernels $`\mathcal{F}^- \psi_j`, so that its square function has $`L^1` norm at least
$`n \|\mathcal{F}^- (\varphi - \varphi (2 \cdot))\|_1`. -/
private theorem exists_eLpNorm_one_eq_and_nat_mul_le_eLpNorm_one_tsum_enorm_sq_rpow
    (φ : ContDiffBump (0 : V)) {m : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) {v : F}
    (hv : ‖v‖ = 1) (n : ℕ) :
    ∃ f : Lp F 2 (volume : Measure V),
      eLpNorm f 1 volume = eLpNorm (𝓕⁻ fun ξ ↦ (φ ξ : ℂ)) 1 volume ∧
      n * eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume ≤
        eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 1
          volume := by
  obtain ⟨k, hk⟩ := φ.exists_rOut_lt_two_pow_mul_rIn
  set N := n ^ 2 + k with hN
  set σ : 𝓢(V, ℂ) := ∑ j ∈ Finset.range (N + 1), φ.inhomogeneousLittlewoodPaleySchwartz j
  have hσ (ξ : V) :
      σ ξ = ((∑ j ∈ Finset.range (N + 1), φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ) := by
    simp [σ]
  refine ⟨(ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2), ?_, ?_⟩
  · -- The partial sum `σ` is the dilate `φ (2^{-N} ·)`, and at `p = 1` dilation is harmless.
    rw [eLpNorm_toSpanSingleton_compLp_toLp _ hv, SchwartzMap.fourierInv_coe]
    have h : (σ : V → ℂ) = fun ξ ↦ (fun η ↦ (φ η : ℂ)) (((2 : ℝ) ^ N)⁻¹ • ξ) :=
      funext fun ξ ↦ by rw [hσ, φ.sum_inhomogeneousLittlewoodPaley_range]
    rw [h, TauCeti.eLpNorm_fourierInv_comp_inv_smul (fun η ↦ (φ η : ℂ)) (pow_pos two_pos N) 1]
    simp
  -- The blocks `Δⱼ f`, `1 ≤ j ≤ n²`, are the kernels `𝓕⁻ ψⱼ`.
  have hblock (j : ℕ) (hj : j ∈ Finset.Icc 1 (n ^ 2)) :
      eLpNorm (𝓕⁻ fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) 1 volume ≤ eLpNorm
        (Lp.fourierMultiplierCLM F (m j)
          ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp ((𝓕⁻ σ).toLp 2))) 1 volume := by
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.1 hj
    have hm' : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley (j : ℤ) ξ : ℂ) := by
      rw [← φ.inhomogeneousLittlewoodPaley_of_ne_zero (by omega : j ≠ 0)]
      exact hm j
    refine (eLpNorm_one_fourierMultiplierCLM_littlewoodPaley_eq φ hm' (fun ξ hξ ↦ ?_) hv).ge
    rw [hσ, φ.sum_inhomogeneousLittlewoodPaley_range_eq_one_of_norm_le, Complex.ofReal_one]
    calc ‖ξ‖ ≤ 2 ^ (j : ℤ) * φ.rOut := hξ.le
      _ ≤ 2 ^ j * (2 ^ k * φ.rIn) := by rw [zpow_natCast]; gcongr
      _ ≤ 2 ^ N * φ.rIn := by
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by rw [hN]; omega))
          φ.rIn_pos.le
  exact TauCeti.nat_mul_le_eLpNorm_one_tsum_enorm_sq_rpow (Finset.Icc 1 (n ^ 2)) (by simp)
    (fun j _ ↦ Lp.aestronglyMeasurable _) hblock

/-- *The Littlewood–Paley inequality fails at $`p = 1`.* Let {lean}`V` and the complex Hilbert space
{lean}`F` be nonzero, let {lean}`φ` be a smooth bump function on {lean}`V`, and let $`\Delta_j`,
$`j \in \mathbb{N}`, be the $`L^2` Fourier multipliers with the pieces $`\psi_0 = \varphi`,
$`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)` of the inhomogeneous Littlewood–Paley
partition as symbols. No constant $`C` satisfies

$`\|(\sum_j \|\Delta_j f\|^2)^{1/2}\|_1 \le C \|f\|_1`

for every $`f \in L^2(V, F)`, unlike every exponent $`1 < p < \infty`
({name}`TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le`). Each symbol enters as
any element of $`L^{\infty}` almost everywhere equal to $`\psi_j`. -/
theorem not_exists_eLpNorm_one_tsum_enorm_fourierMultiplierCLM_sq_rpow_le [Nontrivial V]
    [Nontrivial F] (φ : ContDiffBump (0 : V)) {m : ℕ → Lp ℂ (∞ : ℝ≥0∞) (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure V),
      eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 1
        volume ≤ C * eLpNorm f 1 volume := by
  rintro ⟨C, hC⟩
  obtain ⟨v, hv⟩ : ∃ v : F, ‖v‖ = 1 := exists_norm_eq F zero_le_one
  -- `‖𝓕⁻ φ‖₁` is finite, since `𝓕⁻ φ` is a Schwartz function.
  have hA : eLpNorm (𝓕⁻ fun ξ ↦ (φ ξ : ℂ)) 1 volume ≠ ∞ := by
    have hφ : ⇑(φ.inhomogeneousLittlewoodPaleySchwartz 0) = fun ξ ↦ (φ ξ : ℂ) := by
      funext ξ
      simp
    have h := (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz 0)).memLp 1 one_ne_zero volume
    rw [SchwartzMap.fourierInv_coe, hφ] at h
    exact h.eLpNorm_ne_top
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt
    (φ.eLpNorm_fourierInv_littlewoodPaley_ne_zero 0 one_ne_zero)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hA)
  obtain ⟨f, hf, hSf⟩ :=
    exists_eLpNorm_one_eq_and_nat_mul_le_eLpNorm_one_tsum_enorm_sq_rpow φ hm hv n
  exact (hSf.trans ((hC f).trans_eq (by rw [hf]))).not_gt hn

end ContDiffBump
