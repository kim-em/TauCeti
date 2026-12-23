/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley
public import TauCeti.MeasureTheory.Function.Lp.SquareFunction
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LittlewoodPaley.Reconstruction
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import scripts.DocRoles

set_option doc.verso true

/-!
# The Littlewood–Paley square function theorem fails at $`p = \infty`

Let $`\varphi` be a bump function on a finite-dimensional real inner product space $`V`, and let
$`P_j` be the $`L^2` Fourier multipliers whose symbols are the homogeneous Littlewood–Paley cutoffs
$`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)`, $`j \in \mathbb{Z}`, or the pieces
$`\psi_0 = \varphi, \psi_1, \psi_2, \ldots` of the inhomogeneous partition. For $`1 < p < \infty`
the norm of $`f` in $`L^p` is bounded by a constant times that of its square function
$`S f = \left(\sum_j \|P_j f\|^2\right)^{1/2}` when $`V` is nonzero; for the homogeneous blocks this
is, in the TauCeti namespace,
{name (full := TauCeti.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow)}`exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow`.
This file shows that the reverse inequality $`\|f\|_{\infty} \le C \|S f\|_{\infty}` fails at
$`p = \infty`, for functions with values in any nonzero complex Hilbert space $`F`. In the
{name}`ContDiffBump` namespace, for the homogeneous blocks on every $`V` this is
{forward (full := ContDiffBump.not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow)}`not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow`,
and for the inhomogeneous blocks on every nonzero $`V` it is
{forward (full := ContDiffBump.not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow)}`not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow`.
So the equivalence of $`\|f\|_p` and $`\|S f\|_p` does not extend to $`p = \infty`.

## The witness

The counterexample is a lacunary sum. For $`v \in F` and $`k \in \mathbb{Z}` let $`G_k` be the
Schwartz function with Fourier transform $`\psi_k / \int \psi_k` times $`v`. It peaks at the origin,
$`G_k 0 = v`, since the inverse Fourier transform at $`0` is the integral; and
$`\|G_k\|_{\infty} \le R \|v\|` with $`R = \int |\psi_0| / \int \psi_0`, uniformly in $`k`, because
$`\psi_k = \psi_0 (2^{-k} \cdot)` scales both integrals by $`2^{kn}`. Here
$`\int \psi_0 = (1 - 2^{-n}) \int \varphi` is positive when $`V` is nonzero. Take the frequencies
$`k = a i`, $`i \in \mathbb{N}`, spaced by twice the overlap width of the cutoffs. Then
$`P_j G_{a i}` vanishes unless $`j` lies in a window of bounded size around $`a i`, the windows of
distinct $`i` are disjoint, and
$`\|P_j G_{a i}\|_{\infty} \le \|\mathcal{F}^{-1} \psi_0\|_1 R \|v\|`. So
$`f_N = \sum_{i < N} G_{a i}` has $`\|f_N\|_{\infty} \ge \|f_N 0\| = N \|v\|`, while at every point
at most a bounded multiple of $`N` terms of the square sum are nonzero, and $`\|S f_N\|_{\infty}`
only grows like $`\sqrt{N}`. The abstract form of this argument is
{name}`TauCeti.not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_sq_rpow`. On the zero space every
homogeneous cutoff vanishes, so the homogeneous square function is $`0` and the inequality fails for
every $`f \ne 0`.

## References

* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Section 6.1 (the Littlewood–Paley theorem
  for $`1 < p < \infty`).
-/

public section

open MeasureTheory Module
open scoped FourierTransform ENNReal NNReal SchwartzMap

namespace ContDiffBump

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] (φ : ContDiffBump (0 : V))

/-! ### The lacunary pieces -/

/-- The Schwartz function $`\xi \mapsto (\psi_k(\xi) / \int \psi_k) \cdot v`, the Fourier transform
of the piece $`G_k`. -/
private noncomputable def pieceSymbol (v : F) (k : ℤ) : 𝓢(V, F) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ ↦ ((∫ η, φ.littlewoodPaley k η)⁻¹ * φ.littlewoodPaley k ξ) • v)
    ((φ.hasCompactSupport_littlewoodPaley k).mul_left.smul_right)
    ((contDiff_const.mul (φ.contDiff_littlewoodPaley k)).smul contDiff_const)

/-- The piece $`G_k = \mathcal{F}^{-1}((\psi_k / \int \psi_k) \cdot v)`, frequency localized where
$`\psi_k \ne 0`. -/
private noncomputable def piece (v : F) (k : ℤ) : 𝓢(V, F) :=
  𝓕⁻ (φ.pieceSymbol v k)

omit [CompleteSpace F] in
private theorem pieceSymbol_apply (v : F) (k : ℤ) (ξ : V) :
    φ.pieceSymbol v k ξ = ((∫ η, φ.littlewoodPaley k η)⁻¹ * φ.littlewoodPaley k ξ) • v :=
  rfl

/-- The piece peaks at the origin with value {lean}`v`: the inverse Fourier transform at $`0` is the
integral, $`\int (\psi_k / \int \psi_k) \cdot v = v`. -/
private theorem piece_apply_zero [Nontrivial V] (v : F) (k : ℤ) : φ.piece v k 0 = v := by
  rw [piece, SchwartzMap.fourierInv_coe, Real.fourierInv_apply_zero]
  simp only [pieceSymbol_apply]
  rw [integral_smul_const, integral_const_mul,
    inv_mul_cancel₀ (φ.integral_littlewoodPaley_pos volume k).ne', one_smul]

omit [CompleteSpace F] in
/-- The pieces are bounded uniformly in {lean}`k`:
$`\|G_k(x)\| \le (\int |\psi_0| / \int \psi_0) \|v\|`. -/
private theorem norm_piece_le [Nontrivial V] (v : F) (k : ℤ) (x : V) :
    ‖φ.piece v k x‖ ≤
      (∫ ξ, φ.littlewoodPaley 0 ξ)⁻¹ * (∫ ξ, |φ.littlewoodPaley 0 ξ|) * ‖v‖ := by
  rw [piece, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  refine (Real.norm_fourier_le_integral_norm _ _).trans_eq ?_
  have hpos := φ.integral_littlewoodPaley_pos volume k
  simp_rw [pieceSymbol_apply, norm_smul, norm_mul, norm_inv, Real.norm_eq_abs,
    abs_of_pos hpos]
  rw [integral_mul_const, integral_const_mul, φ.integral_littlewoodPaley volume k,
    φ.integral_comp_littlewoodPaley volume (|·|) k, smul_eq_mul]
  have : (0 : ℝ) < ((2 : ℝ) ^ k) ^ finrank ℝ V := pow_pos (zpow_pos two_pos k) _
  field_simp

omit [CompleteSpace F] in
/-- $`\|G_k\|_{\infty} \le (\int |\psi_0| / \int \psi_0) \|v\|`. -/
private theorem eLpNorm_top_piece_le [Nontrivial V] (v : F) (k : ℤ) :
    eLpNorm ((φ.piece v k).toLp 2 : V → F) ∞ volume ≤ ENNReal.ofReal
      ((∫ ξ, φ.littlewoodPaley 0 ξ)⁻¹ * (∫ ξ, |φ.littlewoodPaley 0 ξ|) * ‖v‖) := by
  rw [eLpNorm_congr_ae ((φ.piece v k).coeFn_toLp two_ne_zero volume),
    eLpNorm_exponent_top (φ.piece v k).continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ φ.norm_piece_le v k x)

/-- A multiplier whose symbol {lean}`ρ` is disjoint from $`\psi_k` annihilates $`G_k`. -/
private theorem fourierMultiplierCLM_piece_eq_zero (v : F) (k : ℤ)
    {m : Lp ℂ ∞ (volume : Measure V)} {ρ : V → ℝ} (hm : m =ᵐ[volume] fun ξ ↦ (ρ ξ : ℂ))
    (hρ : ∀ ξ, ρ ξ * φ.littlewoodPaley k ξ = 0) :
    Lp.fourierMultiplierCLM F m ((φ.piece v k).toLp 2) = 0 := by
  rw [← SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul m (g := 0) hm fun ξ ↦ ?_]
  · exact (SchwartzMap.toLpCLM ℂ F 2 volume).map_zero
  rw [piece, FourierTransform.fourier_fourierInv_eq, pieceSymbol_apply, Complex.coe_smul,
    smul_smul, mul_left_comm (ρ ξ), hρ, mul_zero, zero_smul]
  simp

/-- The partial sums of the pieces grow linearly in $`L^{\infty}`:
$`\|\sum_{i < N} G_{k i}\|_{\infty} \ge N \|v\|`, attained at the origin. -/
private theorem nat_mul_le_eLpNorm_top_sum_piece [Nontrivial V] (v : F) (k : ℕ → ℤ) (N : ℕ) :
    N * (‖v‖₊ : ℝ≥0∞) ≤
      eLpNorm (∑ i ∈ Finset.range N, (φ.piece v (k i)).toLp 2 : Lp F 2 volume) ∞ volume := by
  set G := ∑ i ∈ Finset.range N, φ.piece v (k i)
  have hsum : ∑ i ∈ Finset.range N, (φ.piece v (k i)).toLp 2 = G.toLp 2 (μ := volume) :=
    (map_sum (SchwartzMap.toLpCLM ℂ F 2 volume) _ _).symm
  have hG0 : G 0 = (N : ℂ) • v := by
    simp [G, φ.piece_apply_zero, Nat.cast_smul_eq_nsmul]
  rw [hsum, eLpNorm_congr_ae (G.coeFn_toLp two_ne_zero volume)]
  calc N * (‖v‖₊ : ℝ≥0∞) = ‖G 0‖ₑ := by
        rw [hG0, eNorm_smul, ← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast,
          eNorm_eq_nnNorm]
    _ ≤ eLpNorm G ∞ volume := G.continuous.continuousAt.eNorm_le_eLpNorm_top

/-- The blocks of the pieces are bounded in $`L^{\infty}` uniformly in the scales:
$`\|P_j G_k\|_{\infty} \le \|\mathcal{F}^{-1} \psi_0\|_1 (\int |\psi_0| / \int \psi_0) \|v\|`. -/
private theorem eLpNorm_top_fourierMultiplierCLM_piece_le [Nontrivial V] (v : F) {j k : ℤ}
    {m : Lp ℂ ∞ (volume : Measure V)} (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    eLpNorm (Lp.fourierMultiplierCLM F m ((φ.piece v k).toLp 2)) ∞ volume ≤
      eLpNorm (𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ))) 1 volume * ENNReal.ofReal
        ((∫ ξ, φ.littlewoodPaley 0 ξ)⁻¹ * (∫ ξ, |φ.littlewoodPaley 0 ξ|) * ‖v‖) :=
  (φ.eLpNorm_fourierMultiplierCLM_littlewoodPaley_le hm _ le_top).trans
    (mul_le_mul_of_nonneg_left (φ.eLpNorm_top_piece_le v k) zero_le)

/-- The same bound for the inhomogeneous block $`\Delta_j`, $`j \ne 0`, which is the homogeneous
block $`P_j`. -/
private theorem eLpNorm_top_fourierMultiplierCLM_piece_le_of_ne_zero [Nontrivial V] (v : F)
    {j : ℕ} (hj : j ≠ 0) {k : ℤ} {m : Lp ℂ ∞ (volume : Measure V)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :
    eLpNorm (Lp.fourierMultiplierCLM F m ((φ.piece v k).toLp 2)) ∞ volume ≤
      eLpNorm (𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ))) 1 volume * ENNReal.ofReal
        ((∫ ξ, φ.littlewoodPaley 0 ξ)⁻¹ * (∫ ξ, |φ.littlewoodPaley 0 ξ|) * ‖v‖) := by
  rw [φ.inhomogeneousLittlewoodPaley_of_ne_zero hj] at hm
  exact φ.eLpNorm_top_fourierMultiplierCLM_piece_le v hm

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- The bound of {name}`eLpNorm_top_fourierMultiplierCLM_piece_le` is finite. -/
private theorem eLpNorm_fourierInv_littlewoodPaley_zero_mul_ne_top (v : F) :
    eLpNorm (𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ))) 1 volume * ENNReal.ofReal
        ((∫ ξ, φ.littlewoodPaley 0 ξ)⁻¹ * (∫ ξ, |φ.littlewoodPaley 0 ξ|) * ‖v‖) ≠ ∞ :=
  ENNReal.mul_ne_top (φ.memLp_fourierInv_littlewoodPaley 0 1 one_ne_zero).eLpNorm_ne_top
    ENNReal.ofReal_ne_top

/-! ### The windows around the lacunary frequencies -/

/-- The window $`(a k - (L + 1), a k + (L + 1))` of indices around the lacunary frequency $`a k`,
$`a = 2 (L + 1)`, has at most $`2 (L + 1)` elements. -/
private theorem card_Ioo_lacunary_le (L : ℕ) (k : ℤ) :
    (Finset.Ioo (2 * (L + 1) * k - (L + 1)) (2 * (L + 1) * k + (L + 1))).card ≤ 2 * (L + 1) := by
  rw [Int.card_Ioo]
  omega

/-- The windows $`(a k - (L + 1), a k + (L + 1))`, $`a = 2 (L + 1)`, of distinct {lean}`k` are
disjoint. -/
private theorem disjoint_Ioo_lacunary (L : ℕ) {k k' : ℤ} (h : k ≠ k') :
    Disjoint (Finset.Ioo (2 * (L + 1) * k - (L + 1)) (2 * (L + 1) * k + (L + 1)))
      (Finset.Ioo (2 * (L + 1) * k' - (L + 1)) (2 * (L + 1) * k' + (L + 1))) := by
  wlog hlt : k < k' generalizing k k'
  · exact (this h.symm (h.symm.lt_of_le (not_lt.1 hlt))).symm
  have : 2 * (L + 1) * (k + 1) ≤ 2 * (L + 1) * k' :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  rw [mul_add_one] at this
  exact Finset.disjoint_left.2 fun j hj hj' ↦ by
    rw [Finset.mem_Ioo] at hj hj'
    omega

/-! ### Failure of the reverse square function inequality at $`p = \infty` -/

/-- On the zero space every homogeneous block vanishes, so the square function is $`0`. -/
private theorem eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_eq_zero
    [Subsingleton V] {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
      volume = 0 := by
  simp only [fourierMultiplierCLM_littlewoodPaley_eq_zero (hm _), zero_apply]
  exact (eLpNorm_congr_ae (g := 0) (.of_forall fun x ↦ by simp)).trans eLpNorm_zero

/-- *The reverse homogeneous Littlewood–Paley inequality fails at $`p = \infty`.* Let {lean}`V` be a
finite-dimensional real inner product space, let {lean}`φ` be a smooth bump function on {lean}`V`,
and let $`P_j`, $`j \in \mathbb{Z}`, be the $`L^2` Fourier multipliers with the homogeneous
Littlewood–Paley cutoffs $`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)` as symbols.
For every nonzero complex Hilbert space {lean}`F` no constant $`C` satisfies

$`\|f\|_{\infty} \le C \left\|\left(\sum_{j \in \mathbb{Z}} \|P_j f\|^2\right)^{1/2}\right\|_{\infty}`

for all $`f \in L^2(V, F)`. Each symbol enters as any element of $`L^{\infty}` almost everywhere
equal to $`\psi_j`. On the zero space every cutoff vanishes and the square function is $`0`, so the
inequality fails for every $`p`. For $`1 < p < \infty` and nonzero {lean}`V` the inequality holds;
in the TauCeti namespace this is
{name (full := TauCeti.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow)}`exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow`.
-/
theorem
    not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow
    [Nontrivial F] {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure V), eLpNorm f ∞ volume ≤ C * eLpNorm
      (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ∞ volume := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- On the zero space the square function of `f ≠ 0` is `0`.
    rintro ⟨C, hC⟩
    set f : Lp F 2 (volume : Measure V) := indicatorConstLp 2
      (Metric.isOpen_ball (x := (0 : V)) (ε := 1)).measurableSet measure_ball_lt_top.ne v
    have hf : f ≠ 0 := fun h ↦ (TauCeti.indicatorConstLp_eq_zero_iff.1 h).elim
      (Metric.measure_ball_pos volume (0 : V) one_pos).ne' hv
    have h := hC f
    rw [φ.eLpNorm_tsum_enorm_fourierMultiplierCLM_littlewoodPaley_sq_rpow_eq_zero hm, mul_zero,
      nonpos_iff_eq_zero, eLpNorm_eq_zero_iff ENNReal.top_ne_zero] at h
    exact hf (Lp.eq_zero_iff_ae_eq_zero.2 h)
  · -- On a nonzero space the lacunary witness exists.
    obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
    -- The pieces sit at the frequencies `2^{a i}`, `a = 2 (L + 1)`, with windows of width
    -- `L + 1`.
    set a : ℤ := 2 * (L + 1)
    set s : ℕ → Finset ℤ := fun i ↦ Finset.Ioo (a * i - (L + 1)) (a * i + (L + 1)) with hs
    have hρ : ∀ (i : ℕ) (j : ℤ), j ∉ s i →
        ∀ ξ, φ.littlewoodPaley j ξ * φ.littlewoodPaley (a * i) ξ = 0 := by
      intro i j hj ξ
      rw [hs, Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hj
      rcases hj with hj | hj
      · exact hL j (a * i) (by omega) ξ
      · rw [mul_comm]
        exact hL (a * i) j (by omega) ξ
    refine TauCeti.not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_sq_rpow
      (fun j ↦ Lp.fourierMultiplierCLM F (m j)) (fun i ↦ (φ.piece v (a * i)).toLp 2) s
      (nnNorm_pos.2 hv) (φ.eLpNorm_fourierInv_littlewoodPaley_zero_mul_ne_top v)
      (fun i ↦ card_Ioo_lacunary_le L i)
      (fun i i' h ↦ disjoint_Ioo_lacunary L (Nat.cast_injective.ne h)) ?_ ?_ ?_
    · exact φ.nat_mul_le_eLpNorm_top_sum_piece v fun i ↦ a * i
    · exact fun _ j _ ↦ φ.eLpNorm_top_fourierMultiplierCLM_piece_le v (hm j)
    · exact fun i j hj ↦ φ.fourierMultiplierCLM_piece_eq_zero v (a * i)
        (ρ := φ.littlewoodPaley j) (hm j) (hρ i j hj)

/-- *The reverse inhomogeneous Littlewood–Paley inequality fails at $`p = \infty`.* Let {lean}`V` be
a nonzero finite-dimensional real inner product space, let {lean}`φ` be a smooth bump function on
{lean}`V`, and let $`\Delta_j`, $`j \in \mathbb{N}`, be the $`L^2` Fourier multipliers with the
pieces $`\psi_0 = \varphi, \psi_1, \psi_2, \ldots` of the inhomogeneous Littlewood–Paley partition
as symbols. For every nonzero complex Hilbert space {lean}`F` no constant $`C` satisfies

$`\|f\|_{\infty} \le C \left\|\left(\sum_j \|\Delta_j f\|^2\right)^{1/2}\right\|_{\infty}`

for all $`f \in L^2(V, F)`. Each symbol enters as any element of $`L^{\infty}` almost everywhere
equal to $`\psi_j`. For $`1 < p < \infty` the inequality holds
({name}`TauCeti.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow`). On the zero
space the partition is $`\psi_0 = 1`, $`\psi_j = 0` for $`j \ge 1`, and the inequality holds with
$`C = 1`. -/
theorem not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow
    [Nontrivial V] [Nontrivial F] {m : ℕ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :
    ¬ ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure V), eLpNorm f ∞ volume ≤ C * eLpNorm
      (fun x ↦ (∑' j, ‖Lp.fourierMultiplierCLM F (m j) f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ∞ volume := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  -- The pieces sit at the frequencies `2^{a (i + 1)}`, `a = 2 (L + 1)`, away from `ψ₀`, with the
  -- windows of the homogeneous case restricted to `ℕ`.
  set c : ℕ → ℕ := fun i ↦ 2 * (L + 1) * (i + 1) with hc
  have hc₀ : ∀ i, 2 * (L + 1) ≤ c i := fun i ↦ Nat.le_mul_of_pos_right _ (Nat.succ_pos i)
  have hcZ : ∀ i, ((c i : ℕ) : ℤ) = 2 * (L + 1) * ((i : ℤ) + 1) := fun i ↦ by
    rw [hc]
    push_cast
    ring
  set s : ℕ → Finset ℕ := fun i ↦ (Finset.Ioo (2 * (L + 1) * ((i : ℤ) + 1) - (L + 1))
    (2 * (L + 1) * ((i : ℤ) + 1) + (L + 1))).preimage Nat.cast Nat.cast_injective.injOn with hs
  have hmem : ∀ i j, j ∈ s i ↔ c i < j + (L + 1) ∧ j < c i + (L + 1) := fun i j ↦ by
    have := hcZ i
    rw [hs, Finset.mem_preimage, Finset.mem_Ioo]
    omega
  have hρ : ∀ i j : ℕ, j ∉ s i →
      ∀ ξ, φ.inhomogeneousLittlewoodPaley j ξ * φ.littlewoodPaley (c i) ξ = 0 := by
    intro i j hj ξ
    have := hc₀ i
    rw [← φ.inhomogeneousLittlewoodPaley_of_ne_zero (by omega : c i ≠ 0)]
    rw [hmem, not_and_or, not_lt, not_lt] at hj
    rcases hj with hj | hj
    · exact hL j (c i) (by omega) ξ
    · rw [mul_comm]
      exact hL (c i) j (by omega) ξ
  refine TauCeti.not_exists_eLpNorm_top_le_mul_eLpNorm_tsum_enorm_sq_rpow
    (fun j ↦ Lp.fourierMultiplierCLM F (m j)) (fun i ↦ (φ.piece v (c i)).toLp 2) s
    (nnNorm_pos.2 hv) (φ.eLpNorm_fourierInv_littlewoodPaley_zero_mul_ne_top v)
    (fun i ↦ (Finset.card_le_card_of_injOn Nat.cast (fun _ hj ↦ Finset.mem_preimage.1 hj)
      Nat.cast_injective.injOn).trans (card_Ioo_lacunary_le L _))
    (fun i i' h ↦ Finset.disjoint_preimage (disjoint_Ioo_lacunary L (by omega))) ?_ ?_ ?_
  · exact φ.nat_mul_le_eLpNorm_top_sum_piece v fun i ↦ c i
  · -- In a window `j ≥ 1`, so `Δⱼ` is the homogeneous block `Pⱼ`.
    refine fun i j hj ↦ φ.eLpNorm_top_fourierMultiplierCLM_piece_le_of_ne_zero v ?_ (hm j)
    have := hc₀ i
    rw [hmem] at hj
    omega
  · exact fun i j hj ↦ φ.fourierMultiplierCLM_piece_eq_zero v (c i)
      (ρ := φ.inhomogeneousLittlewoodPaley j) (hm j) (hρ i j hj)

end ContDiffBump
