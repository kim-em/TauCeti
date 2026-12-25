/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Sum.Window
public import TauCeti.NumberTheory.LSeries.WienerIkehara.Approximation
import Mathlib.NumberTheory.LSeries.WienerIkehara
import TauCeti.NumberTheory.LSeries.WienerIkehara.Chebyshev
import scripts.DocRoles

set_option doc.verso true

/-!
# The Wiener--Ikehara theorem

Let $`a n \ge 0` have Dirichlet series $`F(s) = \sum a(n) n^{-s}` convergent on
$`\operatorname{Re} s > 1`, and suppose that $`F s - \kappa / (s - 1)` agrees on
$`\operatorname{Re} s > 1` with a function $`G` continuous on $`\operatorname{Re} s \ge 1`. The
Wiener--Ikehara theorem says that the partial sums then grow like $`\kappa x`:
$`x^{-1} \sum_{1 \le n \le x} a n \to \kappa` as $`x \to \infty`.

The analytic input is the smoothed asymptotic
{name}`TauCeti.LSeries.tendsto_tsum_term_mul_fourier_schwartz_atTop`, which evaluates the limit of
$`\sum a(n) / n \cdot \mathcal{F} g(\log(n / x) / 2\pi)` for a Schwartz function $`g`. This file
makes two passes.

* *Smooth cutoffs.* For a smooth function $`\Psi` with compact support inside $`(0, \infty)`, the
  weight $`W(v) = e^{2\pi v} \Psi(e^{2\pi v})` is smooth and compactly supported, hence the Fourier
  transform of the Schwartz function $`g = \mathcal{F}^- W`, and
  $`a(n) / n \cdot W(\log(n / x) / 2\pi) = x^{-1}(a, n, \Psi, n / x)`. Since
  $`g(0) = \int W = (2\pi)^{-1} \int_{(0, \infty)} \Psi`, this gives
  $`x^{-1} \sum a(n) \Psi(n / x) \to A \int_{(0, \infty)} \Psi`.
* *The sharp cutoff.* For nonnegative real coefficients, the Chebyshev bound
  {name}`TauCeti.LSeries.isBigO_sum_Icc_norm_id_of_boundary` supplies the linear growth bound
  required by Mathlib's {name}`WienerIkehara.tendsto_sum_div`, which gives the sharp-cutoff limit
  after absorbing and subtracting the $`n = 0` term.

The smooth-cutoff step holds for complex coefficients under a Chebyshev bound. For the sharp cutoff,
the coefficients are real and nonnegative, the hypothesis on the series is {name}`LSeriesHasSum` on
the open half-plane (Mathlib's {name}`LSeries` is a total function, zero where the series diverges),
and the continuous extension is a separately named function $`G`, so no junk value of $`F` at
$`s = 1` or on the line $`\operatorname{Re} s = 1` is ever used. The sign of $`\kappa` is not
assumed: it is forced by the conclusion.

## Main results

* {forward}`TauCeti.LSeries.tendsto_inv_mul_tsum_mul_div_atTop`: the smoothed asymptotic
  $`x^{-1} \sum a(n) \Psi(n / x) \to A \int_{(0, \infty)} \Psi` for a smooth $`\Psi` with compact
  support in $`(0, \infty)`.
* {forward}`TauCeti.LSeries.wienerIkehara`: *the Wiener--Ikehara theorem*,
  $`x^{-1} \sum_{1 \le n \le x} a n \to \kappa`.
* {forward}`TauCeti.LSeries.wienerIkehara_zero`: the case $`\kappa = 0`, in which $`F` itself
  extends continuously to $`\operatorname{Re} s \ge 1` and the partial sums are $`o(x)`.

## Provenance

The passage from Schwartz test functions to smooth cutoffs on $`(0, \infty)` follows the source's
lemma WienerIkeharaSmooth in
[PrimeNumberTheoremAnd/Wiener.lean](https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/2667e414c38e5a5dc9aa1946f16f13001e5cd3ed/PrimeNumberTheoremAnd/Wiener.lean)
of the Apache-2.0
[AxiomMath/PrimeNumberTheoremAnd](https://github.com/AxiomMath/PrimeNumberTheoremAnd) repository,
revision
[2667e414c38e5a5dc9aa1946f16f13001e5cd3ed](https://github.com/AxiomMath/PrimeNumberTheoremAnd/commit/2667e414c38e5a5dc9aa1946f16f13001e5cd3ed),
the same source as the sibling files in this directory, derived from the Schwartz-function
asymptotic by Fourier inversion on $`\mathcal{S}(\mathbb{R}, \mathbb{C})`. For the sharp cutoff,
{forward}`TauCeti.LSeries.wienerIkehara` delegates to Mathlib's
{name}`WienerIkehara.tendsto_sum_div` via the Chebyshev bound
{name}`TauCeti.LSeries.isBigO_sum_Icc_norm_id_of_boundary`.

## References

* J. Korevaar, _Tauberian Theory: A Century of Developments_, Chapter III.
* G. Tenenbaum, _Introduction to Analytic and Probabilistic Number Theory_, Chapter II.
-/

public section

open Asymptotics Complex Filter FourierTransform MeasureTheory Real Set
open scoped ContDiff SchwartzMap Topology

namespace TauCeti.LSeries

/-! ### Smooth cutoffs on the positive half-line -/

section Smooth

variable {Ψ : ℝ → ℂ}

/-- The weight $`v \mapsto e^{2\pi v} \Psi(e^{2\pi v})`, which turns the logarithmic frequency
$`\log (n / x) / 2\pi` of the smoothed asymptotic back into the ratio $`n / x`. -/
private noncomputable def expWeight (Ψ : ℝ → ℂ) (v : ℝ) : ℂ :=
  Real.exp (2 * π * v) • Ψ (Real.exp (2 * π * v))

private lemma contDiff_expWeight (hΨ : ContDiff ℝ ∞ Ψ) : ContDiff ℝ ∞ (expWeight Ψ) := by
  have he : ContDiff ℝ ∞ fun v : ℝ ↦ Real.exp (2 * π * v) := by fun_prop
  exact he.smul (hΨ.comp he)

/-- A compact support inside $`(0, \infty)` becomes a compact support after the substitution
$`y = e^{2\pi v}`: it is the image of {lean}`tsupport Ψ` under $`y \mapsto \log y / 2\pi`. -/
private lemma hasCompactSupport_expWeight (hΨc : HasCompactSupport Ψ)
    (hΨpos : tsupport Ψ ⊆ Ioi 0) : HasCompactSupport (expWeight Ψ) := by
  refine HasCompactSupport.intro (K := (fun y ↦ Real.log y / (2 * π)) '' tsupport Ψ)
    (hΨc.isCompact.image_of_continuousOn fun y hy ↦
      ((Real.continuousAt_log (hΨpos hy).ne').div_const _).continuousWithinAt) fun v hv ↦ ?_
  by_contra h
  refine hv ⟨Real.exp (2 * π * v), subset_tsupport _ fun h0 ↦ h ?_, ?_⟩
  · simp [expWeight, h0]
  · simp only [Real.log_exp]
    field_simp

private lemma term_mul_expWeight (a : ℕ → ℂ) (hΨ0 : Ψ 0 = 0) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    _root_.LSeries.term a 1 n * expWeight Ψ (1 / (2 * π) * Real.log (n / x)) =
      (x : ℂ)⁻¹ * (a n * Ψ (n / x)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hΨ0]
  have hexp : Real.exp (2 * π * (1 / (2 * π) * Real.log (n / x))) = n / x := by
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul, Real.exp_log (by positivity)]
  rw [_root_.LSeries.term_of_ne_zero hn, expWeight, hexp, cpow_one, Complex.real_smul]
  push_cast
  field_simp

/-- The substitution $`y = e^{2\pi v}`: $`\int W = (2\pi)^{-1} \int_{(0, \infty)} \Psi`. -/
private lemma integral_expWeight :
    ∫ v, expWeight Ψ v = (2 * π : ℂ)⁻¹ * ∫ y in Ioi 0, Ψ y := by
  have h := Measure.integral_comp_mul_left (fun u ↦ Real.exp u • Ψ (Real.exp u)) (2 * π)
  simp only [expWeight]
  rw [h, integral_comp_exp, abs_of_pos (by positivity), Complex.real_smul]
  push_cast
  rfl

variable {a : ℕ → ℂ} {A : ℂ} {G : ℂ → ℂ}

/-- *The smoothed Wiener--Ikehara asymptotic for a cutoff on $`(0, \infty)`.* Let
$`a : \mathbb{N} \to \mathbb{C}` satisfy the Chebyshev bound $`\sum_{1 \le n \le x} \|a n\| = O(x)`,
with a boundary remainder {forward_lean}`G = LSeries a - A / (s - 1)` continuous on
$`\operatorname{Re} s \ge 1`. For every smooth {lean}`Ψ` whose support is a compact subset of
$`(0, \infty)`, $`x^{-1} \sum a(n) \Psi(n / x) \to A \int_{(0, \infty)} \Psi` as $`x \to \infty`. -/
theorem tendsto_inv_mul_tsum_mul_div_atTop
    (hcheby : (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖a n‖) =O[atTop] fun x ↦ x)
    (hG : ContinuousOn G {z : ℂ | 1 ≤ z.re})
    (hG' : ∀ z : ℂ, 1 < z.re → G z = LSeries a z - A / (z - 1))
    (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) (hΨpos : tsupport Ψ ⊆ Ioi 0) :
    Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑' n : ℕ, a n * Ψ (n / x)) atTop
      (𝓝 (A * ∫ y in Ioi 0, Ψ y)) := by
  set W : 𝓢(ℝ, ℂ) := (hasCompactSupport_expWeight hΨc hΨpos).toSchwartzMap
    (contDiff_expWeight hΨ)
  have hFg : 𝓕 ((𝓕⁻ W : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = expWeight Ψ := by
    rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
    rfl
  have hg0 : (𝓕⁻ W : 𝓢(ℝ, ℂ)) 0 = (2 * π : ℂ)⁻¹ * ∫ y in Ioi 0, Ψ y := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, ← integral_expWeight]
    simp [W]
  have hΨ0 : Ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl (0 : ℝ) (hΨpos h)
  have key := tendsto_tsum_term_mul_fourier_schwartz_atTop hcheby hG hG' (𝓕⁻ W)
  have hscale : 2 * (π : ℂ) * A * ((2 * π : ℂ)⁻¹ * ∫ y in Ioi 0, Ψ y) =
      A * ∫ y in Ioi 0, Ψ y := by
    field_simp
  rw [hFg, hg0, hscale] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp_rw [term_mul_expWeight a hΨ0 hx, tsum_mul_left]

end Smooth

/-! ### The sharp cutoff -/

section Sharp

variable {a : ℕ → ℝ} {F G : ℂ → ℂ} {κ : ℝ}

/-- *The Wiener--Ikehara theorem.* Let $`a n \ge 0` have Dirichlet series with sum $`F(s)` on
$`\operatorname{Re} s > 1`, and let {lean}`G` be continuous on $`\operatorname{Re} s \ge 1` with
$`G s = F s - \kappa / (s - 1)` on $`\operatorname{Re} s > 1`. Then
$`x^{-1} \sum_{1 \le n \le x} a n \to \kappa` as $`x \to \infty`. -/
theorem wienerIkehara (ha : 0 ≤ a)
    (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (F s))
    (hG : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (hGF : ∀ s : ℂ, 1 < s.re → G s = F s - κ / (s - 1)) :
    Tendsto (fun x : ℝ ↦ x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) atTop (𝓝 κ) := by
  have hG' : Set.EqOn G (fun s ↦ _root_.LSeries (fun n ↦ (a n : ℂ)) s - (κ : ℂ) / (s - 1))
      {s : ℂ | 1 < s.re} := fun s hs ↦ by
    dsimp only
    rw [hGF s hs, (hF s hs).LSeries_eq]
  -- The Chebyshev bound `∑_{n < N} a n ≤ C N`.
  obtain ⟨C, hbound⟩ := exists_sum_range_le_mul_of_isBigO <| by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (ha _)] using
      isBigO_sum_Icc_norm_id_of_boundary (a := fun n ↦ (a n : ℂ)) (A := κ)
        (fun n ↦ by simpa using ha n) hG (fun _ hz ↦ hG' hz)
        (fun σ hσ ↦ (hF σ (by simpa using hσ)).LSeriesSummable)
  have hmain := WienerIkehara.tendsto_sum_div (A := κ) ⟨fun n ↦ ha n, hbound, hG, hG'⟩
  have ha0 : Tendsto (fun x : ℝ ↦ a 0 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine (sub_zero κ ▸ hmain.sub ha0).congr fun x ↦ ?_
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), zero_add,
    Finset.sum_insert (by simp), add_div, add_sub_cancel_left, div_eq_inv_mul]

/-- *The Wiener--Ikehara theorem with zero residue.* If the Dirichlet series {lean}`F` of
$`a n \ge 0` extends continuously from $`\operatorname{Re} s > 1` to $`\operatorname{Re} s \ge 1`,
then $`x^{-1} \sum_{1 \le n \le x} a n \to 0`. -/
theorem wienerIkehara_zero (ha : 0 ≤ a)
    (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (F s))
    (hG : ContinuousOn G {s : ℂ | 1 ≤ s.re}) (hGF : ∀ s : ℂ, 1 < s.re → G s = F s) :
    Tendsto (fun x : ℝ ↦ x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) atTop (𝓝 0) :=
  wienerIkehara ha hF hG fun s hs ↦ by simp [hGF s hs]

end Sharp

end TauCeti.LSeries
