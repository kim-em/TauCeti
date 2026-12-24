/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex Gamma function on vertical lines

On a vertical line $`\operatorname{Re} s = \sigma` the complex Gamma function decays faster than
every power of $`|\operatorname{Im} s|`. This file records the elementary form of that decay which
suffices for contour arguments with integrands of polynomial growth, and the Mellin inversion
formula for $`\Gamma`.

For $`\operatorname{Re} s > 0` the Euler integral gives
$`\|\Gamma(s)\| \le \Gamma(\operatorname{Re} s)`. Applying this to $`s + n` and using
$`\Gamma(s + n) = s (s + 1) \cdots (s + n - 1) \Gamma(s)` gives, for every $`s` with
$`\operatorname{Re} s + n > 0`,

$`\|\Gamma(s)\| \|s\| \|s + 1\| \cdots \|s + n - 1\| \le \Gamma(\operatorname{Re} s + n)`,

which also holds at the poles of $`\Gamma` in that half-plane, where a factor $`s + k` vanishes.
Since $`\|s + k\| \ge |\operatorname{Im} s|`, this gives $`\Gamma(\sigma + i t) = O(|t|^{-n})` for
every $`n` without any Stirling asymptotics; on a vertical line avoiding the poles it gives the
explicit bounds $`\|\Gamma(\sigma + i t)\| \le C (1 + t^2)^{-m}` for every $`m`, so $`\Gamma` is
integrable on every such line.

Since $`\Gamma` is the Mellin transform of $`t \mapsto e^{-t}`, Mellin inversion recovers the
exponential from $`\Gamma` on any vertical line $`\operatorname{Re} s = \sigma > 0`:

$`e^{-x} = \frac{1}{2\pi} \int \Gamma(\sigma + i t) x^{-(\sigma + i t)} \, dt` for $`x > 0`.

This is the smoothing kernel that turns a Dirichlet series into an exponentially weighted sum of
its coefficients.

## Main results

* {forward}`Complex.norm_Gamma_le_Gamma_re`: $`\|\Gamma(s)\| \le \Gamma(\operatorname{Re} s)` for
  $`\operatorname{Re} s > 0`.
* {forward}`Complex.norm_Gamma_le_one_of_re_mem_Icc`: $`\|\Gamma(s)\| \le 1` for
  $`1 \le \operatorname{Re} s \le 2`.
* {forward}`Complex.norm_Gamma_mul_prod_norm_le`:
  $`\|\Gamma(s)\| \prod_{k < n} \|s + k\| \le \Gamma(\operatorname{Re} s + n)` whenever
  $`\operatorname{Re} s + n > 0`.
* {forward}`Complex.norm_Gamma_mul_abs_im_le_one`: $`\|\Gamma(s)\| |\operatorname{Im} s| \le 1` on
  the vertical line $`\operatorname{Re} s = -k` through a pole of $`\Gamma`.
* {forward}`Complex.exists_norm_Gamma_le_mul_inv_one_add_sq_pow`:
  $`\|\Gamma(\sigma + i t)\| \le C (1 + t^2)^{-m}` for every $`m` on every vertical line
  $`\operatorname{Re} s = \sigma` with $`\sigma` not a nonpositive integer.
* {forward}`Complex.norm_Gamma_le_of_re_mem_Ioo`: explicit bound
  $`\|\Gamma(s)\| \le (2 m + 1)! / (-\operatorname{Re} s (\operatorname{Re} s + 1) (1 + (\operatorname{Im} s)^2)^{m + 1})`
  for $`-1 < \operatorname{Re} s < 0`.
* {forward}`Complex.exists_norm_Gamma_le_div_pow_of_re_mem_Icc`: uniform polynomial decay
  $`\|\Gamma(s)\| \le C / |\operatorname{Im} s|^m` across any closed strip
  $`\sigma_0 \le \operatorname{Re} s \le \sigma_1` for $`|\operatorname{Im} s| \ge 1`.
* {forward}`Complex.continuousAt_Gamma_of_re_ne_neg_nat`,
  {forward}`Complex.continuous_Gamma_add_mul_I`, {forward}`Complex.continuous_Gamma_sub_mul_I`:
  continuity of $`\Gamma` away from $`-\mathbb{N}` and along pole-free vertical lines
  $`y \mapsto w \pm i y`.
* {forward}`Complex.verticalIntegrable_Gamma`: $`\Gamma` is integrable on every vertical line
  $`\operatorname{Re} s = \sigma` with $`\sigma` not a nonpositive integer.
* {forward}`Complex.verticalIntegrable_Gamma_smul_of_norm_le`: $`w \mapsto \Gamma(w) \cdot g(w)` is
  integrable on $`\operatorname{Re} w = \sigma` ($`\sigma \ne -n`) whenever $`g` is measurable and
  almost everywhere polynomially bounded on that line.
* {forward}`Complex.VerticalIntegrable.mul_Gamma_comp`: multiplying a function integrable on
  $`\operatorname{Re} s = \sigma` by $`\Gamma(w(s))`, where $`w` maps that line continuously into a
  vertical line avoiding the poles of $`\Gamma`, keeps it integrable.
* {forward}`Complex.verticalIntegrable_Gamma_mul_Gamma_add`: $`\Gamma(s) \Gamma(s + a)` is
  integrable on every vertical line $`\operatorname{Re} s = \sigma` with neither $`\sigma` nor
  $`\sigma + \operatorname{Re} a` a nonpositive integer.
* {forward}`Complex.mellinInv_Gamma`: Mellin inversion of $`\Gamma` on
  $`\operatorname{Re} s = \sigma > 0` gives $`e^{-x}`.
* {forward}`Complex.integral_cpow_neg_mul_Gamma`: the same formula as the unnormalised vertical
  integral $`\int y^{-(\sigma + i t)} \Gamma(\sigma + i t) \, dt = 2\pi e^{-y}`.

## References

* E. C. Titchmarsh, _The Theory of Functions_, §4.42 (the Euler integral) and §9.5 (Mellin
  inversion).
* D. Goldfeld, _A simple proof of Siegel's theorem_, Proc. Nat. Acad. Sci. USA 71 (1974), 1055
  (the smoothing kernel $`\Gamma(s) x^s` in the proof of Siegel's theorem).
-/

public section

open Real Set MeasureTheory Filter
open Complex hiding exp continuous_exp

namespace Complex

/-- On the right half-plane the complex Gamma function is bounded by the real Gamma function of
the real part: $`\|\Gamma(s)\| \le \Gamma(\operatorname{Re} s)`. -/
theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, GammaIntegral, ← integral_norm_exp_neg_mul_cpow hs]
  exact norm_integral_le_integral_norm _

/-- The bound $`\|\Gamma(s)\| \le 1` holds at every height in the closed strip
$`1 \le \operatorname{Re} s \le 2`. -/
theorem norm_Gamma_le_one_of_re_mem_Icc {s : ℂ} (hs : s.re ∈ Icc 1 2) : ‖Gamma s‖ ≤ 1 := by
  have hre : 0 < s.re := zero_lt_one.trans_le hs.1
  exact (norm_Gamma_le_Gamma_re hre).trans (Real.Gamma_le_one_of_mem_Icc hs)

/-- The polynomial decay of the Gamma function on vertical lines:
$`\|\Gamma(s)\| \|s\| \|s + 1\| \cdots \|s + n - 1\| \le \Gamma(\operatorname{Re} s + n)` whenever
$`\operatorname{Re} s + n > 0`. This holds also at the poles of $`\Gamma` in the half-plane
$`\operatorname{Re} s > -n`, where one of the factors $`s + k` vanishes. -/
theorem norm_Gamma_mul_prod_norm_le {s : ℂ} {n : ℕ} (hs : 0 < s.re + n) :
    ‖Gamma s‖ * ∏ k ∈ Finset.range n, ‖s + k‖ ≤ Real.Gamma (s.re + n) := by
  induction n generalizing s with
  | zero => simpa using norm_Gamma_le_Gamma_re (by simpa using hs)
  | succ n ih =>
    rcases eq_or_ne s 0 with rfl | hs0
    · simp only [Finset.prod_range_succ', zero_add, Nat.cast_zero, norm_zero, mul_zero]
      exact (Real.Gamma_pos_of_pos (by simpa using hs)).le
    have h := ih (s := s + 1) (by push_cast at hs ⊢; simp only [add_re, one_re]; linarith)
    have hΓ : ‖Gamma (s + 1)‖ = ‖s‖ * ‖Gamma s‖ := by rw [Gamma_add_one s hs0, norm_mul]
    have hprod : ∏ k ∈ Finset.range n, ‖s + ((k + 1 : ℕ) : ℂ)‖ =
        ∏ k ∈ Finset.range n, ‖s + 1 + k‖ :=
      Finset.prod_congr rfl fun k _ ↦ by push_cast; ring_nf
    rw [Finset.prod_range_succ', hprod,
      show s.re + ((n + 1 : ℕ) : ℝ) = (s + 1).re + n by simp; ring]
    calc _ = ‖Gamma (s + 1)‖ * ∏ k ∈ Finset.range n, ‖s + 1 + k‖ := by rw [hΓ]; simp; ring
      _ ≤ _ := h

/-- On the vertical line $`\operatorname{Re} s = -k` through a pole of the Gamma function,
$`\|\Gamma(s)\| |\operatorname{Im} s| \le 1`, so $`\Gamma` grows at most like
$`1 / |\operatorname{Im} s|` as {lean}`s` approaches the pole vertically. At the pole itself both
factors vanish. -/
theorem norm_Gamma_mul_abs_im_le_one {s : ℂ} {k : ℕ} (hs : s.re = -k) :
    ‖Gamma s‖ * |s.im| ≤ 1 := by
  have h := norm_Gamma_mul_prod_norm_le (s := s) (n := k + 1) (by rw [hs]; push_cast; linarith)
  rw [hs, show -(k : ℝ) + ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring, Real.Gamma_one,
    Finset.prod_range_succ] at h
  have hk : ‖s + k‖ = |s.im| := by
    have : s + k = (s.im : ℂ) * I := by apply Complex.ext <;> simp [hs]
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  -- the factors `s + j` with `j < k` have real part `j - k ≤ -1`
  have hone : 1 ≤ ∏ j ∈ Finset.range k, ‖s + j‖ := by
    refine Finset.one_le_prod₀ fun j hj ↦ ?_
    have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hj
    refine le_trans ?_ (abs_re_le_norm _)
    rw [add_re, hs, natCast_re, abs_of_neg (by linarith)]
    linarith
  rw [hk] at h
  calc ‖Gamma s‖ * |s.im| = ‖Gamma s‖ * |s.im| * 1 := (mul_one _).symm
    _ ≤ ‖Gamma s‖ * |s.im| * ∏ j ∈ Finset.range k, ‖s + j‖ :=
      mul_le_mul_of_nonneg_left hone (by positivity)
    _ ≤ 1 := by linarith

/-- On a vertical line $`\operatorname{Re} s = \sigma` avoiding the poles of the Gamma function,
$`\Gamma(\sigma + i t)` decays faster than every power of $`|t|`: for every {lean}`m`,
$`\|\Gamma(\sigma + i t)\|` is bounded by a constant multiple of $`(1 + t^2)^{-m}`. -/
theorem exists_norm_Gamma_le_mul_inv_one_add_sq_pow {σ : ℝ} (hσ : ∀ n : ℕ, σ ≠ -n) (m : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖Gamma (σ + t * I)‖ ≤ C * ((1 + t ^ 2) ^ m)⁻¹ := by
  obtain ⟨n, hn2, hn⟩ : ∃ n : ℕ, 2 * m ≤ n ∧ 0 < σ + n :=
    ⟨⌈-σ⌉₊ + 2 * m + 1, by omega, by push_cast; linarith [Nat.le_ceil (-σ)]⟩
  set c : ℝ := ∏ k ∈ Finset.range n, min ((σ + k) ^ 2) 1
  have hc : 0 < c := Finset.prod_pos fun k _ ↦ lt_min (by
    have : σ + k ≠ 0 := fun h ↦ hσ k (by linarith)
    positivity) one_pos
  refine ⟨Real.Gamma (σ + n) / √c, fun t ↦ ?_⟩
  set s : ℂ := σ + t * I
  have hre : s.re = σ := by simp [s]
  have hT : 0 < 1 + t ^ 2 := by positivity
  -- each factor satisfies `‖s + k‖² ≥ min ((σ + k)², 1) (1 + t²)`
  have hfac (k : ℕ) : min ((σ + k) ^ 2) 1 * (1 + t ^ 2) ≤ ‖s + k‖ ^ 2 := by
    have : ‖s + k‖ ^ 2 = (σ + k) ^ 2 + t ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; simp [s]; ring
    rw [this]
    nlinarith [min_le_left ((σ + k) ^ 2) 1, min_le_right ((σ + k) ^ 2) 1, sq_nonneg t,
      le_min (sq_nonneg (σ + k)) zero_le_one]
  have hprod : c * ((1 + t ^ 2) ^ m) ^ 2 ≤ (∏ k ∈ Finset.range n, ‖s + k‖) ^ 2 := by
    calc c * ((1 + t ^ 2) ^ m) ^ 2 ≤ c * (1 + t ^ 2) ^ n := by
          rw [← pow_mul, mul_comm m]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by nlinarith) hn2) hc.le
      _ = ∏ k ∈ Finset.range n, min ((σ + k) ^ 2) 1 * (1 + t ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range n, ‖s + k‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (le_min (sq_nonneg _) zero_le_one) hT.le)
            fun k _ ↦ hfac k
      _ = _ := Finset.prod_pow _ _ _
  have hbound := norm_Gamma_mul_prod_norm_le (s := s) (n := n) (by rw [hre]; exact hn)
  rw [hre] at hbound
  have hsq : (√c * (1 + t ^ 2) ^ m) ^ 2 ≤ (∏ k ∈ Finset.range n, ‖s + k‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hc.le]
  have hP : √c * (1 + t ^ 2) ^ m ≤ ∏ k ∈ Finset.range n, ‖s + k‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (Finset.prod_nonneg fun k _ ↦ norm_nonneg _) hsq
  rw [show Real.Gamma (σ + n) / √c * ((1 + t ^ 2) ^ m)⁻¹ =
      Real.Gamma (σ + n) / (√c * (1 + t ^ 2) ^ m) by field_simp, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans hbound

/-- Explicit polynomial vertical decay of $`\Gamma` in the strip $`-1 < \operatorname{Re} s < 0`:
for every $`m : \mathbb{N}`,
$`\|\Gamma(s)\| \le (2 m + 1)! / (-\operatorname{Re} s (\operatorname{Re} s + 1) (1 + (\operatorname{Im} s)^2)^{m + 1})`.
-/
theorem norm_Gamma_le_of_re_mem_Ioo {s : ℂ} (hs : s.re ∈ Ioo (-1) 0) (m : ℕ) :
    ‖Gamma s‖ ≤ ((2 * m + 1).factorial : ℝ) / (-s.re * (s.re + 1) * (1 + s.im ^ 2) ^ (m + 1)) := by
  have hbound := norm_Gamma_mul_prod_norm_le (s := s) (n := 2 * m + 2)
    (by push_cast; linarith [hs.1])
  have hΓ_le : Real.Gamma (s.re + (2 * m + 2 : ℕ)) ≤ (2 * m + 1).factorial := by
    have hconv := Real.convexOn_Gamma.le_max_of_mem_Icc (x := (1 : ℝ))
      (y := ((2 * m + 1 : ℕ) : ℝ) + 1) (z := s.re + (2 * m + 2 : ℕ))
      (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by positivity))
      ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩
    rw [Real.Gamma_one, Real.Gamma_nat_eq_factorial] at hconv
    exact hconv.trans (max_le (Nat.one_le_cast.mpr (Nat.factorial_pos _)) le_rfl)
  have hsq (k : ℕ) : ‖s + k‖ ^ 2 = (s.re + k) ^ 2 + s.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have h0 : (-s.re) ^ 2 * (1 + s.im ^ 2) ≤ ‖s + (0 : ℕ)‖ ^ 2 := by
    have hre_sq : (-s.re) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    rw [hsq 0]; push_cast
    nlinarith [mul_le_of_le_one_left (sq_nonneg s.im) hre_sq]
  have h1 : (s.re + 1) ^ 2 * (1 + s.im ^ 2) ≤ ‖s + (1 : ℕ)‖ ^ 2 := by
    have hre_sq : (s.re + 1) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    rw [hsq 1]; push_cast
    nlinarith [mul_le_of_le_one_left (sq_nonneg s.im) hre_sq]
  have htail : (1 + s.im ^ 2) ^ (2 * m) ≤
      ∏ k ∈ Finset.range (2 * m), ‖s + ((k + 2 : ℕ) : ℂ)‖ ^ 2 := by
    calc (1 + s.im ^ 2) ^ (2 * m)
        = ∏ _k ∈ Finset.range (2 * m), (1 + s.im ^ 2) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range (2 * m), ‖s + ((k + 2 : ℕ) : ℂ)‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
            rw [hsq (k + 2)]; push_cast; nlinarith [hs.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hprod_sq : (-s.re * (s.re + 1) * (1 + s.im ^ 2) ^ (m + 1)) ^ 2 ≤
      (∏ k ∈ Finset.range (2 * m + 2), ‖s + k‖) ^ 2 := by
    rw [← Finset.prod_pow, Finset.prod_range_succ', Finset.prod_range_succ']
    calc (-s.re * (s.re + 1) * (1 + s.im ^ 2) ^ (m + 1)) ^ 2
        = (1 + s.im ^ 2) ^ (2 * m) * ((s.re + 1) ^ 2 * (1 + s.im ^ 2)) *
            ((-s.re) ^ 2 * (1 + s.im ^ 2)) := by
          rw [pow_succ _ m, mul_pow (-s.re * (s.re + 1)), mul_pow ((1 + s.im ^ 2) ^ m),
            ← pow_mul, mul_comm m 2]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul htail h1 (by positivity) (by positivity)) h0
          (by positivity) (by positivity)
  have hpos : 0 < -s.re * (s.re + 1) * (1 + s.im ^ 2) ^ (m + 1) :=
    mul_pos (mul_pos (by linarith [hs.2]) (by linarith [hs.1])) (by positivity)
  have hprod : -s.re * (s.re + 1) * (1 + s.im ^ 2) ^ (m + 1) ≤
      ∏ k ∈ Finset.range (2 * m + 2), ‖s + k‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hprod_sq
  rw [le_div_iff₀ hpos]
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (hbound.trans hΓ_le)

/-- Uniform polynomial decay of $`\Gamma` on horizontal segments across a closed vertical strip: for
every $`\sigma_0, \sigma_1 : \mathbb{R}` and $`m : \mathbb{N}`, there is $`C \ge 0` such that
$`\|\Gamma(s)\| \le C / |\operatorname{Im} s|^m` whenever
$`\operatorname{Re} s \in [\sigma_0, \sigma_1]` and $`1 \le |\operatorname{Im} s|`. -/
theorem exists_norm_Gamma_le_div_pow_of_re_mem_Icc (σ₀ σ₁ : ℝ) (m : ℕ) :
    ∃ C ≥ 0, ∀ s : ℂ, s.re ∈ Icc σ₀ σ₁ → 1 ≤ |s.im| → ‖Gamma s‖ ≤ C / |s.im| ^ m := by
  set n : ℕ := ⌈-σ₀⌉₊ + m + 1
  have hn0 : 0 < σ₀ + n := by
    dsimp [n]; push_cast; linarith [Nat.le_ceil (-σ₀)]
  have hcont : ContinuousOn Real.Gamma (Icc (σ₀ + n) (σ₁ + n)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x hx ↦ hn0.trans_le hx.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun s hs him ↦ ?_⟩
  have hpos : 0 < |s.im| ^ m := pow_pos (by linarith) m
  rw [le_div_iff₀ hpos]
  have hs_n : 0 < s.re + n := hn0.trans_le (by linarith [hs.1])
  have hbound := norm_Gamma_mul_prod_norm_le (s := s) (n := n) hs_n
  have hΓ_le : Real.Gamma (s.re + n) ≤ max C 0 := by
    have hmem : s.re + n ∈ Icc (σ₀ + n) (σ₁ + n) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC _ hmem).trans (le_max_left _ _))
  have him_pow : |s.im| ^ m ≤ ∏ k ∈ Finset.range n, ‖s + k‖ := by
    calc |s.im| ^ m ≤ |s.im| ^ n := pow_le_pow_right₀ him (by dsimp [n]; omega)
      _ = ∏ _k ∈ Finset.range n, |s.im| := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range n, ‖s + k‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
            simpa using abs_im_le_norm (s + k)
  exact (mul_le_mul_of_nonneg_left him_pow (norm_nonneg _)).trans (hbound.trans hΓ_le)

/-- {name}`Complex.Gamma` is continuous at every {lean}`s` whose real part is not a nonpositive
integer. -/
theorem continuousAt_Gamma_of_re_ne_neg_nat {s : ℂ} (hs : ∀ n : ℕ, s.re ≠ -n) :
    ContinuousAt Gamma s :=
  continuousAt_Gamma s fun m hm ↦ hs m (by simpa using congrArg re hm)

/-- Along any vertical line $`y \mapsto w + i y` avoiding the nonpositive-integer poles
($`\operatorname{Re} w \notin -\mathbb{N}`), $`y \mapsto \Gamma(w + i y)` is continuous on
$`\mathbb{R}`. -/
theorem continuous_Gamma_add_mul_I {w : ℂ} (hw : ∀ n : ℕ, w.re ≠ -n) :
    Continuous fun y : ℝ ↦ Gamma (w + y * I) :=
  continuous_iff_continuousAt.mpr fun y ↦
    (continuousAt_Gamma_of_re_ne_neg_nat (by simpa using hw)).comp (by fun_prop)

/-- Along any vertical line $`y \mapsto w - i y` avoiding the nonpositive-integer poles
($`\operatorname{Re} w \notin -\mathbb{N}`), $`y \mapsto \Gamma(w - i y)` is continuous on
$`\mathbb{R}`. -/
theorem continuous_Gamma_sub_mul_I {w : ℂ} (hw : ∀ n : ℕ, w.re ≠ -n) :
    Continuous fun y : ℝ ↦ Gamma (w - y * I) :=
  continuous_iff_continuousAt.mpr fun y ↦
    (continuousAt_Gamma_of_re_ne_neg_nat (by simpa [sub_eq_add_neg] using hw)).comp (by fun_prop)

/-- The Gamma function is integrable on every vertical line $`\operatorname{Re} s = \sigma` which
avoids its poles, that is, for {lean}`σ` not a nonpositive integer. -/
theorem verticalIntegrable_Gamma {σ : ℝ} (hσ : ∀ n : ℕ, σ ≠ -n) :
    VerticalIntegrable Gamma σ := by
  obtain ⟨C, hC⟩ := exists_norm_Gamma_le_mul_inv_one_add_sq_pow hσ 1
  exact (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_Gamma_add_mul_I (by simpa using hσ)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by simpa using hC t)

/-- Because $`\Gamma(\sigma + i t)` decays faster than every power of $`|t|`, multiplying any
measurable function {lean}`g` that is almost everywhere polynomially bounded on
$`\operatorname{Re} w = \sigma` ({lean}`σ` not a nonpositive integer) by $`\Gamma` produces a
vertically integrable function. -/
theorem verticalIntegrable_Gamma_smul_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {σ C : ℝ} {m : ℕ} (hσ : ∀ n : ℕ, σ ≠ -n)
    (hmeas : AEStronglyMeasurable fun t : ℝ ↦ g (σ + t * I))
    (hg : ∀ᵐ t : ℝ, ‖g (σ + t * I)‖ ≤ C * (1 + t ^ 2) ^ m) :
    VerticalIntegrable (fun w ↦ Gamma w • g w) σ := by
  obtain ⟨A, hA⟩ := exists_norm_Gamma_le_mul_inv_one_add_sq_pow hσ (m + 1)
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg (Gamma σ)).trans (by simpa using hA 0)
  refine (integrable_inv_one_add_sq.const_mul (A * C)).mono'
    ((continuous_Gamma_add_mul_I (by simpa using hσ)).aestronglyMeasurable.smul hmeas)
    (hg.mono fun t hgt ↦ ?_)
  calc ‖Gamma (σ + t * I) • g (σ + t * I)‖
      = ‖Gamma (σ + t * I)‖ * ‖g (σ + t * I)‖ := norm_smul _ _
    _ ≤ (A * ((1 + t ^ 2) ^ (m + 1))⁻¹) * (C * (1 + t ^ 2) ^ m) :=
        mul_le_mul (hA t) hgt (norm_nonneg _) (mul_nonneg hA0 (by positivity))
    _ = A * C * (1 + t ^ 2)⁻¹ := by rw [pow_succ]; field_simp

/-- If {lean}`f` is integrable on the vertical line $`\operatorname{Re} s = \sigma` and {lean}`w`
maps that line continuously into the vertical line $`\operatorname{Re} s = \tau`, with {lean}`τ` not
a nonpositive integer, then $`s \mapsto f s \Gamma(w s)` is integrable on
$`\operatorname{Re} s = \sigma`, since $`\Gamma` is continuous and bounded on
$`\operatorname{Re} s = \tau`. -/
theorem VerticalIntegrable.mul_Gamma_comp {f w : ℂ → ℂ} {σ τ : ℝ} (hf : VerticalIntegrable f σ)
    (hτ : ∀ n : ℕ, τ ≠ -n) (hw : Continuous w) (hwτ : ∀ y : ℝ, (w (σ + y * I)).re = τ) :
    VerticalIntegrable (fun s ↦ f s * Gamma (w s)) σ := by
  have hline (y : ℝ) : w (σ + y * I) = ↑τ + ↑(w (σ + y * I)).im * I := by
    apply Complex.ext <;> simp [hwτ]
  obtain ⟨C, hC⟩ := exists_norm_Gamma_le_mul_inv_one_add_sq_pow hτ 0
  refine hf.mul_bdd (c := C) ?_
    (Eventually.of_forall fun y ↦ by simpa [← hline] using hC (w (σ + y * I)).im)
  refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y ↦ ?_)
  exact (continuousAt_Gamma_of_re_ne_neg_nat (by simpa [hwτ] using hτ)).comp (by fun_prop)

/-- On every vertical line $`\operatorname{Re} t = \sigma` with neither {lean}`σ` nor
$`\sigma + \operatorname{Re} a` a nonpositive integer, the product $`\Gamma(t) \Gamma(t + a)` is
integrable. -/
theorem verticalIntegrable_Gamma_mul_Gamma_add {a : ℂ} {σ : ℝ} (hσ : ∀ n : ℕ, σ ≠ -n)
    (haσ : ∀ n : ℕ, σ + a.re ≠ -n) :
    VerticalIntegrable (fun t ↦ Gamma t * Gamma (t + a)) σ :=
  (verticalIntegrable_Gamma hσ).mul_Gamma_comp haσ (by fun_prop) fun y ↦ by simp

/-- Mellin inversion for the Gamma function: on every vertical line
$`\operatorname{Re} s = \sigma > 0`,
$`\frac{1}{2\pi} \int x^{-(\sigma + i t)} \Gamma(\sigma + i t) \, dt = e^{-x}` for $`x > 0`.
-/
theorem mellinInv_Gamma {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    mellinInv σ Gamma x = Real.exp (-x) := by
  have hM (t : ℝ) := TauCeti.hasMellin_exp_neg (z := σ + t * I) (by simpa using hσ)
  have hline (t : ℝ) : Gamma (σ + t * I) = mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) (σ + t * I) :=
    (hM t).2.symm
  have hint : VerticalIntegrable (mellin fun u : ℝ ↦ (Real.exp (-u) : ℂ)) σ := by
    refine (verticalIntegrable_Gamma fun n h ↦ ?_).congr (Eventually.of_forall hline)
    linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]
  have hconv : MellinConvergent (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) σ := by simpa using (hM 0).1
  have h := mellinInv_mellin_eq σ _ hx hconv hint (by fun_prop)
  rw [← h, mellinInv, mellinInv]
  simp_rw [hline]

/-- Mellin inversion for the Gamma function as an integral: on every vertical line
$`\operatorname{Re} s = \sigma > 0`,
$`\int y^{-(\sigma + i t)} \Gamma(\sigma + i t) \, dt = 2\pi e^{-y}` for $`y > 0`. -/
theorem integral_cpow_neg_mul_Gamma {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, (y : ℂ) ^ (-(σ + t * I)) * Gamma (σ + t * I) = 2 * π * Real.exp (-y) := by
  have h := mellinInv_Gamma hσ hy
  rw [mellinInv, real_smul] at h
  simp only [smul_eq_mul] at h
  rw [← h, ← mul_assoc,
    show (2 * π : ℂ) * ((1 / (2 * π) : ℝ) : ℂ) = 1 by push_cast; field_simp, one_mul]

end Complex
