/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.PowDivFactorial
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecificLimits.SqrtFactorial
import TauCeti.Data.Nat.Factorial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Tychonoff's example of non-uniqueness for the heat equation

Functions $`u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}` take the time first, so $`u(t)` is the
spatial slice at time $`t`, and the heat equation $`\partial_t u = \partial_x^2 u` reads
{lean}`∀ (u : ℝ → ℝ → ℝ) (t x : ℝ), deriv (fun s ↦ u s x) t = iteratedDeriv 2 (u t) x`.

Tychonoff's comparison principle
({name (scope := "TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Tychonoff")}`TauCeti.PDE.nonpos_of_deriv_le_iteratedDeriv_two_of_le_mul_exp`)
shows that a solution of the Cauchy problem bounded by $`C \exp(a x^2)` is determined by its initial
values. This file proves that the growth condition cannot be dropped: Tychonoff's series

$`u(t, x) = \sum_k \varphi^{(k)}(t) x^{2k} / (2k)!`, $`\varphi(t) = \exp (-1 / t^2)` for $`t > 0`,
$`\varphi(t) = 0` for $`t \le 0`,

is a smooth solution of the heat equation on all of $`\mathbb{R}^2` which vanishes for $`t \le 0`,
while $`u(t, 0) = \exp (-1 / t^2) > 0` for $`t > 0`. Formally $`\partial_x^2` maps the term
$`\varphi^{(k+1)} x^{2(k+1)} / (2k + 2)!` to $`\varphi^{(k+1)} x^{2k} / (2k)!`, which is
$`\partial_t` of the term $`\varphi^{(k)} x^{2k} / (2k)!`.

## The argument

For $`t > 0` the function $`\zeta \mapsto \exp (-1 / \zeta^2)` is holomorphic on the disc of radius
$`t / 2` about $`t`, and on its boundary $`\operatorname{Re} \zeta^{-2} \ge 2 / (9 t^2)`. Cauchy's
estimate gives $`|\varphi^{(n)}(t)| \le n! (2/t)^n \exp (-2 / (9 t^2))`, and maximising over $`t`
the Gevrey bound $`|\varphi^{(n)}(t)| \le 3^n n! \sqrt{n!}` for all $`t`. The first bound also shows
that every derivative vanishes to second order as $`t \to 0^+`, which proves that $`\varphi` is
smooth with $`\varphi^{(n)} = 0` on $`(-\infty, 0]`.

Since $`(2k)! \ge (k!)^2`, the Gevrey bound makes the series of every termwise derivative
$`\partial_t^j \partial_x^m` converge uniformly for $`x` in a bounded set, with terms of size
$`\rho^k / \sqrt{k!}`. The termwise derivatives in $`t` and in $`x` ({name}`hasDerivAt_tsum`) give
the heat equation, and these locally summable bounds give joint smoothness
({name}`TauCeti.contDiff_tsum_of_locally_summable`).

## Main declarations

All declarations are in the TauCeti.PDE namespace.

* {forward (full := TauCeti.PDE.tychonoffProfile)}`tychonoffProfile`: the profile $`\varphi`.
* {forward (full := TauCeti.PDE.contDiff_tychonoffProfile)}`contDiff_tychonoffProfile`,
  {forward (full := TauCeti.PDE.iteratedDeriv_tychonoffProfile_of_nonpos)}`iteratedDeriv_tychonoffProfile_of_nonpos`:
  $`\varphi` is smooth and flat on $`(-\infty, 0]`.
* {forward (full := TauCeti.PDE.abs_iteratedDeriv_tychonoffProfile_le_of_pos)}`abs_iteratedDeriv_tychonoffProfile_le_of_pos`,
  {forward (full := TauCeti.PDE.abs_iteratedDeriv_tychonoffProfile_le)}`abs_iteratedDeriv_tychonoffProfile_le`:
  the Cauchy and Gevrey bounds for the derivatives of $`\varphi`.
* {forward (full := TauCeti.PDE.tychonoffSolution)}`tychonoffSolution`: Tychonoff's series, with its
  defining formula
  {forward (full := TauCeti.PDE.tychonoffSolution_eq_tsum)}`tychonoffSolution_eq_tsum`, and
  {forward (full := TauCeti.PDE.summable_tychonoffSolution)}`summable_tychonoffSolution`, its
  convergence.
* {forward (full := TauCeti.PDE.contDiff_uncurry_tychonoffSolution)}`contDiff_uncurry_tychonoffSolution`:
  Tychonoff's solution is smooth on $`\mathbb{R}^2`.
* {forward (full := TauCeti.PDE.hasDerivAt_tychonoffSolution)}`hasDerivAt_tychonoffSolution`: it
  solves the heat equation everywhere.
* {forward (full := TauCeti.PDE.tychonoffSolution_of_nonpos)}`tychonoffSolution_of_nonpos`,
  {forward (full := TauCeti.PDE.tychonoffSolution_zero_right)}`tychonoffSolution_zero_right`: it
  vanishes for $`t \le 0`, and $`u(t, 0) = \varphi(t)`.
* {forward (full := TauCeti.PDE.tychonoff_nonuniqueness)}`tychonoff_nonuniqueness`: these facts
  together.

## References

* A. Tychonoff, _Théorèmes d'unicité pour l'équation de la chaleur_, Mat. Sb. 42 (1935),
  199–216.
* S. Angenent, _The heat equation — Tychonov's solution_, lecture notes for Math 819,
  University of Wisconsin, 2016,
  https://people.math.wisc.edu/~angenent/819.2016f/heatequationTychonov.html
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Set Filter Topology Asymptotics Metric Nat
open scoped ContDiff

/-! ### The profile -/

/-- *Tychonoff's profile* $`\varphi(t) = \exp (-1 / t^2)` for $`t > 0` and $`\varphi(t) = 0` for
$`t \le 0`. It is smooth on $`\mathbb{R}`, vanishes with all its derivatives on $`(-\infty, 0]`, and
its derivatives satisfy the Gevrey bound $`|\varphi^{(n)}(t)| \le 3^n n! \sqrt{n!}`
({forward}`abs_iteratedDeriv_tychonoffProfile_le`). -/
def tychonoffProfile (t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-1 / t ^ 2) else 0

/-- For $`t > 0`, Tychonoff's profile is $`\exp (-1 / t^2)`. -/
theorem tychonoffProfile_of_pos {t : ℝ} (ht : 0 < t) :
    tychonoffProfile t = Real.exp (-1 / t ^ 2) := by
  simp [tychonoffProfile, ht]

/-- Tychonoff's profile vanishes for $`t \le 0`. -/
theorem tychonoffProfile_of_nonpos {t : ℝ} (ht : t ≤ 0) : tychonoffProfile t = 0 := by
  simp [tychonoffProfile, ht.not_gt]

/-- Tychonoff's profile is positive for $`t > 0`. -/
theorem tychonoffProfile_pos {t : ℝ} (ht : 0 < t) : 0 < tychonoffProfile t := by
  rw [tychonoffProfile_of_pos ht]
  exact Real.exp_pos _

/-- The holomorphic function $`\zeta \mapsto \exp (-1 / \zeta^2)` on $`\mathbb{C} \setminus \{0\}`,
which extends the profile from $`(0, \infty)`. -/
private def cprofile (z : ℂ) : ℂ :=
  Complex.exp (-1 / z ^ 2)

private theorem analyticOnNhd_cprofile : AnalyticOnNhd ℂ cprofile {0}ᶜ := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
  have hz : z ≠ 0 := Set.mem_compl_singleton_iff.1 hz
  unfold cprofile
  fun_prop (disch := exact pow_ne_zero 2 hz)

private theorem differentiableAt_iteratedDeriv_cprofile (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (iteratedDeriv n cprofile) z := by
  rw [iteratedDeriv_eq_iterate]
  exact (analyticOnNhd_cprofile.iterated_deriv n z hz).differentiableAt

/-- On the circle $`|\zeta - t| = t / 2`, the real part of $`\zeta^{-2}` is at least $`2 / (9 t^2)`.
-/
private theorem le_re_inv_sq {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z - t‖ = t / 2) :
    2 / (9 * t ^ 2) ≤ ((z ^ 2)⁻¹).re := by
  have hsq : (z.re - t) ^ 2 + z.im ^ 2 = t ^ 2 / 4 := by
    have := congrArg (· ^ 2) hz
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero] at this
    nlinarith [this]
  have hre : t / 2 ≤ z.re := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - t / 2)]
  have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by nlinarith
  simp only [Complex.inv_re, Complex.normSq_apply, sq, Complex.mul_re, Complex.mul_im]
  rw [div_le_div_iff₀ (by positivity) (by nlinarith [mul_pos hpos hpos])]
  nlinarith [sq_nonneg (z.re - 3 / 5 * t), mul_pos ht ht]

/-- *Cauchy's estimate* for the holomorphic extension of the profile, on the disc of radius
$`t / 2` about $`t > 0`. -/
private theorem norm_iteratedDeriv_cprofile_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖iteratedDeriv n cprofile t‖ ≤ n ! * Real.exp (-2 / (9 * t ^ 2)) / (t / 2) ^ n := by
  have ht2 : 0 < t / 2 := by positivity
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n ht2
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ ht2.ne']
    refine fun z hz => (analyticOnNhd_cprofile z ?_).differentiableAt.differentiableWithinAt
    rintro rfl
    have : ‖(0 : ℂ) - t‖ ≤ t / 2 := mem_closedBall_iff_norm.1 hz
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le] at this
    linarith
  · intro z hz
    rw [cprofile, Complex.norm_exp, neg_div, one_div, Complex.neg_re, Real.exp_le_exp, neg_div,
      neg_le_neg_iff]
    exact le_re_inv_sq ht (mem_sphere_iff_norm.1 hz)

/-- The candidate for the {lean}`n`-th derivative of the profile: the real part of the {lean}`n`-th
complex derivative of $`\zeta \mapsto \exp (-1 / \zeta^2)` for $`t > 0`, and $`0` for $`t \le 0`. -/
private def profileDeriv (n : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then (iteratedDeriv n cprofile t).re else 0

private theorem profileDeriv_zero : profileDeriv 0 = tychonoffProfile := by
  ext t
  unfold profileDeriv tychonoffProfile
  split_ifs
  · rw [iteratedDeriv_zero, cprofile]
    norm_cast
  · rfl

/-- The Gaussian factor of the Cauchy estimate absorbs powers:
$`(2 |y|)^n \exp (-(2/9) y^2) \le 3^n \sqrt{n!}`, the case $`a = 2 / 9` of
{name}`TauCeti.abs_pow_mul_exp_neg_mul_sq_le`. -/
private theorem two_mul_abs_pow_mul_exp_le (n : ℕ) (y : ℝ) :
    (2 * |y|) ^ n * Real.exp (-(2 / 9 * y ^ 2)) ≤ 3 ^ n * √(n ! : ℝ) := by
  have h4 : (2 * (2 / 9) : ℝ) ^ n = ((2 / 3) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  calc (2 * |y|) ^ n * Real.exp (-(2 / 9 * y ^ 2))
      = 2 ^ n * (|y| ^ n * Real.exp (-(2 / 9) * y ^ 2)) := by ring_nf
    _ ≤ 2 ^ n * √(n ! / (2 * (2 / 9)) ^ n) := by
        gcongr
        exact abs_pow_mul_exp_neg_mul_sq_le (by norm_num) n y
    _ = 3 ^ n * √(n ! : ℝ) := by
        rw [h4, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity), div_pow]
        field_simp

private theorem profileDeriv_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) : profileDeriv n t = 0 := by
  simp [profileDeriv, ht.not_gt]

private theorem profileDeriv_of_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    profileDeriv n t = (iteratedDeriv n cprofile t).re := by
  simp [profileDeriv, ht]

/-- Cauchy's estimate for the candidate derivatives. -/
private theorem abs_profileDeriv_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    |profileDeriv n t| ≤ n ! * (2 * |t⁻¹|) ^ n * Real.exp (-(2 / 9 * t⁻¹ ^ 2)) := by
  rw [profileDeriv_of_pos n ht]
  refine (Complex.abs_re_le_norm _).trans ((norm_iteratedDeriv_cprofile_le n ht).trans_eq ?_)
  have h1 : (2 * t⁻¹) ^ n = ((t / 2) ^ n)⁻¹ := by rw [← inv_pow, inv_div, div_eq_mul_inv]
  have h2 : -2 / (9 * t ^ 2) = -(2 / 9 * t⁻¹ ^ 2) := by ring
  rw [abs_of_pos (inv_pos.2 ht), h1, h2, div_eq_mul_inv]
  ring

private theorem abs_profileDeriv_le_gevrey (n : ℕ) (t : ℝ) :
    |profileDeriv n t| ≤ 3 ^ n * n ! * √(n ! : ℝ) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [profileDeriv_of_nonpos n ht, abs_zero]
    positivity
  calc |profileDeriv n t| ≤ n ! * ((2 * |t⁻¹|) ^ n * Real.exp (-(2 / 9 * t⁻¹ ^ 2))) := by
        rw [← mul_assoc]; exact abs_profileDeriv_le n ht
    _ ≤ n ! * (3 ^ n * √(n ! : ℝ)) :=
        mul_le_mul_of_nonneg_left (two_mul_abs_pow_mul_exp_le n t⁻¹) (by positivity)
    _ = 3 ^ n * n ! * √(n ! : ℝ) := by ring

/-- The candidate derivatives vanish to second order at $`0`. -/
private theorem abs_profileDeriv_le_mul_sq (n : ℕ) (t : ℝ) :
    |profileDeriv n t| ≤ n ! * 3 ^ (n + 2) * √((n + 2) ! : ℝ) / 4 * t ^ 2 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [profileDeriv_of_nonpos n ht, abs_zero]
    positivity
  have hpow : (2 * |t⁻¹|) ^ n = t ^ 2 / 4 * (2 * |t⁻¹|) ^ (n + 2) := by
    rw [abs_of_pos (inv_pos.2 ht), pow_add]
    field_simp
    norm_num
  calc |profileDeriv n t|
      ≤ n ! * t ^ 2 / 4 * ((2 * |t⁻¹|) ^ (n + 2) * Real.exp (-(2 / 9 * t⁻¹ ^ 2))) := by
        refine (abs_profileDeriv_le n ht).trans_eq ?_
        rw [hpow]; ring
    _ ≤ n ! * t ^ 2 / 4 * (3 ^ (n + 2) * √((n + 2) ! : ℝ)) :=
        mul_le_mul_of_nonneg_left (two_mul_abs_pow_mul_exp_le (n + 2) t⁻¹) (by positivity)
    _ = n ! * 3 ^ (n + 2) * √((n + 2) ! : ℝ) / 4 * t ^ 2 := by ring

private theorem hasDerivAt_profileDeriv (n : ℕ) (t : ℝ) :
    HasDerivAt (profileDeriv n) (profileDeriv (n + 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [profileDeriv_of_nonpos (n + 1) ht.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs => profileDeriv_of_nonpos n hs.le)
  · rw [profileDeriv_of_nonpos (n + 1) le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, profileDeriv_of_nonpos n le_rfl, sub_zero, smul_zero]
    refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id one_lt_two)
    refine IsBigO.of_bound (n ! * 3 ^ (n + 2) * √((n + 2) ! : ℝ) / 4) ?_
    refine Eventually.of_forall fun h => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
    exact abs_profileDeriv_le_mul_sq n h
  · rw [profileDeriv_of_pos (n + 1) ht, iteratedDeriv_succ]
    have hd := (differentiableAt_iteratedDeriv_cprofile n
      (Complex.ofReal_ne_zero.2 ht.ne')).hasDerivAt.real_of_complex
    exact hd.congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs => profileDeriv_of_pos n hs)

private theorem iteratedDeriv_tychonoffProfile_eq (n : ℕ) :
    iteratedDeriv n tychonoffProfile = profileDeriv n :=
  profileDeriv_zero ▸ iteratedDeriv_eq_of_derivative_tower hasDerivAt_profileDeriv n

/-- Tychonoff's profile is smooth. -/
theorem contDiff_tychonoffProfile : ContDiff ℝ ∞ tychonoffProfile :=
  profileDeriv_zero ▸ contDiff_of_derivative_tower profileDeriv hasDerivAt_profileDeriv

/-- All derivatives of Tychonoff's profile vanish on $`(-\infty, 0]`. -/
theorem iteratedDeriv_tychonoffProfile_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    iteratedDeriv n tychonoffProfile t = 0 := by
  rw [iteratedDeriv_tychonoffProfile_eq, profileDeriv_of_nonpos n ht]

/-- *Cauchy's estimate for Tychonoff's profile*: for $`t > 0`,
$`|\varphi^{(n)}(t)| \le n! (2/t)^n \exp (-2 / (9 t^2))`. -/
theorem abs_iteratedDeriv_tychonoffProfile_le_of_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    |iteratedDeriv n tychonoffProfile t| ≤ n ! * (2 / t) ^ n * Real.exp (-2 / (9 * t ^ 2)) := by
  rw [iteratedDeriv_tychonoffProfile_eq]
  refine (abs_profileDeriv_le n ht).trans_eq ?_
  rw [abs_of_pos (inv_pos.2 ht), ← div_eq_mul_inv,
    show -(2 / 9 * t⁻¹ ^ 2) = -2 / (9 * t ^ 2) by ring]

/-- *The Gevrey bound for Tychonoff's profile*: $`|\varphi^{(n)}(t)| \le 3^n n! \sqrt{n!}` for all
{lean}`t`. -/
theorem abs_iteratedDeriv_tychonoffProfile_le (n : ℕ) (t : ℝ) :
    |iteratedDeriv n tychonoffProfile t| ≤ 3 ^ n * n ! * √(n ! : ℝ) := by
  rw [iteratedDeriv_tychonoffProfile_eq]
  exact abs_profileDeriv_le_gevrey n t

/-! ### Summability -/

/-- The Gevrey bound $`3^n n! \sqrt{n!}` of the derivatives of the profile. -/
private def gevreyBound (n : ℕ) : ℝ :=
  3 ^ n * n ! * √(n ! : ℝ)

private theorem gevreyBound_nonneg (n : ℕ) : 0 ≤ gevreyBound n := by
  unfold gevreyBound; positivity

private theorem gevreyBound_mono {m n : ℕ} (h : m ≤ n) : gevreyBound m ≤ gevreyBound n := by
  unfold gevreyBound
  have hf : (m ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le h
  have h3 : (3 : ℝ) ^ m ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) h
  exact mul_le_mul (mul_le_mul h3 hf (by positivity) (by positivity)) (Real.sqrt_le_sqrt hf)
    (by positivity) (by positivity)

/-- The terms bounding the termwise derivatives of Tychonoff's series are at most
$`C \rho^k / \sqrt{k!}`. -/
private theorem gevreyBound_mul_le (n k : ℕ) (R : ℝ) :
    gevreyBound (k + n) * (2 * k + 1) ^ n * R ^ (2 * k) / (2 * k)! ≤
      (2 ^ 2 * 3) ^ n * n ! * √(n ! : ℝ) * (n ! * Real.exp 1) *
        ((2 ^ 2 * 3 * Real.exp 2 * R ^ 2) ^ k / √(k ! : ℝ)) := by
  have hfac : ((k + n)! : ℝ) ≤ 2 ^ (k + n) * k ! * n ! := by
    exact_mod_cast Nat.factorial_add_le_two_pow_mul_factorial_mul_factorial k n
  have hsqrt : √((k + n)! : ℝ) ≤ 2 ^ (k + n) * √(k ! : ℝ) * √(n ! : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    simp only [mul_pow, Real.sq_sqrt, Nat.cast_nonneg]
    refine hfac.trans ?_
    gcongr
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero
  -- `(2k + 1)^n ≤ n! e^(2k + 1)`
  have hpow : (2 * k + 1 : ℝ) ^ n ≤ n ! * (Real.exp 1 * Real.exp 2 ^ k) := by
    have h := Real.pow_div_factorial_le_exp (x := (2 * k + 1 : ℝ)) (by positivity) n
    rw [div_le_iff₀ (by positivity)] at h
    convert h using 1
    rw [← Real.exp_natCast_mul, ← Real.exp_add, mul_comm]
    congr 2
    ring
  have hdvd : ((k ! : ℝ) * k !) ≤ (2 * k)! := by
    rw [two_mul]; exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add k k)
  have hs : 0 < √(k ! : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hk : (k ! : ℝ) = √(k ! : ℝ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [pow_mul]
  calc gevreyBound (k + n) * (2 * k + 1) ^ n * (R ^ 2) ^ k / (2 * k)!
      ≤ 3 ^ (k + n) * (2 ^ (k + n) * k ! * n !) * (2 ^ (k + n) * √(k ! : ℝ) * √(n ! : ℝ)) *
          (n ! * (Real.exp 1 * Real.exp 2 ^ k)) * (R ^ 2) ^ k / ((k ! : ℝ) * k !) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hdvd
        rw [gevreyBound]
        gcongr
    _ = _ := by
        set a := √(k ! : ℝ)
        rw [hk]
        simp only [mul_pow, ← pow_mul]
        field_simp
        ring

/-- The bounds of the termwise derivatives of Tychonoff's series are summable. -/
private theorem summable_gevreyBound (n : ℕ) (R : ℝ) :
    Summable fun k : ℕ => gevreyBound (k + n) * (2 * k + 1) ^ n * R ^ (2 * k) / (2 * k)! := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (gevreyBound_mul_le n · R)
    ((Real.summable_pow_div_sqrt_factorial _).mul_left _)
  have := gevreyBound_nonneg (k + n)
  rw [pow_mul]
  positivity

/-! ### Tychonoff's series -/

/-- *Tychonoff's solution* $`u(t, x) = \sum_k \varphi^{(k)}(t) x^{2k} / (2k)!` of the heat equation,
where $`\varphi` is {name}`tychonoffProfile`. The series converges for all {lean}`t`, {lean}`x`
({forward}`summable_tychonoffSolution`). -/
def tychonoffSolution (t x : ℝ) : ℝ :=
  ∑' k : ℕ, iteratedDeriv k tychonoffProfile t * (x ^ (2 * k) / (2 * k)!)

/-- The defining formula of Tychonoff's solution. -/
theorem tychonoffSolution_eq_tsum (t x : ℝ) :
    tychonoffSolution t x =
      ∑' k : ℕ, iteratedDeriv k tychonoffProfile t * (x ^ (2 * k) / (2 * k)!) :=
  (rfl)

private theorem contDiff_iteratedDeriv_tychonoffProfile (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k tychonoffProfile) := by
  rw [iteratedDeriv_eq_iterate]
  exact contDiff_tychonoffProfile.iterate_deriv k

/-- The terms of Tychonoff's series with {lean}`j` further time derivatives and {lean}`l` spatial
derivatives, on $`\|y\| \le R`. -/
private theorem norm_term_le (j l k : ℕ) (t : ℝ) {R y : ℝ} (hR : 1 ≤ R) (hy : ‖y‖ ≤ R) :
    ‖iteratedDeriv (k + j) tychonoffProfile t *
        iteratedDeriv l (fun x : ℝ => x ^ (2 * k) / (2 * k)!) y‖ ≤
      gevreyBound (k + (j + l)) * (2 * k + 1) ^ (j + l) * R ^ (2 * k) / (2 * k)! := by
  have h2 := norm_iteratedDeriv_pow_div_factorial_le l (2 * k) hR hy
  push_cast at h2
  rw [norm_mul, mul_assoc, mul_div_assoc]
  refine mul_le_mul
    ((abs_iteratedDeriv_tychonoffProfile_le _ t).trans (gevreyBound_mono (by omega)))
    (h2.trans ?_) (norm_nonneg _) (gevreyBound_nonneg _)
  gcongr
  · linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  · omega

private theorem summable_term (l : ℕ) (t y : ℝ) :
    Summable fun k : ℕ =>
      iteratedDeriv k tychonoffProfile t *
        iteratedDeriv l (fun x : ℝ => x ^ (2 * k) / (2 * k)!) y :=
  .of_norm_bounded (summable_gevreyBound l (‖y‖ + 1)) fun k => by
    simpa only [add_zero, zero_add] using
      norm_term_le 0 l k t (by linarith [norm_nonneg y]) (by linarith)

/-- Tychonoff's series converges for all {lean}`t` and {lean}`x`. -/
theorem summable_tychonoffSolution (t x : ℝ) :
    Summable fun k : ℕ => iteratedDeriv k tychonoffProfile t * (x ^ (2 * k) / (2 * k)!) := by
  simpa only [iteratedDeriv_zero] using summable_term 0 t x

/-- The series of the {lean}`l`-th spatial derivatives of the terms of Tychonoff's series. -/
private def spaceSeries (l : ℕ) (t y : ℝ) : ℝ :=
  ∑' k : ℕ, iteratedDeriv k tychonoffProfile t *
    iteratedDeriv l (fun x : ℝ => x ^ (2 * k) / (2 * k)!) y

private theorem spaceSeries_zero (t : ℝ) : spaceSeries 0 t = tychonoffSolution t := by
  ext y
  simp only [spaceSeries, tychonoffSolution, iteratedDeriv_zero]

private theorem hasDerivAt_spaceSeries (l : ℕ) (t y : ℝ) :
    HasDerivAt (spaceSeries l t) (spaceSeries (l + 1) t y) y := by
  have hR : 1 ≤ ‖y‖ + 1 := by linarith [norm_nonneg y]
  have hy : y ∈ ball (0 : ℝ) (‖y‖ + 1) := by
    rw [mem_ball_zero_iff]; linarith
  unfold spaceSeries
  refine hasDerivAt_tsum_of_isPreconnected (g := fun k z => iteratedDeriv k tychonoffProfile t *
      iteratedDeriv l (fun x : ℝ => x ^ (2 * k) / (2 * k)!) z)
    (g' := fun k z => iteratedDeriv k tychonoffProfile t *
      iteratedDeriv (l + 1) (fun x : ℝ => x ^ (2 * k) / (2 * k)!) z)
    (summable_gevreyBound (l + 1) (‖y‖ + 1)) isOpen_ball
    (convex_ball _ _).isPreconnected (fun k z _ => ?_) (fun k z hz => ?_) hy
    (summable_term l t y) hy
  · rw [iteratedDeriv_succ]
    refine HasDerivAt.const_mul _ (DifferentiableAt.hasDerivAt ?_)
    exact (ContDiff.differentiable_iteratedDeriv l (n := ∞) (by fun_prop)
      (by exact_mod_cast ENat.natCast_lt_top l)) z
  · simpa only [add_zero, zero_add] using norm_term_le 0 (l + 1) k t hR (mem_ball_zero_iff.1 hz).le

private theorem hasDerivAt_tychonoffSolution_time (t x : ℝ) :
    HasDerivAt (fun s => tychonoffSolution s x)
      (∑' k : ℕ, iteratedDeriv (k + 1) tychonoffProfile t * (x ^ (2 * k) / (2 * k)!)) t := by
  have hR : 1 ≤ ‖x‖ + 1 := by linarith [norm_nonneg x]
  unfold tychonoffSolution
  refine hasDerivAt_tsum (y₀ := t)
    (g := fun k s => iteratedDeriv k tychonoffProfile s * (x ^ (2 * k) / (2 * k)!))
    (g' := fun k s => iteratedDeriv (k + 1) tychonoffProfile s * (x ^ (2 * k) / (2 * k)!))
    (summable_gevreyBound 1 (‖x‖ + 1)) (fun k s => ?_) (fun k s => ?_)
    (summable_tychonoffSolution t x) t
  · rw [iteratedDeriv_succ]
    exact ((contDiff_iteratedDeriv_tychonoffProfile k).differentiable
      (by simp)).differentiableAt.hasDerivAt.mul_const _
  · simpa only [add_zero, iteratedDeriv_zero] using norm_term_le 1 0 k s hR (by linarith)

/-- *Tychonoff's series solves the heat equation* $`\partial_t u = \partial_x^2 u` on all of
$`\mathbb{R}^2`. -/
theorem hasDerivAt_tychonoffSolution (t x : ℝ) :
    HasDerivAt (fun s => tychonoffSolution s x) (iteratedDeriv 2 (tychonoffSolution t) x) t := by
  have h1 : deriv (tychonoffSolution t) = spaceSeries 1 t := by
    ext y
    rw [← spaceSeries_zero]
    exact (hasDerivAt_spaceSeries 0 t y).deriv
  have h2 : iteratedDeriv 2 (tychonoffSolution t) x = spaceSeries 2 t x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    exact (hasDerivAt_spaceSeries 1 t x).deriv
  have hz : iteratedDeriv 2 (fun y : ℝ => y ^ (2 * 0) / (2 * 0)!) x = 0 := by
    simp [iteratedDeriv_const]
  have hs (k : ℕ) : iteratedDeriv 2 (fun y : ℝ => y ^ (2 * (k + 1)) / (2 * (k + 1))!) x =
      x ^ (2 * k) / (2 * k)! := by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    exact iteratedDeriv_pow_add_div_factorial 2 (2 * k) x
  rw [h2, spaceSeries, (summable_term 2 t x).tsum_eq_zero_add, hz, mul_zero, zero_add]
  simp_rw [hs]
  exact hasDerivAt_tychonoffSolution_time t x

/-- Tychonoff's solution vanishes for $`t \le 0`. -/
theorem tychonoffSolution_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ) : tychonoffSolution t x = 0 := by
  simp [tychonoffSolution, iteratedDeriv_tychonoffProfile_of_nonpos _ ht]

/-- At $`x = 0` Tychonoff's solution is the profile: $`u(t, 0) = \varphi(t)`. -/
@[simp]
theorem tychonoffSolution_zero_right (t : ℝ) : tychonoffSolution t 0 = tychonoffProfile t := by
  rw [tychonoffSolution, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow (by omega : 2 * k ≠ 0)]

/-! ### Smoothness -/

/-- The derivatives of the terms $`\varphi^{(k)}(t) x^{2k} / (2k)!` of Tychonoff's series, as
functions on $`\mathbb{R}^2`, on the strip $`|x| \le R`. -/
private theorem norm_iteratedFDeriv_term_le (m k : ℕ) {R : ℝ} (hR : 1 ≤ R) {q : ℝ × ℝ}
    (hq : |q.2| ≤ R) :
    ‖iteratedFDeriv ℝ m (fun q => (iteratedDeriv k tychonoffProfile ∘ Prod.fst) q *
        ((fun x : ℝ => x ^ (2 * k) / (2 * k)!) ∘ Prod.snd) q) q‖ ≤
      2 ^ m * (gevreyBound (k + m) * (2 * k + 1) ^ m * R ^ (2 * k) / (2 * k)!) := by
  have hp : ContDiff ℝ ∞ fun x : ℝ => x ^ (2 * k) / (2 * k)! := by fun_prop
  refine (norm_iteratedFDeriv_mul_le (N := ∞)
    ((contDiff_iteratedDeriv_tychonoffProfile k).comp contDiff_fst) (hp.comp contDiff_snd) q
    (by exact_mod_cast le_top)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (gevreyBound (k + m) * ((2 * k + 1) ^ m * R ^ (2 * k) / (2 * k)!)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h := norm_term_le i (m - i) k q.1 hR hq
        rw [Nat.add_sub_cancel' hi, norm_mul, add_comm k i] at h
        simp only [Prod.norm_iteratedFDeriv_comp_fst, Prod.norm_iteratedFDeriv_comp_snd,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_iteratedDeriv]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (by positivity)
    _ = _ := by
        have hsum : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = 2 ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        rw [← Finset.sum_mul, hsum]
        ring

/-- *Tychonoff's solution is smooth* on $`\mathbb{R}^2`. -/
theorem contDiff_uncurry_tychonoffSolution : ContDiff ℝ ∞ (Function.uncurry tychonoffSolution) := by
  have h : Function.uncurry tychonoffSolution = fun q : ℝ × ℝ =>
      ∑' k, (iteratedDeriv k tychonoffProfile ∘ Prod.fst) q *
        ((fun x : ℝ => x ^ (2 * k) / (2 * k)!) ∘ Prod.snd) q := by
    ext q
    simp [Function.uncurry_def, tychonoffSolution_eq_tsum]
  rw [h]
  refine contDiff_tsum_of_locally_summable (N := ⊤) (fun k => ?_) fun p => ⟨1, one_pos,
    fun m _ => ⟨_, (summable_gevreyBound m (|p.2| + 1)).mul_left (2 ^ m), fun k q hq => ?_⟩⟩
  · exact ((contDiff_iteratedDeriv_tychonoffProfile k).comp contDiff_fst).mul
      ((by fun_prop : ContDiff ℝ ∞ fun x : ℝ => x ^ (2 * k) / (2 * k)!).comp contDiff_snd)
  · refine norm_iteratedFDeriv_term_le m k (by linarith [abs_nonneg p.2]) ?_
    have h2 := mem_ball.1 hq
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h2
    linarith [abs_sub_abs_le_abs_sub q.2 p.2, h2.2]

/-- *Tychonoff's example.* For all $`t`, $`x` the series $`\sum_k \varphi^{(k)}(t) x^{2k} / (2k)!`,
with $`\varphi` Tychonoff's profile, converges; its sum {name}`tychonoffSolution` is smooth on
$`\mathbb{R}^2` and solves the heat equation $`\partial_t u = \partial_x^2 u` everywhere; it
vanishes for $`t \le 0`; and $`\operatorname{tychonoffSolution}(t, 0) = \exp(-1 / t^2)` for
$`t > 0`. So the Cauchy problem for the heat equation on the line with zero initial values has a
solution other than $`0`. -/
theorem tychonoff_nonuniqueness :
    (∀ t x : ℝ,
      Summable fun k : ℕ => iteratedDeriv k tychonoffProfile t * (x ^ (2 * k) / (2 * k)!)) ∧
    ContDiff ℝ ∞ (Function.uncurry tychonoffSolution) ∧
    (∀ t x : ℝ,
      HasDerivAt (fun s => tychonoffSolution s x) (iteratedDeriv 2 (tychonoffSolution t) x) t) ∧
    (∀ t : ℝ, t ≤ 0 → ∀ x, tychonoffSolution t x = 0) ∧
    ∀ t : ℝ, 0 < t → tychonoffSolution t 0 = Real.exp (-1 / t ^ 2) :=
  ⟨summable_tychonoffSolution, contDiff_uncurry_tychonoffSolution, hasDerivAt_tychonoffSolution,
    fun _ ht => tychonoffSolution_of_nonpos ht, fun _ ht => by
      rw [tychonoffSolution_zero_right, tychonoffProfile_of_pos ht]⟩

end PDE

end TauCeti
