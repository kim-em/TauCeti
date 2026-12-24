/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Lobachevsky
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.CatalanConstant
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.BlochWigner
import scripts.DocRoles

set_option doc.verso true

/-!
# Log-sine integrals at $`\pi/6`, $`\pi/4` and $`\pi/3`

This file evaluates Lobachevsky's function $`\Lambda(\theta) = -\int_0^\theta \log |2 \sin u| \, du`
at three angles in terms of Catalan's constant {forward_lean}`G = TauCeti.catalanConstant` and
$`L(2, \chi_{-3})` = {name}`TauCeti.lchi3`:

* $`\Lambda(\pi/4) = G / 2`,
* $`\Lambda(\pi/3) = \sqrt{3} L(2, \chi_{-3}) / 4`,
* $`\Lambda(\pi/6) = 3 \sqrt{3} L(2, \chi_{-3}) / 8`,

and the integral $`\int_0^a \log (1 - 1 / (4 \cos^2 \theta)) \, d\theta` for every $`a` as a
combination of values of $`\Lambda`. At $`a = \pi/4` and $`a = \pi/6` it equals $`-G / 3` and
$`-\sqrt{3} L(2, \chi_{-3}) / 8`.

These are the one-variable integrals behind the hyperbolic volumes of the Bianchi orbifolds of
$`\mathbb{Z}[i]` and $`\mathbb{Z}[\omega]`. Above the unit hemisphere, the volume of hyperbolic
3-space over a planar region $`P` in the unit disc is $`\int_P dA / (2 (1 - |w|^2))`. Over the right
triangle with a vertex at $`0`, angle $`a` there and adjacent side $`1/2`, that is
$`0 \le \theta \le a` and $`r \le 1 / (2 \cos \theta)` in polar coordinates, integrating out the
radius leaves $`-(1/4) \int_0^a \log (1 - 1 / (4 \cos^2 \theta)) \, d\theta`. The floors of the
Bianchi domains of $`\mathbb{Z}[i]` and $`\mathbb{Z}[\omega]` are made of four such triangles, with
$`a = \pi/4` and $`a = \pi/6`, which gives the volumes $`G / 3` and $`\sqrt{3} L(2, \chi_{-3}) / 8`;
this file proves only the one-variable integrals.

The value at $`\pi/4` comes from the Bloch–Wigner dilogarithm, $`D(i) = G = 2 \Lambda(\pi/4)`. The
value at $`\pi/3` reads the Fourier series
$`\Lambda(\theta) = \frac{1}{2} \sum_{m \ge 1} \sin (2m\theta) / m^2` against the Dirichlet series
of the Legendre symbol $`(\cdot / 3)`, using $`\sin (2\pi m / 3) = (\sqrt{3} / 2) (m / 3)`, and the
value at $`\pi/6` follows by the duplication formula. The integral of
$`\log (1 - 1 / (4 \cos^2 \theta))` splits through
$`4 \cos^2 \theta - 1 = \sin 3\theta / \sin \theta` into three log-sine integrals.

## Main results

* {forward}`TauCeti.Polylog.lobachevsky_pi_div_four`,
  {forward}`TauCeti.Polylog.lobachevsky_pi_div_three`,
  {forward}`TauCeti.Polylog.lobachevsky_pi_div_six`: the three values of $`\Lambda`.
* {forward}`TauCeti.Polylog.integral_log_two_mul_sin_zero_pi_div_four`,
  {forward}`TauCeti.Polylog.integral_log_two_mul_sin_zero_pi_div_three`,
  {forward}`TauCeti.Polylog.integral_log_two_mul_sin_zero_pi_div_six`: the same values as integrals.
* {forward}`TauCeti.Polylog.integral_log_one_sub_inv_four_mul_cos_sq`:
  $`\int_0^a \log (1 - 1 / (4 \cos^2 \theta)) \, d\theta = \Lambda(2a) - \Lambda(a) - \Lambda(3a) / 3`.
* {forward}`TauCeti.Polylog.integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_four`,
  {forward}`TauCeti.Polylog.integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_six`: its values
  $`-G / 3` and $`-\sqrt{3} L(2, \chi_{-3}) / 8`.

## References

* John W. Milnor, _Hyperbolic geometry: the first 150 years_, Bull. Amer. Math. Soc. 6 (1982),
  9–24.
* John W. Milnor, _Computation of volume_, Chapter 7 of W. P. Thurston, *The Geometry and
  Topology of Three-Manifolds* (1980 notes), §7.1.
* J. Elstrodt, F. Grunewald, J. Mennicke, _Groups Acting on Hyperbolic Space_, Springer 1998,
  Chapter 7.
-/

public section

open Filter Real Set

namespace TauCeti.Polylog

/-! ### Three values of Lobachevsky's function -/

/-- $`\Lambda(\pi/4) = G / 2`, half of Catalan's constant. -/
@[simp] theorem lobachevsky_pi_div_four : lobachevsky (π / 4) = catalanConstant / 2 := by
  have h := blochWigner_exp_two_mul_I (π / 4)
  rw [show (2 : ℂ) * ((π / 4 : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I, blochWigner_I] at h
  linarith

/-- $`\Lambda(\pi/3) = \sqrt{3} L(2, \chi_{-3}) / 4`. -/
@[simp] theorem lobachevsky_pi_div_three : lobachevsky (π / 3) = √3 * lchi3 / 4 := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_quadraticChar_zmod_three_div_sq
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  rw [show √3 * lchi3 / 4 = √3 / 4 * lchi3 by ring]
  refine (hasSum_lobachevsky (π / 3)).unique ((h.mul_left (√3 / 4)).congr_fun fun k ↦ ?_)
  rw [show 2 * ((k : ℝ) + 1) * (π / 3) = 2 * ((k + 1 : ℕ) : ℝ) * (π / 3) by push_cast; ring,
    sin_two_mul_natCast_mul_pi_div_three_eq_quadraticChar]
  push_cast
  field_simp
  ring

/-- $`\Lambda(\pi/6) = 3 \sqrt{3} L(2, \chi_{-3}) / 8`, which is $`3/2` times $`\Lambda(\pi/3)`. -/
@[simp] theorem lobachevsky_pi_div_six : lobachevsky (π / 6) = 3 * √3 * lchi3 / 8 := by
  have h := lobachevsky_two_mul (π / 6)
  rw [show 2 * (π / 6) = π / 3 by ring, show π / 6 + π / 2 = π - π / 3 by ring,
    lobachevsky_pi_sub, lobachevsky_pi_div_three] at h
  linarith

/-- $`\int_0^{\pi/4} \log |2 \sin u| \, du = -G / 2`. -/
theorem integral_log_two_mul_sin_zero_pi_div_four :
    ∫ u in 0..π / 4, log (2 * sin u) = -(catalanConstant / 2) := by
  rw [← lobachevsky_pi_div_four, lobachevsky_def, neg_neg]

/-- $`\int_0^{\pi/3} \log |2 \sin u| \, du = -\sqrt{3} L(2, \chi_{-3}) / 4`. -/
theorem integral_log_two_mul_sin_zero_pi_div_three :
    ∫ u in 0..π / 3, log (2 * sin u) = -(√3 * lchi3 / 4) := by
  rw [← lobachevsky_pi_div_three, lobachevsky_def, neg_neg]

/-- $`\int_0^{\pi/6} \log |2 \sin u| \, du = -3 \sqrt{3} L(2, \chi_{-3}) / 8`. -/
theorem integral_log_two_mul_sin_zero_pi_div_six :
    ∫ u in 0..π / 6, log (2 * sin u) = -(3 * √3 * lchi3 / 8) := by
  rw [← lobachevsky_pi_div_six, lobachevsky_def, neg_neg]

/-! ### The integral of $`\log (1 - 1 / (4 \cos^2 \theta))` -/

/-- The function $`\theta \mapsto \sin 3\theta` is analytic on $`\mathbb{R}`. -/
private lemma analyticOnNhd_sin_three_mul {s : Set ℝ} :
    AnalyticOnNhd ℝ (fun θ : ℝ ↦ sin (3 * θ)) s :=
  analyticOnNhd_sin.comp (analyticOnNhd_const.mul analyticOnNhd_id) (mapsTo_univ _ _)

/-- Off a discrete set,
$`\log (1 - 1 / (4 \cos^2 \theta)) = \log |2 \sin 3\theta| - \log |2 \sin \theta| - 2 \log |2 \cos \theta|`,
from $`4 \cos^2 \theta - 1 = \sin 3\theta / \sin \theta`. -/
private lemma log_one_sub_inv_four_mul_cos_sq_eventuallyEq :
    (fun θ ↦ log (1 - (4 * cos θ ^ 2)⁻¹)) =ᶠ[codiscrete ℝ]
      fun θ ↦ log (2 * sin (3 * θ)) - log (2 * sin θ) - 2 * log (2 * cos θ) := by
  have hs : sin ⁻¹' {0}ᶜ ∈ codiscrete ℝ :=
    analyticOnNhd_sin.preimage_zero_mem_codiscrete (x := π / 2) (by simp)
  have hc : cos ⁻¹' {0}ᶜ ∈ codiscrete ℝ :=
    analyticOnNhd_cos.preimage_zero_mem_codiscrete (x := 0) (by simp)
  have hs3 : (fun θ : ℝ ↦ sin (3 * θ)) ⁻¹' {0}ᶜ ∈ codiscrete ℝ :=
    analyticOnNhd_sin_three_mul.preimage_zero_mem_codiscrete (x := π / 6)
      (by norm_num [show 3 * (π / 6) = π / 2 by ring])
  filter_upwards [hs, hc, hs3] with θ hsθ hcθ hs3θ
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff] at hsθ hcθ hs3θ
  have hkey : 1 - (4 * cos θ ^ 2)⁻¹ = 2 * sin (3 * θ) / (2 * sin θ * (2 * cos θ) ^ 2) := by
    rw [sin_three_mul]
    field_simp
    linear_combination 16 * sin_sq_add_cos_sq θ
  rw [hkey, log_div (by positivity) (by positivity),
    log_mul (x := 2 * sin θ) (by positivity) (by positivity), log_pow]
  push_cast
  ring

/-- The integral
$`\int_0^a \log (1 - 1 / (4 \cos^2 \theta)) \, d\theta = \Lambda(2a) - \Lambda(a) - \Lambda(3a) / 3`,
for every real {lean}`a`. -/
theorem integral_log_one_sub_inv_four_mul_cos_sq (a : ℝ) :
    ∫ θ in 0..a, log (1 - (4 * cos θ ^ 2)⁻¹) =
      lobachevsky (2 * a) - lobachevsky a - lobachevsky (3 * a) / 3 := by
  have hs3 : IntervalIntegrable (fun θ ↦ log (2 * sin (3 * θ))) MeasureTheory.volume 0 a :=
    (analyticOnNhd_const.mul analyticOnNhd_sin_three_mul).meromorphicOn.intervalIntegrable_log
  have hc : IntervalIntegrable (fun θ ↦ log (2 * cos θ)) MeasureTheory.volume 0 a :=
    (analyticOnNhd_const.mul analyticOnNhd_cos).meromorphicOn.intervalIntegrable_log
  have hdil : ∫ θ in 0..a, log (2 * sin (3 * θ)) = -(lobachevsky (3 * a) / 3) := by
    rw [intervalIntegral.integral_comp_mul_left (fun u ↦ log (2 * sin u)) three_ne_zero,
      mul_zero, smul_eq_mul, lobachevsky_def]
    ring
  rw [intervalIntegral.integral_congr_codiscreteWithin
      (log_one_sub_inv_four_mul_cos_sq_eventuallyEq.filter_mono
        (codiscreteWithin_mono (subset_univ _))),
    intervalIntegral.integral_sub (hs3.sub (intervalIntegrable_log_two_mul_sin 0 a))
      (hc.const_mul 2),
    intervalIntegral.integral_sub hs3 (intervalIntegrable_log_two_mul_sin 0 a),
    intervalIntegral.integral_const_mul, hdil, integral_log_two_mul_cos,
    show π / 2 - a = π - (a + π / 2) by ring, lobachevsky_pi_sub]
  -- The duplication formula gives `2 Λ(a + π/2) = Λ(2a) - 2 Λ(a)`.
  have hdup := lobachevsky_two_mul a
  have hΛ := lobachevsky_def a
  linarith

/-- $`\int_0^{\pi/4} \log (1 - 1 / (4 \cos^2 \theta)) \, d\theta = -G / 3`. -/
theorem integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_four :
    ∫ θ in 0..π / 4, log (1 - (4 * cos θ ^ 2)⁻¹) = -(catalanConstant / 3) := by
  rw [integral_log_one_sub_inv_four_mul_cos_sq, show 2 * (π / 4) = π / 2 by ring,
    show 3 * (π / 4) = π - π / 4 by ring, lobachevsky_pi_sub, lobachevsky_pi_div_two,
    lobachevsky_pi_div_four]
  ring

/-- $`\int_0^{\pi/6} \log (1 - 1 / (4 \cos^2 \theta)) \, d\theta = -\sqrt{3} L(2, \chi_{-3}) / 8`.
-/
theorem integral_log_one_sub_inv_four_mul_cos_sq_zero_pi_div_six :
    ∫ θ in 0..π / 6, log (1 - (4 * cos θ ^ 2)⁻¹) = -(√3 * lchi3 / 8) := by
  rw [integral_log_one_sub_inv_four_mul_cos_sq, show 2 * (π / 6) = π / 3 by ring,
    show 3 * (π / 6) = π / 2 by ring, lobachevsky_pi_div_two, lobachevsky_pi_div_three,
    lobachevsky_pi_div_six]
  ring

end TauCeti.Polylog
