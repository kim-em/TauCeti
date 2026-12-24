/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Poisson's integrals for the Struve functions $`\mathbf{H}_{\nu}` and $`\mathbf{L}_{\nu}`

For $`\operatorname{Re} \nu > -1/2` and every complex $`z`, with the principal power $`(z/2)^{\nu}`,

$`\mathbf{H}_\nu(z) = 2(z/2)^\nu/(\sqrt{\pi}\,\Gamma(\nu + \tfrac12)) \int_0^1 (1 - t^2)^{\nu-1/2} \sin(zt)\,dt`
$`= 2(z/2)^\nu/(\sqrt{\pi}\,\Gamma(\nu + \tfrac12)) \int_0^{\pi/2} \sin(z \cos\theta) (\sin\theta)^{2\nu}\,d\theta`,

and the same with {forward_lean (ns := Complex)}`sinh` for $`\mathbf{L}_{\nu}` (DLMF 11.5.1,
11.5.6). They follow from the power series of $`\sin` and {forward_lean (ns := Complex)}`sinh` by
term-by-term integration against the weight $`(1 - t^2)^{\nu-1/2}`, whose odd moments are Beta
integrals, compared with the power series of $`\mathbf{H}_{\nu}` and $`\mathbf{L}_{\nu}`.

## Main results

* {forward}`Complex.struveH_eq_integral`, {forward}`Complex.struveL_eq_integral`: Poisson's
  integrals over $`[0, 1]`.
* {forward}`Complex.struveH_eq_integral_sin`, {forward}`Complex.struveL_eq_integral_sin`: their
  trigonometric forms over $`[0, \pi/2]`.

The proofs are adapted from the file DLMF/Struve/Poisson.lean (its Poisson integral for
$`\mathbf{H}_\nu`, its Poisson integral for $`\mathbf{L}_\nu`) and the file
DLMF/Struve/Representations/Poisson.lean (its trigonometric integral for $`\mathbf{H}_\nu`, its
trigonometric integral for $`\mathbf{L}_\nu`) in lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`).

## References

* _NIST Digital Library of Mathematical Functions_, §11.5, {url}`https://dlmf.nist.gov/11.5`.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974, Ch. 7 §15.2.
-/

public section

noncomputable section

open MeasureTheory
open scoped Nat Real

namespace Complex

/-- Term-by-term integration of $`f(t) = \sum_k \sigma^k (zt)^{2k+1}/(2k+1)!` against
$`(1 - t^2)^{\nu-1/2}`, times Poisson's prefactor, produces the Struve-type series
$`\sum_k \sigma^k (z/2)^{2k+\nu+1}/(\Gamma(k + 3/2)\,\Gamma(k + \nu + 3/2))`. -/
private theorem hasSum_struve_series_integral {ν : ℂ} (hν : -1 / 2 < ν.re) {z σ : ℂ}
    {f : ℝ → ℂ}
    (hf : ∀ t : ℝ, HasSum (fun k : ℕ => σ ^ k * (z * t) ^ (2 * k + 1) / (2 * k + 1)!) (f t)) :
    HasSum (fun k : ℕ => σ ^ k * (z / 2) ^ (2 * k + ν + 1) /
        (Gamma (k + 3 / 2) * Gamma (k + ν + 3 / 2)))
      (2 * (z / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
        ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * f t) := by
  have hs : -1 < (ν - 1 / 2).re := by simp only [sub_re, div_ofNat_re, one_re]; linarith
  rcases eq_or_ne z 0 with rfl | hz
  · have hf0 : f = 0 := funext fun t => (hf t).unique (by simp)
    have hpow (k : ℕ) : (0 : ℂ) ^ (2 * k + ν + 1) = 0 := by
      refine zero_cpow fun h => ?_
      have h' := congrArg re h
      simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
        one_re, zero_re] at h'
      linarith [k.cast_nonneg (α := ℝ)]
    simp [hf0, hpow]
  set c : ℕ → ℂ := fun k => σ ^ k * z ^ (2 * k + 1) / (2 * k + 1)!
  have hS := hasSum_integral_one_sub_sq_cpow_mul hs (c := c) (fun k => 2 * k + 1)
    fun t _ => (hf t).congr_fun fun k => by simp only [c]; rw [mul_pow]; ring
  simp_rw [integral_one_sub_sq_cpow_mul_pow_odd hs] at hS
  refine (hS.mul_left _).congr_fun fun k => ?_
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hpow : (z / 2) ^ (2 * k + ν + 1) = (z / 2) ^ ν * (z / 2) ^ (2 * k + 1) := by
    rw [show (2 * k + ν + 1 : ℂ) = ν + ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
      cpow_add _ _ hz2, cpow_natCast]
  have hΓ : Gamma (k + 3 / 2) = (2 * k + 1 : ℕ)‼ * √π / 2 ^ (k + 1) := by
    rw [show (k : ℂ) + 3 / 2 = k + 1 + 1 / 2 by ring]
    exact Gamma_natCast_add_one_add_half k
  have hfac : (((2 * k + 1)! : ℕ) : ℂ) = (2 * k + 1 : ℕ)‼ * (2 ^ k * k !) := by
    rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
    push_cast
    ring
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG : Gamma (ν + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG2 : Gamma (k + ν + 3 / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; linarith [k.cast_nonneg (α := ℝ)])
  have hd : ((2 * k + 1 : ℕ)‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, show (k : ℂ) + (ν - 1 / 2) + 2 = k + ν + 3 / 2 by
    ring, hpow, hΓ]
  simp only [c, hfac, div_pow]
  generalize Gamma (ν + 1 / 2) = G at hG ⊢
  generalize Gamma (k + ν + 3 / 2) = G2 at hG2 ⊢
  generalize (z / 2) ^ ν = P
  field_simp
  ring

/-- *Poisson's integral for the Struve function* (DLMF 11.5.1): for $`\operatorname{Re} \nu > -1/2`
and every {lean}`z`,
$`\mathbf{H}_\nu(z) = 2(z/2)^\nu/(\sqrt{\pi}\,\Gamma(\nu + \tfrac12)) \int_0^1 (1 - t^2)^{\nu-1/2} \sin(zt)\,dt`.
-/
theorem struveH_eq_integral {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    struveH ν z = 2 * (z / 2) ^ ν * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * Complex.sin (z * t) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [struveH_zero_right (ne_of_apply_ne re (by simp only [add_re, one_re, zero_re]; linarith))]
  exact (hasSum_struveH ν hz).unique
    (hasSum_struve_series_integral hν fun t => hasSum_sin (z * t))

/-- *Poisson's integral for the modified Struve function* (DLMF 11.5.6): for
$`\operatorname{Re} \nu > -1/2` and every {lean}`z`,
$`\mathbf{L}_\nu(z) = 2(z/2)^\nu/(\sqrt{\pi}\,\Gamma(\nu + \tfrac12)) \int_0^1 (1 - t^2)^{\nu-1/2} \sinh(zt)\,dt`.
-/
theorem struveL_eq_integral {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    struveL ν z = 2 * (z / 2) ^ ν * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * Complex.sinh (z * t) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [struveL_zero_right (ne_of_apply_ne re (by simp only [add_re, one_re, zero_re]; linarith))]
  refine (hasSum_struveL ν hz).unique
    ((hasSum_struve_series_integral hν (σ := 1) fun t =>
      (hasSum_sinh (z * t)).congr_fun fun k => by rw [one_pow, one_mul]).congr_fun fun k => ?_)
  rw [one_pow, one_mul]

/-- The trigonometric form of Poisson's integral for the Struve function (DLMF 11.5.1): for
$`\operatorname{Re} \nu > -1/2` and every {lean}`z`,
$`\mathbf{H}_\nu(z) = 2(z/2)^\nu/(\sqrt{\pi}\,\Gamma(\nu + \tfrac12)) \int_0^{\pi/2} \sin(z \cos\theta) (\sin\theta)^{2\nu}\,d\theta`.
-/
theorem struveH_eq_integral_sin {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    struveH ν z = 2 * (z / 2) ^ ν * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ θ in (0 : ℝ)..π / 2, Complex.sin (z * Real.cos θ) * (Real.sin θ : ℂ) ^ (2 * ν) := by
  rw [struveH_eq_integral hν,
    integral_one_sub_sq_cpow_mul_eq_integral_sin _ fun t => Complex.sin (z * t),
    show 2 * (ν - 1 / 2) + 1 = 2 * ν by ring]

/-- The trigonometric form of Poisson's integral for the modified Struve function (DLMF 11.5.6): for
$`\operatorname{Re} \nu > -1/2` and every {lean}`z`,
$`\mathbf{L}_\nu(z) = 2(z/2)^\nu/(\sqrt{\pi}\,\Gamma(\nu + \tfrac12)) \int_0^{\pi/2} \sinh(z \cos\theta) (\sin\theta)^{2\nu}\,d\theta`.
-/
theorem struveL_eq_integral_sin {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    struveL ν z = 2 * (z / 2) ^ ν * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ θ in (0 : ℝ)..π / 2, Complex.sinh (z * Real.cos θ) * (Real.sin θ : ℂ) ^ (2 * ν) := by
  rw [struveL_eq_integral hν,
    integral_one_sub_sq_cpow_mul_eq_integral_sin _ fun t => Complex.sinh (z * t),
    show 2 * (ν - 1 / 2) + 1 = 2 * ν by ring]

end Complex
