/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
public import TauCeti.Analysis.SpecialFunctions.Struve.Poisson
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Bessel.PoissonI
import scripts.DocRoles

set_option doc.verso true

/-!
# The Struve functions $`\mathbf{K}_{\nu}` and $`\mathbf{M}_{\nu}`

The Struve functions of the second kind are the differences

$`\mathbf{K}_{\nu}(z) = \mathbf{H}_{\nu}(z) - Y_{\nu}(z)`,
$`\mathbf{M}_{\nu}(z) = \mathbf{L}_{\nu}(z) - I_{\nu}(z)`

(DLMF 11.2.5–11.2.6). Since $`Y_{\nu}` and $`I_{\nu}` solve the homogeneous Bessel and modified
Bessel equations, $`\mathbf{K}_{\nu}` solves Struve's equation and $`\mathbf{M}_{\nu}` the modified
Struve equation, with the same right side $`(z/2)^{\nu-1}/(\sqrt{\pi}\,\Gamma(\nu + \tfrac{1}{2}))`
as $`\mathbf{H}_{\nu}` and $`\mathbf{L}_{\nu}` (DLMF 11.2.7, 11.2.9). For
$`\operatorname{Re} \nu > -1/2`, Poisson's integrals of $`\mathbf{L}_{\nu}` and $`I_{\nu}` combine
to

$`\mathbf{M}_{\nu}(z) = -2(z/2)^{\nu}/(\sqrt{\pi}\,\Gamma(\nu + \tfrac{1}{2})) \int_0^1 e^{-zt} (1 - t^2)^{\nu-1/2}\, dt`

for every $`z`, with the principal power (DLMF 11.5.4), and at $`\nu = 0`, in the trigonometric
form, $`\mathbf{M}_0(z) = -(2/\pi) \int_0^{\pi/2} e^{-z \cos \theta}\, d\theta` (DLMF 11.5.5).

## Main definitions and results

* {forward}`Complex.struveK`, {forward}`Complex.struveM`: the functions $`\mathbf{K}_{\nu}` and
  $`\mathbf{M}_{\nu}`.
* {forward}`Complex.analyticOnNhd_struveK`, {forward}`Complex.analyticOnNhd_struveM`: holomorphy on
  the slit plane.
* {forward}`Complex.struveK_ode`, {forward}`Complex.struveM_ode`: Struve's equation and the modified
  Struve equation on the slit plane.
* {forward}`Complex.struveM_eq_integral`, {forward}`Complex.struveM_zero_eq_integral`: the integrals
  DLMF 11.5.4 and 11.5.5.

The definitions follow {forward (full := Complex.struveK)}`struveK` and
{forward (full := Complex.struveM)}`struveM` in
[DLMF/Struve/Basic/Functions.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Struve/Basic/Functions.lean),
and the integrals the source's integral of $`\mathbf{M}_{\nu}` and the source's integral of
$`\mathbf{M}_0` in
[DLMF/Struve/Representations/Poisson.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Struve/Representations/Poisson.lean),
of B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`); the proofs are written for
the Tau Ceti API, from Poisson's integrals of $`\mathbf{L}_{\nu}` and $`I_{\nu}`, with AI assistance
(Claude).

## References

* _NIST Digital Library of Mathematical Functions_, §§11.2 and 11.5,
  {url}`https://dlmf.nist.gov/11.2`, {url}`https://dlmf.nist.gov/11.5`.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974, Ch. 7 §§15.1–15.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped Real

namespace Complex

/-- The Struve function of the second kind $`\mathbf{K}_{\nu}(z) = \mathbf{H}_{\nu}(z) - Y_{\nu}(z)`
(DLMF 11.2.5). -/
def struveK (ν z : ℂ) : ℂ := struveH ν z - besselY ν z

/-- The modified Struve function of the second kind
$`\mathbf{M}_{\nu}(z) = \mathbf{L}_{\nu}(z) - I_{\nu}(z)` (DLMF 11.2.6). -/
def struveM (ν z : ℂ) : ℂ := struveL ν z - besselI ν z

/-- The defining formula of {name}`struveK`. -/
theorem struveK_def (ν z : ℂ) : struveK ν z = struveH ν z - besselY ν z :=
  (rfl)

/-- The defining formula of {name}`struveM`. -/
theorem struveM_def (ν z : ℂ) : struveM ν z = struveL ν z - besselI ν z :=
  (rfl)

/-- $`\mathbf{K}_{\nu}` is holomorphic at every point of the slit plane. -/
theorem analyticAt_struveK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (struveK ν) z := by
  rw [show struveK ν = struveH ν - besselY ν from funext (struveK_def ν)]
  exact (analyticAt_struveH ν hz).sub (analyticOnNhd_besselY ν z hz)

/-- $`\mathbf{M}_{\nu}` is holomorphic at every point of the slit plane. -/
theorem analyticAt_struveM (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (struveM ν) z := by
  rw [show struveM ν = struveL ν - besselI ν from funext (struveM_def ν)]
  exact (analyticAt_struveL ν hz).sub (analyticAt_besselI ν hz)

/-- $`\mathbf{K}_{\nu}` is holomorphic on the slit plane. -/
theorem analyticOnNhd_struveK (ν : ℂ) : AnalyticOnNhd ℂ (struveK ν) slitPlane :=
  fun _ hz => analyticAt_struveK ν hz

/-- $`\mathbf{M}_{\nu}` is holomorphic on the slit plane. -/
theorem analyticOnNhd_struveM (ν : ℂ) : AnalyticOnNhd ℂ (struveM ν) slitPlane :=
  fun _ hz => analyticAt_struveM ν hz

/-- *Struve's equation for $`\mathbf{K}_{\nu}`* (DLMF 11.2.7): on the slit plane, for every order
{lean}`ν`,
$`w'' + w'/z + (1 - \nu^2/z^2) w = (z/2)^{\nu-1} / (\sqrt{\pi}\,\Gamma(\nu + \tfrac{1}{2}))` for
$`w = \mathbf{K}_{\nu}`, since $`Y_{\nu}` solves the homogeneous equation. -/
theorem struveK_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (struveK ν) z + deriv (struveK ν) z / z + (1 - ν ^ 2 / z ^ 2) * struveK ν z =
      (z / 2) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2)) := by
  have hH := analyticAt_struveH ν hz
  have hY := analyticOnNhd_besselY ν z hz
  rw [show struveK ν = struveH ν - besselY ν from funext (struveK_def ν),
    ← iteratedDeriv_eq_iterate, iteratedDeriv_sub hH.contDiffAt hY.contDiffAt,
    deriv_sub hH.differentiableAt hY.differentiableAt, Pi.sub_apply, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate]
  have hY0 := bessel_ode_div_sq (slitPlane_ne_zero hz) (besselY_ode ν hz)
  linear_combination struveH_ode ν hz - hY0

/-- *The modified Struve equation for $`\mathbf{M}_{\nu}`* (DLMF 11.2.9): on the slit plane, for
every order {lean}`ν`,
$`w'' + w'/z - (1 + \nu^2/z^2) w = (z/2)^{\nu-1} / (\sqrt{\pi}\,\Gamma(\nu + \tfrac{1}{2}))` for
$`w = \mathbf{M}_{\nu}`, since $`I_{\nu}` solves the homogeneous equation. -/
theorem struveM_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (struveM ν) z + deriv (struveM ν) z / z - (1 + ν ^ 2 / z ^ 2) * struveM ν z =
      (z / 2) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2)) := by
  have := slitPlane_ne_zero hz
  have hL := analyticAt_struveL ν hz
  have hI := analyticAt_besselI ν hz
  rw [show struveM ν = struveL ν - besselI ν from funext (struveM_def ν),
    ← iteratedDeriv_eq_iterate, iteratedDeriv_sub hL.contDiffAt hI.contDiffAt,
    deriv_sub hL.differentiableAt hI.differentiableAt, Pi.sub_apply, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate]
  have hI0 : deriv^[2] (besselI ν) z + deriv (besselI ν) z / z -
      (1 + ν ^ 2 / z ^ 2) * besselI ν z = 0 := by
    field_simp
    linear_combination besselI_ode ν hz
  linear_combination struveL_ode ν hz - hI0

/-- *The integral of $`\mathbf{M}_{\nu}`* (DLMF 11.5.4): for $`\operatorname{Re} \nu > -1/2` and
every {lean}`z`, with the principal power,
$`\mathbf{M}_{\nu}(z) = -2(z/2)^{\nu}/(\sqrt{\pi}\,\Gamma(\nu + \tfrac{1}{2})) \int_0^1 e^{-zt} (1 - t^2)^{\nu-1/2}\, dt`.
-/
theorem struveM_eq_integral {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    struveM ν z = -2 * (z / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ t in (0 : ℝ)..1, exp (-(z * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) := by
  have hs : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  have hw := intervalIntegrable_one_sub_sq_cpow hs
  have hint (f : ℂ → ℂ) (hf : Continuous f) :
      IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * f (z * t)) volume 0 1 :=
    hw.mul_continuousOn (by fun_prop)
  rw [struveM_def, struveL_eq_integral hν, besselI_eq_integral hν, ← mul_sub,
    ← intervalIntegral.integral_sub (hint _ continuous_sinh) (hint _ continuous_cosh)]
  -- `sinh w − cosh w = −e^{−w}`
  have he (t : ℝ) : (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * sinh (z * t) -
      (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (z * t) =
        -(exp (-(z * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)) := by
    rw [← mul_sub, sinh_sub_cosh]
    ring
  simp_rw [he, intervalIntegral.integral_neg]
  ring

/-- *The integral of $`\mathbf{M}_0`* (DLMF 11.5.5): for every {lean}`z`,
$`\mathbf{M}_0(z) = -(2/\pi) \int_0^{\pi/2} e^{-z \cos \theta}\, d\theta`. -/
theorem struveM_zero_eq_integral (z : ℂ) :
    struveM 0 z = -(2 / π) * ∫ θ in (0 : ℝ)..π / 2, exp (-(z * Real.cos θ)) := by
  have h := integral_one_sub_sq_cpow_mul_eq_integral_sin (0 - 1 / 2) fun t => exp (-(z * t))
  rw [show 2 * ((0 : ℂ) - 1 / 2) + 1 = 0 by ring] at h
  simp only [cpow_zero, mul_one] at h
  have hπ : (√π : ℂ) * √π = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [struveM_eq_integral (by norm_num), cpow_zero, zero_add, Gamma_one_half_eq_sqrt]
  simp_rw [mul_comm (exp _)]
  rw [h, ← hπ]
  field_simp

end Complex
