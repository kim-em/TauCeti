/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Transformed
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hankel functions

The Hankel functions are $`H^{(1)}_{\nu} = J_{\nu} + i Y_{\nu}` and
$`H^{(2)}_{\nu} = J_{\nu} - i Y_{\nu}` (DLMF 10.4.3). For every complex order $`\nu`, on the slit
plane, they satisfy the recurrences DLMF 10.6.1 and 10.6.2, solve Bessel's equation
$`z^2 w'' + z w' + (z^2 - \nu^2) w = 0` (DLMF 10.2.1), and have the Wronskians
$`\mathcal{W}\{J_{\nu}, H^{(1)}_{\nu}\} = 2i/(\pi z)`,
$`\mathcal{W}\{J_{\nu}, H^{(2)}_{\nu}\} = -2i/(\pi z)` and
$`\mathcal{W}\{H^{(1)}_{\nu}, H^{(2)}_{\nu}\} = -4i/(\pi z)` (DLMF 10.5.3–10.5.5). All of this
follows from the corresponding facts for $`J_{\nu}` and $`Y_{\nu}`.

## Main definitions

* {forward}`Complex.hankelH1`, {forward}`Complex.hankelH2`: the Hankel functions.

## Main results

* {forward}`Complex.hankelH1_add_hankelH2`, {forward}`Complex.hankelH1_sub_hankelH2`: recover
  $`J_{\nu}` and $`Y_{\nu}` from the Hankel functions (DLMF 10.4.4).
* {forward}`Complex.hasDerivAt_hankelH1`, {forward}`Complex.hasDerivAt_hankelH2`,
  {forward}`Complex.hasDerivAt_hankelH1'`, {forward}`Complex.hasDerivAt_hankelH2'`: the derivatives
  (DLMF 10.6.2).
* {forward}`Complex.analyticOnNhd_hankelH1`, {forward}`Complex.analyticOnNhd_hankelH2`: holomorphy
  on the slit plane.
* {forward}`Complex.differentiable_hankelH1_left`, {forward}`Complex.differentiable_hankelH2_left`:
  entire dependence on the order at nonzero argument.
* {forward}`Complex.hankelH1_ode`, {forward}`Complex.hankelH2_ode`: Bessel's equation.
* {forward}`Complex.analyticAt_cpow_neg_mul_hankelH1_const_mul`,
  {forward}`Complex.hasDerivAt_cpow_neg_mul_hankelH1_const_mul`,
  {forward}`Complex.cpow_neg_mul_hankelH1_const_mul_ode`: where $`z` and $`kz` lie in the slit
  plane, $`w(z) = z^{-\nu} H^{(1)}_{\nu}(kz)` is holomorphic, has derivative
  $`-k z^{-\nu} H^{(1)}_{\nu+1}(kz)` (DLMF 10.6.6) and solves $`w'' + ((2\nu + 1)/z) w' + k^2 w = 0`
  (DLMF 10.13.4), the radial equation of the Helmholtz operator in dimension $`2\nu + 2`.
* {forward}`Complex.hankelH1_sub_one_add_hankelH1_add_one`,
  {forward}`Complex.hankelH1_sub_one_sub_hankelH1_add_one` and their $`H^{(2)}` analogues: DLMF
  10.6.1.
* {forward}`Complex.besselJ_mul_deriv_hankelH1_sub`,
  {forward}`Complex.besselJ_mul_deriv_hankelH2_sub`,
  {forward}`Complex.hankelH1_mul_deriv_hankelH2_sub`: DLMF 10.5.3–10.5.5.
* {forward}`Complex.hasDerivAt_hankelH1_div_besselJ`: the derivative of $`H^{(1)}_{\nu} / J_{\nu}`
  away from zeros of $`J_{\nu}` on the slit plane.

## References

* _NIST Digital Library of Mathematical Functions_, §§10.2, 10.4–10.6 and 10.13,
  {url}`https://dlmf.nist.gov/10.4`, {url}`https://dlmf.nist.gov/10.5`,
  {url}`https://dlmf.nist.gov/10.6`, {url}`https://dlmf.nist.gov/10.13`.
* N. M. Temme, _Special Functions_, Wiley, 1996, (9.5)–(9.9), pp. 222–226, and (9.16)–(9.18),
  p. 229.
* N. N. Lebedev, _Special Functions and Their Applications_, Dover, 1972, (5.9.1)–(5.9.4),
  p. 113.

The statements are adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/Bessel/Basic/WeberAndHankel.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Bessel/Basic/WeberAndHankel.lean)
({forward (full := Complex.hasDerivAt_hankelH1)}`hasDerivAt_hankelH1`,
{forward (full := Complex.hasDerivAt_hankelH2)}`hasDerivAt_hankelH2`, the source's Wronskian lemma
for $`H^{(1)}_{\nu}` and $`H^{(2)}_{\nu}`).
-/

public section

open Filter
open scoped Real Topology

namespace Complex

/-- The Hankel function of the first kind, $`H^{(1)}_{\nu}(z) = J_{\nu}(z) + i Y_{\nu}(z)` (DLMF
10.4.3). -/
@[pp_nodot]
noncomputable def hankelH1 (ν z : ℂ) : ℂ := besselJ ν z + I * besselY ν z

/-- The Hankel function of the second kind, $`H^{(2)}_{\nu}(z) = J_{\nu}(z) - i Y_{\nu}(z)` (DLMF
10.4.3). -/
@[pp_nodot]
noncomputable def hankelH2 (ν z : ℂ) : ℂ := besselJ ν z - I * besselY ν z

/-- The defining formula $`H^{(1)}_{\nu}(z) = J_{\nu}(z) + i Y_{\nu}(z)` (DLMF 10.4.3). -/
theorem hankelH1_def (ν z : ℂ) : hankelH1 ν z = besselJ ν z + I * besselY ν z := (rfl)

/-- The defining formula $`H^{(2)}_{\nu}(z) = J_{\nu}(z) - i Y_{\nu}(z)` (DLMF 10.4.3). -/
theorem hankelH2_def (ν z : ℂ) : hankelH2 ν z = besselJ ν z - I * besselY ν z := (rfl)

/-- The sum of the Hankel functions is $`2 J_{\nu}(z)` (DLMF 10.4.4). -/
@[simp]
theorem hankelH1_add_hankelH2 (ν z : ℂ) :
    hankelH1 ν z + hankelH2 ν z = 2 * besselJ ν z := by
  rw [hankelH1_def, hankelH2_def]
  ring

/-- The difference of the Hankel functions is $`2 i Y_{\nu}(z)` (DLMF 10.4.4). -/
@[simp]
theorem hankelH1_sub_hankelH2 (ν z : ℂ) :
    hankelH1 ν z - hankelH2 ν z = 2 * I * besselY ν z := by
  rw [hankelH1_def, hankelH2_def]
  ring

/-- $`H^{(1)}_{\nu}` is holomorphic on the slit plane, for every order {lean}`ν`. -/
theorem analyticOnNhd_hankelH1 (ν : ℂ) : AnalyticOnNhd ℂ (hankelH1 ν) slitPlane := by
  rw [funext (hankelH1_def ν)]
  intro z hz
  exact (analyticAt_besselJ ν hz).add (analyticAt_const.mul (analyticOnNhd_besselY ν z hz))

/-- $`H^{(2)}_{\nu}` is holomorphic on the slit plane, for every order {lean}`ν`. -/
theorem analyticOnNhd_hankelH2 (ν : ℂ) : AnalyticOnNhd ℂ (hankelH2 ν) slitPlane := by
  rw [funext (hankelH2_def ν)]
  intro z hz
  exact (analyticAt_besselJ ν hz).sub (analyticAt_const.mul (analyticOnNhd_besselY ν z hz))

/-- For $`z \ne 0`, $`H^{(1)}_{\nu}(z)` is an entire function of the order $`\nu`. -/
theorem differentiable_hankelH1_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => hankelH1 ν z := by
  have h := (differentiable_besselJ_left hz).add
    ((differentiable_besselY_left hz).const_mul I)
  have heq : (fun ν => hankelH1 ν z) = _ := funext fun ν => hankelH1_def ν z
  rw [heq]
  exact h

/-- For $`z \ne 0`, $`H^{(2)}_{\nu}(z)` is an entire function of the order $`\nu`. -/
theorem differentiable_hankelH2_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => hankelH2 ν z := by
  have h := (differentiable_besselJ_left hz).sub
    ((differentiable_besselY_left hz).const_mul I)
  have heq : (fun ν => hankelH2 ν z) = _ := funext fun ν => hankelH2_def ν z
  rw [heq]
  exact h

/-- The derivative of $`H^{(1)}_{\nu}` on the slit plane:
$`{H^{(1)}_{\nu}}'(z) = \frac{\nu}{z} H^{(1)}_{\nu}(z) - H^{(1)}_{\nu+1}(z)`. -/
theorem hasDerivAt_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH1 ν) (ν / z * hankelH1 ν z - hankelH1 (ν + 1) z) z := by
  refine ((hasDerivAt_besselJ ν hz).add ((hasDerivAt_besselY ν hz).const_mul I)).congr_deriv ?_
  simp only [hankelH1_def]
  ring

/-- The derivative of $`H^{(2)}_{\nu}` on the slit plane:
$`{H^{(2)}_{\nu}}'(z) = \frac{\nu}{z} H^{(2)}_{\nu}(z) - H^{(2)}_{\nu+1}(z)`. -/
theorem hasDerivAt_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH2 ν) (ν / z * hankelH2 ν z - hankelH2 (ν + 1) z) z := by
  refine ((hasDerivAt_besselJ ν hz).sub ((hasDerivAt_besselY ν hz).const_mul I)).congr_deriv ?_
  simp only [hankelH2_def]
  ring

/-- The derivative of $`H^{(1)}_{\nu}`, as a value of {name}`deriv`. -/
theorem deriv_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1 ν) z = ν / z * hankelH1 ν z - hankelH1 (ν + 1) z :=
  (hasDerivAt_hankelH1 ν hz).deriv

/-- The derivative of $`H^{(2)}_{\nu}`, as a value of {name}`deriv`. -/
theorem deriv_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH2 ν) z = ν / z * hankelH2 ν z - hankelH2 (ν + 1) z :=
  (hasDerivAt_hankelH2 ν hz).deriv

/-- The derivative of $`H^{(1)}_{\nu}` on the slit plane, in the form
$`{H^{(1)}_{\nu}}'(z) = H^{(1)}_{\nu-1}(z) - \frac{\nu}{z} H^{(1)}_{\nu}(z)`. -/
theorem hasDerivAt_hankelH1' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH1 ν) (hankelH1 (ν - 1) z - ν / z * hankelH1 ν z) z := by
  refine ((hasDerivAt_besselJ' ν hz).add ((hasDerivAt_besselY' ν hz).const_mul I)).congr_deriv ?_
  simp only [hankelH1_def]
  ring

/-- The derivative of $`H^{(2)}_{\nu}` on the slit plane, in the form
$`{H^{(2)}_{\nu}}'(z) = H^{(2)}_{\nu-1}(z) - \frac{\nu}{z} H^{(2)}_{\nu}(z)`. -/
theorem hasDerivAt_hankelH2' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (hankelH2 ν) (hankelH2 (ν - 1) z - ν / z * hankelH2 ν z) z := by
  refine ((hasDerivAt_besselJ' ν hz).sub ((hasDerivAt_besselY' ν hz).const_mul I)).congr_deriv ?_
  simp only [hankelH2_def]
  ring

/-- Bessel's equation (DLMF 10.2.1) for $`H^{(1)}_{\nu}` on the slit plane, for every order
{lean}`ν`. -/
theorem hankelH1_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (hankelH1 ν) z + z * deriv (hankelH1 ν) z +
      (z ^ 2 - ν ^ 2) * hankelH1 ν z = 0 := by
  have hH₁ := hasDerivAt_hankelH1' (ν + 1) hz
  rw [add_sub_cancel_right] at hH₁
  simpa only [one_mul] using bessel_ode_of_hasDerivAt (σ := 1)
    (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      by simpa only [one_mul] using hasDerivAt_hankelH1 ν hw) hH₁

/-- Bessel's equation (DLMF 10.2.1) for $`H^{(2)}_{\nu}` on the slit plane, for every order
{lean}`ν`. -/
theorem hankelH2_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (hankelH2 ν) z + z * deriv (hankelH2 ν) z +
      (z ^ 2 - ν ^ 2) * hankelH2 ν z = 0 := by
  have hH₁ := hasDerivAt_hankelH2' (ν + 1) hz
  rw [add_sub_cancel_right] at hH₁
  simpa only [one_mul] using bessel_ode_of_hasDerivAt (σ := 1)
    (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      by simpa only [one_mul] using hasDerivAt_hankelH2 ν hw) hH₁

/-- $`w(z) = z^{-\nu} H^{(1)}_{\nu}(kz)` is holomorphic wherever {lean}`z` and $`kz` lie in the slit
plane. -/
theorem analyticAt_cpow_neg_mul_hankelH1_const_mul (ν : ℂ) {k z : ℂ} (hz : z ∈ slitPlane)
    (hkz : k * z ∈ slitPlane) :
    AnalyticAt ℂ (fun w ↦ w ^ (-ν) * hankelH1 ν (k * w)) z :=
  (analyticAt_id.cpow analyticAt_const hz).mul
    ((analyticOnNhd_hankelH1 ν _ hkz).comp (analyticAt_const.mul analyticAt_id))

/-- The derivative of $`w(z) = z^{-\nu} H^{(1)}_{\nu}(kz)`, wherever {lean}`z` and $`kz` lie in the
slit plane: $`w'(z) = -k z^{-\nu} H^{(1)}_{\nu+1}(kz)` (DLMF 10.6.6 with a scaled argument). -/
theorem hasDerivAt_cpow_neg_mul_hankelH1_const_mul (ν : ℂ) {k z : ℂ} (hz : z ∈ slitPlane)
    (hkz : k * z ∈ slitPlane) :
    HasDerivAt (fun w ↦ w ^ (-ν) * hankelH1 ν (k * w))
      (-(k * (z ^ (-ν) * hankelH1 (ν + 1) (k * z)))) z := by
  have hz0 := slitPlane_ne_zero hz
  have hk0 : k ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero hkz)
  have hH := (hasDerivAt_hankelH1 ν hkz).comp z ((hasDerivAt_id z).const_mul k)
  refine (((hasDerivAt_id z).cpow_const (c := -ν) hz).mul hH).congr_deriv ?_
  simp only [id, Function.comp_apply]
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- *DLMF 10.13.4* for $`H^{(1)}_{\nu}`: wherever {lean}`z` and $`kz` lie in the slit plane,
$`w(z) = z^{-\nu} H^{(1)}_{\nu}(kz)` solves $`w'' + ((2\nu + 1)/z) w' + k^2 w = 0`. For
$`\nu = (d - 2)/2` this is the radial form of the Helmholtz equation $`\Delta u + k^2 u = 0` in
dimension $`d`. -/
theorem cpow_neg_mul_hankelH1_const_mul_ode (ν : ℂ) {k z : ℂ} (hz : z ∈ slitPlane)
    (hkz : k * z ∈ slitPlane) :
    deriv^[2] (fun w ↦ w ^ (-ν) * hankelH1 ν (k * w)) z +
        (2 * ν + 1) / z * deriv (fun w ↦ w ^ (-ν) * hankelH1 ν (k * w)) z +
      k ^ 2 * (z ^ (-ν) * hankelH1 ν (k * z)) = 0 := by
  have h := cpow_mul_comp_mul_ode_of_bessel_ode isOpen_slitPlane
    (analyticOnNhd_hankelH1 ν).differentiableOn
    (fun u hu => by
      simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using hankelH1_ode ν hu)
    (neg_sq ν) k hz hkz
  rw [Function.iterate_succ_apply, Function.iterate_one]
  rwa [show (1 : ℂ) - 2 * -ν = 2 * ν + 1 by ring] at h

/-- The first identity of DLMF 10.6.1 for $`H^{(1)}_{\nu}`. -/
theorem hankelH1_sub_one_add_hankelH1_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH1 (ν - 1) z + hankelH1 (ν + 1) z = 2 * ν / z * hankelH1 ν z := by
  simp only [hankelH1_def]
  linear_combination besselJ_sub_one_add_besselJ_add_one ν hz +
    I * besselY_sub_one_add_besselY_add_one ν z

/-- The first identity of DLMF 10.6.1 for $`H^{(2)}_{\nu}`. -/
theorem hankelH2_sub_one_add_hankelH2_add_one (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    hankelH2 (ν - 1) z + hankelH2 (ν + 1) z = 2 * ν / z * hankelH2 ν z := by
  simp only [hankelH2_def]
  linear_combination besselJ_sub_one_add_besselJ_add_one ν hz -
    I * besselY_sub_one_add_besselY_add_one ν z

/-- The second identity of DLMF 10.6.1 for $`H^{(1)}_{\nu}`:
$`H^{(1)}_{\nu-1} - H^{(1)}_{\nu+1} = 2 {H^{(1)}_{\nu}}'`.
-/
theorem hankelH1_sub_one_sub_hankelH1_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH1 (ν - 1) z - hankelH1 (ν + 1) z = 2 * deriv (hankelH1 ν) z := by
  rw [deriv_hankelH1 ν hz]
  linear_combination hankelH1_sub_one_add_hankelH1_add_one ν (slitPlane_ne_zero hz)

/-- The second identity of DLMF 10.6.1 for $`H^{(2)}_{\nu}`:
$`H^{(2)}_{\nu-1} - H^{(2)}_{\nu+1} = 2 {H^{(2)}_{\nu}}'`.
-/
theorem hankelH2_sub_one_sub_hankelH2_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH2 (ν - 1) z - hankelH2 (ν + 1) z = 2 * deriv (hankelH2 ν) z := by
  rw [deriv_hankelH2 ν hz]
  linear_combination hankelH2_sub_one_add_hankelH2_add_one ν (slitPlane_ne_zero hz)

/-- *DLMF 10.5.3*, $`\mathcal{W}\{J_{\nu}, H^{(1)}_{\nu}\} = 2i/(\pi z)` on the slit plane. -/
theorem besselJ_mul_deriv_hankelH1_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (hankelH1 ν) z - deriv (besselJ ν) z * hankelH1 ν z = 2 * I / (π * z) := by
  rw [deriv_hankelH1 ν hz, deriv_besselJ ν hz]
  simp only [hankelH1_def]
  linear_combination I * besselJ_add_one_mul_besselY_sub ν z

/-- The Wronskian (DLMF 10.5.3) gives $`(H^{(1)}_{\nu} / J_{\nu})'(z) = 2i / (\pi z J_{\nu}(z)^2)`
on the slit plane wherever $`J_{\nu}(z) \ne 0`. -/
theorem hasDerivAt_hankelH1_div_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hJ : besselJ ν z ≠ 0) :
    HasDerivAt (fun w ↦ hankelH1 ν w / besselJ ν w) (2 * I / (π * z * besselJ ν z ^ 2)) z := by
  have hH := (analyticOnNhd_hankelH1 ν z hz).differentiableAt.hasDerivAt
  have hB := (analyticOnNhd_besselJ ν z hz).differentiableAt.hasDerivAt
  refine (hH.div hB hJ).congr_deriv ?_
  rw [mul_comm (deriv (hankelH1 ν) z), mul_comm (hankelH1 ν z),
    besselJ_mul_deriv_hankelH1_sub ν hz, div_div]

/-- *DLMF 10.5.4*, $`\mathcal{W}\{J_{\nu}, H^{(2)}_{\nu}\} = -2i/(\pi z)` on the slit plane. -/
theorem besselJ_mul_deriv_hankelH2_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν z * deriv (hankelH2 ν) z - deriv (besselJ ν) z * hankelH2 ν z =
      -2 * I / (π * z) := by
  rw [deriv_hankelH2 ν hz, deriv_besselJ ν hz]
  simp only [hankelH2_def]
  linear_combination -I * besselJ_add_one_mul_besselY_sub ν z

/-- *DLMF 10.5.5*, $`\mathcal{W}\{H^{(1)}_{\nu}, H^{(2)}_{\nu}\} = -4i/(\pi z)` on the slit plane.
-/
theorem hankelH1_mul_deriv_hankelH2_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH1 ν z * deriv (hankelH2 ν) z - deriv (hankelH1 ν) z * hankelH2 ν z =
      -4 * I / (π * z) := by
  rw [deriv_hankelH1 ν hz, deriv_hankelH2 ν hz]
  simp only [hankelH1_def, hankelH2_def]
  linear_combination (-2 * I) * besselJ_add_one_mul_besselY_sub ν z

end Complex
