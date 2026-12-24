/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import scripts.DocRoles

set_option doc.verso true

/-!
# Equations solved by transformed cylinder functions

Let $`\mathcal{C}` be a holomorphic solution of Bessel's equation
$`z^2 w'' + z w' + (z^2 - \nu^2) w = 0` (DLMF 10.2.1) on an open set $`U`, for instance a fixed
linear combination of $`J_{\nu}` and $`Y_{\nu}` on the slit plane. This file proves the differential
equations satisfied by the functions built from $`\mathcal{C}` by a change of variable, a power
factor, differentiation, or multiplication by a second solution (DLMF 10.13). These are the forms in
which Bessel functions enter Sturm comparison arguments, Liouville normal forms and products of
solutions.

Throughout, powers are principal, so each statement involving a power of $`z` assumes that $`z` lies
in the slit plane; the argument of $`\mathcal{C}` is only required to lie in $`U`. No property of
$`\mathcal{C}` beyond holomorphy and the equation is used.

## Main results

* {forward}`Complex.cpow_mul_comp_mul_cpow_ode_of_bessel_ode`: $`w = z^r \mathcal{C}(\lambda z^q)`
  solves $`z^2 w'' + (1 - 2r) z w' + (\lambda^2 q^2 z^{2q} + r^2 - \nu^2 q^2) w = 0` (DLMF 10.13.5).
* {forward}`Complex.cpow_one_half_mul_comp_mul_ode_of_bessel_ode` (DLMF 10.13.1),
  {forward}`Complex.cpow_one_half_mul_comp_mul_cpow_one_half_ode_of_bessel_ode` (DLMF 10.13.2),
  {forward}`Complex.cpow_one_half_mul_comp_mul_cpow_div_two_ode_of_bessel_ode` (DLMF 10.13.3) and
  {forward}`Complex.cpow_mul_comp_mul_ode_of_bessel_ode` (DLMF 10.13.4): the special cases of
  10.13.5.
* {forward}`Complex.comp_mul_exp_ode_of_bessel_ode`: $`w = \mathcal{C}(\lambda e^z)` solves
  $`w'' + (\lambda^2 e^{2z} - \nu^2) w = 0` (DLMF 10.13.6).
* {forward}`Complex.deriv_ode_of_bessel_ode`: the equation of $`w = \mathcal{C}'` (DLMF 10.13.7).
* {forward}`Complex.mul_ode_of_bessel_ode`, {forward}`Complex.id_mul_mul_ode_of_bessel_ode`: the
  equations of $`w = \mathcal{C} \mathcal{D}` and $`w = z \mathcal{C} \mathcal{D}` for two solutions
  of the same order (DLMF 10.13.9 and 10.13.10).
* {forward}`Complex.mul_ode_of_bessel_ode_of_bessel_ode`: the fourth-order equation of
  $`w = \mathcal{C}_{\nu} \mathcal{D}_{\mu}` for solutions of orders $`\nu` and $`\mu` (DLMF
  10.13.11).
* {forward}`Complex.deriv_ode_of_modified_bessel_ode`,
  {forward}`Complex.mul_ode_of_modified_bessel_ode`: the analogues of 10.13.7 and 10.13.9 for the
  modified equation $`z^2 w'' + z w' - (z^2 + \nu^2) w = 0` (DLMF 10.36.1 and 10.36.2).

DLMF's scale factor $`\lambda` is written $`l` in the statements.

## References

* _NIST Digital Library of Mathematical Functions_, §10.13 and §10.36,
  {url}`https://dlmf.nist.gov/10.13`, {url}`https://dlmf.nist.gov/10.36`.
* R. Beals and R. Wong, _Special Functions: A Graduate Text_, Cambridge University Press, 2010,
  (7.9.1)–(7.9.2), pp. 244–245.
* N. N. Lebedev, _Special Functions and Their Applications_, Dover, 1972, (5.4.11)–(5.4.12),
  p. 106.
* N. M. Temme, _Special Functions_, Wiley, 1996, (9.58), p. 243.
-/

public section

open Filter Topology TauCeti

namespace Complex

variable {U : Set ℂ} {C D : ℂ → ℂ} {σ ν μ z : ℂ}

/-! ### The equation and its derivatives -/

/-- The first derivative of
$`z^2 \mathcal{C}'' + z \mathcal{C}' + (\sigma z^2 - \nu^2) \mathcal{C} = 0`. -/
private theorem bessel_ode_deriv (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ y ∈ U,
      y ^ 2 * deriv (deriv C) y + y * deriv C y + (σ * y ^ 2 - ν ^ 2) * C y = 0)
    (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (deriv C)) z + 3 * z * deriv (deriv C) z +
      (σ * z ^ 2 - ν ^ 2 + 1) * deriv C z + 2 * σ * z * C z = 0 := by
  have hA := hC.analyticOnNhd hU z hz
  -- The left side vanishes on `U`, so its derivative at `z` is zero.
  have h := ((((hasDerivAt_pow 2 z).mul hA.deriv.deriv.differentiableAt.hasDerivAt).add
      ((hasDerivAt_id' z).mul hA.deriv.differentiableAt.hasDerivAt)).add
      ((((hasDerivAt_pow 2 z).const_mul σ).sub_const (ν ^ 2)).mul
        hA.differentiableAt.hasDerivAt)).unique
    ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hz) hode))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  linear_combination h

/-- The second derivative of
$`z^2 \mathcal{C}'' + z \mathcal{C}' + (\sigma z^2 - \nu^2) \mathcal{C} = 0`. -/
private theorem bessel_ode_deriv_deriv (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ y ∈ U,
      y ^ 2 * deriv (deriv C) y + y * deriv C y + (σ * y ^ 2 - ν ^ 2) * C y = 0)
    (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (deriv (deriv C))) z + 5 * z * deriv (deriv (deriv C)) z +
      (σ * z ^ 2 - ν ^ 2 + 4) * deriv (deriv C) z + 4 * σ * z * deriv C z +
      2 * σ * C z = 0 := by
  have hA := hC.analyticOnNhd hU z hz
  -- The left side of `bessel_ode_deriv` vanishes on `U`, so its derivative at `z` is zero.
  have h := (((((hasDerivAt_pow 2 z).mul hA.deriv.deriv.deriv.differentiableAt.hasDerivAt).add
      (((hasDerivAt_id' z).const_mul 3).mul hA.deriv.deriv.differentiableAt.hasDerivAt)).add
      (((((hasDerivAt_pow 2 z).const_mul σ).sub_const (ν ^ 2)).add_const 1).mul
        hA.deriv.differentiableAt.hasDerivAt)).add
      (((hasDerivAt_id' z).const_mul (2 * σ)).mul hA.differentiableAt.hasDerivAt)).unique
    ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hz) fun y hy => bessel_ode_deriv hU hC hode hy))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  linear_combination h

/-! ### Change of variable and power factors -/

/-- The first derivative of $`y \mapsto y^r \mathcal{C}(\lambda y^q)` at a point of the slit plane,
written as $`y^r y^{-1} (r \mathcal{C}(\lambda y^q) + q \lambda y^q \mathcal{C}'(\lambda y^q))`. -/
private theorem hasDerivAt_cpow_mul_comp_mul_cpow (hU : IsOpen U)
    (hC : DifferentiableOn ℂ C U) (r q l : ℂ) {y : ℂ} (hy : y ∈ slitPlane)
    (hl : l * y ^ q ∈ U) :
    HasDerivAt (fun x => x ^ r * C (l * x ^ q))
      (y ^ r * y⁻¹ * (r * C (l * y ^ q) + q * (l * y ^ q) * deriv C (l * y ^ q))) y := by
  have hy0 := slitPlane_ne_zero hy
  have hg := ((hasDerivAt_id y).cpow_const (c := q) hy).const_mul l
  have hCg := (hC.differentiableAt (hU.mem_nhds hl)).hasDerivAt.comp y hg
  refine (((hasDerivAt_id y).cpow_const (c := r) hy).mul hCg).congr_deriv ?_
  simp only [id, Function.comp_apply]
  rw [cpow_sub _ _ hy0, cpow_sub _ _ hy0, cpow_one]
  field_simp

/-- *DLMF 10.13.5*: if $`\mathcal{C}` solves Bessel's equation of order {lean}`ν` on an open set
{lean}`U`, then $`w(z) = z^r \mathcal{C}(\lambda z^q)` solves
$`z^2 w'' + (1 - 2r) z w' + (\lambda^2 q^2 z^{2q} + r^2 - \nu^2 q^2) w = 0` at each {lean}`z` of the
slit plane with $`\lambda z^q \in U`. -/
theorem cpow_mul_comp_mul_cpow_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (r q l : ℂ) (hz : z ∈ slitPlane) (hl : l * z ^ q ∈ U) :
    z ^ 2 * deriv (deriv fun y => y ^ r * C (l * y ^ q)) z +
        (1 - 2 * r) * z * deriv (fun y => y ^ r * C (l * y ^ q)) z +
      (l ^ 2 * q ^ 2 * z ^ (2 * q) + r ^ 2 - ν ^ 2 * q ^ 2) * (z ^ r * C (l * z ^ q)) = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have hA := hC.analyticOnNhd hU _ hl
  have hg := ((hasDerivAt_id' z).cpow_const (c := q) hz).const_mul l
  -- Near `z`, the first derivative is given by `hasDerivAt_cpow_mul_comp_mul_cpow`.
  have hev : ∀ᶠ y in 𝓝 z, y ∈ slitPlane ∧ l * y ^ q ∈ U :=
    (isOpen_slitPlane.eventually_mem hz).and (hg.continuousAt.eventually_mem (hU.mem_nhds hl))
  have hd : deriv (fun y => y ^ r * C (l * y ^ q)) =ᶠ[𝓝 z] fun y =>
      y ^ r * y⁻¹ * (r * C (l * y ^ q) + q * (l * y ^ q) * deriv C (l * y ^ q)) :=
    hev.mono fun y hy => (hasDerivAt_cpow_mul_comp_mul_cpow hU hC r q l hy.1 hy.2).deriv
  have hC₀ := hA.differentiableAt.hasDerivAt.comp z hg
  have hC₁ := hA.deriv.differentiableAt.hasDerivAt.comp z hg
  have h2 : HasDerivAt (fun y =>
      y ^ r * y⁻¹ * (r * C (l * y ^ q) + q * (l * y ^ q) * deriv C (l * y ^ q))) _ z :=
    (((hasDerivAt_id' z).cpow_const (c := r) hz).mul (hasDerivAt_inv hz0)).mul
      ((hC₀.const_mul r).add ((hg.const_mul q).mul hC₁))
  rw [hd.deriv_eq, hd.self_of_nhds, h2.deriv, cpow_ofNat_mul, Pi.mul_apply]
  rw [cpow_sub _ _ hz0, cpow_sub _ _ hz0, cpow_one]
  linear_combination (norm := skip) z ^ r * q ^ 2 * hode _ hl
  field_simp
  ring

/-- *DLMF 10.13.1*: if $`\mathcal{C}` solves Bessel's equation of order {lean}`ν` on an open set
{lean}`U`, then $`w(z) = z^{1/2} \mathcal{C}(\lambda z)` solves
$`w'' + (\lambda^2 - (\nu^2 - 1/4)/z^2) w = 0` at each {lean}`z` of the slit plane with
$`\lambda z \in U`. -/
theorem cpow_one_half_mul_comp_mul_ode_of_bessel_ode (hU : IsOpen U)
    (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (l : ℂ) (hz : z ∈ slitPlane) (hl : l * z ∈ U) :
    deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (l * y)) z +
      (l ^ 2 - (ν ^ 2 - 1 / 4) / z ^ 2) * (z ^ (1 / 2 : ℂ) * C (l * z)) = 0 := by
  have h := cpow_mul_comp_mul_cpow_ode_of_bessel_ode hU hC hode (1 / 2) 1 l hz
    (by rwa [cpow_one])
  simp only [cpow_one, mul_one, cpow_ofNat] at h
  have hz0 := slitPlane_ne_zero hz
  generalize deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (l * y)) z = A at h ⊢
  generalize deriv (fun y => y ^ (1 / 2 : ℂ) * C (l * y)) z = B at h
  linear_combination (norm := skip) (z ^ 2)⁻¹ * h
  field_simp
  ring

/-- *DLMF 10.13.2*: if $`\mathcal{C}` solves Bessel's equation of order {lean}`ν` on an open set
{lean}`U`, then $`w(z) = z^{1/2} \mathcal{C}(\lambda z^{1/2})` solves
$`w'' + (\lambda^2/(4z) - (\nu^2 - 1)/(4z^2)) w = 0` at each {lean}`z` of the slit plane with
$`\lambda z^{1/2} \in U`. -/
theorem cpow_one_half_mul_comp_mul_cpow_one_half_ode_of_bessel_ode (hU : IsOpen U)
    (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (l : ℂ) (hz : z ∈ slitPlane) (hl : l * z ^ (1 / 2 : ℂ) ∈ U) :
    deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (l * y ^ (1 / 2 : ℂ))) z +
      (l ^ 2 / (4 * z) - (ν ^ 2 - 1) / (4 * z ^ 2)) *
        (z ^ (1 / 2 : ℂ) * C (l * z ^ (1 / 2 : ℂ))) = 0 := by
  have h := cpow_mul_comp_mul_cpow_ode_of_bessel_ode hU hC hode (1 / 2) (1 / 2) l hz hl
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, cpow_one] at h
  have hz0 := slitPlane_ne_zero hz
  generalize deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (l * y ^ (1 / 2 : ℂ))) z = A at h ⊢
  generalize deriv (fun y => y ^ (1 / 2 : ℂ) * C (l * y ^ (1 / 2 : ℂ))) z = B at h
  linear_combination (norm := skip) (z ^ 2)⁻¹ * h
  field_simp
  ring

/-- *DLMF 10.13.3*: for $`p \ne 0`, if $`\mathcal{C}` solves Bessel's equation of order $`1/p` on an
open set {lean}`U`, then $`w(z) = z^{1/2} \mathcal{C}(2\lambda z^{p/2}/p)` solves
$`w'' + \lambda^2 z^{p-2} w = 0` at each {lean}`z` of the slit plane with
$`2\lambda z^{p/2}/p \in U`. -/
theorem cpow_one_half_mul_comp_mul_cpow_div_two_ode_of_bessel_ode (hU : IsOpen U)
    (hC : DifferentiableOn ℂ C U) {p : ℂ} (hp : p ≠ 0)
    (hode : ∀ u ∈ U,
      u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - (1 / p) ^ 2) * C u = 0)
    (l : ℂ) (hz : z ∈ slitPlane) (hl : 2 * l / p * z ^ (p / 2) ∈ U) :
    deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (2 * l / p * y ^ (p / 2))) z +
      l ^ 2 * z ^ (p - 2) * (z ^ (1 / 2 : ℂ) * C (2 * l / p * z ^ (p / 2))) = 0 := by
  have h := cpow_mul_comp_mul_cpow_ode_of_bessel_ode hU hC hode (1 / 2) (p / 2) (2 * l / p) hz hl
  have hz0 := slitPlane_ne_zero hz
  rw [show (2 : ℂ) * (p / 2) = p by ring] at h
  rw [cpow_sub _ _ hz0, cpow_ofNat]
  generalize deriv (deriv fun y => y ^ (1 / 2 : ℂ) * C (2 * l / p * y ^ (p / 2))) z = A at h ⊢
  generalize deriv (fun y => y ^ (1 / 2 : ℂ) * C (2 * l / p * y ^ (p / 2))) z = B at h
  linear_combination (norm := skip) (z ^ 2)⁻¹ * h
  field_simp
  ring

/-- *DLMF 10.13.4*: if $`\mathcal{C}` solves Bessel's equation of order {lean}`ν` on an open set
{lean}`U` and $`r^2 = \nu^2`, that is $`r = \pm\nu`, then $`w(z) = z^r \mathcal{C}(\lambda z)`
solves $`w'' + ((1 - 2r)/z) w' + \lambda^2 w = 0` at each {lean}`z` of the slit plane with
$`\lambda z \in U`. -/
theorem cpow_mul_comp_mul_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    {r : ℂ} (hr : r ^ 2 = ν ^ 2) (l : ℂ) (hz : z ∈ slitPlane) (hl : l * z ∈ U) :
    deriv (deriv fun y => y ^ r * C (l * y)) z +
        (1 - 2 * r) / z * deriv (fun y => y ^ r * C (l * y)) z +
      l ^ 2 * (z ^ r * C (l * z)) = 0 := by
  have h := cpow_mul_comp_mul_cpow_ode_of_bessel_ode hU hC hode r 1 l hz (by rwa [cpow_one])
  simp only [cpow_one, mul_one, cpow_ofNat] at h
  have hz0 := slitPlane_ne_zero hz
  generalize deriv (deriv fun y => y ^ r * C (l * y)) z = A at h ⊢
  generalize deriv (fun y => y ^ r * C (l * y)) z = B at h ⊢
  linear_combination (norm := skip) (z ^ 2)⁻¹ * h - (z ^ 2)⁻¹ * (z ^ r * C (l * z)) * hr
  field_simp
  ring

/-- *DLMF 10.13.6*: if $`\mathcal{C}` solves Bessel's equation of order {lean}`ν` on an open set
{lean}`U`, then $`w(z) = \mathcal{C}(\lambda e^z)` solves $`w'' + (\lambda^2 e^{2z} - \nu^2) w = 0`
at each {lean}`z` with $`\lambda e^z \in U`. -/
theorem comp_mul_exp_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (l : ℂ) (hl : l * exp z ∈ U) :
    deriv (deriv fun y => C (l * exp y)) z + (l ^ 2 * exp (2 * z) - ν ^ 2) * C (l * exp z) =
      0 := by
  have hA := hC.analyticOnNhd hU _ hl
  have hg (y : ℂ) : HasDerivAt (fun x => l * exp x) (l * exp y) y := (hasDerivAt_exp y).const_mul l
  have hd : deriv (fun y => C (l * exp y)) =ᶠ[𝓝 z] fun y => deriv C (l * exp y) * (l * exp y) := by
    filter_upwards [((continuous_const.mul continuous_exp).tendsto z).eventually
      (hU.mem_nhds hl)] with y hy
    exact ((hC.differentiableAt (hU.mem_nhds hy)).hasDerivAt.comp y (hg y)).deriv
  have hC₁ := hA.deriv.differentiableAt.hasDerivAt.comp z (hg z)
  have h2 : HasDerivAt (fun y => deriv C (l * exp y) * (l * exp y)) _ z := hC₁.mul (hg z)
  rw [hd.deriv_eq, h2.deriv, two_mul, exp_add]
  simp only [Function.comp_apply]
  linear_combination hode _ hl

/-! ### Derivatives and products of solutions -/

/-- The equation of $`\mathcal{C}'` for a solution $`\mathcal{C}` of
$`z^2 w'' + z w' + (\sigma z^2 - \nu^2) w = 0`. -/
private theorem deriv_ode_of_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ y ∈ U,
      y ^ 2 * deriv (deriv C) y + y * deriv C y + (σ * y ^ 2 - ν ^ 2) * C y = 0)
    (hz : z ∈ U) :
    z ^ 2 * (σ * z ^ 2 - ν ^ 2) * deriv (deriv (deriv C)) z +
        z * (σ * z ^ 2 - 3 * ν ^ 2) * deriv (deriv C) z +
      ((σ * z ^ 2 - ν ^ 2) ^ 2 - (σ * z ^ 2 + ν ^ 2)) * deriv C z = 0 := by
  linear_combination (σ * z ^ 2 - ν ^ 2) * bessel_ode_deriv hU hC hode hz -
    2 * σ * z * hode z hz

/-- The equation of $`\mathcal{C} \mathcal{D}` for two solutions $`\mathcal{C}`, $`\mathcal{D}` of
$`z^2 w'' + z w' + (\sigma z^2 - \nu^2) w = 0`. -/
private theorem mul_ode_of_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hD : DifferentiableOn ℂ D U)
    (hCode : ∀ y ∈ U,
      y ^ 2 * deriv (deriv C) y + y * deriv C y + (σ * y ^ 2 - ν ^ 2) * C y = 0)
    (hDode : ∀ y ∈ U,
      y ^ 2 * deriv (deriv D) y + y * deriv D y + (σ * y ^ 2 - ν ^ 2) * D y = 0)
    (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (deriv fun y => C y * D y)) z +
        3 * z * deriv (deriv fun y => C y * D y) z +
        (4 * σ * z ^ 2 + 1 - 4 * ν ^ 2) * deriv (fun y => C y * D y) z +
      4 * σ * z * (C z * D z) = 0 := by
  have hCa := hC.analyticOnNhd hU z hz
  have hDa := hD.analyticOnNhd hU z hz
  have e2 := iteratedDeriv_two_fun_mul hCa.contDiffAt hDa.contDiffAt
  have e3 := iteratedDeriv_three_fun_mul hCa.contDiffAt hDa.contDiffAt
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at e2 e3
  rw [e3, e2, deriv_fun_mul hCa.differentiableAt hDa.differentiableAt]
  linear_combination D z * bessel_ode_deriv hU hC hCode hz +
    C z * bessel_ode_deriv hU hD hDode hz + 3 * deriv D z * hCode z hz +
    3 * deriv C z * hDode z hz

/-- *DLMF 10.13.7*: if $`\mathcal{C}` solves Bessel's equation of order {lean}`ν` on an open set
{lean}`U`, then $`w = \mathcal{C}'` solves
$`z^2(z^2 - \nu^2) w'' + z(z^2 - 3\nu^2) w' + ((z^2 - \nu^2)^2 - (z^2 + \nu^2)) w = 0` on {lean}`U`.
-/
theorem deriv_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (hz : z ∈ U) :
    z ^ 2 * (z ^ 2 - ν ^ 2) * deriv (deriv (deriv C)) z +
        z * (z ^ 2 - 3 * ν ^ 2) * deriv (deriv C) z +
      ((z ^ 2 - ν ^ 2) ^ 2 - (z ^ 2 + ν ^ 2)) * deriv C z = 0 := by
  simpa only [one_mul] using deriv_ode_of_ode (σ := 1) hU hC (by simpa only [one_mul]) hz

/-- *DLMF 10.36.1*: if $`\mathcal{Z}` solves the modified Bessel equation
$`z^2 w'' + z w' - (z^2 + \nu^2) w = 0` on an open set {lean}`U`, then $`w = \mathcal{Z}'` solves
$`z^2(z^2 + \nu^2) w'' + z(z^2 + 3\nu^2) w' - ((z^2 + \nu^2)^2 + z^2 - \nu^2) w = 0` on {lean}`U`.
-/
theorem deriv_ode_of_modified_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u - (u ^ 2 + ν ^ 2) * C u = 0)
    (hz : z ∈ U) :
    z ^ 2 * (z ^ 2 + ν ^ 2) * deriv (deriv (deriv C)) z +
        z * (z ^ 2 + 3 * ν ^ 2) * deriv (deriv C) z -
      ((z ^ 2 + ν ^ 2) ^ 2 + z ^ 2 - ν ^ 2) * deriv C z = 0 := by
  linear_combination -deriv_ode_of_ode (σ := -1) hU hC
    (fun y hy => by linear_combination hode y hy) hz

/-- *DLMF 10.13.9*: if $`\mathcal{C}` and $`\mathcal{D}` solve Bessel's equation of the same order
{lean}`ν` on an open set {lean}`U`, then $`w = \mathcal{C} \mathcal{D}` solves
$`z^2 w''' + 3z w'' + (4z^2 + 1 - 4\nu^2) w' + 4z w = 0` on {lean}`U`. -/
theorem mul_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hD : DifferentiableOn ℂ D U)
    (hCode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (hDode : ∀ u ∈ U, u ^ 2 * deriv (deriv D) u + u * deriv D u + (u ^ 2 - ν ^ 2) * D u = 0)
    (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (deriv fun y => C y * D y)) z +
        3 * z * deriv (deriv fun y => C y * D y) z +
        (4 * z ^ 2 + 1 - 4 * ν ^ 2) * deriv (fun y => C y * D y) z + 4 * z * (C z * D z) =
      0 := by
  simpa only [one_mul, mul_one] using mul_ode_of_ode (σ := 1) hU hC hD
    (by simpa only [one_mul]) (by simpa only [one_mul]) hz

/-- *DLMF 10.36.2*: if $`\mathcal{Z}` and $`\mathcal{W}` solve the modified Bessel equation
$`z^2 w'' + z w' - (z^2 + \nu^2) w = 0` of the same order {lean}`ν` on an open set {lean}`U`, then
$`w = \mathcal{Z} \mathcal{W}` solves $`z^2 w''' + 3z w'' - (4z^2 - 1 + 4\nu^2) w' - 4z w = 0` on
{lean}`U`. -/
theorem mul_ode_of_modified_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hD : DifferentiableOn ℂ D U)
    (hCode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u - (u ^ 2 + ν ^ 2) * C u = 0)
    (hDode : ∀ u ∈ U, u ^ 2 * deriv (deriv D) u + u * deriv D u - (u ^ 2 + ν ^ 2) * D u = 0)
    (hz : z ∈ U) :
    z ^ 2 * deriv (deriv (deriv fun y => C y * D y)) z +
        3 * z * deriv (deriv fun y => C y * D y) z -
        (4 * z ^ 2 - 1 + 4 * ν ^ 2) * deriv (fun y => C y * D y) z - 4 * z * (C z * D z) =
      0 := by
  linear_combination mul_ode_of_ode (σ := -1) hU hC hD
    (fun y hy => by linear_combination hCode y hy) (fun y hy => by linear_combination hDode y hy)
    hz

/-- *DLMF 10.13.10*: if $`\mathcal{C}` and $`\mathcal{D}` solve Bessel's equation of the same order
{lean}`ν` on an open set {lean}`U`, then $`w = z \mathcal{C} \mathcal{D}` solves
$`z^3 w''' + z(4z^2 + 1 - 4\nu^2) w' + (4\nu^2 - 1) w = 0` on {lean}`U`. -/
theorem id_mul_mul_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hD : DifferentiableOn ℂ D U)
    (hCode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (hDode : ∀ u ∈ U, u ^ 2 * deriv (deriv D) u + u * deriv D u + (u ^ 2 - ν ^ 2) * D u = 0)
    (hz : z ∈ U) :
    z ^ 3 * deriv (deriv (deriv fun y => y * (C y * D y))) z +
        z * (4 * z ^ 2 + 1 - 4 * ν ^ 2) * deriv (fun y => y * (C y * D y)) z +
      (4 * ν ^ 2 - 1) * (z * (C z * D z)) = 0 := by
  have hCa := hC.analyticOnNhd hU z hz
  have hDa := hD.analyticOnNhd hU z hz
  have f1 := iteratedDeriv_succ_id_smul 0 (h := fun y => C y * D y) (hCa.mul hDa).contDiffAt
  have f3 := iteratedDeriv_succ_id_smul 2 (h := fun y => C y * D y) (hCa.mul hDa).contDiffAt
  have e2 := iteratedDeriv_two_fun_mul hCa.contDiffAt hDa.contDiffAt
  have e3 := iteratedDeriv_three_fun_mul hCa.contDiffAt hDa.contDiffAt
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul, nsmul_eq_mul, Nat.reduceAdd,
    Nat.cast_ofNat, Nat.cast_one, one_mul] at f1 f3 e2 e3
  rw [f3, f1, e3, e2, deriv_fun_mul hCa.differentiableAt hDa.differentiableAt]
  have hC₁ := hCode z hz
  have hD₁ := hDode z hz
  have hC₂ := bessel_ode_deriv (σ := 1) hU hC (by simpa only [one_mul]) hz
  have hD₂ := bessel_ode_deriv (σ := 1) hU hD (by simpa only [one_mul]) hz
  linear_combination z ^ 2 * (D z * hC₂ + C z * hD₂ + 3 * deriv D z * hC₁ + 3 * deriv C z * hD₁)

/-- *DLMF 10.13.11*: if $`\mathcal{C}` solves Bessel's equation of order {lean}`ν` and
$`\mathcal{D}` solves Bessel's equation of order {lean}`μ` on an open set {lean}`U`, then
$`w = \mathcal{C} \mathcal{D}` solves
$`(\vartheta^4 - 2(\nu^2 + \mu^2) \vartheta^2 + (\nu^2 - \mu^2)^2) w + 4z^2 (\vartheta + 1)(\vartheta + 2) w = 0`
on {lean}`U`, where $`\vartheta = z d/dz`. The statement writes the powers of $`\vartheta` out as
$`\vartheta w = z w'`, $`\vartheta^2 w = z^2 w'' + z w'` and
$`\vartheta^4 w = z^4 w'''' + 6z^3 w''' + 7z^2 w'' + z w'`, so that
$`(\vartheta + 1)(\vartheta + 2) w = z^2 w'' + 4z w' + 2w`. -/
theorem mul_ode_of_bessel_ode_of_bessel_ode (hU : IsOpen U) (hC : DifferentiableOn ℂ C U)
    (hD : DifferentiableOn ℂ D U)
    (hCode : ∀ u ∈ U, u ^ 2 * deriv (deriv C) u + u * deriv C u + (u ^ 2 - ν ^ 2) * C u = 0)
    (hDode : ∀ u ∈ U, u ^ 2 * deriv (deriv D) u + u * deriv D u + (u ^ 2 - μ ^ 2) * D u = 0)
    (hz : z ∈ U) :
    (z ^ 4 * deriv (deriv (deriv (deriv fun y => C y * D y))) z +
          6 * z ^ 3 * deriv (deriv (deriv fun y => C y * D y)) z +
          7 * z ^ 2 * deriv (deriv fun y => C y * D y) z + z * deriv (fun y => C y * D y) z) -
        2 * (ν ^ 2 + μ ^ 2) *
          (z ^ 2 * deriv (deriv fun y => C y * D y) z + z * deriv (fun y => C y * D y) z) +
        (ν ^ 2 - μ ^ 2) ^ 2 * (C z * D z) +
      4 * z ^ 2 * (z ^ 2 * deriv (deriv fun y => C y * D y) z +
        4 * z * deriv (fun y => C y * D y) z + 2 * (C z * D z)) = 0 := by
  have hC' : ∀ u ∈ U,
      u ^ 2 * deriv (deriv C) u + u * deriv C u + (1 * u ^ 2 - ν ^ 2) * C u = 0 := by
    simpa only [one_mul] using hCode
  have hD' : ∀ u ∈ U,
      u ^ 2 * deriv (deriv D) u + u * deriv D u + (1 * u ^ 2 - μ ^ 2) * D u = 0 := by
    simpa only [one_mul] using hDode
  have hC₂ := bessel_ode_deriv hU hC hC' hz
  have hD₂ := bessel_ode_deriv hU hD hD' hz
  have hC₃ := bessel_ode_deriv_deriv hU hC hC' hz
  have hD₃ := bessel_ode_deriv_deriv hU hD hD' hz
  have hC₁ := hCode z hz
  have hD₁ := hDode z hz
  have hCa := hC.analyticOnNhd hU z hz
  have hDa := hD.analyticOnNhd hU z hz
  have e2 := iteratedDeriv_two_fun_mul hCa.contDiffAt hDa.contDiffAt
  have e3 := iteratedDeriv_three_fun_mul hCa.contDiffAt hDa.contDiffAt
  have e4 := iteratedDeriv_four_fun_mul hCa.contDiffAt hDa.contDiffAt
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at e2 e3 e4
  rw [e4, e3, e2, deriv_fun_mul hCa.differentiableAt hDa.differentiableAt]
  linear_combination z ^ 2 * D z * hC₃ + z ^ 2 * C z * hD₃ +
    (z * D z + 4 * z ^ 2 * deriv D z) * hC₂ + (z * C z + 4 * z ^ 2 * deriv C z) * hD₂ +
    (-2 * μ ^ 2 * D z - ν ^ 2 * D z + 3 * z ^ 2 * D z + 6 * z * deriv D z +
      6 * z ^ 2 * deriv (deriv D) z) * hC₁ +
    (-μ ^ 2 * C z + 4 * ν ^ 2 * C z - 3 * z ^ 2 * C z) * hD₁

end Complex
