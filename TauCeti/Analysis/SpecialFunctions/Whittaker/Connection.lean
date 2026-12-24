/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.Regularized
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Connection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Wronskian
import scripts.DocRoles

set_option doc.verso true

/-!
# Wronskians and connection of Whittaker's functions

On the slit plane, Whittaker's functions
$`\mathbf{M}_{\kappa,\mu}(z) = e^{-z/2} z^{\frac{1}{2}+\mu} \mathbf{M}(\tfrac{1}{2} + \mu - \kappa, 1 + 2\mu, z)`,
$`M_{\kappa,\mu} = \Gamma(1 + 2\mu) \mathbf{M}_{\kappa,\mu}` and
$`W_{\kappa,\mu}(z) = e^{-z/2} z^{\frac{1}{2}+\mu} U(\tfrac{1}{2} + \mu - \kappa, 1 + 2\mu, z)` have
the Wronskians (written $`\mathcal{W}\{f, g\} = f g' - f' g`)

* $`\mathcal{W}\{\mathbf{M}_{\kappa,\mu}, \mathbf{M}_{\kappa,-\mu}\} = -\sin(2\pi\mu)/\pi`,
* $`\mathcal{W}\{\mathbf{M}_{\kappa,\mu}, W_{\kappa,\mu}\} = -1/\Gamma(\tfrac{1}{2} + \mu - \kappa)`,
* $`\mathcal{W}\{\mathbf{M}_{\kappa,-\mu}, W_{\kappa,\mu}\} = -1/\Gamma(\tfrac{1}{2} - \mu - \kappa)`,

for all complex $`\kappa`, $`\mu`. They are Kummer's Wronskians DLMF 13.2.33, 13.2.34 and 13.2.36,
multiplied by the square $`e^{-z} z^{1+2\mu}` of the common prefactor. Multiplying by the Gamma
factors gives DLMF 13.14.25, 13.14.26 and 13.14.28:
$`\mathcal{W}\{M_{\kappa,\mu}, M_{\kappa,-\mu}\} = -2\mu` for
$`2\mu \notin \mathbb{Z} \setminus \{0\}` (under the totalized definition
$`M_{\kappa,-\frac{1}{2}} = 0`, so the condition is needed), and
$`\mathcal{W}\{M_{\kappa,\pm\mu}, W_{\kappa,\mu}\} = -\Gamma(1 \pm 2\mu)/\Gamma(\tfrac{1}{2} \pm \mu - \kappa)`
for every $`\mu` (at a pole of $`\Gamma(1 \pm 2\mu)` the right-hand side is infinite in DLMF; with
Lean's convention $`\Gamma(-n) = 0`, both sides are $`0` there).

Kummer's connection formula DLMF 13.2.41 gives the connection formula DLMF 13.14.32, for all
$`\kappa`, $`\mu` and both signs,
$`\mathbf{M}_{\kappa,\mu}(z) = e^{\mp(\frac{1}{2}+\mu-\kappa)\pi i} W_{\kappa,\mu}(z)/\Gamma(\tfrac{1}{2} + \mu + \kappa) + e^{\pm\kappa\pi i} W_{-\kappa,\mu}(e^{\pm\pi i} z)/\Gamma(\tfrac{1}{2} + \mu - \kappa)`,
where $`W_{-\kappa,\mu}(e^{\pm\pi i} z)` is Whittaker's function on the logarithmic plane
({name}`Complex.whittakerWLog`) at $`\log z \pm \pi i`. The bracket formula for $`U` (DLMF 13.2.42)
gives the connection formula DLMF 13.14.33, for $`2\mu \notin \mathbb{Z}`,
$`W_{\kappa,\mu} = (\pi / \sin 2\pi\mu) (\mathbf{M}_{\kappa,-\mu}/\Gamma(\tfrac{1}{2} + \mu - \kappa) - \mathbf{M}_{\kappa,\mu}/\Gamma(\tfrac{1}{2} - \mu - \kappa))`,
that is,
$`W_{\kappa,\mu} = \Gamma(-2\mu)/\Gamma(\tfrac{1}{2} - \mu - \kappa) M_{\kappa,\mu} + \Gamma(2\mu)/\Gamma(\tfrac{1}{2} + \mu - \kappa) M_{\kappa,-\mu}`.

## Main results

* {forward}`Complex.wronskian_regularizedWhittakerM_neg`,
  {forward}`Complex.wronskian_regularizedWhittakerM_whittakerW`,
  {forward}`Complex.wronskian_regularizedWhittakerM_neg_whittakerW`: the regularized Wronskians.
* {forward}`Complex.wronskian_whittakerM_neg` (DLMF 13.14.25),
  {forward}`Complex.wronskian_whittakerM_whittakerW` (DLMF 13.14.26),
  {forward}`Complex.wronskian_whittakerM_neg_whittakerW` (DLMF 13.14.28).
* {forward}`Complex.regularizedWhittakerMLog_eq_whittakerWLog_add`,
  {forward}`Complex.regularizedWhittakerM_eq_whittakerW_add`: the connection formula DLMF 13.14.32,
  both signs, on the logarithmic plane and for $`z \ne 0`.
* {forward}`Complex.whittakerWLog_eq_div_sin`, {forward}`Complex.whittakerW_eq_div_sin`: the
  connection formula DLMF 13.14.33 in regularized form;
  {forward}`Complex.whittakerW_eq_whittakerM_add`: DLMF 13.14.33.

## References

* NIST _Digital Library of Mathematical Functions_, §13.2(vii), §13.14(v) and §13.14(vi),
  {url}`https://dlmf.nist.gov/13.14`.
* R. Beals and R. Wong, _Special Functions and Orthogonal Polynomials_, Cambridge University
  Press, 2016, (6.7.4), (6.7.5) and (6.7.7), pp. 206–207.
* H. Buchholz, _The Confluent Hypergeometric Function_, Springer, 1969, (2.18a), (2.19) and
  (2.32), pp. 19–25.
* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, 4th ed., Cambridge University
  Press, 1927, §16.41, p. 346.

Adapted from B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`), files
[DLMF/Confluent/Whittaker.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Confluent/Whittaker.lean)
(its Wronskians of $`M_{\kappa,\mu}` with $`M_{\kappa,-\mu}` and of $`M_{\kappa,\pm\mu}` with
$`W_{\kappa,\mu}`) and
[DLMF/Confluent/Basic/Whittaker.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Confluent/Basic/Whittaker.lean)
(its connection formula for $`W_{\kappa,\mu}`), here derived from Tau Ceti's Kummer Wronskians and
stated with the regularized function $`\mathbf{M}_{\kappa,\mu}` as well.
-/

public section

open Filter Set
open scoped Real Topology

namespace Complex

/-- $`\mathbf{M}_{\kappa,\mu}` as the Whittaker prefactor times Olver's $`\mathbf{M}`. -/
private theorem regularizedWhittakerM_eq_fun (κ μ : ℂ) : regularizedWhittakerM κ μ = fun w =>
    exp (-(w / 2)) * w ^ (1 / 2 + μ) * regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} w :=
  funext fun w => by rw [regularizedWhittakerM_def, neg_div]

/-- $`W_{\kappa,\mu}` as the Whittaker prefactor times Tricomi's $`U`. -/
private theorem whittakerW_eq_fun (κ μ : ℂ) : whittakerW κ μ = fun w =>
    exp (-(w / 2)) * w ^ (1 / 2 + μ) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w :=
  funext fun w => by rw [whittakerW_def, neg_div]

/-- $`\mathbf{M}_{\kappa,-\mu}(e^w)` is the Whittaker prefactor of $`\mathbf{M}_{\kappa,\mu}(e^w)`
times the second solution $`e^{(1-b)w} \mathbf{M}(a - b + 1, 2 - b, e^w)` of Kummer's equation at
$`a = \tfrac{1}{2} + \mu - \kappa`, $`b = 1 + 2\mu`. -/
private theorem regularizedWhittakerMLog_neg_eq (κ μ w : ℂ) :
    regularizedWhittakerMLog κ (-μ) w = cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
      (cexp ((1 - (1 + 2 * μ)) * w) *
        regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} (cexp w)) := by
  have ha : 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 + -μ - κ := by ring
  have hb : 2 - (1 + 2 * μ) = 1 + 2 * -μ := by ring
  have he : cexp ((1 / 2 + μ) * w) * cexp ((1 - (1 + 2 * μ)) * w) = cexp ((1 / 2 + -μ) * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [regularizedWhittakerMLog_def, ha, hb, ← he]
  ring

/-- $`\mathbf{M}_{\kappa,-\mu}` as the prefactor of $`\mathbf{M}_{\kappa,\mu}` times the shifted
Kummer solution $`w^{1-b} \mathbf{M}(a - b + 1, 2 - b, w)`, with $`a = \tfrac{1}{2} + \mu - \kappa`
and $`b = 1 + 2\mu`. For $`w \ne 0` it is {name}`regularizedWhittakerMLog_neg_eq` at $`\log w`; at
$`w = 0` both sides are $`0`. -/
private theorem regularizedWhittakerM_neg_eq_fun (κ μ : ℂ) :
    regularizedWhittakerM κ (-μ) = fun w => exp (-(w / 2)) * w ^ (1 / 2 + μ) *
      (w ^ (1 - (1 + 2 * μ)) *
        regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} w) := by
  ext w
  obtain rfl | hw := eq_or_ne w 0
  · -- `½ + μ` and `1 − (1 + 2μ)` are not both `0`, so one power of `0` vanishes.
    have hr : (0 : ℂ) ^ (1 / 2 + μ) * 0 ^ (1 - (1 + 2 * μ)) = 0 := by
      obtain h | h := eq_or_ne (1 / 2 + μ) 0
      · have h' : 1 - (1 + 2 * μ) = 1 := by linear_combination -2 * h
        rw [h', cpow_one, mul_zero]
      · rw [zero_cpow h, zero_mul]
    rw [regularizedWhittakerM_zero_right]
    linear_combination -(exp (-(0 / 2)) *
      regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} 0) * hr
  rw [← regularizedWhittakerMLog_log _ _ hw, regularizedWhittakerMLog_neg_eq, exp_log hw,
    cpow_def_of_ne_zero hw, cpow_def_of_ne_zero hw, neg_div, mul_comm (log w),
    mul_comm (log w)]

/-- The square of the Whittaker prefactor cancels $`z^{-(1+2\mu)} e^z`. -/
private theorem whittaker_prefactor_sq_mul {μ z : ℂ} (hz : z ≠ 0) :
    (exp (-(z / 2)) * z ^ (1 / 2 + μ)) ^ 2 * (exp z * z ^ (-(1 + 2 * μ))) = 1 := by
  have he : exp (-(z / 2)) ^ 2 * exp z = 1 := by
    rw [← exp_natCast_mul, ← exp_add, ← exp_zero]
    congr 1
    push_cast
    ring
  have hp : (z ^ (1 / 2 + μ)) ^ 2 * z ^ (-(1 + 2 * μ)) = 1 := by
    rw [← cpow_nat_mul, ← cpow_add _ _ hz, ← cpow_zero z]
    congr 1
    push_cast
    ring
  linear_combination (z ^ (1 / 2 + μ)) ^ 2 * z ^ (-(1 + 2 * μ)) * he + hp

/-- The sine shift $`\sin(\pi(1 + 2\mu)) = -\sin(2\pi\mu)`. -/
private theorem sin_pi_mul_one_add_two_mul (μ : ℂ) :
    sin (π * (1 + 2 * μ)) = -sin (π * (2 * μ)) := by
  rw [show (π : ℂ) * (1 + 2 * μ) = π * (2 * μ) + π by ring, sin_add_pi]

/-- *The Wronskian of $`\mathbf{M}_{\kappa,\mu}` and $`\mathbf{M}_{\kappa,-\mu}`*: on the slit
plane, for all complex {lean}`κ` and {lean}`μ`,
$`\mathbf{M}_{\kappa,\mu} \mathbf{M}_{\kappa,-\mu}' - \mathbf{M}_{\kappa,\mu}' \mathbf{M}_{\kappa,-\mu} = -\sin(2\pi\mu)/\pi`.
-/
theorem wronskian_regularizedWhittakerM_neg (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ μ z * deriv (regularizedWhittakerM κ (-μ)) z -
        deriv (regularizedWhittakerM κ μ) z * regularizedWhittakerM κ (-μ) z =
      -sin (2 * π * μ) / π := by
  have hu : DifferentiableAt ℂ (regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ}) z :=
    differentiable_regularizedHGFun_of_card_le (by simp) z
  have hv := (differentiableOn_cpow_mul_regularizedHGFun_singleton (1 / 2 + μ - κ)
    (1 + 2 * μ)).differentiableAt (isOpen_slitPlane.mem_nhds hz)
  rw [regularizedWhittakerM_neg_eq_fun, regularizedWhittakerM_eq_fun,
    wronskian_exp_mul_cpow_mul hu hv hz, wronskian_regularizedHGFun_singleton_cpow_mul _ _ hz,
    sin_pi_mul_one_add_two_mul, show (2 : ℂ) * π * μ = π * (2 * μ) by ring]
  linear_combination
    -sin (π * (2 * μ)) / π * whittaker_prefactor_sq_mul (μ := μ) (slitPlane_ne_zero hz)

/-- *The Wronskian of $`\mathbf{M}_{\kappa,\mu}` and $`W_{\kappa,\mu}`*: on the slit plane, for all
complex {lean}`κ` and {lean}`μ`,
$`\mathbf{M}_{\kappa,\mu} W_{\kappa,\mu}' - \mathbf{M}_{\kappa,\mu}' W_{\kappa,\mu} = -1/\Gamma(\tfrac{1}{2} + \mu - \kappa)`.
-/
theorem wronskian_regularizedWhittakerM_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ μ z * deriv (whittakerW κ μ) z -
        deriv (regularizedWhittakerM κ μ) z * whittakerW κ μ z =
      -(Gamma (1 / 2 + μ - κ))⁻¹ := by
  have hu : DifferentiableAt ℂ (regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ}) z :=
    differentiable_regularizedHGFun_of_card_le (by simp) z
  have hU := (analyticOnNhd_kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z hz).differentiableAt
  rw [regularizedWhittakerM_eq_fun, whittakerW_eq_fun, wronskian_exp_mul_cpow_mul hu hU hz,
    wronskian_regularizedHGFun_singleton_kummerU _ _ hz]
  linear_combination
    -(Gamma (1 / 2 + μ - κ))⁻¹ * whittaker_prefactor_sq_mul (μ := μ) (slitPlane_ne_zero hz)

/-- *The Wronskian of $`\mathbf{M}_{\kappa,-\mu}` and $`W_{\kappa,\mu}`*: on the slit plane, for all
complex {lean}`κ` and {lean}`μ`,
$`\mathbf{M}_{\kappa,-\mu} W_{\kappa,\mu}' - \mathbf{M}_{\kappa,-\mu}' W_{\kappa,\mu} = -1/\Gamma(\tfrac{1}{2} - \mu - \kappa)`.
-/
theorem wronskian_regularizedWhittakerM_neg_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ (-μ) z * deriv (whittakerW κ μ) z -
        deriv (regularizedWhittakerM κ (-μ)) z * whittakerW κ μ z =
      -(Gamma (1 / 2 - μ - κ))⁻¹ := by
  have hv := (differentiableOn_cpow_mul_regularizedHGFun_singleton (1 / 2 + μ - κ)
    (1 + 2 * μ)).differentiableAt (isOpen_slitPlane.mem_nhds hz)
  have hU := (analyticOnNhd_kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z hz).differentiableAt
  rw [regularizedWhittakerM_neg_eq_fun, whittakerW_eq_fun,
    wronskian_exp_mul_cpow_mul hv hU hz,
    wronskian_cpow_mul_regularizedHGFun_singleton_kummerU _ _ hz,
    show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring]
  linear_combination
    -(Gamma (1 / 2 - μ - κ))⁻¹ * whittaker_prefactor_sq_mul (μ := μ) (slitPlane_ne_zero hz)

/-- $`M_{\kappa,\mu}` as the constant multiple $`\Gamma(1 + 2\mu) \mathbf{M}_{\kappa,\mu}`, as
functions. -/
private theorem whittakerM_eq_fun (κ μ : ℂ) :
    whittakerM κ μ = fun w => Gamma (1 + 2 * μ) * regularizedWhittakerM κ μ w :=
  funext (whittakerM_eq_Gamma_mul_regularizedWhittakerM κ μ)

/-- *The Wronskian of $`M_{\kappa,\mu}` and $`M_{\kappa,-\mu}`* (DLMF 13.14.25): on the slit plane,
$`M_{\kappa,\mu} M_{\kappa,-\mu}' - M_{\kappa,\mu}' M_{\kappa,-\mu} = -2\mu` when $`2\mu` is not a
nonzero integer. At a nonzero integer $`2\mu = n`, the totalized $`M_{\kappa,-|\mu|}` is identically
$`0`, and so is the Wronskian. -/
theorem wronskian_whittakerM_neg (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, n ≠ 0 → 2 * μ ≠ n) {z : ℂ}
    (hz : z ∈ slitPlane) :
    whittakerM κ μ z * deriv (whittakerM κ (-μ)) z -
        deriv (whittakerM κ μ) z * whittakerM κ (-μ) z = -2 * μ := by
  have hm : (1 : ℂ) + 2 * -μ = 1 - 2 * μ := by ring
  have ha : (2 : ℂ) * π * μ = π * (2 * μ) := by ring
  have h₁ : Gamma (1 + 2 * μ) ≠ 0 := Gamma_ne_zero fun m h =>
    hμ (-(m + 1)) (by omega) (by push_cast; linear_combination h)
  have h₂ : Gamma (1 - 2 * μ) ≠ 0 := Gamma_ne_zero fun m h =>
    hμ (m + 1) (by omega) (by push_cast; linear_combination -h)
  have hΓ : Gamma (1 + 2 * μ) * Gamma (1 + 2 * -μ) * (sin (2 * π * μ) / π) = 2 * μ := by
    rw [hm, ha, ← mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub]
    field_simp
  rw [whittakerM_eq_fun, whittakerM_eq_fun, deriv_const_mul_field', deriv_const_mul_field']
  linear_combination Gamma (1 + 2 * μ) * Gamma (1 + 2 * -μ) *
    wronskian_regularizedWhittakerM_neg κ μ hz - hΓ

/-- *The Wronskian of $`M_{\kappa,\mu}` and $`W_{\kappa,\mu}`* (DLMF 13.14.26): on the slit plane,
for all complex {lean}`κ` and {lean}`μ`,
$`M_{\kappa,\mu} W_{\kappa,\mu}' - M_{\kappa,\mu}' W_{\kappa,\mu} = -\Gamma(1 + 2\mu)/\Gamma(\tfrac{1}{2} + \mu - \kappa)`.
With Lean's convention $`\Gamma(-n) = 0`, both sides are $`0` at a pole of $`\Gamma(1 + 2\mu)`,
where DLMF's right-hand side is infinite. -/
theorem wronskian_whittakerM_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ μ z * deriv (whittakerW κ μ) z - deriv (whittakerM κ μ) z * whittakerW κ μ z =
      -Gamma (1 + 2 * μ) / Gamma (1 / 2 + μ - κ) := by
  rw [whittakerM_eq_fun, deriv_const_mul_field']
  linear_combination Gamma (1 + 2 * μ) * wronskian_regularizedWhittakerM_whittakerW κ μ hz

/-- *The Wronskian of $`M_{\kappa,-\mu}` and $`W_{\kappa,\mu}`* (DLMF 13.14.28): on the slit plane,
for all complex {lean}`κ` and {lean}`μ`,
$`M_{\kappa,-\mu} W_{\kappa,\mu}' - M_{\kappa,-\mu}' W_{\kappa,\mu} = -\Gamma(1 - 2\mu)/\Gamma(\tfrac{1}{2} - \mu - \kappa)`.
With Lean's convention $`\Gamma(-n) = 0`, both sides are $`0` at a pole of $`\Gamma(1 - 2\mu)`,
where DLMF's right-hand side is infinite. -/
theorem wronskian_whittakerM_neg_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ (-μ) z * deriv (whittakerW κ μ) z -
        deriv (whittakerM κ (-μ)) z * whittakerW κ μ z =
      -Gamma (1 - 2 * μ) / Gamma (1 / 2 - μ - κ) := by
  rw [whittakerM_eq_fun, deriv_const_mul_field', show (1 : ℂ) + 2 * -μ = 1 - 2 * μ by ring]
  linear_combination Gamma (1 - 2 * μ) * wronskian_regularizedWhittakerM_neg_whittakerW κ μ hz

/-! ### The connection formulas -/

/-- *The connection formula* DLMF 13.14.32 on the logarithmic plane $`z = e^w`, both signs, for all
{lean}`κ`, {lean}`μ` and {lean}`w`:
$`\mathbf{M}_{\kappa,\mu}(e^w) = e^{\mp(\frac{1}{2}+\mu-\kappa)\pi i} W_{\kappa,\mu}(e^w) / \Gamma(\tfrac{1}{2} + \mu + \kappa) + e^{\pm\kappa\pi i} W_{-\kappa,\mu}(e^{w\pm\pi i}) / \Gamma(\tfrac{1}{2} + \mu - \kappa)`.
It is Kummer's connection formula DLMF 13.2.41 at $`a = \tfrac{1}{2} + \mu - \kappa`,
$`b = 1 + 2\mu`. -/
theorem regularizedWhittakerMLog_eq_whittakerWLog_add (κ μ w : ℂ) :
    regularizedWhittakerMLog κ μ w =
        cexp (-((1 / 2 + μ - κ) * π * I)) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerWLog κ μ w +
          cexp (κ * π * I) * (Gamma (1 / 2 + μ - κ))⁻¹ * whittakerWLog (-κ) μ (w + π * I) ∧
      regularizedWhittakerMLog κ μ w =
        cexp ((1 / 2 + μ - κ) * π * I) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerWLog κ μ w +
          cexp (-(κ * π * I)) * (Gamma (1 / 2 + μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (w - π * I) := by
  -- DLMF 13.2.41 at `a = ½ + μ − κ`, `b = 1 + 2μ`, where `b − a = ½ + μ − (−κ)`
  obtain ⟨h₁, h₂⟩ := regularizedHGFun_exp_eq_kummerULog_add (1 / 2 + μ - κ) (1 + 2 * μ) w
  have hc : 1 + 2 * μ - (1 / 2 + μ - κ) = 1 / 2 + μ - -κ := by ring
  have hΓ : Gamma (1 / 2 + μ - -κ) = Gamma (1 / 2 + μ + κ) := by rw [sub_neg_eq_add]
  rw [hc, hΓ] at h₁ h₂
  -- the prefactors: `e^{w±πi} = −e^w`
  have hp : cexp (w + π * I) = -cexp w := by rw [Complex.exp_add, exp_pi_mul_I, mul_neg_one]
  have hm : cexp (w - π * I) = -cexp w := by
    rw [Complex.exp_sub, exp_pi_mul_I, div_neg, div_one]
  have hE₁ : cexp (κ * π * I) * (cexp (-cexp (w + π * I) / 2) * cexp ((1 / 2 + μ) * (w + π * I))) =
      cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
        (cexp ((1 / 2 + μ - -κ) * π * I) * cexp (cexp w)) := by
    simp only [hp, ← Complex.exp_add]
    congr 1
    ring
  have hE₂ : cexp (-(κ * π * I)) *
      (cexp (-cexp (w - π * I) / 2) * cexp ((1 / 2 + μ) * (w - π * I))) =
      cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
        (cexp (-((1 / 2 + μ - -κ) * π * I)) * cexp (cexp w)) := by
    simp only [hm, ← Complex.exp_add]
    congr 1
    ring
  simp only [regularizedWhittakerMLog_def, whittakerWLog_def]
  constructor
  · rw [h₁]
    linear_combination (-((Gamma (1 / 2 + μ - κ))⁻¹ *
      kummerULog (1 / 2 + μ - -κ) (1 + 2 * μ) (w + π * I))) * hE₁
  · rw [h₂]
    linear_combination (-((Gamma (1 / 2 + μ - κ))⁻¹ *
      kummerULog (1 / 2 + μ - -κ) (1 + 2 * μ) (w - π * I))) * hE₂

/-- *The connection formula* DLMF 13.14.32, both signs, for all {lean}`κ`, {lean}`μ` and every
$`z \ne 0`:
$`\mathbf{M}_{\kappa,\mu}(z) = e^{\mp(\frac{1}{2}+\mu-\kappa)\pi i} W_{\kappa,\mu}(z) / \Gamma(\tfrac{1}{2} + \mu + \kappa) + e^{\pm\kappa\pi i} W_{-\kappa,\mu}(e^{\pm\pi i} z) / \Gamma(\tfrac{1}{2} + \mu - \kappa)`,
where $`W_{-\kappa,\mu}(e^{\pm\pi i} z)` is Whittaker's function on the logarithmic plane at
$`\log z \pm \pi i`. -/
theorem regularizedWhittakerM_eq_whittakerW_add (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularizedWhittakerM κ μ z =
        cexp (-((1 / 2 + μ - κ) * π * I)) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerW κ μ z +
          cexp (κ * π * I) * (Gamma (1 / 2 + μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (log z + π * I) ∧
      regularizedWhittakerM κ μ z =
        cexp ((1 / 2 + μ - κ) * π * I) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerW κ μ z +
          cexp (-(κ * π * I)) * (Gamma (1 / 2 + μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (log z - π * I) := by
  simpa only [regularizedWhittakerMLog_log _ _ hz, whittakerWLog_log _ _ hz] using
    regularizedWhittakerMLog_eq_whittakerWLog_add κ μ (log z)

/-- *DLMF 13.14.33* in regularized form on the logarithmic plane: for $`2\mu \notin \mathbb{Z}` and
every {lean}`w`,
$`W_{\kappa,\mu}(e^w) = (\pi / \sin 2\pi\mu) (\mathbf{M}_{\kappa,-\mu}(e^w) / \Gamma(\tfrac{1}{2} + \mu - \kappa) - \mathbf{M}_{\kappa,\mu}(e^w) / \Gamma(\tfrac{1}{2} - \mu - \kappa))`.
-/
theorem whittakerWLog_eq_div_sin (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) (w : ℂ) :
    whittakerWLog κ μ w = π / sin (2 * π * μ) *
      (regularizedWhittakerMLog κ (-μ) w / Gamma (1 / 2 + μ - κ) -
        regularizedWhittakerMLog κ μ w / Gamma (1 / 2 - μ - κ)) := by
  have hb : ∀ n : ℤ, 1 + 2 * μ ≠ n := fun n h => hμ (n - 1) (by
    push_cast
    linear_combination h)
  have ha : 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ := by ring
  have hp : (π : ℂ) * (2 * μ) = 2 * π * μ := by ring
  rw [whittakerWLog_def, kummerULog_eq_div_sin _ hb, kummerUBracket_def,
    sin_pi_mul_one_add_two_mul, hp, regularizedWhittakerMLog_neg_eq, regularizedWhittakerMLog_def,
    ha, div_neg]
  ring

/-- *DLMF 13.14.33* in regularized form: for $`2\mu \notin \mathbb{Z}` and every {lean}`z`,
$`W_{\kappa,\mu}(z) = (\pi / \sin 2\pi\mu) (\mathbf{M}_{\kappa,-\mu}(z) / \Gamma(\tfrac{1}{2} + \mu - \kappa) - \mathbf{M}_{\kappa,\mu}(z) / \Gamma(\tfrac{1}{2} - \mu - \kappa))`.
At $`z = 0` both sides vanish, since $`\tfrac{1}{2} + \mu \ne 0`. -/
theorem whittakerW_eq_div_sin (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) (z : ℂ) :
    whittakerW κ μ z = π / sin (2 * π * μ) *
      (regularizedWhittakerM κ (-μ) z / Gamma (1 / 2 + μ - κ) -
        regularizedWhittakerM κ μ z / Gamma (1 / 2 - μ - κ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hp : 1 / 2 + μ ≠ 0 := fun h => hμ (-1) (by
      push_cast
      linear_combination 2 * h)
    rw [whittakerW_def, zero_cpow hp]
    simp
  rw [← whittakerWLog_log _ _ hz, whittakerWLog_eq_div_sin κ hμ,
    regularizedWhittakerMLog_log _ _ hz, regularizedWhittakerMLog_log _ _ hz]

/-- *The connection formula* DLMF 13.14.33: for $`2\mu \notin \mathbb{Z}` and every {lean}`z`,
$`W_{\kappa,\mu}(z) = \Gamma(-2\mu)/\Gamma(\tfrac{1}{2} - \mu - \kappa) M_{\kappa,\mu}(z) + \Gamma(2\mu)/\Gamma(\tfrac{1}{2} + \mu - \kappa) M_{\kappa,-\mu}(z)`;
it is the bracket formula for Tricomi's $`U` (DLMF 13.2.42). At $`z = 0` the identity holds only by
Lean's convention $`0^s = 0` (all three terms are then $`0`); it is not an analytic statement there.
-/
theorem whittakerW_eq_whittakerM_add (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) (z : ℂ) :
    whittakerW κ μ z =
      Gamma (-2 * μ) * (Gamma (1 / 2 - μ - κ))⁻¹ * whittakerM κ μ z +
        Gamma (2 * μ) * (Gamma (1 / 2 + μ - κ))⁻¹ * whittakerM κ (-μ) z := by
  have h₁ : Gamma (-2 * μ) * Gamma (1 + 2 * μ) = -(π / sin (2 * π * μ)) := by
    have hs : (1 : ℂ) + 2 * μ = 1 - -2 * μ := by ring
    have hp : (π : ℂ) * (-2 * μ) = -(2 * π * μ) := by ring
    rw [hs, Gamma_mul_Gamma_one_sub, hp, sin_neg, div_neg]
  have h₂ : Gamma (2 * μ) * Gamma (1 + 2 * -μ) = π / sin (2 * π * μ) := by
    have hs : (1 : ℂ) + 2 * -μ = 1 - 2 * μ := by ring
    have hp : (π : ℂ) * (2 * μ) = 2 * π * μ := by ring
    rw [hs, Gamma_mul_Gamma_one_sub, hp]
  rw [whittakerW_eq_div_sin κ hμ, whittakerM_eq_Gamma_mul_regularizedWhittakerM,
    whittakerM_eq_Gamma_mul_regularizedWhittakerM]
  linear_combination -(regularizedWhittakerM κ μ z / Gamma (1 / 2 - μ - κ)) * h₁ -
    regularizedWhittakerM κ (-μ) z / Gamma (1 / 2 + μ - κ) * h₂

end Complex
