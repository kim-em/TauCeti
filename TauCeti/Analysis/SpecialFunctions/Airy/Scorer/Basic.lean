/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Exp.PowerDecay
import scripts.DocRoles

set_option doc.verso true

/-!
# The Scorer functions $`\operatorname{Hi}` and $`\operatorname{Gi}`

The Scorer function $`\operatorname{Hi}` is defined by the Laplace-type integral (DLMF 9.12.20)

$$`\operatorname{Hi}(z) = \frac{1}{\pi} \int_0^\infty \exp\!\left(-\frac{t^3}{3} + z t\right) dt,`

which converges absolutely for every complex $`z`, and
$`\operatorname{Gi} = \operatorname{Bi} - \operatorname{Hi}` (DLMF 9.12.11).

The integrand is the power-decay kernel of {module}`TauCeti.MeasureTheory.Integral.Exp.PowerDecay`
with $`p = 3`, $`b = 1/3` and $`q = 0`; that file proves the integrability and the differentiation
in $`z` of the moment integrals used here. Differentiating under the integral sign shows that
$`\operatorname{Hi}` is entire, with the iterated derivatives given by the moments
$`\pi^{-1} \int_0^\infty t^n \exp(-t^3/3 + z t) \, dt`; at the origin these are Gamma values,
$`\operatorname{Hi}^{(n)}(0) = 3^{(n-2)/3} \Gamma((n+1)/3) / \pi`. Since
$`(t^2 - z) \exp(-t^3/3 + z t) = -\partial_t \exp(-t^3/3 + z t)`, the second moment equals $`z`
times the zeroth moment plus $`1`, which is the inhomogeneous Airy equation
$`\operatorname{Hi}'' = z \operatorname{Hi} + 1/\pi` (DLMF 9.12.1). For a cube root of unity $`\nu`,
the rotation $`f \mapsto (z \mapsto \nu f(\nu z))` preserves every equation $`w'' = z w + c`
({name}`TauCeti.airy_inhomogeneous_ode_rotation`); with $`\nu = e^{\mp 2\pi i/3}` this gives the
$`\operatorname{Hi}` part of DLMF 9.12.3. Since $`\operatorname{Bi}'' = z \operatorname{Bi}`,
$`\operatorname{Gi} = \operatorname{Bi} - \operatorname{Hi}` solves
$`\operatorname{Gi}'' = z \operatorname{Gi} - 1/\pi` (DLMF 9.12.3), and every entire solution of
$`w'' = z w + 1/\pi` differs from $`\operatorname{Hi}` by a solution of Airy's equation, a
combination of $`\operatorname{Ai}` and $`\operatorname{Bi}` (DLMF 9.12.2). On the real line
$`\operatorname{Hi}` is real.

## Main results

* {forward}`TauCeti.scorerHi`, {forward}`TauCeti.scorerGi` — the Scorer functions;
  {forward}`Real.scorerHi`, {forward}`Real.scorerGi` their real restrictions,
  {forward}`Real.scorerHi_eq_integral` — the real integral formula for {forward}`Real.scorerHi`, and
  {forward}`Real.scorerHi_ofReal` — $`\operatorname{Hi}(x)` is the cast of
  {forward_lean}`Real.scorerHi x`.
* {forward}`Nat.iterate_deriv_scorerHi` — the iterated derivatives of $`\operatorname{Hi}` as moment
  integrals.
* {forward}`TauCeti.differentiable_scorerHi`, {forward}`TauCeti.differentiable_scorerGi` —
  $`\operatorname{Hi}` and $`\operatorname{Gi}` are entire; {forward}`Real.hasDerivAt_scorerHi` —
  $`\operatorname{Hi}_{\mathbb{R}}'(x) = \pi^{-1} \int_0^\infty t e^{-t^3/3 + x t}\,dt`, and
  {forward}`Real.hasDerivAt_scorerGi` —
  $`\operatorname{Gi}_{\mathbb{R}}'(x) = \operatorname{Re} \operatorname{Gi}'(x)`; and
  {forward}`Real.differentiable_scorerHi`, {forward}`Real.differentiable_scorerGi` — the real
  restrictions are differentiable.
* {forward}`TauCeti.scorerHi_ode` — $`\operatorname{Hi}'' = z \operatorname{Hi} + 1/\pi` (DLMF
  9.12.1).
* {forward}`Complex.scorerGi_ode` — $`\operatorname{Gi}'' = z \operatorname{Gi} - 1/\pi` (DLMF
  9.12.3), and {forward}`TauCeti.scorerHi_rotation_ode` — $`z \mapsto \nu \operatorname{Hi}(\nu z)`
  solves $`w'' = z w + 1/\pi` when $`\nu^3 = 1` (DLMF 9.12.3).
* DLMF 9.12.2, every entire solution $`w` of $`w'' = z w + 1/\pi` is
  $`\operatorname{Hi} + c_1 \operatorname{Ai} + c_2 \operatorname{Bi}`, is the application to
  {forward}`TauCeti.differentiable_scorerHi`, the hypotheses hw and hode on $`w`, and
  {forward}`TauCeti.scorerHi_ode`, via exists_eq_add_airy_combination, of
  {name}`Differentiable.exists_eq_add_airy_combination` in
  {module}`TauCeti.Analysis.SpecialFunctions.Airy.Equation`. This file imports that module
  privately, so a caller must also import {module}`TauCeti.Analysis.SpecialFunctions.Airy.Equation`
  to use it.
* {forward}`Nat.iterate_deriv_scorerHi_zero` —
  $`\operatorname{Hi}^{(n)}(0) = 3^{(n-2)/3} \Gamma((n+1)/3) / \pi`, and
  {forward}`TauCeti.scorerHi_zero` — $`\operatorname{Hi}(0) = 3^{-2/3} \Gamma(1/3) / \pi`;
  {forward}`TauCeti.deriv_scorerHi_zero` — $`\operatorname{Hi}'(0) = 3^{-1/3} \Gamma(2/3) / \pi`.
* {forward}`TauCeti.deriv_scorerGi` —
  $`\operatorname{Gi}' = \operatorname{Bi}' - \operatorname{Hi}'`; {forward}`TauCeti.scorerGi_zero`
  and {forward}`TauCeti.deriv_scorerGi_zero` — the Gamma values of $`\operatorname{Gi}` and
  $`\operatorname{Gi}'` at the origin (DLMF 9.12.6–9.12.7), with the corresponding ratios to
  $`\operatorname{Hi}`, $`\operatorname{Bi}` and their derivatives.
* {forward}`TauCeti.scorerHi_zero_eq_two_div_three_mul_airyBi_zero`,
  {forward}`TauCeti.deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero` —
  $`\operatorname{Hi}(0) = \tfrac{2}{3} \operatorname{Bi}(0)` and
  $`\operatorname{Hi}'(0) = \tfrac{2}{3} \operatorname{Bi}'(0)` (DLMF 9.12.6–9.12.7), from
  $`\Gamma(\tfrac{1}{3}) \Gamma(\tfrac{2}{3}) = 2\pi/\sqrt{3}`.
* {forward}`TauCeti.scorerGi_eq_scorerHi_rotations` —
  $`\operatorname{Gi}(z) = \tfrac{1}{2} e^{\pi i/3} \operatorname{Hi}(z e^{-2\pi i/3}) + \tfrac{1}{2} e^{-\pi i/3} \operatorname{Hi}(z e^{2\pi i/3})`
  (DLMF 9.12.12), and {forward}`TauCeti.deriv_scorerGi_eq_deriv_scorerHi_rotations` — its
  derivative.
* {forward}`TauCeti.scorerGi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_I_mul_airyAi`,
  {forward}`TauCeti.scorerGi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_sub_I_mul_airyAi` —
  $`\operatorname{Gi}(z) = e^{\mp \pi i/3} \operatorname{Hi}(z e^{\pm 2\pi i/3}) \pm i \operatorname{Ai}(z)`
  (DLMF 9.12.13).
* {forward}`TauCeti.scorerHi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_airyAi_rotation`,
  {forward}`TauCeti.scorerHi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_add_airyAi_rotation` —
  $`\operatorname{Hi}(z) = e^{\pm 2\pi i/3} \operatorname{Hi}(z e^{\pm 2\pi i/3}) + 2 e^{\mp \pi i/6} \operatorname{Ai}(z e^{\mp 2\pi i/3})`
  (DLMF 9.12.14).
* {forward}`TauCeti.scorerGi_eq_integral_cexp_mul_cos` — the absolutely convergent integral
  $`\operatorname{Gi}(z) = -\pi^{-1} \int_0^\infty \exp(-t^3/3 - z t/2) \cos(\sqrt{3} z t/2 + 2\pi/3) \, dt`
  (DLMF 9.12.21), obtained by applying the connection formula DLMF 9.12.12 to the defining integral
  of $`\operatorname{Hi}`, which combines the two exponentials $`\exp(z e^{\mp 2\pi i/3} t)` into a
  cosine.

The connection formulas are proved through the uniqueness theorem for Airy's equation: a combination
of rotations $`z \mapsto \nu \operatorname{Hi}(\nu z)` whose coefficients sum to $`0` solves Airy's
equation, and it is identified with $`\operatorname{Ai}` or $`\operatorname{Bi}` by its value and
derivative at the origin ({name}`TauCeti.eq_of_airy_ode`), which are the Gamma values above.

The norm, integrability and differentiation lemmas for the moment integrals, the decay of the kernel
at infinity and the Gamma values at the origin are shared with the integral of
$`\operatorname{Ai}^2 + \operatorname{Bi}^2` in
{module -checked}`TauCeti.Analysis.SpecialFunctions.Airy.Product.Integral` through
{module}`TauCeti.MeasureTheory.Integral.Exp.PowerDecay`, whose proofs were extracted from that file.
The argument for the equation $`\operatorname{Hi}'' = z \operatorname{Hi} + 1/\pi` is proved here;
it is adapted from the proof of the product differential equation
{name (scope := "TauCeti.Analysis.SpecialFunctions.Airy.Product.Integral")}`TauCeti.airyAi_sq_add_airyBi_sq_differential_equation`
in {module -checked}`TauCeti.Analysis.SpecialFunctions.Airy.Product.Integral`. The rotation argument
is adapted from the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/Airy/Scorer/Representations.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Scorer/Representations.lean),
whose $`\operatorname{Hi}` is defined by its Maclaurin series rather than by the integral used here;
that file also states the connection formulas DLMF 9.12.12–9.12.14, which are proved here from the
integral definition of $`\operatorname{Hi}` and the uniqueness theorem for Airy's equation instead.
The equation for $`\operatorname{Gi}` and the general solution (DLMF 9.12.2) are adapted from
{forward (full := Complex.scorerGi_ode)}`scorerGi_ode` and the general-solution theorem in
lean-DLMF's file
[DLMF/Airy/Basic/Scorer.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Basic/Scorer.lean).
The values of $`\operatorname{Gi}` and $`\operatorname{Gi}'` at the origin are adapted from the
lemma on the values at zero and the lemma on the derivatives at zero in that same file. The
statement of DLMF 9.12.21 follows the exponential-cosine integral theorem in lean-DLMF's
[DLMF/Airy/Scorer/Representations.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Scorer/Representations.lean);
it is derived here from the connection formula 9.12.12 instead of the differential equation used
there.

## References

* NIST Digital Library of Mathematical Functions, §9.12, {url}`https://dlmf.nist.gov/9.12`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- The Scorer function $`\operatorname{Hi}(z) = \pi^{-1} \int_0^\infty \exp(-t^3/3 + z t) \, dt`
(DLMF 9.12.20). -/
def scorerHi (z : ℂ) : ℂ :=
  (π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * t)

/-- The defining integral of $`\operatorname{Hi}`. -/
theorem _root_.Complex.scorerHi_def (z : ℂ) :
    scorerHi z = (π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * t) := (rfl)

/-- The Scorer function $`\operatorname{Gi} = \operatorname{Bi} - \operatorname{Hi}` (DLMF 9.12.11).
-/
def scorerGi (z : ℂ) : ℂ := airyBi z - scorerHi z

/-- The defining expression of $`\operatorname{Gi}`. -/
theorem _root_.Complex.scorerGi_def (z : ℂ) : scorerGi z = airyBi z - scorerHi z := (rfl)

/-- The real restriction of $`\operatorname{Hi}`. -/
def _root_.Real.scorerHi (x : ℝ) : ℝ := (TauCeti.scorerHi x).re

/-- The defining expression of the real restriction of $`\operatorname{Hi}`. -/
theorem _root_.Real.scorerHi_def (x : ℝ) : Real.scorerHi x = (TauCeti.scorerHi x).re := (rfl)

/-- The real restriction of $`\operatorname{Gi}`. -/
def _root_.Real.scorerGi (x : ℝ) : ℝ := (TauCeti.scorerGi x).re

/-- The defining expression of the real restriction of $`\operatorname{Gi}`. -/
theorem _root_.Real.scorerGi_def (x : ℝ) : Real.scorerGi x = (TauCeti.scorerGi x).re := (rfl)

/-- For real {lean}`x`, the moment integral $`\int_0^\infty t^n \exp(-t^3/3 + x t) \, dt` is the
cast of the corresponding real integral. -/
private theorem integral_pow_mul_cexp_ofReal (n : ℕ) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * cexp (-(t : ℂ) ^ 3 / 3 + x * t) =
      ((∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  push_cast
  ring_nf

/-- $`\operatorname{Hi}(x)` for real {lean}`x` is the cast of the real integral
$`\pi^{-1} \int_0^\infty \exp(-t^3/3 + x t) \, dt`. -/
private theorem scorerHi_ofReal_eq_integral (x : ℝ) :
    scorerHi x = ((π⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
  simpa only [pow_zero, one_mul, ofReal_mul, ofReal_inv, ← Complex.scorerHi_def] using
    congrArg ((π : ℂ)⁻¹ * ·) (integral_pow_mul_cexp_ofReal 0 x)

/-- The real restriction of $`\operatorname{Hi}` is the real integral
$`\operatorname{Hi}_{\mathbb{R}}(x) = \pi^{-1} \int_0^\infty e^{-t^3/3 + x t}\,dt`. -/
theorem _root_.Real.scorerHi_eq_integral (x : ℝ) :
    Real.scorerHi x = π⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t) := by
  rw [Real.scorerHi_def, scorerHi_ofReal_eq_integral, ofReal_re]

/-- On the real line $`\operatorname{Hi}` is real: $`\operatorname{Hi}(x)` is the cast of its real
restriction. -/
@[simp]
theorem _root_.Real.scorerHi_ofReal (x : ℝ) : TauCeti.scorerHi x = Real.scorerHi x := by
  rw [scorerHi_ofReal_eq_integral, Real.scorerHi_eq_integral]

/-! ### Derivatives of $`\operatorname{Hi}` -/

/-- Every iterated derivative of $`\operatorname{Hi}` is a moment integral:
$`\operatorname{Hi}^{(n)}(z) = \pi^{-1} \int_0^\infty t^n \exp(-t^3/3 + z t) \, dt`. -/
theorem _root_.Nat.iterate_deriv_scorerHi (n : ℕ) (z : ℂ) :
    deriv^[n] scorerHi z =
      (π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * cexp (-(t : ℂ) ^ 3 / 3 + z * t) := by
  -- The moment integrals form a tower of successive derivatives starting at `Hi`.
  have htower := iteratedDeriv_eq_of_derivative_tower
    (F := fun k w => (π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-(t : ℂ) ^ 3 / 3 + w * t))
    (fun k w => (Nat.hasDerivAt_integral_pow_mul_cexp_neg_cube_div_three_add_mul k w).const_mul
      ((π : ℂ)⁻¹)) n
  simp only [pow_zero, one_mul, ← Complex.scorerHi_def, iteratedDeriv_eq_iterate] at htower
  rw [htower]

/-- The derivative of $`\operatorname{Hi}` is
$`\operatorname{Hi}'(z) = \pi^{-1} \int_0^\infty t \exp(-t^3/3 + z t) \, dt`. -/
theorem _root_.Complex.hasDerivAt_scorerHi (z : ℂ) :
    HasDerivAt scorerHi
      ((π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) z := by
  simpa only [pow_zero, one_mul, zero_add, pow_one, ← Complex.scorerHi_def] using
    (Nat.hasDerivAt_integral_pow_mul_cexp_neg_cube_div_three_add_mul 0 z).const_mul ((π : ℂ)⁻¹)

/-- The Scorer function $`\operatorname{Hi}` is entire. -/
@[fun_prop]
theorem differentiable_scorerHi : Differentiable ℂ scorerHi :=
  fun z => (Complex.hasDerivAt_scorerHi z).differentiableAt

/-- $`\operatorname{Gi}` is entire. -/
@[fun_prop]
theorem differentiable_scorerGi : Differentiable ℂ scorerGi := by
  rw [funext Complex.scorerGi_def]
  fun_prop

/-- The derivative of $`\operatorname{Gi} = \operatorname{Bi} - \operatorname{Hi}` is
$`\operatorname{Gi}'(z) = \operatorname{Bi}'(z) - \operatorname{Hi}'(z)`. -/
theorem deriv_scorerGi (z : ℂ) : deriv scorerGi z = deriv airyBi z - deriv scorerHi z := by
  rw [funext Complex.scorerGi_def]
  exact deriv_fun_sub (differentiable_airyBi z) (differentiable_scorerHi z)

/-- The derivative of the real restriction of $`\operatorname{Hi}` is
$`\operatorname{Hi}_{\mathbb{R}}'(x) = \pi^{-1} \int_0^\infty t e^{-t^3/3 + x t}\,dt`. -/
theorem _root_.Real.hasDerivAt_scorerHi (x : ℝ) :
    HasDerivAt Real.scorerHi (π⁻¹ * ∫ t in Ioi (0 : ℝ), t * Real.exp (-t ^ 3 / 3 + x * t)) x := by
  have hval : (π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(t : ℂ) ^ 3 / 3 + x * t) =
      ((π⁻¹ * ∫ t in Ioi (0 : ℝ), t * Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
    simpa only [pow_one, ofReal_mul, ofReal_inv] using
      congrArg ((π : ℂ)⁻¹ * ·) (integral_pow_mul_cexp_ofReal 1 x)
  rw [funext Real.scorerHi_def]
  simpa only [hval, ofReal_re] using (Complex.hasDerivAt_scorerHi x).real_of_complex

/-- The real restriction of $`\operatorname{Hi}` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_scorerHi : Differentiable ℝ Real.scorerHi := fun x =>
  (Real.hasDerivAt_scorerHi x).differentiableAt

/-- The derivative of the real restriction {name}`Real.scorerGi` at {lean}`x` is the real part of
$`\operatorname{Gi}'(x)`. -/
theorem _root_.Real.hasDerivAt_scorerGi (x : ℝ) :
    HasDerivAt Real.scorerGi (deriv scorerGi (x : ℂ)).re x := by
  rw [funext Real.scorerGi_def]
  exact (differentiable_scorerGi (x : ℂ)).hasDerivAt.real_of_complex

/-- The real restriction of $`\operatorname{Gi}` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_scorerGi : Differentiable ℝ Real.scorerGi := fun x =>
  (Real.hasDerivAt_scorerGi x).differentiableAt

/-- The kernel identity $`\int_0^\infty (t^2 \exp(-t^3/3 + z t) - z \exp(-t^3/3 + z t)) \, dt = 1`,
from $`(t^2 - z) \exp(-t^3/3 + z t) = -\partial_t \exp(-t^3/3 + z t)`. -/
private theorem integral_sq_mul_cexp_sub_mul_cexp_neg_cube_div_three_add_mul (z : ℂ) :
    ∫ t in Ioi (0 : ℝ),
        ((t : ℂ) ^ 2 * cexp (-(t : ℂ) ^ 3 / 3 + z * t) - z * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) =
      1 := by
  let g : ℝ → ℂ := fun t => -cexp (-(t : ℂ) ^ 3 / 3 + z * t)
  have hcont : Continuous g := by fun_prop
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g
      ((t : ℂ) ^ 2 * cexp (-(t : ℂ) ^ 3 / 3 + z * t) - z * cexp (-(t : ℂ) ^ 3 / 3 + z * t)) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ => -(s : ℂ) ^ 3 / 3 + z * s) (-(t : ℂ) ^ 2 + z) t := by
      refine ((((hasDerivAt_pow 3 (t : ℂ)).neg.div_const 3).add
        ((hasDerivAt_id (t : ℂ)).const_mul z)).comp_ofReal).congr_deriv ?_
      push_cast
      ring
    exact harg.cexp.neg.congr_deriv (by ring)
  have hint := (Nat.integrableOn_pow_mul_cexp_neg_cube_div_three_add_mul 2 z).sub
    ((Complex.integrableOn_cexp_neg_cube_div_three_add_mul z).const_mul z)
  -- `g` is the negated kernel of `TauCeti.MeasureTheory.Integral.Exp.PowerDecay` with `q = 0`.
  have htend : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_cpow_mul_cexp_mul_sub_mul_rpow_atTop (q := 0) (p := 3) (b := 1 / 3)
      (by norm_num) (by norm_num) z).neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    have hk := Nat.pow_mul_cexp_neg_cube_div_three_add_mul_eq_cpow_mul_cexp 0 z t
    rw [pow_zero, one_mul, CharP.cast_eq_zero] at hk
    rw [← hk]
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv hint htend
  simpa [g] using hibp

/-- $`\operatorname{Hi}` solves the inhomogeneous Airy equation
$`\operatorname{Hi}'' = z \operatorname{Hi} + 1/\pi` (DLMF 9.12.1). -/
theorem scorerHi_ode (z : ℂ) : deriv^[2] scorerHi z = z * scorerHi z + (π : ℂ)⁻¹ := by
  have hk := integral_sq_mul_cexp_sub_mul_cexp_neg_cube_div_three_add_mul z
  rw [integral_sub (Nat.integrableOn_pow_mul_cexp_neg_cube_div_three_add_mul 2 z)
    ((Complex.integrableOn_cexp_neg_cube_div_three_add_mul z).const_mul z),
    integral_const_mul] at hk
  rw [Nat.iterate_deriv_scorerHi, Complex.scorerHi_def]
  linear_combination (π : ℂ)⁻¹ * hk

/-- For a cube root of unity {lean}`ν`, the rotated function
$`z \mapsto \nu \operatorname{Hi}(\nu z)` solves the inhomogeneous Airy equation
$`w'' = z w + 1/\pi`; with $`\nu = e^{\mp 2\pi i/3}` this is DLMF 9.12.3 for $`\operatorname{Hi}`.
-/
theorem scorerHi_rotation_ode {ν : ℂ} (hν : ν ^ 3 = 1) (z : ℂ) :
    deriv^[2] (fun w => ν * scorerHi (ν * w)) z = z * (ν * scorerHi (ν * z)) + (π : ℂ)⁻¹ :=
  airy_inhomogeneous_ode_rotation scorerHi_ode hν z

/-- $`\operatorname{Gi}` solves the inhomogeneous Airy equation
$`\operatorname{Gi}'' = z \operatorname{Gi} - 1/\pi` (DLMF 9.12.3). -/
theorem _root_.Complex.scorerGi_ode (z : ℂ) :
    deriv^[2] scorerGi z = z * scorerGi z - (π : ℂ)⁻¹ := by
  rw [funext Complex.scorerGi_def, ← iteratedDeriv_eq_iterate,
    iteratedDeriv_fun_sub differentiable_airyBi.contDiff.contDiffAt
    differentiable_scorerHi.contDiff.contDiffAt, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate, airyBi_ode, scorerHi_ode]
  ring

/-! ### Values at the origin -/

/-- The iterated derivatives of $`\operatorname{Hi}` at the origin:
$`\operatorname{Hi}^{(n)}(0) = 3^{(n - 2)/3} \Gamma((n + 1)/3) / \pi`. -/
theorem _root_.Nat.iterate_deriv_scorerHi_zero (n : ℕ) :
    deriv^[n] scorerHi 0 = (3 : ℂ) ^ (((n : ℂ) - 2) / 3) * Gamma (((n : ℂ) + 1) / 3) / π := by
  -- `(1/3)^(-(n + 1)/3) * (1/3) = 3^((n - 2)/3)`, as real numbers.
  have h3 : (1 / 3 : ℝ) ^ (-((n : ℝ) + 1) / 3) * (1 / 3) = (3 : ℝ) ^ (((n : ℝ) - 2) / 3) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_neg_one 3, ← Real.rpow_add (by norm_num)]
    ring_nf
  simp_rw [Nat.iterate_deriv_scorerHi,
    Nat.pow_mul_cexp_neg_cube_div_three_add_mul_eq_cpow_mul_cexp, zero_mul,
    zero_sub]
  rw [integral_cpow_mul_cexp_neg_mul_rpow (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
    (by norm_num), h3, ofReal_mul, ofReal_cpow (by norm_num), ← Gamma_ofReal]
  push_cast
  ring

/-- The value $`\operatorname{Hi}(0) = 3^{-2/3} \Gamma(1/3) / \pi`. -/
@[simp]
theorem scorerHi_zero : scorerHi 0 = (3 : ℂ) ^ (-2 / 3 : ℂ) * Gamma (1 / 3) / π := by
  simpa using Nat.iterate_deriv_scorerHi_zero 0

/-- The derivative of $`\operatorname{Hi}` at the origin:
$`\operatorname{Hi}'(0) = 3^{-1/3} \Gamma(2/3)/\pi`. -/
@[simp]
theorem deriv_scorerHi_zero : deriv scorerHi 0 = (3 : ℂ) ^ (-1 / 3 : ℂ) * Gamma (2 / 3) / π := by
  rw [← Function.iterate_one deriv, Nat.iterate_deriv_scorerHi_zero]
  norm_num

/-- The Gamma-value identity behind $`\operatorname{Hi}(0) = \tfrac{2}{3} \operatorname{Bi}(0)` and
$`\operatorname{Hi}'(0) = \tfrac{2}{3} \operatorname{Bi}'(0)`: for $`q = p - 1/2`,
$`3^q \Gamma(\tfrac{1}{3}) \Gamma(\tfrac{2}{3}) \cdot 3 = 2\pi \, 3^p`, from
$`\Gamma(\tfrac{1}{3}) \Gamma(\tfrac{2}{3}) 3^{1/2} = 2\pi`. -/
private theorem three_cpow_mul_Gamma_one_third_mul_Gamma_two_thirds {p q : ℂ}
    (hq : q = p - 1 / 2) :
    (3 : ℂ) ^ q * Gamma (1 / 3) * Gamma (2 / 3) * 3 = 2 * π * (3 : ℂ) ^ p := by
  -- `3^q · 3 = 3^{q + 1} = 3^{p + 1/2} = 3^p · 3^{1/2}`.
  have e : (3 : ℂ) ^ q * 3 = (3 : ℂ) ^ p * (3 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ (by norm_num),
      show (3 : ℂ) ^ q * 3 = (3 : ℂ) ^ q * (3 : ℂ) ^ (1 : ℂ) by rw [cpow_one],
      ← cpow_add _ _ (by norm_num), hq]
    congr 1
    ring
  linear_combination Gamma (1 / 3) * Gamma (2 / 3) * e +
    (3 : ℂ) ^ p * Gamma_one_third_mul_Gamma_two_thirds_mul_cpow_half

/-- $`\operatorname{Hi}(0) = \tfrac{2}{3} \operatorname{Bi}(0)` (DLMF 9.12.6). -/
theorem scorerHi_zero_eq_two_div_three_mul_airyBi_zero : scorerHi 0 = 2 / 3 * airyBi 0 := by
  have h2 : Gamma (2 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have key :=
    three_cpow_mul_Gamma_one_third_mul_Gamma_two_thirds (p := -1 / 6) (q := -2 / 3) (by norm_num)
  rw [scorerHi_zero, airyBi_zero]
  generalize (3 : ℂ) ^ (-2 / 3 : ℂ) = a at key ⊢
  generalize (3 : ℂ) ^ (-1 / 6 : ℂ) = b at key ⊢
  field_simp
  linear_combination key

/-- $`\operatorname{Hi}'(0) = \tfrac{2}{3} \operatorname{Bi}'(0)` (DLMF 9.12.7). -/
theorem deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero :
    deriv scorerHi 0 = 2 / 3 * deriv airyBi 0 := by
  have h1 : Gamma (1 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have key :=
    three_cpow_mul_Gamma_one_third_mul_Gamma_two_thirds (p := 1 / 6) (q := -1 / 3) (by norm_num)
  rw [deriv_scorerHi_zero, deriv_airyBi_zero]
  generalize (3 : ℂ) ^ (-1 / 3 : ℂ) = a at key ⊢
  generalize (3 : ℂ) ^ (1 / 6 : ℂ) = b at key ⊢
  field_simp
  linear_combination key

/-- $`\operatorname{Gi}(0) = \operatorname{Hi}(0)/2` (DLMF 9.12.6). -/
theorem scorerGi_zero_eq_scorerHi_zero_div_two : scorerGi 0 = scorerHi 0 / 2 := by
  rw [Complex.scorerGi_def, scorerHi_zero_eq_two_div_three_mul_airyBi_zero]
  ring

/-- $`\operatorname{Gi}(0) = \operatorname{Bi}(0)/3` (DLMF 9.12.6). -/
theorem scorerGi_zero_eq_airyBi_zero_div_three : scorerGi 0 = airyBi 0 / 3 := by
  rw [Complex.scorerGi_def, scorerHi_zero_eq_two_div_three_mul_airyBi_zero]
  ring

/-- $`\operatorname{Gi}(0) = 1/(3^{7/6} \Gamma(2/3))` (DLMF 9.12.6). -/
@[simp]
theorem scorerGi_zero : scorerGi 0 = ((3 : ℂ) ^ (7 / 6 : ℂ) * Gamma (2 / 3))⁻¹ := by
  have e : (3 : ℂ) ^ (-1 / 6 : ℂ) / 3 = ((3 : ℂ) ^ (7 / 6 : ℂ))⁻¹ := by
    rw [← cpow_neg, div_eq_mul_inv, ← cpow_neg_one, ← cpow_add _ _ three_ne_zero]
    norm_num
  rw [scorerGi_zero_eq_airyBi_zero_div_three, airyBi_zero, mul_inv, ← e]
  ring

/-- $`\operatorname{Gi}'(0) = \operatorname{Hi}'(0)/2` (DLMF 9.12.7). -/
theorem deriv_scorerGi_zero_eq_deriv_scorerHi_zero_div_two :
    deriv scorerGi 0 = deriv scorerHi 0 / 2 := by
  rw [deriv_scorerGi, deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero]
  ring

/-- $`\operatorname{Gi}'(0) = \operatorname{Bi}'(0)/3` (DLMF 9.12.7). -/
theorem deriv_scorerGi_zero_eq_deriv_airyBi_zero_div_three :
    deriv scorerGi 0 = deriv airyBi 0 / 3 := by
  rw [deriv_scorerGi, deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero]
  ring

/-- $`\operatorname{Gi}'(0) = 1/(3^{5/6} \Gamma(1/3))` (DLMF 9.12.7). -/
@[simp]
theorem deriv_scorerGi_zero : deriv scorerGi 0 = ((3 : ℂ) ^ (5 / 6 : ℂ) * Gamma (1 / 3))⁻¹ := by
  have e : (3 : ℂ) ^ (1 / 6 : ℂ) / 3 = ((3 : ℂ) ^ (5 / 6 : ℂ))⁻¹ := by
    rw [← cpow_neg, div_eq_mul_inv, ← cpow_neg_one, ← cpow_add _ _ three_ne_zero]
    norm_num
  rw [deriv_scorerGi_zero_eq_deriv_airyBi_zero_div_three, deriv_airyBi_zero, mul_inv, ← e]
  ring

/-! ### Combinations of rotations of $`\operatorname{Hi}` -/

/-- The derivative of a multiple $`w \mapsto \mu \operatorname{Hi}(\nu w)` of $`\operatorname{Hi}`
at scaled argument. -/
private theorem hasDerivAt_mul_scorerHi_mul (μ ν z : ℂ) :
    HasDerivAt (fun w => μ * scorerHi (ν * w)) (μ * ν * deriv scorerHi (ν * z)) z := by
  have h := ((differentiable_scorerHi (ν * z)).hasDerivAt.comp z
    ((hasDerivAt_id z).const_mul ν)).const_mul μ
  exact h.congr_deriv (by ring)

/-- A combination $`\sum a_i \nu_i \operatorname{Hi}(\nu_i z)` of rotations of $`\operatorname{Hi}`
by cube roots of unity whose coefficients sum to $`0` solves Airy's equation. -/
private theorem scorerHi_rotations_ode {a₁ a₂ a₃ ν₁ ν₂ ν₃ : ℂ} (h₁ : ν₁ ^ 3 = 1)
    (h₂ : ν₂ ^ 3 = 1) (h₃ : ν₃ ^ 3 = 1) (ha : a₁ + a₂ + a₃ = 0) (z : ℂ) :
    deriv^[2] (fun w => a₁ * (ν₁ * scorerHi (ν₁ * w)) + a₂ * (ν₂ * scorerHi (ν₂ * w)) +
        a₃ * (ν₃ * scorerHi (ν₃ * w))) z =
      z * (a₁ * (ν₁ * scorerHi (ν₁ * z)) + a₂ * (ν₂ * scorerHi (ν₂ * z)) +
        a₃ * (ν₃ * scorerHi (ν₃ * z))) := by
  have hc : ∀ g : ℂ → ℂ, Differentiable ℂ g → ContDiffAt ℂ 2 g z :=
    fun g hg => hg.contDiff.contDiffAt
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_fun_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    iteratedDeriv_fun_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    iteratedDeriv_const_mul_field a₁, iteratedDeriv_const_mul_field a₂,
    iteratedDeriv_const_mul_field a₃,
    iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    scorerHi_rotation_ode h₁, scorerHi_rotation_ode h₂, scorerHi_rotation_ode h₃]
  linear_combination (π : ℂ)⁻¹ * ha

/-- An entire solution {lean}`w` of Airy's equation is the combination
$`\sum a_i \nu_i \operatorname{Hi}(\nu_i z)` of rotations of $`\operatorname{Hi}` by cube roots of
unity, with coefficients summing to $`0`, as soon as the two agree in value and derivative at the
origin. -/
private theorem eq_scorerHi_rotations {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hode : ∀ z, deriv^[2] w z = z * w z) {a₁ a₂ a₃ ν₁ ν₂ ν₃ : ℂ} (h₁ : ν₁ ^ 3 = 1)
    (h₂ : ν₂ ^ 3 = 1) (h₃ : ν₃ ^ 3 = 1) (ha : a₁ + a₂ + a₃ = 0)
    (h0 : w 0 = (a₁ * ν₁ + a₂ * ν₂ + a₃ * ν₃) * scorerHi 0)
    (h1 : deriv w 0 = (a₁ * ν₁ ^ 2 + a₂ * ν₂ ^ 2 + a₃ * ν₃ ^ 2) * deriv scorerHi 0) (z : ℂ) :
    w z = a₁ * (ν₁ * scorerHi (ν₁ * z)) + a₂ * (ν₂ * scorerHi (ν₂ * z)) +
      a₃ * (ν₃ * scorerHi (ν₃ * z)) := by
  have hd := (((hasDerivAt_mul_scorerHi_mul ν₁ ν₁ 0).const_mul a₁).fun_add
    ((hasDerivAt_mul_scorerHi_mul ν₂ ν₂ 0).const_mul a₂)).fun_add
    ((hasDerivAt_mul_scorerHi_mul ν₃ ν₃ 0).const_mul a₃)
  refine congrFun (eq_of_airy_ode hw (by fun_prop) hode
    (scorerHi_rotations_ode h₁ h₂ h₃ ha) (w := 0) ?_ ?_) z
  · rw [h0]
    simp only [mul_zero]
    ring
  · rw [h1, hd.deriv]
    simp only [mul_zero]
    ring

/-- $`\operatorname{Ai}(z) = (i/2) (e^{-\pi i/3} \operatorname{Hi}(z e^{2\pi i/3})
- e^{\pi i/3} \operatorname{Hi}(z e^{-2\pi i/3}))`,
the difference of the two cases of DLMF 9.12.13. -/
private theorem airyAi_eq_scorerHi_rotations (z : ℂ) :
    airyAi z = I / 2 * (cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) -
      cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3)))) := by
  have h3 := sq_ofReal_sqrt_three
  have h := eq_scorerHi_rotations differentiable_airyAi airyAi_ode (a₁ := 0) (ν₁ := 1)
    (a₂ := -I / 2) (ν₂ := cexp (2 * π * I / 3)) (a₃ := I / 2) (ν₃ := cexp (-(2 * π * I / 3)))
    (one_pow 3) exp_two_pi_mul_I_div_three_pow_three exp_neg_two_pi_mul_I_div_three_pow_three
    (by ring) ?_ ?_ z
  · rw [h, ← neg_exp_two_pi_mul_I_div_three, ← neg_exp_neg_two_pi_mul_I_div_three,
      mul_comm z (cexp (2 * π * I / 3)), mul_comm z (cexp (-(2 * π * I / 3)))]
    ring
  · rw [scorerHi_zero_eq_two_div_three_mul_airyBi_zero, airyBi_zero_eq_cpow_mul_airyAi_zero,
      ofNat_cpow_one_half, exp_two_pi_mul_I_div_three, exp_neg_two_pi_mul_I_div_three]
    grind [I_sq]
  · rw [deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero,
      deriv_airyBi_zero_eq_neg_cpow_mul_deriv_airyAi_zero, ofNat_cpow_one_half,
      exp_two_pi_mul_I_div_three, exp_neg_two_pi_mul_I_div_three]
    grind [I_sq]

/-- $`\operatorname{Bi}(z) = \operatorname{Hi}(z)
+ \tfrac{1}{2} e^{-\pi i/3} \operatorname{Hi}(z e^{2\pi i/3})
+ \tfrac{1}{2} e^{\pi i/3} \operatorname{Hi}(z e^{-2\pi i/3})`,
which is DLMF 9.12.12 through $`\operatorname{Gi} = \operatorname{Bi} - \operatorname{Hi}`. -/
private theorem airyBi_eq_scorerHi_add_rotations (z : ℂ) :
    airyBi z = scorerHi z + 1 / 2 * cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) +
      1 / 2 * cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) := by
  have h3 := sq_ofReal_sqrt_three
  have h := eq_scorerHi_rotations differentiable_airyBi airyBi_ode (a₁ := 1) (ν₁ := 1)
    (a₂ := -1 / 2) (ν₂ := cexp (2 * π * I / 3)) (a₃ := -1 / 2)
    (ν₃ := cexp (-(2 * π * I / 3))) (one_pow 3) exp_two_pi_mul_I_div_three_pow_three
    exp_neg_two_pi_mul_I_div_three_pow_three (by ring) ?_ ?_ z
  · rw [h, ← neg_exp_two_pi_mul_I_div_three, ← neg_exp_neg_two_pi_mul_I_div_three,
      mul_comm z (cexp (2 * π * I / 3)), mul_comm z (cexp (-(2 * π * I / 3)))]
    simp only [one_mul]
    ring
  · rw [scorerHi_zero_eq_two_div_three_mul_airyBi_zero, exp_two_pi_mul_I_div_three,
      exp_neg_two_pi_mul_I_div_three]
    ring
  · rw [deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero, exp_two_pi_mul_I_div_three,
      exp_neg_two_pi_mul_I_div_three]
    grind [I_sq]

/-! ### Connection formulas -/

/-- *Connection formula*
$`\operatorname{Gi}(z) = \tfrac{1}{2} e^{\pi i/3} \operatorname{Hi}(z e^{-2\pi i/3}) + \tfrac{1}{2} e^{-\pi i/3} \operatorname{Hi}(z e^{2\pi i/3})`
(DLMF 9.12.12). -/
theorem scorerGi_eq_scorerHi_rotations (z : ℂ) :
    scorerGi z = 1 / 2 * cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) +
      1 / 2 * cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) := by
  rw [Complex.scorerGi_def, airyBi_eq_scorerHi_add_rotations]
  ring

/-- *The derivative of the connection formula* DLMF 9.12.12:
$`\operatorname{Gi}'(z) = \tfrac{1}{2} e^{\pi i/3} e^{-2\pi i/3} \operatorname{Hi}'(z e^{-2\pi i/3}) + \tfrac{1}{2} e^{-\pi i/3} e^{2\pi i/3} \operatorname{Hi}'(z e^{2\pi i/3})`.
-/
theorem deriv_scorerGi_eq_deriv_scorerHi_rotations (z : ℂ) :
    deriv scorerGi z =
      1 / 2 * cexp (π * I / 3) * cexp (-(2 * π * I / 3)) *
          deriv scorerHi (z * cexp (-(2 * π * I / 3))) +
        1 / 2 * cexp (-(π * I / 3)) * cexp (2 * π * I / 3) *
          deriv scorerHi (z * cexp (2 * π * I / 3)) := by
  have h : scorerGi = fun w =>
      1 / 2 * cexp (π * I / 3) * scorerHi (cexp (-(2 * π * I / 3)) * w) +
        1 / 2 * cexp (-(π * I / 3)) * scorerHi (cexp (2 * π * I / 3) * w) :=
    funext fun w => by rw [scorerGi_eq_scorerHi_rotations, mul_comm w, mul_comm w]
  rw [h, ((hasDerivAt_mul_scorerHi_mul _ _ z).fun_add (hasDerivAt_mul_scorerHi_mul _ _ z)).deriv,
    mul_comm z, mul_comm z]

/-- *Connection formula*
$`\operatorname{Gi}(z) = e^{-\pi i/3} \operatorname{Hi}(z e^{2\pi i/3}) + i \operatorname{Ai}(z)`
(DLMF 9.12.13, $`\varepsilon = 1`). -/
theorem scorerGi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_I_mul_airyAi (z : ℂ) :
    scorerGi z = cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) + I * airyAi z := by
  rw [scorerGi_eq_scorerHi_rotations, airyAi_eq_scorerHi_rotations]
  grind [I_sq]

/-- *Connection formula*
$`\operatorname{Gi}(z) = e^{\pi i/3} \operatorname{Hi}(z e^{-2\pi i/3}) - i \operatorname{Ai}(z)`
(DLMF 9.12.13, $`\varepsilon = -1`). -/
theorem scorerGi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_sub_I_mul_airyAi (z : ℂ) :
    scorerGi z = cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) - I * airyAi z := by
  rw [scorerGi_eq_scorerHi_rotations, airyAi_eq_scorerHi_rotations]
  grind [I_sq]

/-- *Connection formula*
$`\operatorname{Hi}(z) = e^{2\pi i/3} \operatorname{Hi}(z e^{2\pi i/3}) + 2 e^{-\pi i/6} \operatorname{Ai}(z e^{-2\pi i/3})`
(DLMF 9.12.14, $`\varepsilon = 1`). -/
theorem scorerHi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_airyAi_rotation (z : ℂ) :
    scorerHi z = cexp (2 * π * I / 3) * scorerHi (z * cexp (2 * π * I / 3)) +
      2 * cexp (-(π * I / 6)) * airyAi (z * cexp (-(2 * π * I / 3))) := by
  have h3 := sq_ofReal_sqrt_three
  -- Rotating `z e^{−2πi/3}` once more by `e^{±2πi/3}` gives `z` and `z e^{2πi/3}`.
  have h₁ : z * cexp (-(2 * π * I / 3)) * cexp (2 * π * I / 3) = z := by
    rw [mul_assoc, mul_comm (cexp (-(2 * π * I / 3))),
      exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three, mul_one]
  have h₂ :
      z * cexp (-(2 * π * I / 3)) * cexp (-(2 * π * I / 3)) = z * cexp (2 * π * I / 3) := by
    rw [mul_assoc, ← sq, exp_neg_two_pi_mul_I_div_three_sq]
  rw [airyAi_eq_scorerHi_rotations, h₁, h₂]
  generalize scorerHi z = A
  generalize scorerHi (z * cexp (2 * π * I / 3)) = B
  rw [exp_two_pi_mul_I_div_three, exp_neg_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  grind [I_sq]

/-- *Connection formula*
$`\operatorname{Hi}(z) = e^{-2\pi i/3} \operatorname{Hi}(z e^{-2\pi i/3}) + 2 e^{\pi i/6} \operatorname{Ai}(z e^{2\pi i/3})`
(DLMF 9.12.14, $`\varepsilon = -1`). -/
theorem scorerHi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_add_airyAi_rotation (z : ℂ) :
    scorerHi z = cexp (-(2 * π * I / 3)) * scorerHi (z * cexp (-(2 * π * I / 3))) +
      2 * cexp (π * I / 6) * airyAi (z * cexp (2 * π * I / 3)) := by
  have h3 := sq_ofReal_sqrt_three
  -- Rotating `z e^{2πi/3}` once more by `e^{±2πi/3}` gives `z e^{−2πi/3}` and `z`.
  have h₁ : z * cexp (2 * π * I / 3) * cexp (2 * π * I / 3) = z * cexp (-(2 * π * I / 3)) := by
    rw [mul_assoc, ← sq, exp_two_pi_mul_I_div_three_sq]
  have h₂ : z * cexp (2 * π * I / 3) * cexp (-(2 * π * I / 3)) = z := by
    rw [mul_assoc, exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three, mul_one]
  rw [airyAi_eq_scorerHi_rotations, h₁, h₂]
  generalize scorerHi z = A
  generalize scorerHi (z * cexp (-(2 * π * I / 3))) = B
  rw [exp_neg_two_pi_mul_I_div_three, exp_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  grind [I_sq]

/-! ### An absolutely convergent integral for $`\operatorname{Gi}` -/

/-- The negative of the integrand of DLMF 9.12.21 is the combination of the integrands of
$`\operatorname{Hi}` at the two rotations of DLMF 9.12.12:
$`-\exp(-t^3/3 - z t/2) \cos(\sqrt{3} z t/2 + 2\pi/3) = \tfrac{1}{2} e^{\pi i/3} \exp(-t^3/3 + z e^{-2\pi i/3} t) + \tfrac{1}{2} e^{-\pi i/3} \exp(-t^3/3 + z e^{2\pi i/3} t)`.
-/
private theorem neg_cexp_mul_cos_eq (z : ℂ) (t : ℝ) :
    -(cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) * cos (√3 * z * t / 2 + 2 * π / 3)) =
      1 / 2 * cexp (π * I / 3) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (-(2 * π * I / 3)) * t) +
        1 / 2 * cexp (-(π * I / 3)) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (2 * π * I / 3) * t) := by
  rw [mul_right_comm z _ (t : ℂ), mul_right_comm z _ (t : ℂ),
    half_exp_mul_exp_add_add_half_exp_mul_exp_add, mul_assoc _ z]

/-- *An absolutely convergent integral for $`\operatorname{Gi}`* (DLMF 9.12.21):
$`\operatorname{Gi}(z) = -\pi^{-1} \int_0^\infty \exp(-t^3/3 - z t/2) \cos(\sqrt{3} z t/2 + 2\pi/3) \, dt`
for every complex {lean}`z`. The integrand is integrable by
{name}`Complex.integrableOn_cexp_neg_cube_div_three_add_mul_mul_cos` with the parameters $`-z / 2`,
$`\sqrt{3} \cdot z / 2` and $`2 \cdot \pi / 3`. -/
theorem scorerGi_eq_integral_cexp_mul_cos (z : ℂ) :
    scorerGi z = -(π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ),
      cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) * cos (√3 * z * t / 2 + 2 * π / 3) := by
  -- Substitute the integrand pointwise, then split the integral by linearity.
  have h : ∫ t in Ioi (0 : ℝ),
      -(cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) * cos (√3 * z * t / 2 + 2 * π / 3)) =
      1 / 2 * cexp (π * I / 3) *
          (∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (-(2 * π * I / 3)) * t)) +
        1 / 2 * cexp (-(π * I / 3)) *
          ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (2 * π * I / 3) * t) :=
    calc _ = ∫ t in Ioi (0 : ℝ),
          (1 / 2 * cexp (π * I / 3) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (-(2 * π * I / 3)) * t) +
            1 / 2 * cexp (-(π * I / 3)) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (2 * π * I / 3) * t)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ => neg_cexp_mul_cos_eq z t
      _ = _ := by
          rw [integral_add ((integrableOn_cexp_neg_cube_div_three_add_mul _).const_mul _)
            ((integrableOn_cexp_neg_cube_div_three_add_mul _).const_mul _), integral_const_mul,
            integral_const_mul]
  rw [scorerGi_eq_scorerHi_rotations, Complex.scorerHi_def, Complex.scorerHi_def, neg_mul,
    ← mul_neg, ← integral_neg, h]
  ring

end TauCeti
