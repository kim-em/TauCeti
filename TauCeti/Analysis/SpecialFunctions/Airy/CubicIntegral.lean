/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Real
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import scripts.DocRoles

set_option doc.verso true

/-!
# The cubic integral for $`\operatorname{Ai}` and its consequences on $`[0, \infty)`

For $`|\arg z| \le \pi/6`, where $`\operatorname{Re} z^3 \ge 0`, Airy's function has the
representation with a positive integrand on the real axis (DLMF 9.5.6)

$`\operatorname{Ai}(z) = (\sqrt{3}/(2\pi)) \int_0^\infty \exp(-t^3/3 - z^3/(3t^3))\, dt`.

For $`x > 0` the substitution $`s = t^3/3` turns the integral into
$`\int_0^\infty s^{-2/3} e^{-s - X/s}\, ds` with $`X = x^3/9`, which is evaluated as a combination
of $`{}_0F_1` series by {name}`Complex.integral_cpow_mul_exp_neg_add_div_Ioi`
({module}`TauCeti.Analysis.SpecialFunctions.Bessel.K.Integral`); that combination is the defining
series of $`\operatorname{Ai}`. At $`x = 0` the integral is a Gamma integral and the identity is the
reflection formula $`\Gamma(1/3) \Gamma(2/3) = 2\pi/\sqrt{3}`. The identity theorem extends the
formula from the positive axis to the open sector, and dominated convergence to its closure.

On $`[0, \infty)` the integrand is positive, which gives $`\int_0^\infty \operatorname{Ai} = 1/3`
(DLMF 9.10.11), by Fubini, with $`\int_0^\infty \exp(-x^3/(3t^3))\, dx = 3^{-2/3} \Gamma(1/3) t`,
$`\int_0^\infty t \exp(-t^3/3)\, dt = 3^{-1/3} \Gamma(2/3)` and the reflection formula. The
positivity, decay and sign facts
{name (scope := "TauCeti.Analysis.SpecialFunctions.Airy.Recessive")}`Real.airyAi_pos`,
{name (scope := "TauCeti.Analysis.SpecialFunctions.Airy.Recessive")}`Real.tendsto_airyAi_atTop` and
{name (scope := "TauCeti.Analysis.SpecialFunctions.Airy.Recessive")}`Real.deriv_airyAi_neg` are
proved from the ray integrals in
{module -checked}`TauCeti.Analysis.SpecialFunctions.Airy.Recessive`.

## Main results

* {forward}`TauCeti.airyAi_eq_cubic_integral`: DLMF 9.5.6 for $`|\arg z| \le \pi/6`.
* {forward}`Real.airyAi_eq_cubic_integral`: its real form for $`x \ge 0`.
* {forward}`TauCeti.airyAi_ofReal_eq_integral_cpow_mul_exp_neg_add_div_Ioi`: for $`x > 0`,
  $`\operatorname{Ai}(x)` is a multiple of the Macdonald integral
  $`\int_0^\infty s^{-2/3} e^{-s - (x^3/9)/s}\, ds`.
* {forward}`Real.integrableOn_airyAi_Ioi`, {forward}`Real.integral_airyAi_Ioi`: $`\operatorname{Ai}`
  is integrable on $`(0, \infty)`, with integral $`1/3`.

## References

* NIST Digital Library of Mathematical Functions, 9.5.6 and 9.10.11,
  {url}`https://dlmf.nist.gov/9.5`, {url}`https://dlmf.nist.gov/9.10`.

The cubic integral is adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/Airy/IntegralRepresentations.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/IntegralRepresentations.lean)
(the source's real form of the cubic integral, the source's norm bound for the cubic integrand, the
source's nonnegativity of the real part of the cube, the source's cubic integral theorem for Ai),
with the Schläfli integral for $`K_{1/3}` used there replaced by the $`{}_0F_1` evaluation above and
the sector written as the image of a strip under $`\exp`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- The moments of $`\exp(-t^3/3)`:
$`\int_0^\infty t^q \exp(-t^3/3)\, dt = 3^{(q-2)/3} \Gamma((q+1)/3)` for $`q > -1`. This is
{name (full := Complex.integral_rpow_mul_exp_neg_mul_rpow)}`integral_rpow_mul_exp_neg_mul_rpow` at
$`p = 3`, $`b = 1/3`. -/
private theorem integral_rpow_mul_exp_neg_cube_div_three {q : ℝ} (hq : -1 < q) :
    ∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-(t ^ 3 / 3)) =
      3 ^ ((q - 2) / 3) * Real.Gamma ((q + 1) / 3) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 3) (b := 1 / 3) (by norm_num) hq
    (by norm_num)
  have h3 : ((1 : ℝ) / 3) ^ (-(q + 1) / 3) * (1 / 3) = 3 ^ ((q - 2) / 3) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num)]
    ring_nf
  rw [← h3, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Real.rpow_ofNat]
  ring_nf

/-- $`t^q \exp(-t^3/3)` is integrable on $`(0, \infty)` for $`q > -1`. -/
private theorem integrableOn_rpow_mul_exp_neg_cube_div_three {q : ℝ} (hq : -1 < q) :
    IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-(t ^ 3 / 3))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (b := 1 / 3) hq (by norm_num)
    (by norm_num)).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_ofNat]
  ring_nf

/-- The zeroth moment of $`\exp(-t^3/3)`: $`\int_0^\infty \exp(-t^3/3)\, dt = 3^{-2/3} \Gamma(1/3)`.
-/
private theorem integral_exp_neg_cube_div_three :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3)) = 3 ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3) := by
  have h0 := integral_rpow_mul_exp_neg_cube_div_three (q := 0) (by norm_num)
  norm_num at h0
  norm_num [h0]

/-- $`3^{-2/3} = (3^{2/3})^{-1}`. -/
private theorem three_rpow_neg_two_thirds : (3 : ℝ) ^ (-2 / 3 : ℝ) = (3 ^ (2 / 3 : ℝ))⁻¹ := by
  rw [← Real.rpow_neg (by norm_num)]
  norm_num

/-- The substitution $`s = t^3/3`: $`\int_0^\infty \exp(-t^3/3 - x^3/(3t^3))\, dt` is $`3^{-2/3}`
times $`\int_0^\infty s^{-2/3} \exp(-s - (x^3/9)/s)\, ds`. -/
private theorem integral_cubic_eq_mul_integral (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) =
      3 ^ (-2 / 3 : ℝ) *
        ∫ s in Ioi (0 : ℝ), s ^ ((1 / 3 : ℝ) - 1) * Real.exp (-(s + x ^ 3 / 9 / s)) := by
  set G : ℝ → ℝ := fun s => s ^ ((1 / 3 : ℝ) - 1) * Real.exp (-(s + x ^ 3 / 9 / s))
  have e1 := integral_comp_mul_left_Ioi G 0 (b := 3⁻¹) (by norm_num)
  have e2 := integral_comp_rpow_Ioi (fun y => G (3⁻¹ * y)) (p := 3) (by norm_num)
  rw [mul_zero, inv_inv, smul_eq_mul] at e1
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (|(3 : ℝ)| * t ^ ((3 : ℝ) - 1)) • G (3⁻¹ * t ^ (3 : ℝ)) =
      (3 * 3 ^ (2 / 3 : ℝ)) * Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have key : t ^ ((3 : ℝ) - 1) * (t ^ (3 : ℝ)) ^ ((1 / 3 : ℝ) - 1) = 1 := by
      rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      norm_num
    have k3 : ((3 : ℝ)⁻¹) ^ ((1 / 3 : ℝ) - 1) = 3 ^ (2 / 3 : ℝ) := by
      rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      norm_num
    have harg : -(3⁻¹ * t ^ (3 : ℝ) + x ^ 3 / 9 / (3⁻¹ * t ^ (3 : ℝ))) =
        -(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3) := by
      rw [Real.rpow_ofNat]
      field_simp
      ring
    simp only [G, smul_eq_mul]
    rw [Real.mul_rpow (by norm_num) (by positivity), harg, k3,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linear_combination (3 * 3 ^ (2 / 3 : ℝ) * Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3))) *
      key
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, e1] at e2
  have h3 : (0 : ℝ) < 3 ^ (2 / 3 : ℝ) := by positivity
  rw [three_rpow_neg_two_thirds, eq_comm, ← div_eq_inv_mul, div_eq_iff h3.ne']
  linarith

/-- $`(x^3/9)^{1/3} = 3^{-2/3} x` for $`x \ge 0`, as a principal complex power. -/
private theorem ofReal_cube_div_nine_cpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    ((x ^ 3 / 9 : ℝ) : ℂ) ^ ((1 / 3 : ℝ) : ℂ) = ((x * 3 ^ (-2 / 3 : ℝ) : ℝ) : ℂ) := by
  rw [← ofReal_cpow (by positivity)]
  congr 1
  have hx3 := Real.pow_rpow_inv_natCast hx (n := 3) (by norm_num)
  have h9 : (9 : ℝ) ^ (1 / 3 : ℝ) = 3 ^ (2 / 3 : ℝ) := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  push_cast at hx3
  rw [Real.div_rpow (by positivity) (by norm_num), one_div, hx3, ← one_div, h9,
    three_rpow_neg_two_thirds, div_eq_mul_inv]

/-- The complex integral $`\int_0^\infty s^{-2/3} e^{-s-X/s}\, ds` with a real integrand is the cast
of the real integral. -/
private theorem integral_cpow_mul_exp_eq_ofReal (X : ℝ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (((1 / 3 : ℝ) : ℂ) - 1) * Real.exp (-(s + X / s)) =
      ((∫ s in Ioi (0 : ℝ), s ^ ((1 / 3 : ℝ) - 1) * Real.exp (-(s + X / s)) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [ofReal_mul, ofReal_cpow (le_of_lt hs), ofReal_sub, ofReal_one]

/-- *$`\operatorname{Ai}` on the positive axis as a Macdonald integral*: for $`x > 0`,
$`\operatorname{Ai}(x) = (\sqrt{3}/(2\pi)) 3^{-2/3} \int_0^\infty s^{-2/3} e^{-s-(x^3/9)/s}\, ds`.
This is the $`{}_0F_1` evaluation {name}`Complex.integral_cpow_mul_exp_neg_add_div_Ioi` at
$`p = 1/3`, $`X = x^3/9`, since the defining series of $`\operatorname{Ai}` is
$`3^{-2/3} \mathbf{F}(2/3, X) - 3^{-4/3} x \mathbf{F}(4/3, X)` and $`X^{1/3} = 3^{-2/3} x`. -/
theorem airyAi_ofReal_eq_integral_cpow_mul_exp_neg_add_div_Ioi {x : ℝ} (hx : 0 < x) :
    airyAi x = √3 / (2 * π) * (3 : ℂ) ^ (-2 / 3 : ℂ) *
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (((1 / 3 : ℝ) : ℂ) - 1) * Real.exp (-(s + x ^ 3 / 9 / s)) := by
  have h := Complex.integral_cpow_mul_exp_neg_add_div_Ioi (p := 1 / 3) (by norm_num)
    (by norm_num) (by positivity : 0 < x ^ 3 / 9)
  have hsin : π / Real.sin (π * (1 / 3)) = 2 * π / √3 := by
    rw [show π * (1 / 3) = π / 3 by ring, Real.sin_pi_div_three]
    field_simp
  have c1 : (((3 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) = (3 : ℂ) ^ (-2 / 3 : ℂ) := by
    rw [ofReal_cpow (by norm_num)]
    push_cast
    ring_nf
  have c2 : (((3 : ℝ) ^ (-2 / 3 : ℝ) * 3 ^ (-2 / 3 : ℝ) : ℝ) : ℂ) = (3 : ℂ) ^ (-4 / 3 : ℂ) := by
    rw [← Real.rpow_add (by norm_num), ofReal_cpow (by norm_num)]
    push_cast
    ring_nf
  rw [hsin, ofReal_cube_div_nine_cpow_one_third hx.le,
    show (1 : ℂ) - ((1 / 3 : ℝ) : ℂ) = 2 / 3 by push_cast; norm_num,
    show (1 : ℂ) + ((1 / 3 : ℝ) : ℂ) = 4 / 3 by push_cast; norm_num,
    show ((x ^ 3 / 9 : ℝ) : ℂ) = (x : ℂ) ^ 3 / 9 by push_cast; ring] at h
  rw [airyAi_def, ← c1, ← c2]
  push_cast at h ⊢
  rw [h]
  have hs3 : (√3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- *The cubic integral for $`\operatorname{Ai}` on $`[0, \infty)`* (DLMF 9.5.6): for $`x \ge 0`,
$`\operatorname{Ai}(x) = (\sqrt{3}/(2\pi)) \int_0^\infty \exp(-t^3/3 - x^3/(3t^3))\, dt`. -/
theorem _root_.Real.airyAi_eq_cubic_integral {x : ℝ} (hx : 0 ≤ x) :
    Real.airyAi x = √3 / (2 * π) *
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) := by
  rcases hx.eq_or_lt with rfl | hx
  · -- At `x = 0` the integral is `3^{-2/3} Γ(1/3)`.
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    rw [integral_exp_neg_cube_div_three, realAiryAi_zero,
      div_eq_iff (Real.Gamma_pos_of_pos (by norm_num)).ne',
      show √3 / (2 * π) * (3 ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3)) * Real.Gamma (2 / 3) =
        √3 / (2 * π) * 3 ^ (-2 / 3 : ℝ) * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring,
      Real.Gamma_one_third_mul_Gamma_two_thirds]
    field_simp
  -- For `x > 0`, the substitution `s = t³/3` turns the cubic integral into the Macdonald integral.
  apply ofReal_injective
  rw [Real.ofReal_real_airyAi, airyAi_ofReal_eq_integral_cpow_mul_exp_neg_add_div_Ioi hx,
    integral_cubic_eq_mul_integral, integral_cpow_mul_exp_eq_ofReal, ofReal_mul, ofReal_mul,
    ofReal_cpow (by norm_num)]
  push_cast
  ring

/-- $`\exp(-t^3/3)` is integrable on $`(0, \infty)`. -/
private theorem integrableOn_exp_neg_cube_div_three :
    IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 3 / 3))) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_cube_div_three (q := 0) (by norm_num)

/-- The integral of the cubic integrand over $`x \in (0, \infty)` at fixed $`t > 0`:
$`\int_0^\infty \exp(-t^3/3 - x^3/(3t^3))\, dx = 3^{-2/3} \Gamma(1/3) t \exp(-t^3/3)`, with
integrability. -/
private theorem integral_exp_cubic_left {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) =
        3 ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3) * (t * Real.exp (-(t ^ 3 / 3))) := by
  have hpt : ∀ x : ℝ, Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) =
      Real.exp (-(t ^ 3 / 3)) * Real.exp (-((t⁻¹ * x) ^ 3 / 3)) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [hpt]
  have hint := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => Real.exp (-(u ^ 3 / 3))) 0
    (inv_pos.2 ht)).2 (by simpa using integrableOn_exp_neg_cube_div_three)
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-(u ^ 3 / 3))) 0
    (inv_pos.2 ht), mul_zero, inv_inv, smul_eq_mul, integral_exp_neg_cube_div_three]
  ring

/-- The cubic integrand as a function on $`(0, \infty) \times (0, \infty)`, in the variables
$`(x, t)`, is integrable. -/
private theorem integrable_exp_cubic_prod :
    Integrable (Function.uncurry fun x t : ℝ => Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff' (by fun_prop : Measurable _).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (integral_exp_cubic_left ht).1
  · refine ((integrableOn_rpow_mul_exp_neg_cube_div_three (q := 1) (by norm_num)).const_mul
      (3 ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.rpow_one]
    exact (integral_exp_cubic_left ht).2.symm

/-- $`\operatorname{Ai}` is integrable on $`(0, \infty)`. -/
theorem _root_.Real.integrableOn_airyAi_Ioi : IntegrableOn Real.airyAi (Ioi 0) := by
  refine (integrable_exp_cubic_prod.integral_prod_left.const_mul (√3 / (2 * π))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (Real.airyAi_eq_cubic_integral (le_of_lt hx)).symm

/-- *The integral of $`\operatorname{Ai}` over the positive half-line* (DLMF 9.10.11):
$`\int_0^\infty \operatorname{Ai}(x)\, dx = 1/3`. -/
theorem _root_.Real.integral_airyAi_Ioi : ∫ x in Ioi (0 : ℝ), Real.airyAi x = 3⁻¹ := by
  have h1 := integral_rpow_mul_exp_neg_cube_div_three (q := 1) (by norm_num)
  rw [show ((1 : ℝ) - 2) / 3 = -1 / 3 by norm_num, show ((1 : ℝ) + 1) / 3 = 2 / 3 by norm_num]
    at h1
  simp only [Real.rpow_one] at h1
  calc ∫ x in Ioi (0 : ℝ), Real.airyAi x
      = ∫ x in Ioi (0 : ℝ), √3 / (2 * π) *
          ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx =>
          Real.airyAi_eq_cubic_integral (le_of_lt hx)
    _ = √3 / (2 * π) * ∫ t in Ioi (0 : ℝ),
          ∫ x in Ioi (0 : ℝ), Real.exp (-(t ^ 3 / 3) - x ^ 3 / (3 * t ^ 3)) := by
        rw [integral_const_mul, integral_integral_swap integrable_exp_cubic_prod]
    _ = √3 / (2 * π) * (3 ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3) *
          ∫ t in Ioi (0 : ℝ), t * Real.exp (-(t ^ 3 / 3))) := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) =>
          (integral_exp_cubic_left ht).2, integral_const_mul]
    _ = √3 / (2 * π) * (3 ^ (-2 / 3 : ℝ) * 3 ^ (-1 / 3 : ℝ)) *
          (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by
        rw [h1]
        ring
    _ = 3⁻¹ := by
        rw [← Real.rpow_add (by norm_num), Real.Gamma_one_third_mul_Gamma_two_thirds,
          show (-2 / 3 : ℝ) + -1 / 3 = -1 by norm_num, Real.rpow_neg_one]
        field_simp

/-- For $`\operatorname{Re} w^3 \ge 0` and $`t > 0` the complex cubic integrand is dominated by
$`\exp(-t^3/3)`. -/
private theorem norm_cexp_cubic_le {w : ℂ} (hw : 0 ≤ (w ^ 3).re) {t : ℝ} (ht : 0 < t) :
    ‖cexp (-(t : ℂ) ^ 3 / 3 - w ^ 3 / (3 * (t : ℂ) ^ 3))‖ ≤ Real.exp (-(t ^ 3 / 3)) := by
  have hre : (-(t : ℂ) ^ 3 / 3 - w ^ 3 / (3 * (t : ℂ) ^ 3)).re =
      -(t ^ 3 / 3) - (w ^ 3).re / (3 * t ^ 3) := by
    rw [show (3 * (t : ℂ) ^ 3) = ((3 * t ^ 3 : ℝ) : ℂ) by push_cast; ring, sub_re, div_ofReal_re,
      show -(t : ℂ) ^ 3 / 3 = ((-(t ^ 3 / 3) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  rw [norm_exp, hre]
  gcongr
  have : 0 ≤ (w ^ 3).re / (3 * t ^ 3) := by positivity
  linarith

/-- The complex form of the cubic integral on $`[0, \infty)`. -/
private theorem airyAi_ofReal_eq_cubic_integral {x : ℝ} (hx : 0 ≤ x) :
    airyAi x = √3 / (2 * π) *
      ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 - (x : ℂ) ^ 3 / (3 * (t : ℂ) ^ 3)) := by
  rw [← Real.ofReal_real_airyAi, Real.airyAi_eq_cubic_integral hx, ofReal_mul,
    ← integral_complex_ofReal]
  push_cast
  simp only [neg_div]

/-- The image under {name}`exp` of the strip $`|\operatorname{Im} v| < \pi/6`, which is the open
sector $`|\arg w| < \pi/6` without the origin. -/
private def cubicSector : Set ℂ := cexp '' (im ⁻¹' Ioo (-(π / 6)) (π / 6))

/-- On the closure of the sector {lean}`|arg w| < π/6`, $`\operatorname{Re} w^3 \ge 0`. -/
private theorem re_cube_nonneg_of_mem_closure {w : ℂ} (hw : w ∈ closure cubicSector) :
    0 ≤ (w ^ 3).re := by
  refine closure_minimal (fun w hw => ?_) (isClosed_le continuous_const
    (by fun_prop : Continuous fun w : ℂ => (w ^ 3).re)) hw
  obtain ⟨v, hv, rfl⟩ := hw
  rw [mem_ofPred_eq, ← exp_natCast_mul, exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
    simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero] <;>
    push_cast <;> nlinarith [hv.1, hv.2]

/-- The cubic integral agrees with $`\operatorname{Ai}` on the open sector $`|\arg w| < \pi/6`, by
the identity theorem from the positive real axis. -/
private theorem eqOn_airyAi_cubic_integral : EqOn airyAi (fun w => √3 / (2 * π) *
    ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 - w ^ 3 / (3 * (t : ℂ) ^ 3))) cubicSector := by
  have hU : IsOpen cubicSector := isOpenMap_exp _ (isOpen_Ioo.preimage continuous_im)
  have hUc : IsPreconnected cubicSector :=
    ((convex_Ioo _ _).linear_preimage imLm).isPreconnected.image _ continuous_exp.continuousOn
  have hint : AnalyticOnNhd ℂ (fun w => ∫ t in Ioi (0 : ℝ),
      cexp (-(t : ℂ) ^ 3 / 3 - w ^ 3 / (3 * (t : ℂ) ^ 3))) cubicSector := by
    refine analyticOnNhd_integral_of_dominated hU
      (fun w _ => (by fun_prop : Measurable _).aestronglyMeasurable)
      (fun w hw => ⟨cubicSector, hU.mem_nhds hw, fun t => Real.exp (-(t ^ 3 / 3)),
        integrableOn_exp_neg_cube_div_three, ?_⟩)
      (Eventually.of_forall fun t => (by fun_prop : Differentiable ℂ _).differentiableOn)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    exact norm_cexp_cubic_le (re_cube_nonneg_of_mem_closure (subset_closure hy)) ht
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => by
      simpa using (show (1 : ℝ) < x from hx).ne'
  refine (differentiable_airyAi.differentiableOn.analyticOnNhd
    hU).eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const.mul hint) hUc
    ⟨0, by simp [Real.pi_pos], exp_zero⟩ (hlim.frequently (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  exact airyAi_ofReal_eq_cubic_integral (by linarith)

/-- *The cubic integral for $`\operatorname{Ai}`* (DLMF 9.5.6): for {lean}`|arg z| ≤ π/6`,
$`\operatorname{Ai}(z) = (\sqrt{3}/(2\pi)) \int_0^\infty \exp(-t^3/3 - z^3/(3t^3))\, dt`. On this
closed sector $`\operatorname{Re} z^3 \ge 0`, so the integrand is bounded by $`\exp(-t^3/3)`. -/
theorem airyAi_eq_cubic_integral {z : ℂ} (hz : |arg z| ≤ π / 6) :
    airyAi z = √3 / (2 * π) *
      ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 - z ^ 3 / (3 * (t : ℂ) ^ 3)) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using airyAi_ofReal_eq_cubic_integral le_rfl
  have hzU : z ∈ closure cubicSector := by
    refine image_closure_subset_closure_image continuous_exp ⟨log z, ?_, exp_log hz0⟩
    rw [closure_preimage_im, closure_Ioo (by linarith [Real.pi_pos])]
    simpa [log_im] using abs_le.mp hz
  refine eqOn_airyAi_cubic_integral.of_subset_closure differentiable_airyAi.continuous.continuousOn
    (continuousOn_const.mul ?_) subset_closure le_rfl hzU
  refine continuousOn_of_dominated (fun w _ => (by fun_prop : Measurable _).aestronglyMeasurable)
    (fun w hw => ?_) integrableOn_exp_neg_cube_div_three
    (Eventually.of_forall fun t => (by fun_prop : Continuous _).continuousOn)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_cexp_cubic_le (re_cube_nonneg_of_mem_closure hw) ht

end TauCeti
