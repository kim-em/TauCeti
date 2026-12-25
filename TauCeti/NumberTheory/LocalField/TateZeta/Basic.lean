/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import scripts.DocRoles

set_option doc.verso true

/-!
# The local Tate zeta integral

Let $`F` be a field, $`\nu` a measure on $`F^x`, $`a : F \to \mathbb{R}` an absolute value (in the
arithmetic applications the normalized absolute value of a local field),
$`\chi : F^x \to \mathbb{C}^x` a continuous quasi-character and $`f : F \to \mathbb{C}` a test
function. The *local Tate zeta integral* is

$`z(s, \chi; f) = \int_{F^{\times}} f(x) \chi(x) a(x)^s \, d\nu(x)`,

Tate's $`\zeta(f, \chi |\cdot|^s)`. This file defines it with no hypothesis on $`F`, $`\nu`, $`a` or
$`\chi`, as Mathlib's totalized Bochner integral, and proves the identities that only use the shape
of the integrand:

* it is linear in the test function;
* it is holomorphic in $`s` on every half-plane $`\alpha < re s` on which $`\|f \chi\| a^{\sigma}`
  is integrable for all $`\sigma > \alpha`;
* rescaling the measure by $`c` rescales the integral by $`c`;
* twisting $`\chi` by the norm power $`a^t` translates $`s` by $`t`:
  $`z(s, \chi a^t; f) = z(s + t, \chi; f)`;
* for a left-invariant $`\nu` and a multiplicative positive $`a`, translating the test function by
  $`b \in F^x` multiplies the integral by $`(\chi a^s)(b)^{-1}`:
  $`z(s, \chi; f(b \cdot)) = \chi(b)^{-1} a(b)^{-s} z(s, \chi; f)`.

The last identity says that $`f \mapsto z(s, \chi; f)` is an eigendistribution for the scalar action
of $`F^x` with eigencharacter $`\chi a^s`; in particular it vanishes on test functions invariant
under some $`b` with $`(\chi a^s)(b) \ne 1`. The convergence and the explicit values over a
nonarchimedean local field are in
{module -checked}`TauCeti.NumberTheory.LocalField.TateZeta.Nonarchimedean`.

## Main definitions

* {forward_lean}`TauCeti.TateZeta.localZetaIntegral ν a χ f s`: the integral
  $`\int f(x) \chi(x) a(x)^s \, d\nu(x)`.

## Main results

* {forward}`TauCeti.TateZeta.localZetaIntegral_add`,
  {forward}`TauCeti.TateZeta.localZetaIntegral_const_mul`: linearity in the test function.
* {forward}`TauCeti.TateZeta.differentiableOn_localZetaIntegral_of_integrable`: holomorphy on the
  half-plane $`\alpha < re s` under the weighted-norm integrability condition.
* {forward}`TauCeti.TateZeta.localZetaIntegral_smul_measure`: $`z_{c \nu} = c z_{\nu}`.
* {forward}`TauCeti.TateZeta.localZetaIntegral_of_twist`: $`z(s, \chi a^t; f) = z(s + t, \chi; f)`.
* {forward}`TauCeti.TateZeta.localZetaIntegral_comp_mul_left`:
  $`z(s, \chi; f(b \cdot)) = \chi(b)^{-1} a(b)^{-s} z(s, \chi; f)`.
* {forward}`TauCeti.TateZeta.localZetaIntegral_eq_zero_of_comp_mul_left`: if $`f(b \cdot) = c f` and
  $`c \chi(b) a(b)^s \ne 1`, then $`z(s, \chi; f) = 0`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels
  and A. Fröhlich, eds., _Algebraic Number Theory_, §2.4.
* S. S. Kudla, _Tate's thesis_, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, (3.4).
* The definition follows the source's local idelic zeta integral in the source's Chapter 3 idelic
  zeta file of the Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo),
  which integrates $`f(x) c(x)` against a quasi-character $`c` that already contains the power
  $`a^s`.
-/

public section
noncomputable section

open MeasureTheory Complex

namespace TauCeti.TateZeta

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

/-- The *local Tate zeta integral*
$`z(s, \chi; f) = \int_{F^{\times}} f(x) \chi(x) a(x)^s \, d\nu(x)` of a test function {lean}`f`, a
quasi-character {lean}`χ` and an exponent {lean}`s`, for a measure {lean}`ν` on $`F^x` and an
absolute value {lean}`a`. It is Mathlib's totalized Bochner integral: its value is $`0` when the
integrand is not integrable. With {lean}`ν` the multiplicative Haar measure and {lean}`a` the
normalized absolute value of a local field, it is Tate's local zeta integral
$`\zeta(f, \chi |\cdot|^s)`. -/
def localZetaIntegral (ν : Measure Fˣ) (a : F → ℝ) (χ : Fˣ →ₜ* ℂˣ) (f : F → ℂ) (s : ℂ) : ℂ :=
  ∫ x : Fˣ, f x * (χ x : ℂ) * (a x : ℂ) ^ s ∂ν

variable (ν : Measure Fˣ) (a : F → ℝ) (χ : Fˣ →ₜ* ℂˣ)

theorem localZetaIntegral_def (f : F → ℂ) (s : ℂ) :
    localZetaIntegral ν a χ f s = ∫ x : Fˣ, f x * (χ x : ℂ) * (a x : ℂ) ^ s ∂ν :=
  (rfl)

/-- The local zeta integral is additive in the test function, for integrable integrands. -/
theorem localZetaIntegral_add {f g : F → ℂ} {s : ℂ}
    (hf : Integrable (fun x : Fˣ ↦ f x * (χ x : ℂ) * (a x : ℂ) ^ s) ν)
    (hg : Integrable (fun x : Fˣ ↦ g x * (χ x : ℂ) * (a x : ℂ) ^ s) ν) :
    localZetaIntegral ν a χ (f + g) s =
      localZetaIntegral ν a χ f s + localZetaIntegral ν a χ g s := by
  rw [localZetaIntegral_def, localZetaIntegral_def, localZetaIntegral_def, ← integral_add hf hg]
  congr 1
  ext x
  simp only [Pi.add_apply]
  ring

/-- The local zeta integral is homogeneous in the test function. -/
theorem localZetaIntegral_const_mul (c : ℂ) (f : F → ℂ) (s : ℂ) :
    localZetaIntegral ν a χ (fun x ↦ c * f x) s = c * localZetaIntegral ν a χ f s := by
  rw [localZetaIntegral_def, localZetaIntegral_def, ← integral_const_mul]
  simp only [mul_assoc]

/-- *Holomorphy of the local zeta integral under weighted integrability.* If {lean}`a` is positive
and a.e. measurable on $`F^x` and $`\|f(x) \chi(x)\| a(x)^{\sigma}` is integrable for every
$`\sigma > \alpha`, then $`s \mapsto z(s, \chi; f)` is holomorphic on the half-plane
$`\alpha < re s`. If $`f \chi` is not a.e. strongly measurable, the integrals are all $`0` by
Mathlib's convention. -/
theorem differentiableOn_localZetaIntegral_of_integrable {f : F → ℂ} (ha : ∀ x : Fˣ, 0 < a x)
    (ham : AEMeasurable (fun x : Fˣ ↦ a x) ν) {α : ℝ}
    (hint : ∀ σ : ℝ, α < σ → Integrable (fun x : Fˣ ↦ ‖f x * (χ x : ℂ)‖ * a x ^ σ) ν) :
    DifferentiableOn ℂ (localZetaIntegral ν a χ f) {s | α < s.re} :=
  differentiableOn_integral_mul_cpow ν ha ham hint

/-- Rescaling the multiplicative measure by {lean}`c` rescales the local zeta integral by {lean}`c`.
-/
theorem localZetaIntegral_smul_measure (c : ENNReal) (f : F → ℂ) (s : ℂ) :
    localZetaIntegral (c • ν) a χ f s = c.toReal • localZetaIntegral ν a χ f s := by
  rw [localZetaIntegral_def, localZetaIntegral_def, integral_smul_measure]

/-- *Twisting by a norm power translates the exponent*: if $`\chi' = \chi a^t` on $`F^x`, then
$`z(s, \chi'; f) = z(s + t, \chi; f)`. -/
theorem localZetaIntegral_of_twist {χ' : Fˣ →ₜ* ℂˣ} {t : ℂ}
    (hχ' : ∀ x : Fˣ, (χ' x : ℂ) = χ x * (a x : ℂ) ^ t) (f : F → ℂ) (s : ℂ) :
    localZetaIntegral ν a χ' f s = localZetaIntegral ν a χ f (s + t) := by
  rw [localZetaIntegral_def, localZetaIntegral_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hχ' x, cpow_zero, mul_one, add_zero]
  -- For `t ≠ 0`, `a x ≠ 0`, since otherwise `χ' x = χ x * 0 ^ t = 0`.
  have ha : (a x : ℂ) ≠ 0 := fun h ↦ (χ' x).ne_zero (by rw [hχ' x, h, zero_cpow ht, mul_zero])
  rw [hχ' x, add_comm s t, cpow_add _ _ ha]
  ring

/-- *The local zeta integral is an eigendistribution*: for a left-invariant measure and a positive
multiplicative {lean}`a`, translating the test function by $`b \in F^x` multiplies the integral by
$`(\chi a^s)(b)^{-1}`, that is $`z(s, \chi; f(b \cdot)) = \chi(b)^{-1} a(b)^{-s} z(s, \chi; f)`. -/
theorem localZetaIntegral_comp_mul_left [MeasurableMul Fˣ] [ν.IsMulLeftInvariant]
    (ha : ∀ x : Fˣ, 0 < a x) (hmul : ∀ x y : Fˣ, a ((x * y : Fˣ) : F) = a x * a y)
    (f : F → ℂ) (b : Fˣ) (s : ℂ) :
    localZetaIntegral ν a χ (fun x ↦ f (b * x)) s =
      (χ b : ℂ)⁻¹ * (a b : ℂ) ^ (-s) * localZetaIntegral ν a χ f s := by
  have h1 : a ((1 : Fˣ) : F) = 1 := by
    have h := hmul 1 1
    rw [mul_one] at h
    nlinarith [ha 1]
  have hinv : a ((b⁻¹ : Fˣ) : F) = (a b)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [← hmul, inv_mul_cancel, h1])
  -- Substitute `y = b * x` in the integral of `y ↦ f y χ(b⁻¹ y) a(b⁻¹ y) ^ s`.
  have key := integral_mul_left_eq_self (μ := ν)
    (fun y : Fˣ ↦ f y * (χ (b⁻¹ * y) : ℂ) * (a ((b⁻¹ * y : Fˣ) : F) : ℂ) ^ s) b
  simp only [inv_mul_cancel_left, Units.val_mul] at key
  rw [localZetaIntegral_def, localZetaIntegral_def, key, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [map_mul, Units.val_mul, map_inv, Units.val_inv_eq_inv_val, ← Units.val_mul, hmul,
    hinv, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (inv_nonneg.2 (ha b).le), Complex.ofReal_inv, Complex.inv_cpow,
    Complex.cpow_neg]
  · ring
  · rw [Complex.arg_ofReal_of_nonneg (ha b).le]
    exact Real.pi_ne_zero.symm

/-- *Vanishing by an eigenfunction*: for a left-invariant measure and a positive multiplicative
{lean}`a`, if translating the test function by $`b \in F^x` multiplies it by {lean}`c`, that is
$`f(b \cdot) = c f`, and $`c (\chi a^s)(b) \ne 1`, then $`z(s, \chi; f) = 0`. The invariant case is
$`c = 1`. -/
theorem localZetaIntegral_eq_zero_of_comp_mul_left [MeasurableMul Fˣ] [ν.IsMulLeftInvariant]
    (ha : ∀ x : Fˣ, 0 < a x) (hmul : ∀ x y : Fˣ, a ((x * y : Fˣ) : F) = a x * a y)
    {f : F → ℂ} {b : Fˣ} {c : ℂ} (hb : ∀ x, f (b * x) = c * f x) {s : ℂ}
    (hχ : c * (χ b : ℂ) * (a b : ℂ) ^ s ≠ 1) :
    localZetaIntegral ν a χ f s = 0 := by
  have h := localZetaIntegral_comp_mul_left ν a χ ha hmul f b s
  simp only [hb, localZetaIntegral_const_mul] at h
  have hs : (a b : ℂ) ^ s ≠ 0 := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (ha b).ne')]
    exact exp_ne_zero _
  have h1 : (χ b : ℂ) * (a b : ℂ) ^ s * ((χ b : ℂ)⁻¹ * (a b : ℂ) ^ (-s)) = 1 := by
    have := (χ b).ne_zero
    rw [cpow_neg]
    field_simp
  -- `(c (χ a ^ s)(b) - 1) z = (χ a ^ s)(b) (c z - (χ a ^ s)(b)⁻¹ z)`.
  have h0 : (c * (χ b : ℂ) * (a b : ℂ) ^ s - 1) * localZetaIntegral ν a χ f s = 0 := by
    linear_combination ((χ b : ℂ) * (a b : ℂ) ^ s) * h + localZetaIntegral ν a χ f s * h1
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hχ)

end TauCeti.TateZeta
