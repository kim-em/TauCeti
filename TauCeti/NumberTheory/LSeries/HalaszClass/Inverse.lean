/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.HalaszClass.Basic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import TauCeti.NumberTheory.ArithmeticFunction.Inverse
import TauCeti.NumberTheory.LSeries.Convolution
import TauCeti.NumberTheory.LSeries.HalaszClass.CompletelyMultiplicative
import scripts.DocRoles

set_option doc.verso true

/-!
# Logarithmic-derivative coefficients of an inverse $`L`-series

If $`b` is a logarithmic-derivative coefficient of $`f`
({forward_lean}`TauCeti.IsHalaszCoefficient κ f b`) and the $`L`-series of $`g` is the reciprocal of
the $`L`-series of $`f` on {forward_lean (ns := TauCeti)}`1 < Complex.re s`, then $`-b` is a
logarithmic-derivative coefficient of $`g`, with the same constant: the Euler logarithm and the
logarithmic derivative of $`1 / F` are the negatives of those of $`F`. The hypothesis is
{forward_lean}`LSeries f s * LSeries g s = 1` for {forward_lean (ns := TauCeti)}`1 < Complex.re s`;
it already makes the $`L`-series of $`g` converge absolutely there, because
{forward_lean}`LSeries g s` is $`0` by convention when the series is not summable.

For $`f = \zeta` (the arithmetic function equal to $`1` at every $`n \ge 1`) and $`g = \mu`, this
shows that the Möbius function belongs to the class $`C(1)` of Granville, Harper and Soundararajan,
with $`\Lambda_{\mu} = -\Lambda`.

## Main results

* {forward}`TauCeti.IsHalaszCoefficient.neg_of_LSeries_mul_eq_one`: $`-b` is a
  logarithmic-derivative coefficient of $`g` when $`b` is one of $`f` and
  {forward_lean}`LSeries f s * LSeries g s = 1` on {forward_lean (ns := TauCeti)}`1 < Complex.re s`.
* {forward}`TauCeti.isHalaszCoefficient_neg_iff_of_LSeries_mul_eq_one`: under the same identity,
  $`-b` is a coefficient of $`g` if and only if $`b` is a coefficient of $`f`.
* {forward}`TauCeti.halaszCoeff_eq_neg_of_LSeries_mul_eq_one`: then $`\Lambda_g = -\Lambda_f`.
* {forward}`TauCeti.HalaszCoefficientClass.of_LSeries_mul_eq_one`: if $`f \in C(\kappa)` and
  {forward_lean}`LSeries f s * LSeries g s = 1` on {forward_lean (ns := TauCeti)}`1 < Complex.re s`,
  then $`g \in C(\kappa)`.
* {forward}`TauCeti.halaszCoefficientClass_moebius`, {forward}`TauCeti.halaszCoeff_moebius`: the
  Möbius function belongs to $`C(1)`, with $`\Lambda_{\mu} = -\Lambda`.

## References

* A. Granville, A. J. Harper, K. Soundararajan, *A new proof of Halász's theorem, and its
  consequences*, Compos. Math. 155 (2019), 126–163, §1.
-/

public section

open ArithmeticFunction Complex Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TauCeti

variable {κ : ℝ} {f g b : ArithmeticFunction ℂ}

/-- The Euler logarithm of $`-b` is the negative of that of {lean}`b`. -/
private theorem neg_apply_div_log (b : ArithmeticFunction ℂ) :
    (fun n ↦ (-b) n / (Real.log n : ℂ)) = -fun n ↦ b n / (Real.log n : ℂ) :=
  funext fun n ↦ by rw [neg_apply, Pi.neg_apply, neg_div]

/-- *The coefficient of an inverse $`L`-series.* If {lean}`b` is a logarithmic-derivative
coefficient of {lean}`f` with constant {lean}`κ` and {forward_lean}`LSeries f s * LSeries g s = 1`
for every $`s` with {forward_lean}`1 < re s`, then $`-b` is a logarithmic-derivative coefficient of
{lean}`g` with constant {lean}`κ`. -/
theorem IsHalaszCoefficient.neg_of_LSeries_mul_eq_one (hb : IsHalaszCoefficient κ f b)
    (hfg : ∀ s : ℂ, 1 < s.re → LSeries f s * LSeries g s = 1) :
    IsHalaszCoefficient κ g (-b) where
  norm_le n := by
    rw [neg_apply, norm_neg]
    exact hb.norm_le n
  summable {s} hs := by
    -- A series that is not summable has sum `0`, which the product identity excludes.
    by_contra h
    have h1 := hfg s hs
    rw [LSeries.eq_zero_of_not_LSeriesSummable g s h, mul_zero] at h1
    exact zero_ne_one h1
  summable_coeff hs := by
    rw [FunLike.coe_neg]
    exact (hb.summable_coeff hs).neg
  summable_div_log hs := by
    rw [neg_apply_div_log]
    exact (hb.summable_div_log hs).neg
  eq_exp {s} hs := by
    rw [neg_apply_div_log, LSeries_neg, exp_neg, ← hb.eq_exp hs]
    exact eq_inv_of_mul_eq_one_right (hfg s hs)
  neg_deriv_div {s} hs := by
    have hF0 : LSeries f s ≠ 0 := hb.LSeries_ne_zero hs
    have habs : LSeries.abscissaOfAbsConv f < s.re :=
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
        hb.summable (by rwa [ofReal_re])).trans_lt (mod_cast hs)
    -- Near `s` the `L`-series of `g` is the reciprocal of that of `f`.
    have hev : LSeries g =ᶠ[𝓝 s] fun z ↦ (LSeries f z)⁻¹ := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
      exact eq_inv_of_mul_eq_one_right (hfg z hz)
    have hderiv : deriv (LSeries g) s = -deriv (LSeries f) s / LSeries f s ^ 2 := by
      rw [hev.deriv_eq]
      exact ((LSeries_hasDerivAt habs).differentiableAt.hasDerivAt.inv hF0).deriv
    rw [FunLike.coe_neg, LSeries_neg, ← hb.neg_deriv_div hs, hderiv,
      eq_inv_of_mul_eq_one_right (hfg s hs)]
    field_simp

/-- If {forward_lean}`LSeries f s * LSeries g s = 1` for every $`s` with {forward_lean}`1 < re s`,
then $`-b` is a logarithmic-derivative coefficient of {lean}`g` with constant {lean}`κ` if and only
if {lean}`b` is one of {lean}`f`. -/
theorem isHalaszCoefficient_neg_iff_of_LSeries_mul_eq_one
    (hfg : ∀ s : ℂ, 1 < s.re → LSeries f s * LSeries g s = 1) :
    IsHalaszCoefficient κ g (-b) ↔ IsHalaszCoefficient κ f b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.neg_of_LSeries_mul_eq_one hfg⟩
  simpa only [neg_neg] using
    h.neg_of_LSeries_mul_eq_one fun s hs ↦ (mul_comm _ _).trans (hfg s hs)

/-- If {forward_lean}`LSeries f s * LSeries g s = 1` for every $`s` with {forward_lean}`1 < re s`,
then $`\Lambda_g = -\Lambda_f`. This holds also when {lean}`f` has no logarithmic-derivative
coefficient: then {lean}`g` has none either, and both sides are $`0`. -/
theorem halaszCoeff_eq_neg_of_LSeries_mul_eq_one
    (hfg : ∀ s : ℂ, 1 < s.re → LSeries f s * LSeries g s = 1) :
    halaszCoeff g = -halaszCoeff f := by
  by_cases h : ∃ κ b, IsHalaszCoefficient κ f b
  · obtain ⟨κ, b, hb⟩ := h
    rw [hb.halaszCoeff_eq, (hb.neg_of_LSeries_mul_eq_one hfg).halaszCoeff_eq]
  · have hg : ¬∃ κ b, IsHalaszCoefficient κ g b := by
      rintro ⟨κ, b, hb⟩
      exact h ⟨κ, -b, (isHalaszCoefficient_neg_iff_of_LSeries_mul_eq_one hfg).1
        (by rwa [neg_neg])⟩
    rw [halaszCoeff_of_not_exists h, halaszCoeff_of_not_exists hg, neg_zero]

/-- *The class $`C(\kappa)` is closed under inverses of $`L`-series.* If $`f \in C(\kappa)` and
{forward_lean}`LSeries f s * LSeries g s = 1` for every $`s` with {forward_lean}`1 < re s`, then
$`g \in C(\kappa)`. -/
theorem HalaszCoefficientClass.of_LSeries_mul_eq_one (hf : HalaszCoefficientClass κ f)
    (hfg : ∀ s : ℂ, 1 < s.re → LSeries f s * LSeries g s = 1) :
    HalaszCoefficientClass κ g :=
  (hf.isHalaszCoefficient_halaszCoeff.neg_of_LSeries_mul_eq_one hfg).halaszCoefficientClass
    hf.pos (hf.isMultiplicative.of_mul_eq_one (mul_eq_one_of_LSeries_mul_eq_one hfg))

/-! ### The Möbius function -/

/-- The negative of the logarithmic-derivative coefficient $`\Lambda_{\zeta}` of $`\zeta`, which is
the von Mangoldt function ({name}`TauCeti.halaszCoeff_zeta`), is the logarithmic-derivative
coefficient of the Möbius function, with constant $`1`. -/
theorem isHalaszCoefficient_moebius :
    IsHalaszCoefficient 1 (μ : ArithmeticFunction ℂ) (-halaszCoeff (ζ : ArithmeticFunction ℂ)) :=
  halaszCoefficientClass_zeta.isHalaszCoefficient_halaszCoeff.neg_of_LSeries_mul_eq_one
    fun _ hs ↦ LSeries_zeta_mul_Lseries_moebius hs

/-- *The Möbius function is in $`C(1)`.* -/
@[simp]
theorem halaszCoefficientClass_moebius : HalaszCoefficientClass 1 (μ : ArithmeticFunction ℂ) :=
  halaszCoefficientClass_zeta.of_LSeries_mul_eq_one
    fun _ hs ↦ LSeries_zeta_mul_Lseries_moebius hs

/-- The logarithmic-derivative coefficient of the Möbius function is the negative of the von
Mangoldt function: $`\Lambda_{\mu} = -\Lambda`. -/
@[simp]
theorem halaszCoeff_moebius (n : ℕ) : halaszCoeff (μ : ArithmeticFunction ℂ) n = -Λ n := by
  rw [isHalaszCoefficient_moebius.halaszCoeff_eq, neg_apply, halaszCoeff_zeta]

/-! ### Examples -/

/-- At the prime `2`, `Λ_μ(2) = -log 2`. -/
example : halaszCoeff (μ : ArithmeticFunction ℂ) 2 = -Real.log 2 := by
  rw [halaszCoeff_moebius, vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]

/-- At `1`, `Λ_μ(1) = 0`. -/
example : halaszCoeff (μ : ArithmeticFunction ℂ) 1 = 0 := by
  rw [halaszCoeff_moebius, vonMangoldt_apply_one, ofReal_zero, neg_zero]

end TauCeti
