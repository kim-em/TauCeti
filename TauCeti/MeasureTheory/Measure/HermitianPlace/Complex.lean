/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex numbers as a place

The field $`\mathbb{C}` with complex conjugation is a place
({forward}`TauCeti.HermitianPlace.complex`), with

* $`\tau = 1/2` and $`\delta = i/2`;
* $`\nu` the image of Lebesgue measure under $`t \mapsto it`, so that
  $`(a, b) \mapsto \tau\delta^{-1}a + b = -ia + b` carries $`\nu \times \nu` to Lebesgue measure on
  $`\mathbb{C}`;
* the modulus $`\operatorname{mod}(u) = |u|^2` of a unit $`u`
  ({name}`MeasureTheory.distribHaarChar_complex_eq`): a complex matrix $`M` scales Lebesgue measure
  of $`\mathbb{C}^n` by $`|\det M|^2`, the real determinant of $`M`
  ({name}`TauCeti.map_mulVec_addHaar_eq_smul`);
* the character $`\psi(x) = \exp(x - \operatorname{conj}(x)) = \exp(2i \operatorname{Im}(x))`
  ({forward}`TauCeti.HermitianPlace.complexChar`);
* the Plancherel constant $`c_{\mathbb{C}} = \pi^2`, attained by the Gaussian
  $`G(v) = \exp(-|v|^2)`, whose transform
  $`w \mapsto \int G(v) \psi(\operatorname{conj}(v) \cdot w)\, dv` is $`\pi \exp(-|w|^2)`
  ({forward}`TauCeti.HermitianPlace.integral_gaussian_mul_complexChar`), of $`L^1` norm $`\pi^2`;
* every nonzero complex number a unit, and $`|u|^{-2} = g(u)^2` for the locally integrable
  $`g(u) = |u|^{-1}`.

## Main definitions

* {forward}`TauCeti.HermitianPlace.complexChar`: the character
  $`x \mapsto \exp(x - \operatorname{conj}(x))` of $`\mathbb{C}`.
* {forward}`TauCeti.HermitianPlace.complex`: the place $`\mathbb{C}`.

## Main results

* {forward}`TauCeti.HermitianPlace.integral_gaussian_mul_complexChar`,
  {forward}`TauCeti.HermitianPlace.lintegral_enorm_integral_gaussian_mul_complexChar`: the transform
  of the Gaussian under $`\psi` and its $`L^1` norm $`\pi^2`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, thesis (1950), Chapter 2:
  the archimedean places, their characters and self-dual measures.

The data, and the Gaussian attaining $`c_{\mathbb{C}} = \pi^2`, are those of the source's complex
place declaration (New.Floors.complexPlace) in the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
src/Lib/DiscreteSeries/Bruhat/ComplexPlace.lean.
-/

public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace TauCeti.HermitianPlace

/-- The additive character
$`x \mapsto \exp(x - \operatorname{conj}(x)) = \exp(2i \operatorname{Im}(x))` of $`\mathbb{C}`: the
pullback of the character {name}`Real.probChar` of $`\mathbb{R}`, shifted by $`2`, along the
imaginary part. -/
noncomputable def complexChar : AddChar ℂ Circle :=
  (Real.probChar.mulShift 2).compAddMonoidHom imCLM.toLinearMap.toAddMonoidHom

/-- $`\psi(x) = \exp(x - \operatorname{conj}(x))`. -/
theorem complexChar_apply (x : ℂ) : (complexChar x : ℂ) = Complex.exp (x - conj x) := by
  simp [complexChar, Real.probChar_apply, sub_conj]

/-- The character $`x \mapsto \exp(x - \operatorname{conj}(x))` is continuous. -/
theorem continuous_complexChar : Continuous complexChar :=
  Real.continuous_probChar.comp (continuous_const.mul continuous_im)

/-- The imaginary axis $`t \mapsto it`, as an isomorphism of topological groups from $`\mathbb{R}`
onto the skew elements of $`\mathbb{C}`. -/
noncomputable def imaginaryAxisEquiv : ℝ ≃ₜ+ skewAdjoint ℂ where
  toFun t := ⟨t * I, by simp [skewAdjoint.mem_iff]⟩
  invFun z := (z : ℂ).im
  left_inv t := by simp
  right_inv z := by
    have h : (z : ℂ).re = 0 := by
      have := congrArg re (skewAdjoint.mem_iff.1 z.property)
      simp only [star_def, conj_re, neg_re] at this
      linarith
    ext : 1
    apply Complex.ext <;> simp [h]
  map_add' s t := by ext : 1; simp [add_mul]
  continuous_toFun := (continuous_ofReal.mul continuous_const).subtype_mk fun t ↦ by
    simp [skewAdjoint.mem_iff]
  continuous_invFun := continuous_im.comp continuous_subtypeVal

/-- The imaginary axis sends {lean}`t` to $`it`. -/
@[simp]
theorem coe_imaginaryAxisEquiv (t : ℝ) : (imaginaryAxisEquiv t : ℂ) = t * I := by
  simp [imaginaryAxisEquiv]

/-- The inverse of the imaginary axis sends a skew element {lean}`z` to its imaginary part. -/
@[simp]
theorem imaginaryAxisEquiv_symm_apply (z : skewAdjoint ℂ) :
    imaginaryAxisEquiv.symm z = (z : ℂ).im :=
  (rfl)

/-- $`(a, b) \mapsto -ia + b` carries the product of two copies of the image of Lebesgue measure
under $`t \mapsto it` to Lebesgue measure on $`\mathbb{C}`. -/
theorem map_prod_imaginaryAxisEquiv :
    (((volume : Measure ℝ).map imaginaryAxisEquiv).prod
      ((volume : Measure ℝ).map imaginaryAxisEquiv)).map
      (fun p : skewAdjoint ℂ × skewAdjoint ℂ ↦ -I * p.1 + p.2) = volume := by
  have he : Measurable imaginaryAxisEquiv := imaginaryAxisEquiv.continuous.measurable
  rw [Measure.map_prod_map _ _ he he, Measure.map_map (by fun_prop) (he.prodMap he),
    ← Measure.volume_eq_prod, ← volume_preserving_equiv_real_prod.symm.map_eq]
  congr 1
  ext p : 1
  apply Complex.ext <;> simp

/-- The transform $`w \mapsto \int G(v) \psi(\operatorname{conj}(v) \cdot w)\, dv` of the Gaussian
$`G(v) = \exp(-|v|^2)` under the character $`\psi(x) = \exp(x - \operatorname{conj}(x))` is
$`\pi \exp(-|w|^2)`. -/
theorem integral_gaussian_mul_complexChar (w : ℂ) :
    ∫ v : ℂ, (Real.exp (-‖v‖ ^ 2) : ℂ) * complexChar (conj v * w) =
      π * Complex.exp (-‖w‖ ^ 2) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := 1) (by simp)
    (2 * I) (-I * w)
  convert h using 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    beta_reduce
    rw [complexChar_apply, ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · simp [Complex.inner]
    · simp [Complex.inner]
      ring
  · rw [Complex.finrank_real_complex]
    simp only [div_one, Nat.cast_ofNat, div_self (two_ne_zero' ℂ), cpow_one, norm_mul,
      norm_neg, norm_I, one_mul]
    congr 2
    ring_nf
    simp [I_sq]

/-- The transform of the Gaussian under $`\psi(x) = \exp(x - \operatorname{conj}(x))` has $`L^1`
norm $`\pi^2`. -/
theorem lintegral_enorm_integral_gaussian_mul_complexChar :
    ∫⁻ w : ℂ, ‖∫ v : ℂ, (Real.exp (-‖v‖ ^ 2) : ℂ) * complexChar (conj v * w)‖ₑ =
      ENNReal.ofReal (π ^ 2) := by
  have h (w : ℂ) :
      ‖(π : ℂ) * Complex.exp (-‖w‖ ^ 2)‖ₑ = ENNReal.ofReal (π * Real.exp (-‖w‖ ^ 2)) := by
    rw [← ofReal_norm, norm_mul, Complex.norm_exp]
    simp [abs_of_pos Real.pi_pos, ← ofReal_pow]
  have hi : Integrable fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2) := by
    simpa using integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq (E := ℂ) one_pos 0
  have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (b := 1) one_pos
  simp only [neg_mul, one_mul, Complex.finrank_real_complex, div_one] at hg
  simp_rw [integral_gaussian_mul_complexChar, h]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul π)
    (Filter.Eventually.of_forall fun w ↦ by positivity), integral_const_mul, hg]
  norm_num [sq]

/-- The complex numbers with complex conjugation are a place, with $`\tau = 1/2`, $`\delta = i/2`,
{name}`ν` the image of Lebesgue measure under $`t \mapsto it`, the character
$`\psi(x) = \exp(x - \operatorname{conj}(x))` and the Plancherel constant $`c_{\mathbb{C}} = \pi^2`;
the modulus of a unit $`u` is $`\operatorname{distribHaarChar}(\mathbb{C}, u) = |u|^2`. -/
noncomputable def complex : HermitianPlace ℂ where
  τ := 2⁻¹
  τ_add_star := by simp [← two_mul]
  δ := Units.mk0 (I / 2) (by simp)
  star_δ := by simp [neg_div]
  ν := (volume : Measure ℝ).map imaginaryAxisEquiv
  isAddHaarMeasure_ν := ContinuousAddEquiv.isAddHaarMeasure_map _ _
  map_prod_ν := by
    convert map_prod_imaginaryAxisEquiv using 3 with p
    simp [div_eq_mul_inv, mul_comm]
  map_mulVec_fin _ M u hM := by
    have h := map_mulVec_addHaar_eq_smul (μ := volume) (u := M) (hM ▸ u.ne_zero)
    rw [hM] at h
    simpa [distribHaarChar_complex_eq, Complex.finrank_real_complex, ENNReal.smul_def,
      eNorm_eq_nnNorm] using h
  ψ := complexChar
  continuous_ψ := continuous_complexChar
  plancherelConst := ENNReal.ofReal (π ^ 2)
  exists_damping_kernel := ⟨fun v ↦ Real.exp (-‖v‖ ^ 2), by fun_prop,
    by simpa using integrable_norm_pow_two_mul_mul_exp_neg_mul_norm_sq (E := ℂ) one_pos 0,
    fun _ ↦ (Real.exp_pos _).le, by simp,
    (lintegral_enorm_integral_gaussian_mul_complexChar).le⟩
  ae_isUnit := (Measure.ae_ne volume 0).mono fun _ hx ↦ isUnit_iff_ne_zero.2 hx
  exists_locallyIntegrable := ⟨fun u ↦ ‖u‖⁻¹, by
    simpa [Real.rpow_neg_one] using locallyIntegrable_norm_sub_rpow (mu := volume) (s := -1)
      (by simp [Complex.finrank_real_complex]) (0 : ℂ),
    fun u ↦ by simp [distribHaarChar_complex_eq, Complex.finrank_real_complex]⟩

@[simp] theorem complex_τ : complex.τ = 2⁻¹ := (rfl)
@[simp] theorem coe_complex_δ : (complex.δ : ℂ) = I / 2 := (rfl)
@[simp] theorem complex_ν : complex.ν = (volume : Measure ℝ).map imaginaryAxisEquiv := (rfl)
@[simp] theorem complex_ψ : complex.ψ = complexChar := (rfl)
@[simp] theorem complex_plancherelConst : complex.plancherelConst = ENNReal.ofReal (π ^ 2) := (rfl)

end TauCeti.HermitianPlace
