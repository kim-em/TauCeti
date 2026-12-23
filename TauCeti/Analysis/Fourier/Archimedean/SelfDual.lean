/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.RingTheory.Complex

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# The self-dual measures of the standard characters of $`\mathbb{R}` and $`\mathbb{C}`

The standard additive character of $`\mathbb{R}` is $`\psi_{\mathbb{R}}(x) = \exp(2\pi i x)`
(Mathlib's {name}`Real.fourierChar`, written $`\mathbf{e}`), and that of $`\mathbb{C}` is
$`\psi_{\mathbb{C}} = \psi_{\mathbb{R}} \circ \operatorname{Tr}_{\mathbb{C}/\mathbb{R}}`,
$`\psi_{\mathbb{C}}(z) = \exp(2\pi i (z + \overline{z}))` ({forward}`TauCeti.complexTraceChar`). For
an additive character $`\psi` of a field $`F` and a measure $`\mu` on $`F`, the Fourier transform of
$`f : F \to E` for the pairing $`(x, y) \mapsto \psi(x y)` is Mathlib's
{name}`Fourier.fourierIntegral`,

$`\operatorname{fourierIntegral}(\psi, \mu, f)(y) = \int \psi(-(x y)) \cdot f(x) \, d\mu(x)`,

the convention of
{name (scope := "TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure")}`AddChar.selfDualMeasure`
at the finite places. The transform with the opposite sign is
$`y \mapsto \operatorname{fourierIntegral}(\psi, \mu, f)(-y)`, so both have the same self-dual
measures.

## Sign convention

$`\psi_{\mathbb{R}}` and $`\psi_{\mathbb{C}}` are the inverses of the real and complex components of
the archimedean part
{name (scope := "TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar")}`TauCeti.GlobalNumberFields.infiniteAdeleAddChar`
of the standard adelic character, which is $`x \mapsto \exp(-2\pi i \operatorname{Tr}(x))` (Tate's
convention, with $`\lambda(x) = -x` at $`\infty`) so that, together with the finite-place characters
{name (scope := "TauCeti.NumberTheory.NumberField.Global.Adeles.LocalAddChar")}`TauCeti.GlobalNumberFields.adicCompletionAddChar`,
it is trivial on the number field. The product of $`\psi_{\mathbb{R}}` or $`\psi_{\mathbb{C}}` with
the finite-place characters is therefore not trivial on the number field. A character and its
inverse have the same self-dual measure: the transform for $`\psi^{-1}` is the transform for $`\psi`
with the opposite sign, $`y \mapsto \mathcal{F} f (-y)`, so $`dx` and $`2 \, dx \, dy` are also the
self-dual measures of the archimedean components of
{name (scope := "TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar") (full := TauCeti.GlobalNumberFields.infiniteAdeleAddChar)}`infiniteAdeleAddChar`.

This file proves that Lebesgue measure $`dx` on $`\mathbb{R}` and twice Lebesgue measure
$`2 \, dx \, dy` on $`\mathbb{C}` are self-dual: for an integrable $`f` with integrable transform,
the double transform at $`x` is $`f(-x)` whenever $`f` is continuous at $`-x`
({forward}`Real.fourierIntegral_fourierIntegral_fourierChar` and
{forward}`TauCeti.fourierIntegral_fourierIntegral_complexTraceChar`). On $`\mathbb{C}` the transform
for $`\psi_{\mathbb{C}}` and $`2 \, dx \, dy` is $`w \mapsto 2 \mathcal{F} f(2 \overline{w})` in
terms of the transform $`\mathcal{F}` of $`\mathbb{C}` as a real inner product space
({forward}`TauCeti.fourierIntegral_complexTraceChar`); the substitution $`w \mapsto 2 \overline{w}`
has Jacobian $`4`, which the factor $`2` of the measure, appearing once in each transform, cancels.
As checks, $`\exp(-\pi(x^2))` and $`\exp(-2\pi |z|^2)` are their own transforms
({forward}`Real.fourierIntegral_fourierChar_gaussian`,
{forward}`TauCeti.fourierIntegral_complexTraceChar_gaussian`).

## Main definitions

* {forward}`TauCeti.complexTraceChar`: the standard character
  $`z \mapsto \exp(2\pi i \operatorname{Tr}_{\mathbb{C}/\mathbb{R}} z)` of $`\mathbb{C}`.

## Main results

* {forward}`Real.fourierIntegral_fourierIntegral_fourierChar`: $`dx` is self-dual for
  $`\psi_{\mathbb{R}}`.
* {forward}`TauCeti.fourierIntegral_complexTraceChar`: the transform for $`\psi_{\mathbb{C}}` and
  $`2 \, dx \, dy` in terms of Mathlib's $`\mathcal{F}`.
* {forward}`TauCeti.fourierIntegral_fourierIntegral_complexTraceChar`: $`2 \, dx \, dy` is self-dual
  for $`\psi_{\mathbb{C}}`.

## References

The two self-duality statements are adapted from the source's self-duality lemma for the real
Tamagawa measure and the source's self-duality lemma for the complex Tamagawa measure in
[Sec3.lean](https://github.com/mccorvie/riemann-masullo/blob/main/RiemannMasullo/AppA_AlgebraicNT/Sec3.lean)
of the Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo), which states
them as Plancherel identities for the Pontryagin dual.

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §2.2.
-/

public section

noncomputable section

open MeasureTheory Complex FourierTransform Real
open scoped ENNReal ComplexConjugate RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### The real place -/

namespace Real

/-- For the character $`\mathbf{e}` and Lebesgue measure, {name}`Fourier.fourierIntegral` is
Mathlib's $`\mathcal{F}`. -/
theorem fourierIntegral_fourierChar_volume (f : ℝ → E) :
    Fourier.fourierIntegral 𝐞 volume f = 𝓕 f :=
  funext fun w ↦ (fourier_real_eq f w).symm

/-- *Lebesgue measure is self-dual for $`\psi_{\mathbb{R}}(x) = \exp(2\pi i x)`*: for an integrable
{lean}`f` with integrable transform, the double transform at {lean}`x` is {lean}`f (-x)` if
{lean}`f` is continuous at $`-x`. -/
theorem fourierIntegral_fourierIntegral_fourierChar [CompleteSpace E] {f : ℝ → E}
    (hf : Integrable f) (hf' : Integrable (Fourier.fourierIntegral 𝐞 volume f)) {x : ℝ}
    (hx : ContinuousAt f (-x)) :
    Fourier.fourierIntegral 𝐞 volume (Fourier.fourierIntegral 𝐞 volume f) x = f (-x) := by
  rw [fourierIntegral_fourierChar_volume] at hf' ⊢
  rw [fourierIntegral_fourierChar_volume, ← neg_neg x, ← fourierInv_eq_fourier_neg, neg_neg]
  exact hf.fourierInv_fourier_eq hf' hx

/-- The Gaussian $`\exp(-\pi(x^2))` is its own transform for $`\psi_{\mathbb{R}}` and Lebesgue
measure. -/
theorem fourierIntegral_fourierChar_gaussian (w : ℝ) :
    Fourier.fourierIntegral 𝐞 volume (fun x : ℝ ↦ cexp (-π * ‖x‖ ^ 2)) w = cexp (-π * ‖w‖ ^ 2) := by
  rw [fourierIntegral_fourierChar_volume,
    fourier_gaussian_innerProductSpace (by simp [Real.pi_pos])]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [div_self hπ, one_cpow, one_mul]
  congr 1
  field_simp

end Real

/-! ### The complex place -/

namespace TauCeti

/-- *The standard additive character of $`\mathbb{C}`*:
$`\psi_{\mathbb{C}}(z) = \exp(2\pi i \operatorname{Tr}_{\mathbb{C}/\mathbb{R}} z) = \exp(2\pi i (z + \overline{z}))`.
Twice Lebesgue measure is self-dual for it
({forward}`fourierIntegral_fourierIntegral_complexTraceChar`). It is the inverse of the complex
components $`\exp(-2\pi i \operatorname{Tr}_{\mathbb{C}/\mathbb{R}} z)` of
{name (scope := "TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar")}`TauCeti.GlobalNumberFields.infiniteAdeleAddChar`,
which have the same self-dual measure. -/
def complexTraceChar : AddChar ℂ Circle :=
  Real.fourierChar.compAddMonoidHom (Algebra.trace ℝ ℂ).toAddMonoidHom

/-- $`\psi_{\mathbb{C}}(z) = \exp(2\pi i \cdot 2 \operatorname{Re} z)`. -/
@[simp]
theorem complexTraceChar_apply (z : ℂ) : complexTraceChar z = 𝐞 (2 * z.re) := by
  rw [complexTraceChar, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
    Algebra.trace_complex_apply]

/-- $`2 \operatorname{Re}(z w)` is the real inner product of {lean}`z` with
{lean}`(2 : ℝ) • conj w`. -/
private theorem two_mul_re_mul (z w : ℂ) : 2 * (z * w).re = ⟪z, (2 : ℝ) • conj w⟫ := by
  rw [Complex.inner, Complex.real_smul]
  simp only [mul_re, conj_re, conj_im, ofReal_re, ofReal_im, mul_im]
  ring

/-- *The transform for $`\psi_{\mathbb{C}}` and $`2 \, dx \, dy` in terms of Mathlib's
$`\mathcal{F}`*: it is {lean}`(2 : ℝ) • 𝓕 f ((2 : ℝ) • conj w)`, where $`\mathcal{F}` is the Fourier
transform of $`\mathbb{C}` as a real inner product space. -/
theorem fourierIntegral_complexTraceChar (f : ℂ → E) (w : ℂ) :
    Fourier.fourierIntegral complexTraceChar ((2 : ℝ≥0∞) • volume) f w =
      (2 : ℝ) • 𝓕 f ((2 : ℝ) • conj w) := by
  rw [Fourier.fourierIntegral_def, integral_smul_measure, fourier_eq, ENNReal.toReal_ofNat]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [complexTraceChar_apply, neg_re, mul_neg, two_mul_re_mul]

/-- The transform of $`2 g (2 \cdot)` at {lean}`(2 : ℝ) • x` is {lean}`𝓕 g x`: the dilation law
{name}`TauCeti.fourier_comp_smul` with $`c = 2` in real dimension $`2`. -/
private theorem fourier_two_smul_comp_two_smul (g : ℂ → E) (x : ℂ) :
    (2 : ℝ) • 𝓕 (fun u ↦ (2 : ℝ) • g ((2 : ℝ) • u)) ((2 : ℝ) • x) = 𝓕 g x := by
  rw [fourier_comp_smul (fun v ↦ (2 : ℝ) • g v), inv_smul_smul₀ two_ne_zero, finrank_real_complex]
  simp only [fourier_eq, smul_comm _ (2 : ℝ), integral_smul, smul_smul]
  norm_num

/-- *Twice Lebesgue measure is self-dual for
$`\psi_{\mathbb{C}}(z) = \exp(2\pi i (z + \overline{z}))`*: for an integrable {lean}`f` with
integrable transform, the double transform at {lean}`x` is {lean}`f (-x)` if {lean}`f` is continuous
at $`-x`. -/
theorem fourierIntegral_fourierIntegral_complexTraceChar [CompleteSpace E] {f : ℂ → E}
    (hf : Integrable f)
    (hf' : Integrable (Fourier.fourierIntegral complexTraceChar ((2 : ℝ≥0∞) • volume) f))
    {x : ℂ} (hx : ContinuousAt f (-x)) :
    Fourier.fourierIntegral complexTraceChar ((2 : ℝ≥0∞) • volume)
      (Fourier.fourierIntegral complexTraceChar ((2 : ℝ≥0∞) • volume) f) x = f (-x) := by
  set h : ℂ → E := fun u ↦ (2 : ℝ) • 𝓕 f ((2 : ℝ) • u)
  have hF : Fourier.fourierIntegral complexTraceChar ((2 : ℝ≥0∞) • volume) f = h ∘ conjLIE :=
    funext (fourierIntegral_complexTraceChar f)
  -- `𝓕 f` is integrable, since `h` is and `h` rescales `𝓕 f`
  have hh : Integrable h := by
    rw [hF] at hf'
    exact ((LinearIsometryEquiv.measurePreserving conjLIE).integrable_comp_emb
      conjLIE.toHomeomorph.measurableEmbedding).1 hf'
  have hg : Integrable (𝓕 f) := by
    have hfun : (fun u ↦ 𝓕 f ((2 : ℝ) • u)) = (2⁻¹ : ℝ) • h := by
      ext u
      simp only [h, Pi.smul_apply, smul_smul]
      norm_num
    exact (integrable_comp_smul_iff volume (𝓕 f) two_ne_zero).1 (hfun ▸ hh.smul _)
  rw [hF, fourierIntegral_complexTraceChar, fourier_comp_linearIsometry,
    show conjLIE ((2 : ℝ) • conj x) = (2 : ℝ) • x by
      apply Complex.ext <;> simp, fourier_two_smul_comp_two_smul,
    ← neg_neg x, ← fourierInv_eq_fourier_neg, neg_neg]
  exact hf.fourierInv_fourier_eq hg hx

/-- The Gaussian $`\exp(-2\pi |z|^2)` is its own transform for $`\psi_{\mathbb{C}}` and
$`2 \, dx \, dy`. -/
theorem fourierIntegral_complexTraceChar_gaussian (w : ℂ) :
    Fourier.fourierIntegral complexTraceChar ((2 : ℝ≥0∞) • volume)
      (fun z : ℂ ↦ cexp (-(2 * π) * ‖z‖ ^ 2)) w = cexp (-(2 * π) * ‖w‖ ^ 2) := by
  have hb : 0 < (((2 * π : ℝ) : ℂ)).re := by simp [Real.pi_pos]
  have h := fourier_gaussian_innerProductSpace hb ((2 : ℝ) • conj w)
  push_cast at h
  rw [fourierIntegral_complexTraceChar, h, finrank_real_complex]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (π : ℂ) / (2 * π) = 2⁻¹ by field_simp, norm_smul, norm_conj]
  rw [show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, cpow_one, Complex.real_smul, ← mul_assoc,
    show ((2 : ℝ) : ℂ) * 2⁻¹ = 1 by norm_num, one_mul, Real.norm_ofNat]
  congr 1
  field_simp
  push_cast
  ring

end TauCeti
