/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier transform of a dilation by a unit

Let $`\mathbb{k}` be a commutative topological ring and $`V` a locally compact $`\mathbb{k}`-module,
with an additive Haar measure $`\mu`, an additive character $`e` (a {name}`AddChar` from
$`\mathbb{k}` to $`\mathbb{S}`) and a $`\mathbb{k}`-bilinear pairing
$`L : V \times W \to \mathbb{k}`. For a unit $`a \in \mathbb{k}^x`, the Fourier transform of the
dilated function $`v \mapsto f (a \cdot v)` is

$`\mathcal{F}(f(a \cdot \,\cdot\,))(w) = |a|_V^{-1} \cdot \mathcal{F} f(a^{-1} \cdot w)`,

where $`|a|_V`, the value of {name}`MeasureTheory.distribHaarChar` at $`V` and $`a`, is the factor
by which $`a` scales Haar measure on $`V` ({forward}`VectorFourier.fourierIntegral_comp_smul`). This
only uses that $`\mu` is a Haar measure, the substitution $`v \mapsto a \cdot v`, and bilinearity of
$`L`; no normalization of $`\mu` is needed.

For a field $`F` acting on itself with the multiplication pairing, this is the scaling law
$`\widehat{r(a) f} = |a|^{-1} r(a^{-1}) \hat{f}` of Tate's thesis, where $`r(a) f(x) = f(x a)` and
$`|a|` is the module of $`F` ({forward}`Fourier.fourierIntegral_comp_mul_right`). The module is the
absolute value on $`\mathbb{R}` ({name}`MeasureTheory.distribHaarChar_real_eq`), the square
$`a \cdot \operatorname{conj}(a)` of the absolute value on $`\mathbb{C}`
({name}`MeasureTheory.distribHaarChar_complex_eq`) and the normalized absolute value on a
nonarchimedean local field
({name (scope := "TauCeti.NumberTheory.LocalField.Haar.Character")}`MeasureTheory.distribHaarChar_eq_normalizedAbsoluteValue`),
so the law holds uniformly for every local field and every nontrivial additive character.

Rescaling the measure instead of the function is simpler: for any measure $`\mu` and
$`c : \mathbb{R}\ge0`, the transform for $`c \cdot \mu` is $`c` times the transform for $`\mu`
({forward}`VectorFourier.fourierIntegral_smul_nnreal_measure`), and so is dilating the character:
the transform for $`x \mapsto e(a x)` at $`w` is the transform for $`e` at $`a \cdot w`
({forward}`VectorFourier.fourierIntegral_mulShift`).

## Main results

* {forward}`VectorFourier.fourierIntegral_comp_smul`: the Fourier transform of $`f (a \cdot \cdot)`.
* {forward}`VectorFourier.fourierIntegral_smul_nnreal_measure`: the Fourier transform for
  $`c \cdot \mu`.
* {forward}`VectorFourier.fourierIntegral_mulShift`: the Fourier transform for the character
  $`e(a \cdot \cdot)`.
* {forward}`Fourier.fourierIntegral_comp_mul_right`: the Fourier transform of $`f(\cdot \cdot a)` on
  a field.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, §2.2.
* S. S. Kudla, _Tate's thesis_, in _An introduction to the Langlands program_, §2.
-/

public section

open MeasureTheory
open scoped NNReal

namespace VectorFourier

/-- *Fourier transform for a rescaled measure*: scaling the measure by $`c : \mathbb{R}\ge0` scales
the Fourier transform by {lean}`c`. No assumption on {lean}`μ`, {lean}`e`, {lean}`L` or {lean}`f` is
needed. -/
theorem fourierIntegral_smul_nnreal_measure {𝕜 V W E : Type*} [CommRing 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [MeasurableSpace V] [AddCommGroup W] [Module 𝕜 W] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (e : AddChar 𝕜 Circle) (μ : Measure V) (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (c : ℝ≥0)
    (f : V → E) :
    fourierIntegral e (c • μ) L f = (c : ℝ) • fourierIntegral e μ L f := by
  ext w
  rw [fourierIntegral, integral_smul_nnreal_measure, NNReal.smul_def, Pi.smul_apply,
    fourierIntegral]

/-- *Fourier transform for a dilated character*: the transform for the character $`x \mapsto e(a x)`
at {lean}`w` is the transform for {lean}`e` at $`a \cdot w`. No assumption on {lean}`μ`, {lean}`L`
or {lean}`f` is needed. -/
theorem fourierIntegral_mulShift {𝕜 V W E : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [MeasurableSpace V] [AddCommGroup W] [Module 𝕜 W] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : AddChar 𝕜 Circle) (μ : Measure V) (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (a : 𝕜) (f : V → E) (w : W) :
    fourierIntegral (e.mulShift a) μ L f w = fourierIntegral e μ L f (a • w) := by
  simp [fourierIntegral, AddChar.mulShift_apply]

end VectorFourier

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [LocallyCompactSpace V] [ContinuousConstSMul 𝕜 V] [MeasurableSpace V]
  [BorelSpace V] {W : Type*} [AddCommGroup W] [Module 𝕜 W] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

namespace VectorFourier

/-- *Fourier transform of a dilation*: for a unit {lean}`a` of the scalar ring and an additive Haar
measure {lean}`μ`,
$`\mathcal{F}(f(a \cdot \,\cdot\,))(w) = |a|_V^{-1} \cdot \mathcal{F} f(a^{-1} \cdot w)`, where
$`|a|_V` = {lean}`distribHaarChar V a` is the factor by which {lean}`a` scales Haar measure. No
integrability hypothesis is needed. -/
theorem fourierIntegral_comp_smul (e : AddChar 𝕜 Circle) (μ : Measure V) [μ.IsAddHaarMeasure]
    [μ.Regular] (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (f : V → E) (a : 𝕜ˣ) (w : W) :
    fourierIntegral e μ L (fun v ↦ f (a • v)) w =
      ((distribHaarChar V a : ℝ))⁻¹ • fourierIntegral e μ L f (a⁻¹ • w) := by
  have hL (v : V) : L (a • v) (a⁻¹ • w) = L v w := by
    simp [Units.smul_def]
  unfold fourierIntegral
  rw [← integral_comp_smul_eq_inv_distribHaarChar_smul μ _ a]
  simp only [hL]

end VectorFourier

namespace Fourier

variable [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [LocallyCompactSpace 𝕜] [MeasurableSpace 𝕜]
  [BorelSpace 𝕜]

/-- *Fourier transform of a dilation on a ring*: for a unit {lean}`a` and an additive Haar measure
{lean}`μ`, the transform of $`r(a) f = f(\,\cdot\, a)` is $`|a|^{-1} \cdot r(a^{-1}) \mathcal{F} f`,
where $`|a|` = {lean}`distribHaarChar 𝕜 a` is the module of {lean}`a`. -/
theorem fourierIntegral_comp_mul_right (e : AddChar 𝕜 Circle) (μ : Measure 𝕜) [μ.IsAddHaarMeasure]
    [μ.Regular] (f : 𝕜 → E) (a : 𝕜ˣ) (w : 𝕜) :
    fourierIntegral e μ (fun x ↦ f (x * a)) w =
      ((distribHaarChar 𝕜 a : ℝ))⁻¹ • fourierIntegral e μ f (w * ↑a⁻¹) := by
  have h := VectorFourier.fourierIntegral_comp_smul e μ (LinearMap.mul 𝕜 𝕜) f a w
  simp only [Units.smul_def, smul_eq_mul, mul_comm (a : 𝕜), mul_comm (↑a⁻¹ : 𝕜)] at h
  exact h

end Fourier
