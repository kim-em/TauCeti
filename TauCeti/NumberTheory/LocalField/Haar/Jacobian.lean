/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Jacobian.Ultrametric
public import TauCeti.NumberTheory.LocalField.Haar.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic change of variables over a nonarchimedean local field

Let $`K` be a nonarchimedean local field, normed compatibly with its topology, with normalized
absolute value $`|\cdot|_K` ({name}`TauCeti.normalizedAbsoluteValue` applied to $`K`), and let $`E`
be a finite-dimensional normed $`K`-space whose norm is ultrametric, for instance $`K^d` with the
sup norm. Let $`f` be injective on a measurable set $`s \subseteq E`, with an invertible strict
derivative $`f'(x)` at every $`x \in s`; a locally analytic isomorphism with locally analytic
inverse is the main case. For every additive Haar measure $`\mu` on $`E`,

```
∫ y in f '' s, g y ∂μ = ∫ x in s, |det f' x|_K • g (f x) ∂μ,
```

the nonarchimedean counterpart of Mathlib's
{name (scope := "Mathlib.MeasureTheory.Function.Jacobian")}`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`.
The statements, and the proof of the open-set form, are adapted from Mathlib's
{name (scope := "Mathlib.MeasureTheory.Function.Jacobian")}`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`
family and
{name (scope := "Mathlib.MeasureTheory.Function.Jacobian")}`MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul`.
The Jacobian is the normalized absolute value of the determinant, and the formula holds in every
characteristic. This file specializes the change of variables over ultrametric spaces of
{module}`TauCeti.MeasureTheory.Function.Jacobian.Ultrametric` to that Jacobian, through the linear
scaling law
{name}`MeasureTheory.Measure.addHaar_image_continuousLinearEquiv_of_isNonarchimedeanLocalField`.

These are the substitution formulas consumed by Haar measures attached to gauge forms on
$`K`-analytic manifolds, whose chart measures are glued along analytic coordinate changes.

## Main results

* {forward}`MeasureTheory.lintegral_normalizedAbsoluteValue_det_eq_addHaar_image`: the Haar measure
  of the image $`f '' s` is the integral of $`|\det f' x|_K` over $`s`.
* {forward}`MeasureTheory.map_withDensity_normalizedAbsoluteValue_det_eq_addHaar`: the same as an
  equality of measures.
* {forward}`MeasureTheory.lintegral_image_eq_lintegral_normalizedAbsoluteValue_det_mul`,
  {forward}`MeasureTheory.integrableOn_image_iff_integrableOn_normalizedAbsoluteValue_det_smul`,
  {forward}`MeasureTheory.integral_image_eq_integral_normalizedAbsoluteValue_det_smul`: change of
  variables in lower Lebesgue and Bochner integrals.
* {forward}`MeasureTheory.integral_target_eq_integral_normalizedAbsoluteValue_det_smul`: the same
  for a partial homeomorphism between open sets.

## References

* P. Schneider, _p-Adic Lie Groups_, Springer, 2011, Proposition 6.4 and its proof.
* A. Weil, _Adeles and Algebraic Groups_, Birkhäuser, 1982, §2.2.
-/

public section

open Set ValuativeRel TauCeti

open scoped NNReal ENNReal

namespace MeasureTheory

/-- The real value of $`|a|_K`, through $`\mathbb{R}\ge0` or directly. -/
private theorem coe_nnreal_normalizedAbsoluteValue {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (a : K) :
    ((normalizedAbsoluteValue K a : ℝ≥0) : ℝ) = normalizedAbsoluteValue K a := by
  norm_cast

variable {K E : Type*} [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
  [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [IsUltrametricDist E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → E} {f' : E → E ≃L[K] E} {s : Set E}

include μ in
/-- Each $`f'(x)` multiplies {lean}`μ` by $`|\det f' x|_K`. -/
private theorem addHaar_image_eq_normalizedAbsoluteValue_det_mul (T : E ≃L[K] E) (t : Set E) :
    μ (T '' t) =
      ((normalizedAbsoluteValue K (LinearMap.det (T : E →ₗ[K] E)) : ℝ≥0) : ℝ≥0∞) * μ t :=
  have := isModuleTopologyOfFiniteDimensional (𝕜 := K) (E := E)
  Measure.addHaar_image_continuousLinearEquiv_of_isNonarchimedeanLocalField μ T t

/-- *Haar measure of the image under a map with invertible strict derivatives.* If {lean}`f` is
injective on a measurable set {lean}`s`, with an invertible strict derivative $`f'(x)` at every
$`x \in s`, then $`\int^{-}_{x \in s} |\det f'(x)|_K \, \partial\mu = \mu(f(s))`. -/
theorem lintegral_normalizedAbsoluteValue_det_eq_addHaar_image (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[K] E) x) (hinj : InjOn f s) :
    ∫⁻ x in s, ((normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ≥0) : ℝ≥0∞)
      ∂μ = μ (f '' s) :=
  have := FiniteDimensional.proper K E
  lintegral_eq_addHaar_image_of_isUltrametricDist μ μ hs hf' hinj fun x _ ↦
    addHaar_image_eq_normalizedAbsoluteValue_det_mul μ (f' x)

/-- *Change of variables over a local field, pushforward form.* If {lean}`f` is injective on a
measurable set {lean}`s`, with an invertible strict derivative $`f'(x)` at every $`x \in s`, then
the pushforward under {lean}`f` of the measure with density $`|\det f' x|_K` on {lean}`s` is
{lean}`μ` on $`f '' s`. -/
theorem map_withDensity_normalizedAbsoluteValue_det_eq_addHaar (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[K] E) x) (hinj : InjOn f s) :
    ((μ.restrict s).withDensity fun x ↦
        ((normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ≥0) : ℝ≥0∞)).map f =
      μ.restrict (f '' s) :=
  have := FiniteDimensional.proper K E
  map_withDensity_eq_addHaar_of_isUltrametricDist μ μ hs hf' hinj fun x _ ↦
    addHaar_image_eq_normalizedAbsoluteValue_det_mul μ (f' x)

/-- *Change of variables in lower Lebesgue integrals over a local field.* If {lean}`f` is injective
on a measurable set {lean}`s`, with an invertible strict derivative $`f'(x)` at every $`x \in s`,
then
$`\int^{-}_{y \in f(s)} g(y) \, \partial\mu = \int^{-}_{x \in s} |\det f'(x)|_K \cdot g(f(x)) \, \partial\mu`
for every $`g : E \to \mathbb{R}\ge0\infty`. -/
theorem lintegral_image_eq_lintegral_normalizedAbsoluteValue_det_mul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[K] E) x) (hinj : InjOn f s)
    (g : E → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂μ = ∫⁻ x in s,
      ((normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ≥0) : ℝ≥0∞) * g (f x)
        ∂μ :=
  have := FiniteDimensional.proper K E
  lintegral_image_eq_lintegral_mul_of_isUltrametricDist μ μ hs hf' hinj
    (fun x _ ↦ addHaar_image_eq_normalizedAbsoluteValue_det_mul μ (f' x)) g

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- *Integrability in the change of variables over a local field.* If {lean}`f` is injective on a
measurable set {lean}`s`, with an invertible strict derivative $`f'(x)` at every $`x \in s`, then
{lean}`g` is integrable on $`f '' s` if and only if $`x \mapsto |\det f'(x)|_K \bullet g(f(x))` is
integrable on {lean}`s`. -/
theorem integrableOn_image_iff_integrableOn_normalizedAbsoluteValue_det_smul
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[K] E) x)
    (hinj : InjOn f s) (g : E → G) :
    IntegrableOn g (f '' s) μ ↔ IntegrableOn
      (fun x ↦ (normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ) • g (f x))
        s μ := by
  have := FiniteDimensional.proper K E
  rw [integrableOn_image_iff_integrableOn_toReal_smul_of_isUltrametricDist μ μ hs hf' hinj
    (fun x _ ↦ addHaar_image_eq_normalizedAbsoluteValue_det_mul μ (f' x)) g]
  simp [coe_nnreal_normalizedAbsoluteValue]

/-- *Change of variables in Bochner integrals over a local field.* If {lean}`f` is injective on a
measurable set {lean}`s`, with an invertible strict derivative $`f'(x)` at every $`x \in s`, then
$`\int_{y \in f(s)} g(y) \, \partial\mu = \int_{x \in s} |\det f'(x)|_K \bullet g(f(x)) \, \partial\mu`
for every $`g : E \to G`. -/
theorem integral_image_eq_integral_normalizedAbsoluteValue_det_smul (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[K] E) x) (hinj : InjOn f s) (g : E → G) :
    ∫ y in f '' s, g y ∂μ = ∫ x in s,
      (normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ) • g (f x) ∂μ := by
  have := FiniteDimensional.proper K E
  rw [integral_image_eq_integral_toReal_smul_of_isUltrametricDist μ μ hs hf' hinj
    (fun x _ ↦ addHaar_image_eq_normalizedAbsoluteValue_det_mul μ (f' x)) g]
  simp [coe_nnreal_normalizedAbsoluteValue]

/-- *Change of variables between open sets over a local field.* For a partial homeomorphism
{lean}`e` of {lean}`E`, with an invertible strict derivative $`f'(x)` at every point $`x` of its
(open) source,
$`\int_{y \in \operatorname{target}(e)} g(y) \, \partial\mu = \int_{x \in \operatorname{source}(e)} |\det f'(x)|_K \bullet g(e(x)) \, \partial\mu`.
-/
theorem integral_target_eq_integral_normalizedAbsoluteValue_det_smul
    {e : OpenPartialHomeomorph E E}
    (hf' : ∀ x ∈ e.source, HasStrictFDerivAt e (f' x : E →L[K] E) x) (g : E → G) :
    ∫ y in e.target, g y ∂μ = ∫ x in e.source,
      (normalizedAbsoluteValue K (LinearMap.det (f' x : E →ₗ[K] E)) : ℝ) • g (e x) ∂μ := by
  rw [← e.image_source_eq_target]
  exact integral_image_eq_integral_normalizedAbsoluteValue_det_smul μ e.open_source.measurableSet
    hf' e.injOn g

end MeasureTheory
