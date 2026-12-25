/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard Haar measure on the finite adeles of a number field

Let $`K` be a number field with $`r_2` complex places, discriminant $`d_K`, finite adeles
$`\mathbb{A}_f` and integral finite adeles {forward_lean}`Ô`. The _standard Haar measure_ on
$`\mathbb{A}_f` ({forward}`TauCeti.GlobalNumberFields.standardFiniteAdeleHaar`) is the additive Haar
measure for which {forward_lean}`Ô` has volume $`\operatorname{vol}(\hat{O}) = 2^{r_2}/\sqrt{|d_K|}`
({forward}`TauCeti.GlobalNumberFields.volIntegralAdeles`). This is the normalisation of the Haar
measure of $`\mathbb{A}_f` used for the Fourier integrals over the finite adeles of a totally
complex field, such as the density of a function at a norm
({name (scope := "TauCeti.NumberTheory.NumberField.CMField.Norm.Density")}`TauCeti.standardNormDensity`).

## Main declarations

* {forward}`TauCeti.GlobalNumberFields.volIntegralAdeles`: the number $`2^{r_2}/\sqrt{|}d_K|`.
* {forward}`TauCeti.GlobalNumberFields.standardFiniteAdeleHaar`: the Haar measure on $`\mathbb{A}_f`
  giving {forward_lean}`Ô` this volume
  ({forward}`TauCeti.GlobalNumberFields.standardFiniteAdeleHaar_integralAdeles`), defined as
  $`\operatorname{vol}(\hat{O})` times the Haar measure giving {forward_lean}`Ô` volume one
  ({forward}`TauCeti.GlobalNumberFields.standardFiniteAdeleHaar_def`).

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, thesis (1950), §4.1.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
  MeasureTheory MeasureTheory.Measure
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The volume $`\operatorname{vol}(\hat{O}) = 2^{r_2}/\sqrt{|d_K|}` of the integral finite adeles
of a number field {lean}`K` for its standard Haar measure, where $`r_2` is the number of complex
places and $`d_K` the discriminant. -/
def volIntegralAdeles : ℝ≥0 :=
  2 ^ nrComplexPlaces K / NNReal.sqrt ‖(discr K : ℝ)‖₊

/-- The standard volume of the integral finite adeles in terms of the field discriminant. -/
theorem volIntegralAdeles_def :
    volIntegralAdeles K = 2 ^ nrComplexPlaces K / NNReal.sqrt ‖(discr K : ℝ)‖₊ :=
  (rfl)

/-- The volume $`2^{r_2}/\sqrt{|}d_K|` of the integral finite adeles is nonzero. -/
theorem volIntegralAdeles_ne_zero : volIntegralAdeles K ≠ 0 := by
  simp [volIntegralAdeles, discr_ne_zero]

/-- The *standard Haar measure* on the finite adeles $`\mathbb{A}_f` of a number field {lean}`K`:
the additive Haar measure for which the integral finite adeles {forward_lean}`Ô` have volume
$`2^{r_2}/\sqrt{|}d_K|`. -/
def standardFiniteAdeleHaar : Measure 𝔸ᶠ[K] :=
  volIntegralAdeles K • addHaarMeasure (integralAdelesPositiveCompacts (𝓞 K) K)

/-- Unfolding {name}`standardFiniteAdeleHaar`: it is $`\operatorname{vol}(\hat{O})` times the Haar
measure giving {forward_lean}`Ô` volume one. -/
theorem standardFiniteAdeleHaar_def :
    standardFiniteAdeleHaar K =
      volIntegralAdeles K • addHaarMeasure (integralAdelesPositiveCompacts (𝓞 K) K) :=
  (rfl)

instance : IsAddHaarMeasure (standardFiniteAdeleHaar K) :=
  .nnreal_smul _ (volIntegralAdeles_ne_zero K)

/-- The integral finite adeles {forward_lean}`Ô` have volume $`2^{r_2}/\sqrt{|}d_K|` for the
standard Haar measure. -/
@[simp]
theorem standardFiniteAdeleHaar_integralAdeles :
    standardFiniteAdeleHaar K (integralAdeles (𝓞 K) K) = volIntegralAdeles K := by
  rw [standardFiniteAdeleHaar_def, _root_.smul_apply, ← coe_integralAdelesPositiveCompacts,
    addHaarMeasure_self, ENNReal.smul_def, smul_eq_mul, mul_one]

end TauCeti.GlobalNumberFields
