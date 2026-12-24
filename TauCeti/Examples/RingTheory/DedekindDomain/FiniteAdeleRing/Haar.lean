/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Countable
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar

set_option doc.verso true

/-!
# Checks for the normalized Haar measure on the finite adeles

Checks of the additive Haar measure $`\mu_f` on the finite adeles $`\mathbb{A}_{K,f}` of a number
field $`K`, normalized to give $`\prod_v \mathcal{O}_v` mass one:

* for a nonzero ideal $`\mathfrak{a}` of $`\mathcal{O} K`, the closure of $`\mathfrak{a}` in
  $`\prod_v \mathcal{O}_v` has measure $`(\operatorname{absNorm}(\mathfrak{a}))^{-1}` (with
  {name}`Ideal.absNorm`);
* $`\mu_f` is not a finite measure.
-/

public section

open MeasureTheory Measure IsDedekindDomain FiniteAdeleRing NumberField
open scoped ENNReal

namespace TauCeti.Examples

variable (K : Type*) [Field K] [NumberField K]

/-- For a nonzero ideal `𝔞` of `𝓞 K`, the closure of `𝔞` in the integral finite adeles has
measure `(Ideal.absNorm 𝔞)⁻¹` for the Haar measure giving them mass one. -/
example {𝔞 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) :
    addHaarMeasure (integralAdelesPositiveCompacts (𝓞 K) K)
        (((↑) : integralAdeles (𝓞 K) K → FiniteAdeleRing (𝓞 K) K) ''
          (completedIdeal K 𝔞 : Set (integralAdeles (𝓞 K) K))) =
      (Ideal.absNorm 𝔞 : ℝ≥0∞)⁻¹ := by
  have := Ring.HasFiniteQuotients.finiteQuotient h𝔞
  rw [Ideal.absNorm_eq_natCard]
  exact addHaarMeasure_image_completedIdeal h𝔞

/-- The normalized Haar measure on the finite adeles is not a finite measure. -/
example : addHaarMeasure (integralAdelesPositiveCompacts (𝓞 K) K) Set.univ = ∞ :=
  addHaar_univ_eq_top _

end TauCeti.Examples
