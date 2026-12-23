/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.PosDef
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Characteristic functions as positive-definite functions

This file connects the quadratic-form positivity calculation for characteristic functions to
Tau Ceti's generic positive-definite-function predicate. If the involution on an additive group is
negation, then Mathlib's characteristic function $`\operatorname{charFun}(\mu)` of a measure is
{name}`TauCeti.IsPositiveDefinite`.

Together with {name}`TauCeti.continuous_charFun_of_opensMeasurableSpace`, this shows that the
characteristic function of every measure on a real inner product space with an
{name}`OpensMeasurableSpace` instance on $`E` is continuous and positive definite, the easy
direction of Bochner's theorem.

## Main declarations

* {forward}`TauCeti.charFun_isPositiveDefinite_of_star_eq_neg`: $`\operatorname{charFun}(\mu)` is
  positive definite for any explicit $`\operatorname{star} = -` involution.
* {forward}`TauCeti.continuous_charFun_and_isPositiveDefinite_of_star_eq_neg`: the paired continuity
  and positive-definiteness package.
* {forward}`TauCeti.isPositiveDefiniteSub_charFun`: $`\operatorname{charFun}(\mu)` is positive
  definite in the subtraction form {name}`TauCeti.IsPositiveDefiniteSub`, with no choice of
  involution.
-/

public section

open MeasureTheory

namespace TauCeti

open scoped ComplexOrder

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

/-- The characteristic function of a measure is positive definite for any additive-group
involution that is explicitly negation. This is the generic-predicate form of
{name}`charFun_sum_mul_conj_nonneg`, using
$`F(v_i + \operatorname{star}(v_j)) = \operatorname{charFun}(\mu, v_i - v_j)`. -/
theorem charFun_isPositiveDefinite_of_star_eq_neg [StarAddMonoid E] (hstar : ∀ x : E, star x = -x) :
    IsPositiveDefinite (MeasureTheory.charFun μ) := by
  intro n c v
  refine le_of_le_of_eq (charFun_sum_mul_conj_nonneg (μ := μ) Finset.univ c v) ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [hstar, sub_eq_add_neg]

/-- The characteristic function of a measure is positive definite in the subtraction form:
$`\sum_i \sum_j c_i \overline{c_j} \operatorname{charFun}(\mu)(v_i - v_j)` is nonnegative. -/
theorem isPositiveDefiniteSub_charFun : IsPositiveDefiniteSub (MeasureTheory.charFun μ) :=
  isPositiveDefiniteSub_iff_posSemidef.mpr posSemidef_charFun

/-- The characteristic function of a measure on a real inner product space is continuous and
positive definite, provided the chosen involution is negation. This is the forward bridge toward
Bochner's theorem in the language of {name}`TauCeti.IsPositiveDefinite`. For a measure that is not
finite, {lean}`charFun μ` vanishes. -/
theorem continuous_charFun_and_isPositiveDefinite_of_star_eq_neg [StarAddMonoid E]
    (hstar : ∀ x : E, star x = -x) :
    Continuous (MeasureTheory.charFun μ) ∧ IsPositiveDefinite (MeasureTheory.charFun μ) :=
  ⟨continuous_charFun_of_opensMeasurableSpace, charFun_isPositiveDefinite_of_star_eq_neg hstar⟩

end Seminormed

end TauCeti
