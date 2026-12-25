/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Group.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# Point reflections of $`L^p`

Let $`\mu` be a left- and negation-invariant measure on a commutative additive group $`E`, and let
$`g \in E` be such that the point reflection $`x \mapsto g - x` maps a set $`t` onto a set $`s`,
that is, $`g - x \in s \leftrightarrow x \in t`. It carries the restriction of $`\mu` to $`t` to its
restriction to $`s` ({name}`MeasureTheory.Measure.measurePreserving_sub_left_restrict`), so
precomposition with it is a linear isometric equivalence $`L^p(s, F) \simeq L^p(t, F)`. Since the
reflection is an involution, it also maps $`s` onto $`t` ({name}`TauCeti.sub_mem_iff_symm`), and the
equivalence for that pair is the inverse.

For $`s = t` this is a linear isometric involution of $`L^p(s, F)`. For two different sets, such as
the half-lines $`s = (a, \infty)` and $`t = (-\infty, g - a)` of the real line, it compares
functions on a set with functions on its reflection.

## Main declarations

* {forward}`MeasureTheory.Measure.reflectLp`: the point reflection $`f \mapsto f (g - \cdot)` from
  $`L^p(s, F)` to $`L^p(t, F)`, as a linear isometric equivalence.
* {forward}`MeasureTheory.Measure.coeFn_reflectLp`: the reflection is almost everywhere
  precomposition by $`x \mapsto g - x`.
* {forward}`MeasureTheory.Measure.reflectLp_reflectLp`,
  {forward}`MeasureTheory.Measure.reflectLp_symm`: the reflection from $`L^p(t, F)` back to
  $`L^p(s, F)` is its inverse.
* {forward}`MeasureTheory.Measure.negLp`: the reflection $`f \mapsto f (-\cdot)` of $`L^p(E, F)` for
  a negation-invariant measure on the whole space, an involution
  ({forward}`MeasureTheory.Measure.negLp_negLp`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E F : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] [MeasurableNeg E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddLeftInvariant]
  [μ.IsNegInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E} {s t : Set E}

variable (μ p g) in
/-- The point reflection $`f \mapsto f (g - \cdot)` from $`L^p(s, F)` to $`L^p(t, F)`, for a left-
and negation-invariant measure and sets with $`g - x \in s \leftrightarrow x \in t`, as a linear
isometric equivalence. Its inverse is the point reflection from $`L^p(t, F)` to $`L^p(s, F)`
({forward}`MeasureTheory.Measure.reflectLp_symm`). -/
def reflectLp (hs : ∀ x, g - x ∈ s ↔ x ∈ t) : Lp F p (μ.restrict s) ≃ₗᵢ[ℝ] Lp F p (μ.restrict t) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (μ.measurePreserving_sub_left_restrict g hs)
    (μ.measurePreserving_sub_left_restrict g (TauCeti.sub_mem_iff_symm hs))
    (.of_forall fun x ↦ sub_sub_cancel g x)

/-- The point reflection of an $`L^p` class is represented by the reflection of its
representative. -/
theorem coeFn_reflectLp (hs : ∀ x, g - x ∈ s ↔ x ∈ t) (f : Lp F p (μ.restrict s)) :
    reflectLp μ p g hs f =ᵐ[μ.restrict t] fun x ↦ f (g - x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- The inverse of the point reflection from $`L^p(s, F)` to $`L^p(t, F)` is the point reflection
from $`L^p(t, F)` to $`L^p(s, F)`. -/
@[simp]
theorem reflectLp_symm (hs : ∀ x, g - x ∈ s ↔ x ∈ t) :
    (reflectLp (F := F) μ p g hs).symm = reflectLp μ p g (TauCeti.sub_mem_iff_symm hs) :=
  Lp.compMeasurePreservingₗᵢEquiv_symm ℝ _ _ _ _ _ (.of_forall fun x ↦ sub_sub_cancel g x) .rfl

/-- Reflecting an $`L^p` class from {lean}`s` to {lean}`t` and back gives the class back. -/
@[simp]
theorem reflectLp_reflectLp (hs : ∀ x, g - x ∈ s ↔ x ∈ t) (f : Lp F p (μ.restrict s)) :
    reflectLp μ p g (TauCeti.sub_mem_iff_symm hs) (reflectLp μ p g hs f) = f := by
  simpa only [reflectLp_symm hs] using (reflectLp μ p g hs).symm_apply_apply f

section Neg

variable {E F : Type*} [MeasurableSpace E] [InvolutiveNeg E] [MeasurableNeg E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E) [μ.IsNegInvariant] (p : ℝ≥0∞)
  [Fact (1 ≤ p)]

/-- The reflection $`f \mapsto f (-\cdot)` of $`L^p(E, F)` for a negation-invariant measure
{lean}`μ` on the whole space, as a linear isometric equivalence. It is an involution
({forward}`MeasureTheory.Measure.negLp_symm`, {forward}`MeasureTheory.Measure.negLp_negLp`). -/
def negLp : Lp F p μ ≃ₗᵢ[ℝ] Lp F p μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (μ.measurePreserving_neg) (μ.measurePreserving_neg)
    (.of_forall fun x ↦ neg_neg x)

/-- The reflection of an $`L^p` class is precomposition with $`x \mapsto -x`. -/
theorem negLp_apply (f : Lp F p μ) :
    negLp μ p f = Lp.compMeasurePreserving Neg.neg μ.measurePreserving_neg f :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℝ _ _ _ f

/-- The reflection of an $`L^p` class is represented by the reflection of its representative. -/
theorem coeFn_negLp (f : Lp F p μ) : negLp μ p f =ᵐ[μ] fun x ↦ f (-x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- The reflection of $`L^p(E, F)` is its own inverse. -/
@[simp]
theorem negLp_symm : (negLp (F := F) μ p).symm = negLp μ p :=
  Lp.compMeasurePreservingₗᵢEquiv_symm ℝ _ _ _ _ _ (.of_forall fun x ↦ neg_neg x) .rfl

/-- Reflecting an $`L^p` class twice gives the class back. -/
@[simp]
theorem negLp_negLp (f : Lp F p μ) : negLp μ p (negLp μ p f) = f := by
  simpa only [negLp_symm] using (negLp μ p).symm_apply_apply f

end Neg

end MeasureTheory.Measure
