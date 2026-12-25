/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Integral.Marginal
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import scripts.DocRoles

set_option doc.verso true

/-!
# Measurability of marginals for the coordinates they keep

Mathlib's marginal $`\int\cdots\int^{-}_{s} f \, \partial\mu` ({name}`MeasureTheory.lmarginal`)
integrates a function on a product $`\prod_{i} X(i)` over the coordinates in a finite set $`s`,
giving a function that does not depend on those coordinates ({name}`MeasureTheory.lmarginal_congr`).
Mathlib proves it measurable for the product σ-algebra ({name}`Measurable.lmarginal`). This file
proves the stronger statement that it is measurable for the σ-algebra
$`\operatorname{cylinderEvents}(s^c)` of the coordinates off $`s`
({forward}`Measurable.lmarginal_cylinderEvents`), the form needed when the marginal is a kernel in
the coordinates off $`s`, as for the finite-volume Gibbs distributions of statistical mechanics.
-/

public section

open MeasureTheory TauCeti.MeasureTheory
open scoped ENNReal

variable {δ : Type*} {X : δ → Type*} [∀ i, MeasurableSpace (X i)] [DecidableEq δ]

/-- The marginal {lean}`∫⋯∫⁻_s, f ∂μ` of a measurable function is measurable for the σ-algebra of
the coordinates off {lean}`s`. -/
theorem Measurable.lmarginal_cylinderEvents {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f)
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (s : Finset δ) :
    Measurable[cylinderEvents (s : Set δ)ᶜ] (∫⋯∫⁻_s, f ∂μ) :=
  @Measurable.lintegral_prod_right' (∀ i, X i) (∀ i : s, X i) (cylinderEvents (s : Set δ)ᶜ) _ _
    _ (fun p ↦ f (Function.updateFinset p.1 s p.2))
    (hf.comp (measurable_updateFinset_prod_cylinderEvents s))
