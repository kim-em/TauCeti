/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.BrownianMotion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Canonical pre-Brownian measure on product path space

Combines {name}`ProbabilityTheory.BrownianReal.projectiveFamily` with
{name}`MeasureTheory.projectiveLimit` to define
{forward}`TauCeti.Probability.brownianProjectiveLimit` on $`\mathbb{R}\ge0 \to \mathbb{R}` (product
$`\sigma`-algebra), where coordinate evaluation is {name}`ProbabilityTheory.IsPreBrownianReal`.

## References

* I. Karatzas, S. E. Shreve, _Brownian Motion and Stochastic Calculus_, Springer, 1991, §2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal

namespace TauCeti.Probability

/-- Kolmogorov projective limit of {name}`BrownianReal.projectiveFamily` on
$`\mathbb{R}\ge0 \to \mathbb{R}`. -/
def brownianProjectiveLimit : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit projectiveFamily isProjectiveMeasureFamily_projectiveFamily

/-- {name}`brownianProjectiveLimit` is a probability measure on $`\mathbb{R}\ge0 \to \mathbb{R}`. -/
instance isProbabilityMeasure_brownianProjectiveLimit :
    IsProbabilityMeasure brownianProjectiveLimit := by
  unfold brownianProjectiveLimit; infer_instance

/-- {name}`brownianProjectiveLimit` is the projective limit of
{name}`BrownianReal.projectiveFamily`. -/
theorem isProjectiveLimit_brownianProjectiveLimit :
    IsProjectiveLimit brownianProjectiveLimit projectiveFamily :=
  isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily

/-- Uniqueness of {name}`brownianProjectiveLimit` as projective limit of {name}`projectiveFamily`.
-/
theorem isProjectiveLimit_projectiveFamily_iff {μ : Measure (ℝ≥0 → ℝ)} :
    IsProjectiveLimit μ projectiveFamily ↔ μ = brownianProjectiveLimit :=
  ⟨fun h ↦ h.unique isProjectiveLimit_brownianProjectiveLimit,
    fun h ↦ h ▸ isProjectiveLimit_brownianProjectiveLimit⟩

/-- Under {name}`brownianProjectiveLimit`, evaluation $`(t, \omega) \mapsto \omega t` is a scalar
pre-Brownian motion. -/
theorem isPreBrownianReal_eval_brownianProjectiveLimit :
    IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) brownianProjectiveLimit :=
  ⟨fun I ↦ ⟨(Finset.measurable_restrict I).aemeasurable,
    isProjectiveLimit_brownianProjectiveLimit I⟩⟩

/-- Evaluation $`(t, \omega) \mapsto \omega t` is {name}`IsPreBrownianReal` under {lean}`μ` iff
{lean}`μ = brownianProjectiveLimit`. -/
theorem isPreBrownianReal_eval_iff {μ : Measure (ℝ≥0 → ℝ)} :
    IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) μ ↔ μ = brownianProjectiveLimit :=
  ⟨fun h ↦ isProjectiveLimit_projectiveFamily_iff.mp fun I ↦ (h.hasLaw I).map_eq,
    fun h ↦ h ▸ isPreBrownianReal_eval_brownianProjectiveLimit⟩

/-- {lean}`X` has path law {name}`brownianProjectiveLimit` iff {lean}`IsPreBrownianReal X P` and
a.e. measurable. -/
theorem hasLaw_brownianProjectiveLimit_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} : HasLaw (fun ω t ↦ X t ω) brownianProjectiveLimit P ↔
      IsPreBrownianReal X P ∧ AEMeasurable (fun ω t ↦ X t ω) P :=
  ⟨fun h ↦ ⟨⟨fun I ↦ (isPreBrownianReal_eval_brownianProjectiveLimit.hasLaw I).fun_comp h⟩,
      h.aemeasurable⟩,
    fun ⟨hX, hm⟩ ↦ ⟨hm, isProjectiveLimit_projectiveFamily_iff.mp fun I ↦ by
      rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hm]
      exact (hX.hasLaw I).map_eq⟩⟩

end TauCeti.Probability
