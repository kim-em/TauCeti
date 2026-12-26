/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.ProbabilityMeasure
public import TauCeti.Probability.Process.Tail.Basic
public import Mathlib.Probability.Kernel.CondDistrib
import scripts.DocRoles

set_option doc.verso true

/-!
# Tail-conditioned laws of a process

For a process $`X : \mathbb{N} \to \Omega \to \alpha` valued in a standard Borel space $`\alpha`,
{forward (full := TauCeti.Probability.tailConditionalMeasure)}`tailConditionalMeasure`
$`\mu\ X\ \omega` is Mathlib's
{name (full := ProbabilityTheory.condDistrib)}`condDistrib` construction for $`X(0)`, conditioning
on $`\operatorname{tailProcess}(X)` via the identity map. When $`X(0)` is measurable and
$`\operatorname{tailProcess}(X)` is contained in the ambient measurable space, it represents the
conditional law of the initial coordinate $`X(0)` given the process tail σ-algebra:

$$`\operatorname{tailConditionalMeasure}\ \mu\ X\ \omega = \operatorname{condDistrib}\ (X\ 0)\ \mathrm{id}\ \mu\ \omega`

(conditioning on $`\operatorname{tailProcess}(X)`).

Because it lives over the *value* space $`\alpha`, it needs only
{name}`StandardBorelSpace` on $`\alpha` (and {forward_lean}`[Nonempty α]`); the sample
space $`\Omega` is an arbitrary measurable space.

No symmetry assumption is needed for this construction. It becomes a directing
measure when a separate theorem establishes that the coordinates are conditionally i.i.d. with
this law. The construction alone does not assert that it is the conditional law of any coordinate
other than $`X(0)`.

Conditioning on a different σ-algebra gives a different construction: see
{module -checked}`TauCeti.Probability.Process.PathLaw.InvariantConditionalLaw` for the
shift-invariant one. Agreement of these conditional laws under suitable hypotheses is a separate
theorem.

This file records the basic theory: it is a probability measure
({forward (full := TauCeti.Probability.isProbabilityMeasure_tailConditionalMeasure)}`isProbabilityMeasure_tailConditionalMeasure`),
its set evaluations are $`\operatorname{tailProcess}(X)`-measurable
({forward (full := TauCeti.Probability.measurable_tailProcess_tailConditionalMeasure_coe)}`measurable_tailProcess_tailConditionalMeasure_coe`,
with the ambient corollary
{forward (full := TauCeti.Probability.measurable_tailConditionalMeasure_coe)}`measurable_tailConditionalMeasure_coe`),
and, when $`X(0)` is measurable and the tail is contained in the ambient measurable space, it is the
conditional law of $`X(0)` given the tail
({forward (full := TauCeti.Probability.tailConditionalMeasure_ae_eq_condExp)}`tailConditionalMeasure_ae_eq_condExp`).
It is also bundled as the
{name (full := MeasureTheory.ProbabilityMeasure)}`ProbabilityMeasure`-valued
{forward (full := TauCeti.Probability.tailConditionalProbabilityMeasure)}`tailConditionalProbabilityMeasure`,
measurable at the $`\operatorname{tailProcess}(X)` level
({forward (full := TauCeti.Probability.measurable_tailProcess_tailConditionalProbabilityMeasure)}`measurable_tailProcess_tailConditionalProbabilityMeasure`,
with the ambient corollary
{forward (full := TauCeti.Probability.measurable_tailConditionalProbabilityMeasure)}`measurable_tailConditionalProbabilityMeasure`).
Integration of finite products of its evaluations lives in
{module -checked}`TauCeti.Probability.Process.Tail.ConditionalLaw.Integral`.

Adapted from [cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability) (the
file DeFinetti/ViaMartingale/DirectingMeasure.lean, pin
[e0532e59ceff23edab44dda9ab0655debbc9cc22](https://github.com/cameronfreer/exchangeability/commit/e0532e59ceff23edab44dda9ab0655debbc9cc22));
that version conditions over $`\Omega` (needing {name}`StandardBorelSpace` on
$`\Omega`), here strengthened to the value-space formulation over Mathlib's
{name (full := ProbabilityTheory.condDistrib)}`condDistrib` and the Tau Ceti
{name (full := TauCeti.Probability.tailProcess)}`tailProcess` API.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]

/-- Mathlib's {name}`condDistrib` construction for {lean}`X 0`, conditioning on
{lean}`tailProcess X` via the identity map. It represents the conditional law of the initial
coordinate {lean}`X 0` given the process tail σ-algebra when {lean}`X 0` is measurable and
{lean}`tailProcess X` is contained in the ambient measurable space. It lives over the value space
{lean}`α`, so it needs {lean}`α` standard Borel, not {lean}`Ω`. -/
-- `tailConditionalMeasure` is intentionally opaque (no `@[expose]`): downstream code uses the
-- characteristic lemmas below (probability measure, `tailProcess`-measurability,
-- `tailConditionalMeasure_ae_eq_condExp`) rather than the definition body. A public `rfl`-unfold
-- lemma is incompatible with hiding the body (an exported unfold would require `@[expose]`), so the
-- characteristic API takes its place.
def tailConditionalMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → α) (ω : Ω) :
    Measure α :=
  @condDistrib Ω Ω α _ _ _ _ (tailProcess X) (X 0) id μ _ ω

/-- The tail-conditioned law is a probability measure: the regular conditional distribution is a
Markov kernel. -/
instance isProbabilityMeasure_tailConditionalMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} {ω : Ω} : IsProbabilityMeasure (tailConditionalMeasure μ X ω) := by
  rw [tailConditionalMeasure]
  infer_instance

/-- The characteristic measurability of the tail-conditioned law: each set-evaluation
{lean}`fun ω ↦ tailConditionalMeasure μ X ω B` is *{lean}`tailProcess X`-measurable* (it is a
coordinate of the conditional-distribution kernel conditioning on {lean}`tailProcess X`). -/
theorem measurable_tailProcess_tailConditionalMeasure_coe {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} {B : Set α} (hB : MeasurableSet B) :
    Measurable[tailProcess X] fun ω => tailConditionalMeasure μ X ω B := by
  have h := measurable_condDistrib (μ := μ) (Y := X 0) (X := (id : Ω → Ω))
    (mβ := tailProcess X) hB
  rwa [MeasurableSpace.comap_id] at h

/-- Ambient-measurability of the set-evaluation, a corollary of the {name}`tailProcess`-measurable
form via {lean}`hTail : tailProcess X ≤ ‹MeasurableSpace Ω›`. -/
@[fun_prop]
theorem measurable_tailConditionalMeasure_coe {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hTail : tailProcess X ≤ (inferInstance : MeasurableSpace Ω)) {B : Set α}
    (hB : MeasurableSet B) : Measurable fun ω => tailConditionalMeasure μ X ω B :=
  (measurable_tailProcess_tailConditionalMeasure_coe hB).mono hTail le_rfl

/-- The tail-conditioned law is the *conditional law of the initial coordinate* {lean}`X 0` given
the tail σ-algebra: for measurable {lean}`B`, the real evaluation
{lean}`fun ω ↦ tailConditionalMeasure μ X ω B` is a version of the conditional expectation of
$`𝟙_B \circ X 0` given {lean}`tailProcess X`. -/
theorem tailConditionalMeasure_ae_eq_condExp {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hTail : tailProcess X ≤ (inferInstance : MeasurableSpace Ω)) (hX0 : Measurable (X 0))
    {B : Set α} (hB : MeasurableSet B) :
    (fun ω => (tailConditionalMeasure μ X ω).real B)
      =ᵐ[μ] μ[Set.indicator B (fun _ => (1 : ℝ)) ∘ X 0 | tailProcess X] := by
  have hid : @Measurable Ω Ω _ (tailProcess X) id := measurable_id'' hTail
  have hcomp : ((X 0) ⁻¹' B).indicator (fun _ => (1 : ℝ))
      = Set.indicator B (fun _ => (1 : ℝ)) ∘ X 0 := by
    funext y
    by_cases h : X 0 y ∈ B <;> simp [Set.mem_preimage, h]
  have h := condDistrib_ae_eq_condExp (μ := μ) (Y := X 0) (X := (id : Ω → Ω)) hid hX0 hB
  rw [MeasurableSpace.comap_id, hcomp] at h
  exact h

/-- The tail-conditioned law bundled as a {name}`ProbabilityMeasure`-valued map. -/
def tailConditionalProbabilityMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → α) (ω : Ω) :
    ProbabilityMeasure α :=
  Kernel.probabilityMeasure (mβ := tailProcess X)
    (@condDistrib Ω Ω α _ _ _ _ (tailProcess X) (X 0) id μ _) ω

/-- The underlying measure of the bundled tail-conditioned law is
{lean}`tailConditionalMeasure μ X ω`. -/
@[simp]
theorem tailConditionalProbabilityMeasure_toMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} (ω : Ω) :
    (tailConditionalProbabilityMeasure μ X ω : Measure α) = tailConditionalMeasure μ X ω := by
  simp only [tailConditionalProbabilityMeasure, Kernel.probabilityMeasure_toMeasure,
    tailConditionalMeasure]

/-- The bundled tail-conditioned law is *{lean}`tailProcess X`-measurable* into
{lean}`ProbabilityMeasure α`. -/
theorem measurable_tailProcess_tailConditionalProbabilityMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} : Measurable[tailProcess X] (tailConditionalProbabilityMeasure μ X) :=
  Kernel.measurable_probabilityMeasure (mβ := tailProcess X)
    (@condDistrib Ω Ω α _ _ _ _ (tailProcess X) (X 0) id μ _)

/-- The bundled tail-conditioned law is ambient-measurable whenever the process tail is contained
in the ambient measurable space. -/
@[fun_prop]
theorem measurable_tailConditionalProbabilityMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α}
    (hTail : tailProcess X ≤ (inferInstance : MeasurableSpace Ω)) :
    Measurable (tailConditionalProbabilityMeasure μ X) :=
  measurable_tailProcess_tailConditionalProbabilityMeasure.mono hTail le_rfl

end Probability

end TauCeti
