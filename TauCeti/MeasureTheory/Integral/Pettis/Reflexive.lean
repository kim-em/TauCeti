/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weakly integrable functions with values in a reflexive space are Pettis integrable

Let $`X` be a normed space over $`\mathbb{k}`, for instance $`\mathbb{R}` or $`\mathbb{C}`, and let
$`f : S \to X` be *weakly integrable* ({name}`TauCeti.WeaklyIntegrable`): every scalar test
$`s \mapsto x'(f(s))`, for $`x'` in the dual $`X^{\star}`, is integrable. For each set $`A`, the
scalar integrals $`x' \mapsto \int_{A} x'(f(s)) \, d\mu(s)` form a linear functional on
$`X^{\star}`. By Dunford's lemma this functional is bounded, so it lies in the bidual
$`X^{\star\star}`: the scalar-evaluation map $`x' \mapsto [x' \circ f]` from $`X^{\star}` to
$`L^1(\mu)` is bounded by the closed graph theorem, and integration is a bounded functional on
$`L^1(\mu)` ({name}`ContinuousLinearMap.exists_apply_eq_integral`). This bidual element is the
Dunford integral of $`f` over $`A`, and $`f` is Pettis integrable ({name}`TauCeti.PettisIntegrable`)
when, for every measurable $`A`, it is represented by a vector of $`X`.

When $`X` is reflexive, that is, when the canonical embedding $`X \to X^{\star\star}` is onto, every
element of the bidual is represented by a vector. Hence a weakly integrable function with values in
a reflexive space has a weak integral in $`X`
({forward}`TauCeti.exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual`),
also for complete scalar fields other than $`\mathbb{R}` and $`\mathbb{C}`. Applied to each
restriction of the measure, this shows that over $`\mathbb{R}` or $`\mathbb{C}` every weakly
integrable function with values in a reflexive space is Pettis integrable
({forward}`TauCeti.pettisIntegrable_of_surjective_inclusionInDoubleDual`). No measurability of $`f`
and no σ-finiteness of $`\mu` is required.

Reflexivity cannot be dropped: without it the Dunford integral can lie outside $`X`. For instance,
for $`X = c_0`, Lebesgue measure on $`[0, 1]` and $`f t = (n 𝟙_{(0, 1/n)}(t))_n`, every scalar test
is integrable, but the Dunford integral over $`[0, 1]` is the constant sequence $`(1, 1, \ldots)`,
which is not in $`c_0`.

## Main results

* {forward}`TauCeti.exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual`:
  a weakly integrable function into a reflexive space has a weak integral in $`X`.
* {forward}`TauCeti.pettisIntegrable_of_surjective_inclusionInDoubleDual`: over $`\mathbb{R}` or
  $`\mathbb{C}`, a weakly integrable function into a reflexive space is Pettis integrable.

## References

* J. Diestel and J. J. Uhl, Jr., _Vector Measures_, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter II, §3 (Dunford's lemma and the Pettis integral).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, §1.2.c.
-/

public section

open MeasureTheory NormedSpace

namespace TauCeti

section NontriviallyNormedField

variable {𝕜 S X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedSpace ℝ 𝕜]
  [SMulCommClass ℝ 𝕜 𝕜] {mS : MeasurableSpace S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- *Weak integrals in reflexive spaces.* If {lean}`X` is reflexive, every weakly integrable
function $`f : S \to X` has a weak integral in {lean}`X`: a vector $`x` with
$`x'(x) = \int x'(f(s)) \, d\mu(s)` for every $`x' \in X^{\star}`. The measure is arbitrary and
{lean}`f` need not be measurable. -/
theorem exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual
    {μ : Measure S} (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) {f : S → X}
    (hf : WeaklyIntegrable 𝕜 f μ) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, x' (f s) ∂μ := by
  -- Dunford's lemma: `x' ↦ ∫ s, x' (f s) ∂μ` is a bounded functional on `X⋆`, which reflexivity
  -- represents by a vector of `X`.
  obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_apply_eq_integral
    (F := fun s ↦ inclusionInDoubleDual 𝕜 X (f s)) fun x' ↦ by
      simpa only [dual_def] using hf.integrable_apply x'
  obtain ⟨x, rfl⟩ := hX A
  exact ⟨x, fun x' ↦ by simpa only [dual_def] using hA x'⟩

end NontriviallyNormedField

section RCLike

variable {𝕜 S X : Type*} [RCLike 𝕜] {mS : MeasurableSpace S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- *Pettis integrability in reflexive spaces.* If {lean}`X` is a reflexive normed space over
$`\mathbb{R}` or $`\mathbb{C}`, every weakly integrable function $`f : S \to X` is Pettis
integrable. The measure is arbitrary and {lean}`f` need not be measurable. -/
theorem pettisIntegrable_of_surjective_inclusionInDoubleDual {μ : Measure S}
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) {f : S → X}
    (hf : WeaklyIntegrable 𝕜 f μ) : PettisIntegrable 𝕜 f μ :=
  pettisIntegrable_iff.2 ⟨hf, fun A _ ↦
    exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual hX
      (hf.restrict A)⟩

end RCLike

end TauCeti
