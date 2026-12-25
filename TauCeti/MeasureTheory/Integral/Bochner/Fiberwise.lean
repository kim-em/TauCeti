/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.InfiniteSum.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fiberwise Bochner integration of infinite sums

Applying {name}`TauCeti.hasSum_integral_of_dominated_partialSums` to the fiber sums
$`a \mapsto \sum_{i \in \chi^{-1}(\{a\})} K(i, x)` of an a.e. summable family
$`K : \iota \to X \to E` along a classifying map $`\chi : \iota \to \alpha` yields the fiberwise
decomposition of a Bochner integral $`\int \sum_{i} K(i, x) \, d\mu(x)` into
$`\int \sum_{i \in \chi^{-1}(\{a\})} K(i, x) \, d\mu(x)` (for instance, grouping rational elements
$`\gamma` of an algebraic group by their characteristic polynomial).

## Main results

* {forward}`MeasureTheory.integral_tsum_preimage_fiberwise`: decomposition of the Bochner integral
  of the infinite sum over the indices in {forward_lean}`χ ⁻¹' F`
  ({forward_lean (ns := MeasureTheory)}`(F : Finset α)`) into the finite sum of fiber integrals.
* {forward}`MeasureTheory.hasSum_integral_tsum_fiberwise`: on an arbitrary measure space $`(X, \mu)`
  with a countable target $`\alpha` and a real Banach space $`E`, if $`i \mapsto K i x` is a.e.
  summable, each fiber sum is a.e. strongly measurable, and the finite partial sums over
  {forward_lean (ns := MeasureTheory)}`(F : Finset α)` are uniformly dominated a.e. by an integrable
  function $`g : X \to \mathbb{R}`, then
  $`\operatorname{HasSum}\left(a \mapsto \int \sum_{i \in \chi^{-1}(\{a\})} K(i, x) \, d\mu(x), \int \sum_{i} K(i, x) \, d\mu(x)\right)`.

## Provenance

Adapted from the source's lemma geometricSide\_coe\_finset and the source's lemma
hasSum\_geometricSide in
[src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean][ReduciblePolynomials] of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized from adelic unitary groups and characteristic polynomials to an arbitrary
classifying map $`\chi : \iota \to \alpha`, arbitrary measure space $`(X, \mu)` with integrable
dominating bound, and arbitrary real normed / Banach space $`E`.

[ReduciblePolynomials]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Filter Topology

namespace MeasureTheory

section Bochner

variable {ι α X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace X] {μ : Measure X}

/-- For a finite set {lean}`F : Finset α`, when each fiber $`i \in \chi^{-1}(\{a\}) \mapsto K(i, x)`
is a.e. summable and each fiber sum $`x \mapsto \sum_{i \in \chi^{-1}(\{a\})} K(i, x)` is integrable
for $`a \in F`, the integral {lean}`∫ x, ∑' i : χ ⁻¹' (F : Set α), K i x ∂μ` of the sum over the
indices in {lean}`χ ⁻¹' F` equals the sum over $`a \in F` of the fiber integrals. -/
theorem integral_tsum_preimage_fiberwise {χ : ι → α} {K : ι → X → E} (F : Finset α)
    (hs : ∀ᵐ x ∂μ, ∀ a ∈ F, Summable fun i : χ ⁻¹' {a} ↦ K i x)
    (hint : ∀ a ∈ F, Integrable (fun x ↦ ∑' i : χ ⁻¹' {a}, K i x) μ) :
    ∫ x, ∑' i : χ ⁻¹' (F : Set α), K i x ∂μ = ∑ a ∈ F, ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ := by
  rw [← integral_finsetSum F hint]
  refine integral_congr_ae ?_
  filter_upwards [hs] with x hx
  exact F.tsum_preimage_fiberwise (f := fun i ↦ K i x) hx

/-- *Fiberwise decomposition of a Bochner integral of an infinite sum.* On a measure space
$`(X, \mu)` with a countable target {lean}`α` and a real Banach space {lean}`E`, if
$`i \mapsto K i x` is a.e. summable, each fiber sum
$`x \mapsto \sum_{i \in \chi^{-1}(\{a\})} K(i, x)` is a.e. strongly measurable, and the finite
partial sums $`x \mapsto \sum_{a \in F} \sum_{i \in \chi^{-1}(\{a\})} K(i, x)` are uniformly
dominated a.e. by an integrable function $`g : X \to \mathbb{R}`, then the fiber integrals
{lean}`fun a : α ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ` sum to {lean}`∫ x, ∑' i, K i x ∂μ`. -/
theorem hasSum_integral_tsum_fiberwise [CompleteSpace E] [Countable α] {χ : ι → α} {K : ι → X → E}
    (hs : ∀ᵐ x ∂μ, Summable fun i ↦ K i x)
    (hmeas : ∀ a : α, AEStronglyMeasurable (fun x ↦ ∑' i : χ ⁻¹' {a}, K i x) μ)
    {g : X → ℝ} (hg : Integrable g μ)
    (hbound : ∀ F : Finset α, ∀ᵐ x ∂μ, ‖∑ a ∈ F, ∑' i : χ ⁻¹' {a}, K i x‖ ≤ g x) :
    HasSum (fun a : α ↦ ∫ x, ∑' i : χ ⁻¹' {a}, K i x ∂μ) (∫ x, ∑' i, K i x ∂μ) :=
  TauCeti.hasSum_integral_of_dominated_partialSums hmeas hg hbound <| by
    filter_upwards [hs] with x hx
    exact hx.hasSum.tsum_fiberwise χ

end Bochner

end MeasureTheory
