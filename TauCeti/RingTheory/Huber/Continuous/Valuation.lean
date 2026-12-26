/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Valuation.Continuous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of a valuation on a Huber ring

On a Huber ring the neighbourhood filter of $`0` has a concrete basis — the images of the powers
$`I^n` of an ideal of definition ({name}`TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero`).
Continuity of a valuation, which is openness of the sets $`\{a \mid v(a) < v(b)\}`, can therefore be
tested against that basis instead of against the topology: *$`v` is continuous exactly when each of
those sets swallows some $`I^n`.*

That replaces a quantifier over open sets by one over a single natural number, and it is the
form Wedhorn's §7.2 arguments actually use — his proof of Theorem 7.10 produces continuity by
exhibiting, for a given $`\gamma`, an $`n` with $`v < \gamma` on $`I^{n+1}`.

## The codomain is a monoid, so {name}`Valuation.ltAddSubgroup` is unavailable

Mathlib's {name}`Valuation.ltAddSubgroup` packages a sublevel set as an additive subgroup, but it is
indexed by $`\Gamma_0^x` and so forces a {name}`LinearOrderedCommGroupWithZero` codomain.
{name (full := Valuation.IsContinuous)}`IsContinuous` is stated over a
{name}`LinearOrderedCommMonoidWithZero`, matching Mathlib's {name}`Valuation`, and this criterion is
stated over one too — the strict triangle inequality needs no inverses. The subgroup used is
therefore
{name (scope := "TauCeti.RingTheory.Valuation.LtAddSubgroup")}`Valuation.ltAddSubgroupOfNeZero`, the
analogue of Mathlib's construction at the weaker codomain, rather than Mathlib's own.

The criterion is the instance, for the ideal-of-definition basis, of the general test against a
basis of neighbourhoods of $`0` ({name}`Valuation.isContinuous_iff_of_hasBasis_nhds_zero`). Only
separate continuity of addition is required on the domain: a subgroup that is a neighbourhood of
$`0` is open because translation by each fixed element is continuous. No continuity of
multiplication or joint continuity of addition is used.

## Main results

* {forward}`TauCeti.Huber.PairOfDefinition.isContinuous_iff_forall_exists_idealImage_subset` : the
  criterion, in both directions.

## References

* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, Proposition and Definition 6.1, and §7.2.
* AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
  [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], the file SpvAITopology.lean in the
  directory projects/AdicSpaces/Adic spaces, was consulted. It names the source's lemma on openness
  of the images of ideal powers and the source's lemma deriving continuity from ideal powers lying
  in the sublevel sets as consumers of exactly this criterion, which is what fixed its
  downstream-facing shape, but does not state the criterion itself and leaves the surrounding
  Wedhorn 7.10 sub-leaves incomplete.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

namespace TauCeti.Huber.PairOfDefinition

open Set Topology TauCeti

variable {A : Type*} [CommRing A] [TopologicalSpace A] [SeparatelyContinuousAdd A]
  {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]

/-- *Continuity, tested against the ideal-of-definition basis.* A valuation on a Huber ring is
continuous exactly when every set $`\{a \mid v(a) < v(b)\}` contains the image of some power $`I^n`
of an ideal of definition.

The $`b` with $`v(b) = 0` are excluded because {lean}`{a | v a < 0}` is empty, hence not a subgroup;
{name}`Valuation.isContinuous_iff_forall_ne_zero` shows they cost nothing. Only separate continuity
of addition is needed, to translate the neighbourhood of zero throughout the sublevel subgroup; this
is {name}`Valuation.isContinuous_iff_of_hasBasis_nhds_zero` for the basis
{name}`TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero`. -/
theorem isContinuous_iff_forall_exists_idealImage_subset (P : PairOfDefinition A)
    (v : Valuation A Γ₀) :
    v.IsContinuous ↔
      ∀ b : A, v b ≠ 0 → ∃ n : ℕ, (P.idealImage n : Set A) ⊆ {a : A | v a < v b} := by
  simp only [Valuation.isContinuous_iff_of_hasBasis_nhds_zero P.hasBasis_nhds_zero, true_and]

end TauCeti.Huber.PairOfDefinition
