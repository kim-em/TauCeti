/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Counting.Morley
public import TauCeti.ModelTheory.RelationalConfiguration.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Countable model classes from thinness and smoothness

In a countable relational vocabulary, a countable-branching infinitary sentence $`\varphi` has
countably many models on $`\mathbb{N}` up to isomorphism if and only if $`\varphi` is thin on
$`\mathbb{N}` ({name}`TauCeti.IsThinOnNatModels`) and restricted isomorphism on its models on
$`\mathbb{N}` ($`\operatorname{isoSetoidOn}(\mathbb{N}, \varphi)`) is smooth
({forward (full := TauCeti.countable_quotient_isoSetoidOn_nat_iff_isThinOnNatModels_and_isSmooth)}`countable_quotient_isoSetoidOn_nat_iff_isThinOnNatModels_and_isSmooth`).

## Main results

* {forward}`TauCeti.countable_quotient_isoSetoidOn_nat_iff_isThinOnNatModels_and_isSmooth`: a
  countable-branching sentence has countably many models on $`\mathbb{N}` up to isomorphism iff it
  is thin on $`\mathbb{N}` and has smooth isomorphism.

## References

* J. H. Silver, *Counting the number of equivalence classes of Borel and coanalytic equivalence
  relations*, Annals of Mathematical Logic 18 (1980), 1–28.
* S. Gao, _Invariant Descriptive Set Theory_, Chapman & Hall/CRC, 2009, Chapters 5 and 11.
-/

public section

universe u v uκ

open FirstOrder FirstOrder.Language

namespace TauCeti

open RelationalConfiguration

/-- An infinitary sentence {lean}`φ` with countable branching has countably many models on
$`\mathbb{N}` up to isomorphism if and only if {lean}`φ` is thin on $`\mathbb{N}` and
{lean}`isoSetoidOn ℕ φ` is smooth. -/
theorem countable_quotient_isoSetoidOn_nat_iff_isThinOnNatModels_and_isSmooth
    {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
    {κ : Type uκ} [Countable κ] {φ : L.SentenceInf κ} :
    Countable (Quotient (isoSetoidOn ℕ φ)) ↔
      IsThinOnNatModels φ ∧ (isoSetoidOn ℕ φ).IsSmooth :=
  (countable_quotient_comap_isoSetoid_iff_isThinOn_and_isSmooth
    (measurableSet_modelsOf φ)).trans (and_congr_left' isThinOnNatModels_iff_isThinOn.symm)

end TauCeti
