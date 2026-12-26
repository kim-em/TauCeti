/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Subquotients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The short exact sequence of an open subrepresentation

Let $`X` be a topological representation of a topological group $`G` and $`W \subseteq X` an
invariant submodule that is open in $`X`. The quotient $`X/W` is then discrete
({name}`TopRep.discreteTopology_quotient`, imported from the TopRep subquotients file), so every
set-theoretic section of $`X \to X/W` is continuous. Together with the inclusion $`W \to X` being an
embedding, this makes the short complex $`0 \to W \to X \to X/W \to 0`
({name}`TopRep.quotientShortComplex`) topologically short exact as soon as $`G` acts jointly
continuously on $`X`. When $`G` is moreover a locally compact topological group (for instance a
profinite group), continuous cohomology therefore has a long exact sequence for it
({name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.TopHomologySequence")}`CategoryTheory.ShortComplex.TopShortExact.delta`).

For example, let $`V` be a continuous $`\mathbb{Q}_p`-representation, viewed as a
$`\mathbb{Z}_p`-representation, and $`T \subseteq V` a $`G`-stable open $`\mathbb{Z}_p`-submodule
(such as a lattice). Then $`V/T` is discrete and $`0 \to T \to V \to V/T \to 0` is topologically
short exact.

## Main results

* {forward}`TopRep.topShortExact_quotientShortComplex`: for $`W` open and a jointly continuous
  action on $`X`, $`0 \to W \to X \to X/W \to 0` is topologically short exact.
-/

public section

open CategoryTheory Topology

namespace TopRep

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G]

/-- *Open subrepresentations give topologically short exact sequences.* If {lean}`W` is open in
{lean}`X` and {lean}`G` acts jointly continuously on {lean}`X`, then $`0 \to W \to X \to X/W \to 0`
is topologically short exact. -/
theorem topShortExact_quotientShortComplex [TopologicalSpace G] (X : TopRep.{v} R G)
    (W : Submodule R X.V) (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) (hWo : IsOpen (W : Set X))
    (hρ : Continuous fun p : G × X ↦ X.ρ p.1 p.2) :
    (quotientShortComplex X W hW).TopShortExact := by
  have : DiscreteTopology (quotientShortComplex X W hW).X₃ :=
    discreteTopology_quotient X W hW hWo
  refine ⟨?_, ?_, ?_, hρ⟩
  -- `rw [quotientShortComplex_f]` would leave the terms `X₁`, `X₂` in the coercion's type and
  -- produce an ill-typed goal; restate the field with the terms unfolded instead.
  · change IsEmbedding (subrepresentationι X W hW).hom
    convert IsEmbedding.subtypeVal (p := (· ∈ W)) using 1
    ext x
    exact subrepresentationι_apply X W hW x
  · change Function.Exact (subrepresentationι X W hW).hom (quotientπ X W hW).hom
    rw [show ⇑(subrepresentationι X W hW).hom = W.subtype from
        funext (subrepresentationι_apply X W hW),
      show ⇑(quotientπ X W hW).hom = W.mkQ from funext (quotientπ_apply X W hW)]
    exact LinearMap.exact_subtype_mkQ W
  · exact ⟨Function.surjInv (quotientπ_surjective X W hW), continuous_of_discreteTopology,
      Function.surjInv_eq (quotientπ_surjective X W hW)⟩

end TopRep
