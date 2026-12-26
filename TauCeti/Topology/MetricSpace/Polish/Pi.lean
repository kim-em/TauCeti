/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Polish
import scripts.DocRoles

set_option doc.verso true

/-!
# Countable products of countable discrete spaces are Polish

A countable product of countable discrete spaces is separable and completely metrizable, hence
Polish. The main examples are Cantor space {lean}`ℕ → Bool`, the spaces {forward_lean}`ℕ → Fin k`,
and Baire space $`\mathbb{N} \to \mathbb{N}`; they are the model spaces of descriptive set theory,
and statements about Polish spaces are applied to them and to their finite products such as
{lean}`(ℕ → Bool) × (ℕ → Bool)`.

## Main results

* {forward}`TauCeti.polishSpace_pi_of_discreteTopology`: a countable product of countable discrete
  spaces is a Polish space.

## Implementation notes

Both ingredients of Mathlib's generic instance {name}`PolishSpace.mk`, separability and complete
metrizability, are found by instance search for {lean}`ℕ → Bool`, and so is
{lean}`PolishSpace Bool`, but the search for {lean}`PolishSpace (ℕ → Bool)` itself fails: on the way
it seeks separability of {name}`Bool` through {name}`PolishSpace.toSecondCountableTopology`, which
revisits the goal {lean}`PolishSpace Bool` inside its own search. The same failure occurs for
{forward_lean}`ℕ → Fin k` and for {lean}`(ℕ → Bool) × (ℕ → Bool)`, while
$`\mathbb{N} \to \mathbb{N}` is found. The instance below gives the conclusion directly for products
of countable discrete spaces, so that Polish-space results apply to Cantor space and its finite
powers without a local instance.
-/

public section

namespace TauCeti

/-- *A countable product of countable discrete spaces is Polish.* In particular Cantor space
{lean}`ℕ → Bool` and the spaces {forward_lean}`ℕ → Fin k` are Polish spaces. -/
instance polishSpace_pi_of_discreteTopology {ι : Type*} {π : ι → Type*} [Countable ι]
    [∀ i, TopologicalSpace (π i)] [∀ i, DiscreteTopology (π i)] [∀ i, Countable (π i)] :
    PolishSpace (∀ i, π i) :=
  PolishSpace.mk

end TauCeti
