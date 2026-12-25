/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.Map
public import TauCeti.Probability.Exchangeability.MarkovExchangeable
public import TauCeti.Probability.Exchangeability.MixedMarkovChain
public import TauCeti.Probability.Exchangeability.Family
public import TauCeti.Probability.Exchangeability.MixedIID.Map
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Implications
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Const
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Map
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Congr
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Bridge

set_option doc.verso true

/-!
# Exchangeability: the symmetry layer

The reusable symmetry API — predicates, their basic implications, reindexing, closure under
coordinate maps, and the path-law bridges — without de Finetti's theorem.

This module declares nothing of its own; it is a curated re-export.

## What is here

* the finite-dimensional laws {name}`TauCeti.Probability.blockLaw`,
  {name}`TauCeti.Probability.prefixLaw`, {name}`TauCeti.Probability.pathLaw`, and finite-marginal
  uniqueness;
* the symmetry predicates {name}`TauCeti.Probability.ExchangeableAt`,
  {name}`TauCeti.Probability.Exchangeable`, {name}`TauCeti.Probability.FullyExchangeable`,
  {name}`TauCeti.Probability.Contractable`, {name}`TauCeti.Probability.MarkovExchangeable`, and the
  index-generic {name}`TauCeti.Probability.ExchangeableFamily`;
* the representation predicates {name}`TauCeti.Probability.MixedIIDWith`,
  {name}`TauCeti.Probability.MixedIID`, {name}`TauCeti.Probability.MixedMarkovChainWith`,
  {name}`TauCeti.Probability.MixedMarkovChain`, {name}`TauCeti.Probability.ConditionallyIIDWith`,
  {name}`TauCeti.Probability.ConditionallyIID`, with their constructors, accessors, and simp-normal
  forms;
* the implications between them, including the symmetry consequences of each and the projection
  from the conditional predicate to the mixture one;
* reindexing along injections, and closure under measurable coordinate maps;
* the congruences under a coordinatewise a.e. change of process, and — for the representation
  predicates — under an a.e. change of witness;
* the constant-witness (i.i.d.) degenerate case.

## What is deliberately not here

*De Finetti's theorem and everything that concludes it* — import
{module -checked}`TauCeti.Probability.DeFinetti` for that. The dependency runs one way: the de
Finetti facade builds on this one, never the reverse, and this module does not transitively import
{module -checked}`TauCeti.Probability.DeFinetti.Theorem`.

Also excluded: the martingale, $`L^2`, and Koopman route internals; the Hewitt–Savage and path-space
σ-field development; and the worked examples that are _not_ included — the random-bias coin flips,
the three-cycle, and the stationary example. Those are reachable by importing their own modules.

One worked example *is* included: {module}`TauCeti.Probability.Exchangeability.IID`, showing that an
i.i.d. sequence is mixed i.i.d., exchangeable, and contractable. It is exported here because it
doubles as constructor API — the results that build the representation predicates from independence
together with a common law — not because examples are curated in general.
-/
