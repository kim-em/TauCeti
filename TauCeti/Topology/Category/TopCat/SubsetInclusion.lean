/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic

set_option doc.verso true

/-!
# The inclusion of a subset as a morphism of {name}`TopCat`

For a subset $`S` of a topological space {forward_lean}`(X : TopCat)`,
{forward}`TopCat.subsetInclusion` of $`S`, a morphism from {name}`TopCat.of` of $`S` to $`X` is the
inclusion {name}`Subtype.val`, as a morphism of {name}`TopCat`.

## Implementation notes

The morphism agrees with {name}`TopCat.ofHom` applied to {name}`ContinuousMap.subtypeVal` of $`S` by
definition, but it is an {name}`Lean.Parser.Command.abbrev` whose target is $`X` itself rather than
{name}`TopCat.of` of $`X`. Its value at $`\langle x, hx\rangle` therefore unfolds to $`x` at
reducible transparency. Statements about the twisted local homology of $`S` at a point
$`\langle x, hx\rangle` and of $`X` at $`x` need that unfolding to be rewritten into each other; for
{name}`ContinuousMap.subtypeVal`, which is not reducible, those rewrites fail.
-/

public section

universe u

namespace TopCat

/-- The inclusion of a subset {lean}`S` of {lean}`X`, as a morphism {lean}`TopCat.of S ⟶ X` of
{name}`TopCat`. -/
abbrev subsetInclusion {X : TopCat.{u}} (S : Set X) : of S ⟶ X :=
  ofHom ⟨Subtype.val, continuous_subtypeVal⟩

end TopCat
