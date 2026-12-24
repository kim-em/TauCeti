/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.FintypeCat
import scripts.DocRoles

set_option doc.verso true

/-!
# Actions on an essentially small category are essentially small

If $`V` is essentially small, so is the category {name}`Action` $`V` $`G` of $`G`-actions on
objects of $`V`. The object type of $`\operatorname{Action}(V, G)` is not small merely because $`V`
is essentially small (an object carries an object of $`V` together with a monoid homomorphism from
$`G` to the endomorphism monoid {name}`CategoryTheory.End` of that object), but up to isomorphism it
is: $`\operatorname{Action}(V, G)` is equivalent to a small category.

The smallness universe is $`\max(v, z)`, where $`V` is essentially small in universe $`z` and $`G`
lives in {forward_lean}`Type v`. It cannot be lowered to $`z` in general: for $`V` a small model of
finite sets and $`G` an elementary abelian $`2`-group of large rank, the actions of $`G` on a
two-element set are the homomorphisms from $`G` to
$`\operatorname{Multiplicative}(\operatorname{ZMod}(2))`, pairwise non-isomorphic and too many to be
$`z`-small. The universe $`z` is independent of the morphism universe $`w` of $`V`.

This supplies the smallness hypothesis of
{name (scope := "TauCeti.CategoryTheory.GrothendieckGroup.Split")}`TauCeti.SplitK0` for
$`\operatorname{FDRep}(k, G)`, used by the representation ring
{name (scope := "TauCeti.RepresentationTheory.RepresentationRing.Basic")}`TauCeti.repRing`.

Finite types form an essentially small category ({forward}`FintypeCat.essentiallySmall`), so finite
$`G`-sets $`\operatorname{Action}(\operatorname{FintypeCat}, G)` do too.

## Main statements

* {forward}`CategoryTheory.Action.essentiallySmall`: actions of a monoid on an essentially small
  category form an essentially small category.
* {forward}`FintypeCat.essentiallySmall`: finite types form an essentially small category.

## Implementation notes

Mathlib's {name}`Action.functorCategoryEquivalence` identifies
{name}`Action` $`V` $`G` with the functor category from
{name (full := CategoryTheory.SingleObj)}`SingleObj` $`G` to $`V`. Replacing $`V` by
{name}`CategoryTheory.SmallModel` $`V` along {name}`CategoryTheory.equivSmallModel` gives a functor
category out of a one-object category into a small one, which is essentially small in universe
$`\max(v, z)` by instance search, and smallness transports back along
{name}`CategoryTheory.essentiallySmall_congr`.
-/

public section

universe u v w z

namespace CategoryTheory

namespace Action

/-- *Actions on an essentially small category are essentially small.* If {lean}`V` is essentially
small in universe $`z`, then the category of actions on objects of {lean}`V` of a monoid
{lean}`G : Type v` is essentially small in universe $`\max(v, z)`. -/
instance essentiallySmall {V : Type u} [Category.{w} V] [EssentiallySmall.{z} V] (G : Type v)
    [Monoid G] : EssentiallySmall.{max v z} (Action V G) :=
  (essentiallySmall_congr ((Action.functorCategoryEquivalence V G).trans
    (equivSmallModel V).congrRight)).2 inferInstance

end Action

end CategoryTheory

/-- Finite types form an essentially small category: Mathlib's {name}`FintypeCat.Skeleton` is a
small model. -/
instance FintypeCat.essentiallySmall : CategoryTheory.EssentiallySmall.{u} FintypeCat.{u} :=
  .mk' FintypeCat.Skeleton.equivalence.symm
