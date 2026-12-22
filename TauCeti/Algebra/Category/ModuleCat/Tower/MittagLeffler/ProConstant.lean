/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
public import TauCeti.CategoryTheory.Pro.Const.Limit
import scripts.DocRoles

set_option doc.verso true

/-!
# Pro-constant towers of modules have vanishing $`\lim^1`

A tower of modules $`A_0 \leftarrow A_1 \leftarrow \cdots` that is isomorphic, as a pro-object, to
the constant pro-object on the vertex of a cone over it is Mittag-Leffler
({name}`TauCeti.Pro.isMittagLeffler_comp_of_isIso_lift_mapCone`), so its $`\lim^1` vanishes. With
{name}`TauCeti.Pro.isLimitOfIsIsoLiftMapCone`, which identifies the limit with the vertex, this
computes both terms of the Milnor sequence of such a tower.

Pro-objects of {name}`ModuleCat` (in universe $`v`, over the ring $`R`) are indexed by categories in
{forward_lean}`Type v`, so the towers here are towers of modules in {lean}`Type`.

## References

* T. Nikolaus and P. Scholze, _On topological cyclic homology_, Acta Math. 221 (2018), no. 2,
  203–409, proof of Theorem III.1.7.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ModuleTower

universe u

variable {R : Type u} [Ring R] {F : ModuleTower.{0} R}

/-- *A pro-constant tower of modules has vanishing $`\lim^1`.* If the comparison from the constant
pro-object on the vertex of a cone {lean}`c` over a tower of modules {lean}`F` is an isomorphism,
then $`\lim^1 F = 0`. -/
theorem subsingleton_limOne_of_isIso_lift_mapCone (c : Cone F)
    [IsIso (Pro.lift (Pro.const.mapCone c))] : Subsingleton F.limOne :=
  F.subsingleton_limOne_of_isMittagLeffler (Pro.isMittagLeffler_comp_of_isIso_lift_mapCone _ c)

end TauCeti.ModuleTower
