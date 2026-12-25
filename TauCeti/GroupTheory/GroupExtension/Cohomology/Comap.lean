/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.RepresentationTheory.Rep.OfMulDistribMulAction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# The class of the pullback of a factor set

Let $`f : G' \to G` be a homomorphism and let $`M` carry actions of $`G` and $`G'` with
$`g' \cdot m = f g' \cdot m`. A factor set $`\alpha` of $`G` with values in $`M` pulls back to the
factor set $`(g'_1, g'_2) \mapsto \alpha(f(g'_1), f(g'_2))` of $`G'`
({name}`TauCeti.FactorSet.comap`, defined with the twisted products in
{module}`TauCeti.GroupTheory.GroupExtension.Of.FactorSet`). On cohomology classes this is Mathlib's
map {name}`groupCohomology.map` applied to $`f`, $`\varphi` and $`2`, of type
$`H^2(G, M) \to H^2(G', M)`, for the identity of $`M` read as the morphism
of representations $`\varphi` = {name}`TauCeti.Rep.resOfMulDistribMulActionHom` applied to
$`f` and $`hf` from the restriction along $`f` of the $`G`-module $`M` to the $`G'`-module $`M`
({forward}`TauCeti.FactorSet.cohomologyClass_comap`).

## Main results

* {forward}`TauCeti.FactorSet.cohomologyClass_comap`: *the class of the pullback is the image of the
  class under {name}`groupCohomology.map` applied to $`f`, to
  {name}`TauCeti.Rep.resOfMulDistribMulActionHom` of $`f` and $`hf`, and to $`2`.*
-/

public section

open CategoryTheory groupCohomology

namespace TauCeti

namespace FactorSet

variable {G G' M : Type} [Group G] [Group G'] [CommGroup M] [MulDistribMulAction G M]
  [MulDistribMulAction G' M] (f : G' →* G) (hf : ∀ (g : G') (m : M), g • m = f g • m)

/-- *Naturality of the class of a factor set*: the class of the pullback of {lean}`α` along
{lean}`f` is the image of the class of {lean}`α` under the map $`H^2(G, M) \to H^2(G', M)` induced
by {lean}`f`. -/
theorem cohomologyClass_comap (α : FactorSet G M) :
    (α.comap f hf).cohomologyClass =
      groupCohomology.map f (Rep.resOfMulDistribMulActionHom f hf) 2 α.cohomologyClass := by
  rw [cohomologyClass_def, cohomologyClass_def, H2π_comp_map_apply]
  congr 1
  ext p
  rw [TauCeti.groupCohomology.mapCocycles₂_apply, coe_toCocycles₂, coe_toCocycles₂]
  simp only [comap_apply]
  exact (Rep.resOfMulDistribMulActionHom_hom_apply f hf _).symm

end FactorSet

end TauCeti
