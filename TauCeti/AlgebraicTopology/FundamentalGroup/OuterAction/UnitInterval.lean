/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.OuterAction
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.LinearOrder
public import TauCeti.Topology.UnitInterval.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# The outer action of the mapping classes of the unit interval is not injective

The outer action $`\Psi_x : \operatorname{Mod}^{\pm}(X) \to \operatorname{Out}(\pi_1(X, x))` of
ambient mapping classes, through ordinary isotopy classes, need not be injective. For the unit
interval $`I = [0, 1]` the fundamental group is trivial, so $`\operatorname{Out}(\pi_1(I, x))` is
trivial and $`\Psi_x` is the trivial homomorphism ({name}`TauCeti.OuterAut.instSubsingleton`), while
the flip $`t \mapsto 1 - t` is not ambient isotopic to the identity, so
$`\operatorname{Mod}^{\pm}(I)` has two elements
({name}`TauCeti.natCard_ambientMappingClassGroup_unitInterval`). Hence $`\Psi_x` is not injective on
$`\operatorname{Mod}^{\pm}(I)`.

## Main results

* {forward}`TauCeti.not_injective_mappingClassOuterAction_comp_toMappingClassGroupFull_unitInterval`:
  $`\Psi_x` is not injective on the ambient mapping classes of $`I`.
-/

public section

open unitInterval

namespace TauCeti

/-- *$`\Psi_x` is not injective on $`\operatorname{Mod}^{\pm}(I)`.* The outer action of ambient
mapping classes of the unit interval, through ordinary isotopy classes, is trivial, while the flip
represents a nontrivial ambient mapping class. -/
theorem not_injective_mappingClassOuterAction_comp_toMappingClassGroupFull_unitInterval (x : I) :
    ¬ Function.Injective
      ((mappingClassOuterAction x).comp (AmbientMappingClassGroup.toMappingClassGroupFull I)) := by
  intro h
  have := h.subsingleton
  have := natCard_ambientMappingClassGroup_unitInterval
  rw [Nat.card_unique] at this
  exact absurd this (by decide)

end TauCeti
