/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.McLaughlin.Perfect
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.McLaughlin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Perfectness of the McLaughlin permutation model

The canonical ATLAS permutation model {name}`TauCeti.Sporadic.McL` is perfect, because the exact
presented group {lean}`TauCeti.SporadicName.McL.Group` is
({name}`TauCeti.Sporadic.isPerfect_group_McL`) and surjects onto it
({name}`TauCeti.Sporadic.exists_surjective_McL`). This does not assume finiteness or simplicity of
the presented group.

The argument is that of
{name (scope := "TauCeti.GroupTheory.SpecificGroups.Sporadic.HigmanSims.Perfect")}`TauCeti.Sporadic.isPerfect_HS`
in {module -checked}`TauCeti.GroupTheory.SpecificGroups.Sporadic.HigmanSims.Perfect`.

## Main results

* {forward}`TauCeti.Sporadic.isPerfect_McL`: the degree-275 permutation model is perfect.
-/

public section

namespace TauCeti.Sporadic

/-- The canonical ATLAS McLaughlin permutation model is perfect. -/
instance isPerfect_McL : Group.IsPerfect McL := by
  obtain ⟨f, hf⟩ := exists_surjective_McL
  exact Group.IsPerfect.ofSurjective hf

end TauCeti.Sporadic
