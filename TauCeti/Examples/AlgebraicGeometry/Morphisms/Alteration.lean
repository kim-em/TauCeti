/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.AlgebraicGeometry.Morphisms.Alteration
import scripts.DocRoles

set_option doc.verso true

/-!
# An alteration of degree two

The morphism $`\operatorname{Spec} \mathbb{C} \longrightarrow \operatorname{Spec} \mathbb{R}` is
finite and surjective, hence an alteration
({name}`TauCeti.AlgebraicGeometry.isAlteration_of_isFinite`). Its generic degree is
$`[\mathbb{C} : \mathbb{R}] = 2`: the predicate
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`IsAlteration` admits finite covers of degree
greater than one.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

/-- $`\operatorname{Spec} \mathbb{C} \longrightarrow \operatorname{Spec} \mathbb{R}` is an
alteration. -/
theorem isAlteration_Spec_algebraMap_real_complex :
    IsAlteration (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  infer_instance

end TauCeti.AlgebraicGeometry
