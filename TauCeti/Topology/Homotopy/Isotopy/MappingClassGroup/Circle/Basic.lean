/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient
import scripts.DocRoles

set_option doc.verso true

/-!
# Ambient mapping classes of the circle

An ambient isotopy $`\Phi` of the unit circle is a homotopy from the identity to its final map
({name}`TauCeti.AmbientIsotopy.toHomotopy`), so every element of $`\operatorname{Homeo}_0(S^1)` has
degree $`1` ({forward}`Circle.circleDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup`, by homotopy
invariance of {name}`ContinuousMap.circleDegree`). Complex conjugation, the inversion
$`z \mapsto z^{-1}`, has degree $`-1` ({name}`ContinuousMap.circleDegree_inv`). So the reflection is
not ambient isotopic to the identity and $`\operatorname{Mod}^{\pm}(S^1)` is nontrivial
({forward}`Circle.mk_inv_ne_one`), while every rotation is ambient isotopic to the identity
({name (scope := "TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.GroupAction")}`TauCeti.smul_mem_ambientIsotopicToIdSubgroup_of_pathConnectedSpace`,
the circle being path connected).

## Main results

* {forward}`Circle.circleDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup`: elements of
  $`\operatorname{Homeo}_0(S^1)` have degree $`1`.
* {forward}`Circle.inv_notMem_ambientIsotopicToIdSubgroup`: the reflection $`z \mapsto z^{-1}` is
  not in $`\operatorname{Homeo}_0(S^1)`.
* {forward}`Circle.mk_inv_ne_one`: the class of the reflection in $`\operatorname{Mod}^{\pm}(S^1)`
  is not the identity, giving the instance
  {lean}`Nontrivial (TauCeti.AmbientMappingClassGroup Circle)`.
-/

public section

open TauCeti

namespace Circle

/-- *Homeomorphisms ambient isotopic to the identity have degree $`1`.* -/
theorem circleDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup {f : Circle ≃ₜ Circle}
    (hf : f ∈ ambientIsotopicToIdSubgroup Circle) : f.toContinuousMap.circleDegree = 1 := by
  obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
  rw [AmbientIsotopy.ofClass_finalHomeomorph,
    ← ContinuousMap.Homotopic.circleDegree_eq ⟨Φ.toHomotopy⟩, ContinuousMap.circleDegree_id]

/-- *The reflection is not ambient isotopic to the identity.* -/
theorem inv_notMem_ambientIsotopicToIdSubgroup :
    Homeomorph.inv Circle ∉ ambientIsotopicToIdSubgroup Circle := fun h ↦ by
  have := circleDegree_eq_one_of_mem_ambientIsotopicToIdSubgroup h
  rw [ContinuousMap.circleDegree_inv] at this
  exact absurd this (by decide)

/-- *$`\operatorname{Mod}^{\pm}(S^1)` is nontrivial*: the class of the reflection is not the
identity. -/
theorem mk_inv_ne_one :
    (QuotientGroup.mk (Homeomorph.inv Circle) : AmbientMappingClassGroup Circle) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff]
  exact inv_notMem_ambientIsotopicToIdSubgroup

/-- *$`\operatorname{Mod}^{\pm}(S^1)` is nontrivial.* -/
instance : Nontrivial (AmbientMappingClassGroup Circle) :=
  ⟨⟨_, 1, mk_inv_ne_one⟩⟩

end Circle
