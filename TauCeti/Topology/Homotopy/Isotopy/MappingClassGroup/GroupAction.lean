/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Ambient
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.PathConnected
import scripts.DocRoles

set_option doc.verso true

/-!
# Ambient isotopies along paths in a group acting on a space

Let a group $`G` with continuous inversion act continuously on a space $`Y`. A path $`\gamma` in
$`G` from $`1` to $`g` moves $`Y` by the ambient isotopy $`(t, y) \mapsto \gamma t \cdot y`
({forward}`TauCeti.AmbientIsotopy.ofPath`), whose level preserving total map has inverse
$`(t, y) \mapsto (\gamma t)^{-1} \cdot y`. Its final homeomorphism is $`y \mapsto g \cdot y`. So the
action of every element of the identity path component of $`G` is in $`\operatorname{Homeo}_0(Y)`
({forward}`TauCeti.smul_mem_ambientIsotopicToIdSubgroup`); for instance every rotation of the circle
is ambient isotopic to the identity.

## Main definitions

* {forward}`TauCeti.AmbientIsotopy.ofPath`: the ambient isotopy moving $`Y` along a path in $`G`.

## Main results

* {forward}`TauCeti.AmbientIsotopy.finalHomeomorph_ofPath`: its final homeomorphism is the action of
  the end point.
* {forward}`TauCeti.smul_mem_ambientIsotopicToIdSubgroup`: the action of an element joined to $`1`
  is ambient isotopic to the identity.
-/

public section

open unitInterval

namespace TauCeti

variable {G Y : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

namespace AmbientIsotopy

/-- The ambient isotopy $`(t, y) \mapsto \gamma t \cdot y` moving {lean}`Y` along a path {lean}`γ`
from $`1` in a group acting continuously on {lean}`Y`. -/
def ofPath {g : G} (γ : Path 1 g) : AmbientIsotopy Y where
  toFun p := γ p.1 • p.2
  continuous_toFun := (γ.continuous.comp continuous_fst).smul continuous_snd
  isHomeomorph_total' :=
    (Homeomorph.mk
      { toFun := fun p : I × Y ↦ (p.1, γ p.1 • p.2)
        invFun := fun p ↦ (p.1, (γ p.1)⁻¹ • p.2)
        left_inv := fun p ↦ by simp
        right_inv := fun p ↦ by simp }
      (continuous_fst.prodMk ((γ.continuous.comp continuous_fst).smul continuous_snd))
      (continuous_fst.prodMk
        ((γ.continuous.comp continuous_fst).inv.smul continuous_snd))).isHomeomorph
  map_zero_left' y := by simp

@[simp]
theorem ofPath_apply {g : G} (γ : Path 1 g) (p : I × Y) :
    (ofPath γ : AmbientIsotopy Y).toContinuousMap p = γ p.1 • p.2 :=
  (rfl)

/-- The time-{lean}`t` homeomorphism of the ambient isotopy along {lean}`γ` is the action of
{lean}`γ t`. -/
@[simp]
theorem homeomorph_ofPath {g : G} (γ : Path 1 g) (t : I) :
    (ofPath γ : AmbientIsotopy Y).homeomorph t = Homeomorph.smul (γ t) := by
  ext y
  simp

/-- The final homeomorphism of the ambient isotopy along a path from $`1` to {lean}`g` is the action
of {lean}`g`. -/
@[simp]
theorem finalHomeomorph_ofPath {g : G} (γ : Path 1 g) :
    (ofPath γ : AmbientIsotopy Y).finalHomeomorph = Homeomorph.smul g := by
  ext y
  simp [finalHomeomorph_apply, final_apply]

end AmbientIsotopy

/-- *Elements joined to the identity act by ambient isotopic homeomorphisms.* If {lean}`g` lies in
the path component of $`1` in a group with continuous inversion acting continuously on {lean}`Y`,
then $`y \mapsto g \cdot y` is in $`\operatorname{Homeo}_0(Y)`. -/
theorem smul_mem_ambientIsotopicToIdSubgroup {g : G} (hg : Joined 1 g) :
    (Homeomorph.smul g : Y ≃ₜ Y) ∈ ambientIsotopicToIdSubgroup Y :=
  mem_ambientIsotopicToIdSubgroup.2
    ⟨AmbientIsotopy.ofPath hg.somePath, AmbientIsotopy.finalHomeomorph_ofPath _⟩

/-- In a path-connected group with continuous inversion acting continuously on {lean}`Y`, the action
of every element is in $`\operatorname{Homeo}_0(Y)`. -/
theorem smul_mem_ambientIsotopicToIdSubgroup_of_pathConnectedSpace [PathConnectedSpace G]
    (g : G) : (Homeomorph.smul g : Y ≃ₜ Y) ∈ ambientIsotopicToIdSubgroup Y :=
  smul_mem_ambientIsotopicToIdSubgroup (PathConnectedSpace.joined 1 g)

end TauCeti
