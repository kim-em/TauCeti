/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Functoriality
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Bundle
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison from the weak simplicial classifying space to Milnor's strong model

This module constructs the canonical continuous comparison map
{forward}`TauCeti.weakToMilnorClassifyingSpace` applied to $`G`, a continuous map
$`\operatorname{classifyingSpace}(G) \to \operatorname{MilnorClassifyingSpace}(G)`
descending from {forward_lean (ns := TauCeti)}`TauCeti.weakToMilnorTotalSpace G` on the total
spaces, proves its orbit-projection
and base-point formulas, and establishes naturality under continuous group homomorphisms.

## Main definitions and results

* {forward}`TauCeti.weakToMilnorClassifyingSpace`: continuous map comparing the weak-topology
  classifying space to the strong-topology {name}`TauCeti.MilnorClassifyingSpace` of $`G`.
* {forward}`TauCeti.weakToMilnorClassifyingSpace_proj`,
  {forward}`TauCeti.weakToMilnorClassifyingSpace_basepoint`: compatibility with the orbit projection
  and base point.
* {forward}`ContinuousMonoidHom.milnorClassifyingSpaceMap_comp_weakToMilnorClassifyingSpace`:
  naturality square with {name}`MonoidHom.classifyingSpaceMap`.

## References

* J. Milnor, _Construction of universal bundles, II_, Ann. of Math. (2) 63 (1956), 430–436, §§2–3.
* T. tom Dieck, _Algebraic Topology_, EMS Textbooks in Mathematics, 2008, §14.4.3.
-/

public section

noncomputable section

open TauCeti

universe u v

namespace TauCeti

/-- Continuous comparison map {lean}`classifyingSpace G → MilnorClassifyingSpace G` induced by
{lean}`weakToMilnorTotalSpace G`. -/
def weakToMilnorClassifyingSpace (G : Type u) [Group G] [TopologicalSpace G] :
    C(classifyingSpace G, MilnorClassifyingSpace G) :=
  classifyingSpaceLift
    ⟨milnorClassifyingSpaceProj G ∘ weakToMilnorTotalSpace G,
      (continuous_milnorClassifyingSpaceProj G).comp (weakToMilnorTotalSpace G).continuous⟩
    fun g x ↦ by
      rw [ContinuousMap.coe_mk, Function.comp_apply, weakToMilnorTotalSpace_smul]
      exact milnorClassifyingSpaceProj_smul _ _

/-- Applying {lean}`weakToMilnorClassifyingSpace G` on a weak orbit representative equals the strong
orbit of {lean}`weakToMilnorTotalSpace G x`. -/
@[simp] theorem weakToMilnorClassifyingSpace_proj {G : Type u} [Group G] [TopologicalSpace G]
    (x : universalGSpace G) :
    weakToMilnorClassifyingSpace G (classifyingSpaceProj G x) =
      milnorClassifyingSpaceProj G (weakToMilnorTotalSpace G x) :=
  classifyingSpaceLift_apply _ _ x

/-- {lean}`weakToMilnorClassifyingSpace G` preserves the distinguished base point. -/
@[simp] theorem weakToMilnorClassifyingSpace_basepoint (G : Type u) [Group G] [TopologicalSpace G] :
    weakToMilnorClassifyingSpace G (classifyingSpaceBasepoint G) =
      milnorClassifyingSpaceBasepoint G := by
  rw [← classifyingSpaceProj_universalGSpaceBasepoint, weakToMilnorClassifyingSpace_proj,
    weakToMilnorTotalSpace_basepoint, milnorClassifyingSpaceProj_basepoint]

end TauCeti

namespace ContinuousMonoidHom

open TauCeti

variable {G : Type u} {H : Type v} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- *Naturality of {name}`weakToMilnorClassifyingSpace`* with respect to continuous group
homomorphisms. -/
theorem milnorClassifyingSpaceMap_comp_weakToMilnorClassifyingSpace (φ : G →ₜ* H) :
    φ.milnorClassifyingSpaceMap.comp (weakToMilnorClassifyingSpace G) =
      (weakToMilnorClassifyingSpace H).comp φ.toMonoidHom.classifyingSpaceMap := by
  apply ContinuousMap.ext
  intro b
  obtain ⟨x, rfl⟩ := classifyingSpaceProj_surjective G b
  simp only [ContinuousMap.comp_apply, weakToMilnorClassifyingSpace_proj,
    milnorClassifyingSpaceMap_proj, MonoidHom.classifyingSpaceMap_proj]
  exact congrArg (milnorClassifyingSpaceProj H)
    (congrArg (· x) φ.milnorTotalSpaceMap_comp_weakToMilnorTotalSpace)

end ContinuousMonoidHom
