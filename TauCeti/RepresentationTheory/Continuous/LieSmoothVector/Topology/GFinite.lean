/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Complete
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.JointContinuity
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.RepresentationTheory.Compact.LocallyConvex.GFiniteDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# $`G`-finite vectors are dense in the smooth topology

Let $`\pi` be a strongly continuous representation (every orbit $`g \mapsto \pi g v` is continuous)
of a real Lie group $`G` on a Banach space $`V` over $`\mathbb{R}` or $`\mathbb{C}`. A $`G`-finite
vector $`v`, one whose orbit spans a finite-dimensional subspace, is smooth
({name (scope := "TauCeti.RepresentationTheory.Continuous.GFinite.LieSmooth")}`Representation.IsGFinite.isLieSmoothVector`,
{name (scope := "TauCeti.RepresentationTheory.Continuous.GFinite.LieSmooth")}`ContRepresentation.gFiniteSubmodule_le_lieSmoothVectors`).

For a family $`X` spanning the Lie algebra, the inclusion of
{name}`ContRepresentation.LieSmoothSpace` for I, π and X into $`V` is an injective intertwining map,
so a smooth vector is $`G`-finite for the action on the smooth vectors exactly when it is
$`G`-finite in $`V`. When $`G` is compact, {name}`ContRepresentation.LieSmoothSpace` for I, π and X
is a complete Hausdorff locally convex space on which $`G` acts with continuous orbits, so its
$`G`-finite vectors are dense by
{name}`ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace`. Hence the $`G`-finite
vectors of $`V`, which all lie in the smooth vectors, are dense in the smooth topology.

## Main results

* {forward}`ContRepresentation.LieSmoothSpace.isGFinite_contRepresentation_iff`: $`G`-finiteness in
  the smooth vectors agrees with $`G`-finiteness in $`V`.
* {forward}`ContRepresentation.LieSmoothSpace.dense_gFiniteSubmodule`,
  {forward}`ContRepresentation.LieSmoothSpace.dense_inclusion_preimage_gFiniteSubmodule`: for a
  compact Lie group, the $`G`-finite vectors are dense in the smooth topology.

## References

* J. Bernstein, B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_,
  Israel J. Math. 199 (2014), §§2.1–2.5.
-/

public section

open scoped ContDiff Manifold

namespace ContRepresentation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace LieSmoothSpace

variable [T2Space G] {ι : Type*} [Fintype ι] {X : ι → LeftInvariantDerivation I G}

section IsGFinite

variable [BoundarylessManifold I G] {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] {π : ContRepresentation 𝕜 G V}

/-- A smooth vector is {lean}`G`-finite in {lean}`LieSmoothSpace I π X` exactly when it is
{lean}`G`-finite in {lean}`V`: the inclusion is an injective intertwining map. -/
theorem isGFinite_contRepresentation_iff (hX : Submodule.span ℝ (Set.range X) = ⊤)
    (v : LieSmoothSpace I π X) :
    (contRepresentation I π X hX).toRepresentation.IsGFinite v ↔
      π.toRepresentation.IsGFinite (inclusion I π X v) := by
  let f := (inclusion I π X).toLinearMap.intertwiningMap_of_isIntertwiningMap
    (ρ := (contRepresentation I π X hX).toRepresentation) (σ := π.toRepresentation)
    fun g w ↦ by simp [toMonoidHom_apply]
  exact ⟨fun h ↦ h.map f, fun h ↦ .of_injective f inclusion_injective h⟩

end IsGFinite

variable [I.Boundaryless] [CompactSpace G] [CompleteSpace V] {𝕜 : Type*} [RCLike 𝕜]
  [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V] {π : ContRepresentation 𝕜 G V}

/-- *The {lean}`G`-finite vectors are dense in the smooth topology.* For a strongly continuous
representation of a compact real Lie group on a Banach space and a family {lean}`X` spanning the Lie
algebra, the {lean}`G`-finite vectors of the Fréchet representation {lean}`LieSmoothSpace I π X` are
dense. -/
theorem dense_gFiniteSubmodule (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) :
    Dense ((contRepresentation I π X hX).toRepresentation.gFiniteSubmodule :
      Set (LieSmoothSpace I π X)) := by
  have := completeSpace hπ hX
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact dense_gFiniteSubmodule_of_locallyConvexSpace _ (continuous_contRepresentation_apply hπ hX)

/-- *The {lean}`G`-finite vectors of {lean}`V` are dense in the smooth topology.* For a strongly
continuous representation of a compact real Lie group on a Banach space, the smooth vectors that are
{lean}`G`-finite in {lean}`V` are dense in {lean}`LieSmoothSpace I π X`; every {lean}`G`-finite
vector of {lean}`V` is smooth
({name (scope := "TauCeti.RepresentationTheory.Continuous.GFinite.LieSmooth")}`ContRepresentation.gFiniteSubmodule_le_lieSmoothVectors`).
-/
theorem dense_inclusion_preimage_gFiniteSubmodule (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) :
    Dense (inclusion I π X ⁻¹' π.toRepresentation.gFiniteSubmodule) := by
  convert dense_gFiniteSubmodule hπ hX using 1
  ext v
  simp [isGFinite_contRepresentation_iff hX]

end LieSmoothSpace

end ContRepresentation
