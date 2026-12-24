/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

import TauCeti.Topology.Algebra.Group.OpenSubgroup.SigmaCompact
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about Lie groups

This file records lightweight consequences of the Lie-group regularity hierarchy.

## Main results

* {forward}`ModelWithCorners.t2Space_of_lieGroup`: a Lie group modeled on a normed space is
  Hausdorff.
* {forward}`LieGroup.secondCountableTopology_of_preconnectedSpace`: a preconnected Lie group modeled
  on a locally compact second-countable space, for instance a finite-dimensional real one, is second
  countable.
* {forward}`LieGroup.minSmoothness_of_isRCLikeNormedField`: over a field satisfying
  {name}`IsRCLikeNormedField`, a $`C^n` Lie group is a
  $`C^{\operatorname{minSmoothness}(\mathbb{k}, n)}` Lie group; Mathlib's tangent Lie algebra
  {name (scope := "Mathlib.Geometry.Manifold.GroupLieAlgebra")}`GroupLieAlgebra` assumes regularity
  $`\operatorname{minSmoothness}(\mathbb{k}, 3)`.
-/

public section

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable (I) in
/-- A Lie group modeled on a normed space is Hausdorff. -/
theorem ModelWithCorners.t2Space_of_lieGroup (n : ℕ∞ω) [LieGroup I n G] : T2Space G := by
  have := I.t1Space G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
  infer_instance

variable (I) in
/-- *A preconnected Lie group is second countable*, when its model space is locally compact and
second countable, for instance finite-dimensional over $`\mathbb{R}`: it is a preconnected locally
compact group, hence σ-compact, and a σ-compact manifold over a second-countable model is second
countable. -/
theorem LieGroup.secondCountableTopology_of_preconnectedSpace [LocallyCompactSpace E]
    [SecondCountableTopology E] (n : ℕ∞ω) [LieGroup I n G] [PreconnectedSpace G] :
    SecondCountableTopology G :=
  have := topologicalGroup_of_lieGroup I n (G := G)
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H G
  have := IsTopologicalGroup.sigmaCompactSpace_of_preconnectedSpace (G := G)
  have := I.secondCountableTopology
  ChartedSpace.secondCountable_of_sigmaCompact H G

/-- Over a field satisfying {name}`IsRCLikeNormedField`, {lean}`minSmoothness 𝕜 n = n`, so a $`C^n`
Lie group is a $`C^{\operatorname{minSmoothness}(\mathbb{k}, n)}` Lie group. Mathlib's tangent Lie
algebra {name (scope := "Mathlib.Geometry.Manifold.GroupLieAlgebra")}`GroupLieAlgebra` assumes
{lean}`LieGroup I (minSmoothness 𝕜 3) G`, which this supplies from {lean}`LieGroup I 3 G`. This
theorem is deliberately not a global instance, so the downgrade applies only in files that opt in
with {syntax command}`attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField`. -/
theorem LieGroup.minSmoothness_of_isRCLikeNormedField [IsRCLikeNormedField 𝕜] {n : ℕ∞ω}
    [LieGroup I n G] : LieGroup I (minSmoothness 𝕜 n) G := by
  rwa [_root_.minSmoothness_of_isRCLikeNormedField]
