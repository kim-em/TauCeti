/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The ends of a cylinder

For a manifold $`Y` modelled on $`I`, the cylinder $`Y \times [a, b]` is a manifold modelled on
the product $`I \times \mathcal{R}^{\partial}_{1}` of $`I` with the half-line model
{name}`modelWithCornersEuclideanHalfSpace` at dimension $`1`. This file packages its bottom and top
slices $`y \mapsto (y, a)` and $`y \mapsto (y, b)` as bundled smooth embeddings, and identifies
their underlying continuous maps with the slice homotopy equivalences
$`Y \simeq_{h} Y \times [a, b]`.

## Main definitions

* {forward}`TauCeti.SmoothEmbedding.cylinderBot`, {forward}`TauCeti.SmoothEmbedding.cylinderTop`:
  the inclusions $`y \mapsto (y, a)` and $`y \mapsto (y, b)` of a manifold as the ends of the
  cylinder $`Y \times [a, b]`.

## Main results

* {forward}`TauCeti.SmoothEmbedding.toContinuousMap_cylinderBot`,
  {forward}`TauCeti.SmoothEmbedding.toContinuousMap_cylinderTop`: the ends are the slice homotopy
  equivalences {name}`ContinuousMap.HomotopyEquiv.prodIcc` at $`a` and $`b`.
-/

public section

noncomputable section

open Manifold Set Fact.Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (n : ℕ∞ω)
  (a b : ℝ) [Fact (a < b)] (Y : Type*) [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I n Y]

/-- The inclusion $`y \mapsto (y, a)` of a manifold as the bottom end of the cylinder
$`Y \times [a, b]`. -/
def SmoothEmbedding.cylinderBot : SmoothEmbedding I (I.prod (𝓡∂ 1)) n Y (Y × Icc a b) :=
  .ofIsSmoothEmbedding _ (isSmoothEmbedding_prodMkLeft_of_extChartAt_eq_zero extChartAt_Icc_bot)

/-- The inclusion $`y \mapsto (y, b)` of a manifold as the top end of the cylinder
$`Y \times [a, b]`. -/
def SmoothEmbedding.cylinderTop : SmoothEmbedding I (I.prod (𝓡∂ 1)) n Y (Y × Icc a b) :=
  .ofIsSmoothEmbedding _ (isSmoothEmbedding_prodMkLeft_of_extChartAt_eq_zero extChartAt_Icc_top)

variable {I n a b Y}

/-- The bottom end of a cylinder sends {lean}`y` to $`(y, a)`. -/
@[simp]
theorem SmoothEmbedding.cylinderBot_apply (y : Y) :
    SmoothEmbedding.cylinderBot I n a b Y y = (y, ⊥) := by
  simp [SmoothEmbedding.cylinderBot]

/-- The top end of a cylinder sends {lean}`y` to $`(y, b)`. -/
@[simp]
theorem SmoothEmbedding.cylinderTop_apply (y : Y) :
    SmoothEmbedding.cylinderTop I n a b Y y = (y, ⊤) := by
  simp [SmoothEmbedding.cylinderTop]

/-- The bottom end of a cylinder is the slice homotopy equivalence $`Y \simeq_{h} Y \times [a, b]`
at {lean}`a`.
-/
theorem SmoothEmbedding.toContinuousMap_cylinderBot :
    (SmoothEmbedding.cylinderBot I n a b Y).toContinuousMap =
      (ContinuousMap.HomotopyEquiv.prodIcc ⊥).toFun := by
  ext1 y
  simp

/-- The top end of a cylinder is the slice homotopy equivalence $`Y \simeq_{h} Y \times [a, b]` at
{lean}`b`. -/
theorem SmoothEmbedding.toContinuousMap_cylinderTop :
    (SmoothEmbedding.cylinderTop I n a b Y).toContinuousMap =
      (ContinuousMap.HomotopyEquiv.prodIcc ⊤).toFun := by
  ext1 y
  simp

end TauCeti
