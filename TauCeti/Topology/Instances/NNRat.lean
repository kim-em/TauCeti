/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Metric coercions from $`\mathbb{Q}\ge0` into $`\mathbb{R}\ge0` and $`\mathbb{R}`

The canonical coercions $`\mathbb{Q}\ge0 \to \mathbb{R}\ge0` and $`\mathbb{Q}\ge0 \to \mathbb{R}`
are isometries, and hence preserve {name}`dist`, {name}`nnDist`, and {name}`edist`. The coercion
$`\mathbb{Q}\ge0 \to \mathbb{R}\ge0` has dense range, so two continuous functions on
$`\mathbb{R}\ge0` that agree at nonnegative rationals are equal.

## Main results

* {forward}`NNRat.isometry_cast_nnreal` and {forward}`NNRat.isometry_cast_real`: the coercions
  $`\mathbb{Q}\ge0 \to \mathbb{R}\ge0` and $`\mathbb{Q}\ge0 \to \mathbb{R}` are isometries.
* {forward}`NNRat.dist_cast_nnreal`, {forward}`NNRat.nndist_cast_nnreal`,
  {forward}`NNRat.edist_cast_nnreal`: metric preservation under
  $`\mathbb{Q}\ge0 \to \mathbb{R}\ge0`.
* {forward}`NNRat.dist_cast_real`, {forward}`NNRat.nndist_cast_real`,
  {forward}`NNRat.edist_cast_real`: metric preservation under $`\mathbb{Q}\ge0 \to \mathbb{R}`.
* {forward}`NNRat.denseRange_cast_nnreal`: the coercion $`\mathbb{Q}\ge0 \to \mathbb{R}\ge0` has
  dense range.
-/

public section

open scoped NNReal

namespace NNRat

/-- The coercion $`\mathbb{Q}\ge0 \to \mathbb{R}\ge0` is an isometry. -/
theorem isometry_cast_nnreal : Isometry ((↑) : ℚ≥0 → ℝ≥0) := by
  intro r s
  rw [edist_dist, edist_dist, NNRat.dist_eq, Rat.dist_eq, NNReal.dist_eq]
  have hcast (q : ℚ≥0) : ((q : ℝ≥0) : ℝ) = ((q : ℚ) : ℝ) :=
    (map_nnratCast NNReal.toRealHom q).trans (map_nnratCast (Rat.castHom ℝ) q).symm
  rw [hcast r, hcast s]

/-- The coercion $`\mathbb{Q}\ge0 \to \mathbb{R}` is an isometry. -/
theorem isometry_cast_real : Isometry ((↑) : ℚ≥0 → ℝ) := by
  have hcomp : ((↑) : ℚ≥0 → ℝ) = ((↑) : ℝ≥0 → ℝ) ∘ ((↑) : ℚ≥0 → ℝ≥0) := by
    ext q
    exact (map_nnratCast NNReal.toRealHom q).symm
  rw [hcomp]
  exact NNReal.isometry_coe.comp isometry_cast_nnreal

/-- Distance in $`\mathbb{R}\ge0` between coerced nonnegative rationals equals their distance in
$`\mathbb{Q}\ge0`. -/
@[norm_cast, simp]
theorem dist_cast_nnreal (x y : ℚ≥0) : dist (x : ℝ≥0) (y : ℝ≥0) = dist x y :=
  isometry_cast_nnreal.dist_eq x y

/-- Nonnegative distance in $`\mathbb{R}\ge0` between coerced nonnegative rationals equals their
{name}`nnDist` in $`\mathbb{Q}\ge0`. -/
@[norm_cast, simp]
theorem nndist_cast_nnreal (x y : ℚ≥0) : nnDist (x : ℝ≥0) (y : ℝ≥0) = nnDist x y :=
  isometry_cast_nnreal.nnDist_eq x y

/-- Extended distance in $`\mathbb{R}\ge0` between coerced nonnegative rationals equals their
{name}`edist` in $`\mathbb{Q}\ge0`. -/
@[norm_cast, simp]
theorem edist_cast_nnreal (x y : ℚ≥0) : edist (x : ℝ≥0) (y : ℝ≥0) = edist x y :=
  isometry_cast_nnreal.edist_eq x y

/-- Distance in $`\mathbb{R}` between coerced nonnegative rationals equals their distance in
$`\mathbb{Q}\ge0`. -/
@[norm_cast, simp]
theorem dist_cast_real (x y : ℚ≥0) : dist (x : ℝ) (y : ℝ) = dist x y :=
  isometry_cast_real.dist_eq x y

/-- Nonnegative distance in $`\mathbb{R}` between coerced nonnegative rationals equals their
{name}`nnDist` in $`\mathbb{Q}\ge0`. -/
@[norm_cast, simp]
theorem nndist_cast_real (x y : ℚ≥0) : nnDist (x : ℝ) (y : ℝ) = nnDist x y :=
  isometry_cast_real.nnDist_eq x y

/-- Extended distance in $`\mathbb{R}` between coerced nonnegative rationals equals their
{name}`edist` in $`\mathbb{Q}\ge0`. -/
@[norm_cast, simp]
theorem edist_cast_real (x y : ℚ≥0) : edist (x : ℝ) (y : ℝ) = edist x y :=
  isometry_cast_real.edist_eq x y

/-- The coercion $`\mathbb{Q}\ge0 \to \mathbb{R}\ge0` has dense range. -/
theorem denseRange_cast_nnreal : DenseRange ((↑) : ℚ≥0 → ℝ≥0) := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  obtain ⟨q, hq, haq, hqb⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
  have hcast : (q.toNNRat : ℝ≥0) = Real.toNNReal q := by
    ext
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 hq)]
    conv_rhs => rw [← Rat.coe_toNNRat q hq]
    norm_cast
  exact ⟨_, Set.mem_range_self q.toNNRat, by rwa [hcast], by rwa [hcast]⟩

end NNRat
