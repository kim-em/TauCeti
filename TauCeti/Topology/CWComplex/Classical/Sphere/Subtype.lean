/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.CWComplex.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# The CW structure on the sphere as a space

The CW structure {name}`TauCeti.sphereCWComplex` lives on the unit sphere $`S^n` as a subset of
{forward_lean}`EuclideanSpace ℝ ι`. The sphere is also a space in its own right, the subtype the
sphere of radius $`1` about $`0` in {forward_lean}`EuclideanSpace ℝ ι`, on which its manifold
structure lives. This file gives the whole of that space the CW structure
{name}`TauCeti.cwComplexUniv` of the CW complex $`S^n` ({forward}`TauCeti.sphereSpaceCWComplex`). It
keeps the two cells: for $`1 \le k \le n`, $`\operatorname{skeletonLT}(k)`, the $`(k - 1)`-skeleton,
is the pole ({forward}`TauCeti.skeletonLT_sphereSpaceCWComplex`), and the $`n`-skeleton is
everything ({forward}`TauCeti.skeletonLT_sphereSpaceCWComplex_eq_univ`); in every dimension the pole
lies in the $`0`-skeleton ({forward}`TauCeti.spherePolePoint_mem_skeletonLT_one`).

## Main definitions

* {forward}`TauCeti.sphereSpaceCWComplex` applied to $`h`: the CW structure on the sphere as a
  space, with one $`0`-cell at the pole and one $`n`-cell; it is finite
  ({forward}`TauCeti.finite_sphereSpaceCWComplex`) with no cells of dimension greater than $`n`
  ({forward}`TauCeti.isEmpty_cell_sphereSpaceCWComplex`).
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1)

/-- *The CW structure on the sphere as a space*: the CW structure {name}`TauCeti.cwComplexUniv` on
the whole subtype {lean}`sphere (0 : EuclideanSpace ℝ ι) 1` given by the CW structure
{name}`TauCeti.sphereCWComplex` on the subset $`S^n` of {lean}`EuclideanSpace ℝ ι`. It has one
$`0`-cell, at the pole {lean}`TauCeti.spherePolePoint h`, and one {lean}`n`-cell. -/
@[instance_reducible]
def sphereSpaceCWComplex : CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) :=
  letI := sphereCWComplex h
  cwComplexUniv (sphere (0 : EuclideanSpace ℝ ι) 1)

/-- The CW structure on the sphere as a space is finite. -/
theorem finite_sphereSpaceCWComplex :
    letI := sphereSpaceCWComplex h
    RelCWComplex.Finite (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) :=
  letI := sphereCWComplex h
  haveI := finite_sphereCWComplex h
  finite_cwComplexUniv _

/-- The CW structure on the sphere as a space has no cells of dimension greater than {lean}`n`. -/
theorem isEmpty_cell_sphereSpaceCWComplex {m : ℕ} (hm : n + 1 ≤ m) :
    letI := sphereSpaceCWComplex h
    IsEmpty (cell (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) m) :=
  letI := sphereCWComplex h
  (cwComplexUnivCellEquiv _ m).isEmpty_congr.2 (isEmpty_cell_sphereCWComplex h hm)

/-- For $`1 \le k \le n`, $`\operatorname{skeletonLT}(k)` of the CW structure on the sphere as a
space, the $`(k - 1)`-skeleton, is the pole. -/
theorem skeletonLT_sphereSpaceCWComplex {k : ℕ∞} (hk : 1 ≤ k) (hkn : k ≤ n) :
    letI := sphereSpaceCWComplex h
    (skeletonLT (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) k :
      Set (sphere (0 : EuclideanSpace ℝ ι) 1)) = {spherePolePoint h} := by
  let _ := sphereCWComplex h
  lift k to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top n) hkn
  refine Subtype.val_injective.image_injective ?_
  rw [image_cwComplexUniv_skeletonLT, skeletonLT_sphereCWComplex h hk hkn, image_singleton,
    coe_spherePolePoint]

/-- The {lean}`n`-skeleton of the CW structure on the sphere as a space,
$`\operatorname{skeletonLT}(n + 1)`, is everything: there are no cells of dimension greater than
{lean}`n`. -/
theorem skeletonLT_sphereSpaceCWComplex_eq_univ :
    letI := sphereSpaceCWComplex h
    (skeletonLT (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) ((n + 1 : ℕ) : ℕ∞) :
      Set (sphere (0 : EuclideanSpace ℝ ι) 1)) = univ :=
  letI := sphereSpaceCWComplex h
  skeletonLT_eq_complex_of_isEmpty_cell _ (n + 1) fun _ hm ↦
    isEmpty_cell_sphereSpaceCWComplex h hm

/-- The pole lies in the $`0`-skeleton, $`\operatorname{skeletonLT}(1)`, of the CW structure on the
sphere as a space. -/
theorem spherePolePoint_mem_skeletonLT_one :
    letI := sphereSpaceCWComplex h
    spherePolePoint h ∈ (skeletonLT (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1))
      ((1 : ℕ) : ℕ∞) : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [skeletonLT_sphereSpaceCWComplex_eq_univ h]
    exact mem_univ _
  · rw [skeletonLT_sphereSpaceCWComplex h (by simp) (by exact_mod_cast hn)]
    exact mem_singleton _

end TauCeti
