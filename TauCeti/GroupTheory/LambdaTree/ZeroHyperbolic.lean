/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LambdaTree.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Geodesic $`0`-hyperbolic $`\Lambda`-metric spaces are $`\Lambda`-trees

Let $`(X, d)` be a $`\Lambda`-metric space and $`v` a point of $`X`. The _Gromov product_ of $`x`
and $`y` based at $`v` is $`(x \cdot y)_v = (d v x + d v y - d x y) / 2`; we work with its double
$`d(v, x) + d(v, y) - d(x, y)`, which lies in $`\Lambda`. The space is _$`0`-hyperbolic with respect
to $`v`_ when $`\min ((x \cdot y)_v, (y \cdot z)_v) \le (x \cdot z)_v` for all $`x`, $`y`, $`z`.

In a $`\Lambda`-tree the Gromov products lie in $`\Lambda` and are $`0`-hyperbolic with respect to
every base point
({name (scope := "TauCeti.GroupTheory.LambdaTree.GromovProduct")}`TauCeti.LambdaMetric.IsTree.even_dist_add_dist_sub_dist`
and
{name (scope := "TauCeti.GroupTheory.LambdaTree.GromovProduct")}`TauCeti.LambdaMetric.IsTree.min_dist_add_dist_sub_dist_le`).
This file proves the converse: a geodesic $`\Lambda`-metric space which, for _one_ base point $`v`,
is $`0`-hyperbolic and has its Gromov products in $`\Lambda`, is a $`\Lambda`-tree. This is the
criterion by which the spaces built from a based $`0`-hyperbolic object, such as a Lyndon length
function, are shown to be $`\Lambda`-trees.

Both conditions pass from one base point to every base point. Given them, a point of a segment from
$`x` to $`y` at distance at most $`(y \cdot z)_x` from $`x` lies on every segment from $`x` to $`z`,
which gives (T3), and two segments from $`w` whose other ends $`x`, $`y` satisfy
$`(x \cdot y)_w = 0` have a segment as their union, which gives (T2).

## Main results

* {forward}`TauCeti.LambdaMetric.even_dist_add_dist_sub_dist_of_forall`: if the Gromov products
  based at one point lie in $`\Lambda`, so do those based at any point.
* {forward}`TauCeti.LambdaMetric.min_dist_add_dist_sub_dist_le_of_forall`: $`0`-hyperbolicity with
  respect to one base point implies $`0`-hyperbolicity with respect to any base point.
* {forward}`TauCeti.LambdaMetric.IsGeodesic.isTree`: a geodesic $`\Lambda`-metric space which is
  $`0`-hyperbolic and has its Gromov products in $`\Lambda`, for one base point, is a
  $`\Lambda`-tree.

## References

* I. Chiswell, _Introduction to Λ-trees_, World Scientific, 2001, §1.2 ($`0`-hyperbolic
  $`\Lambda`-metric spaces and the change of base point) and §2.4 (the criterion).
-/

public section

namespace TauCeti.LambdaMetric

open Set

variable {Λ X : Type*} [AddCommGroup Λ] [LinearOrder Λ] [IsOrderedAddMonoid Λ]
  {d : LambdaMetric Λ X}

/-- If the Gromov products based at one point {lean}`v` lie in {lean}`Λ`, then so do the Gromov
products based at any point {lean}`t`. -/
theorem even_dist_add_dist_sub_dist_of_forall {v : X}
    (h : ∀ x y, Even (d v x + d v y - d x y)) (t x y : X) : Even (d t x + d t y - d x y) := by
  obtain ⟨a, ha⟩ := h t x
  obtain ⟨b, hb⟩ := h t y
  obtain ⟨c, hc⟩ := h x y
  exact ⟨d v t - a - b + c, by grind⟩

/-- A {lean}`Λ`-metric space which is $`0`-hyperbolic with respect to one base point {lean}`v` is
$`0`-hyperbolic with respect to any base point {lean}`t`. -/
theorem min_dist_add_dist_sub_dist_le_of_forall {v : X}
    (h : ∀ x y z, min (d v x + d v y - d x y) (d v y + d v z - d y z) ≤ d v x + d v z - d x z)
    (t x y z : X) :
    min (d t x + d t y - d x y) (d t y + d t z - d y z) ≤ d t x + d t z - d x z := by
  grind [h x y z, h t x y, h y t z, h t z y, h x t y, h x t z, d.symm y t, d.symm x t, d.symm z t,
    d.symm z y]

namespace IsSegment

variable {σ τ : Set X} {x y z : X}

/-- In a {lean}`Λ`-metric space which is $`0`-hyperbolic with respect to {lean}`x`, a point of a
segment from {lean}`x` to {lean}`y` whose distance from {lean}`x` is at most the Gromov product of
{lean}`y` and {lean}`z` based at {lean}`x` lies on every segment from {lean}`x` to {lean}`z`. -/
theorem mem_of_two_nsmul_dist_le
    (hx : ∀ y z t, min (d x y + d x z - d y z) (d x z + d x t - d z t) ≤ d x y + d x t - d y t)
    (hσ : d.IsSegment σ x y) (hτ : d.IsSegment τ x z) {u : X} (hu : u ∈ σ)
    (h : 2 • d x u ≤ d x y + d x z - d y z) : u ∈ τ := by
  rw [two_nsmul] at h
  obtain ⟨u', hu', hd⟩ := hτ.exists_dist_eq hτ.left_mem hτ.right_mem (d.nonneg x u)
    (by grind [d.triangle x z y, d.symm z y])
  have h₁ := hσ.dist_add_dist hu
  have h₂ := hτ.dist_add_dist hu'
  have : d u u' = 0 := by
    grind [hx u y z, hx u z u', d.nonneg u u', d.symm z u']
  rwa [d.eq_zero_iff.1 this]

/-- In a {lean}`Λ`-metric space which is $`0`-hyperbolic with respect to {lean}`x`, two segments
from {lean}`x`, to {lean}`y` and to {lean}`z`, intersect in a segment from {lean}`x` when the Gromov
product of {lean}`y` and {lean}`z` based at {lean}`x` lies in {lean}`Λ`: the intersection is the
part of either segment up to that distance from {lean}`x`. -/
theorem exists_isSegment_inter
    (hx : ∀ y z t, min (d x y + d x z - d y z) (d x z + d x t - d z t) ≤ d x y + d x t - d y t)
    (heven : Even (d x y + d x z - d y z)) (hσ : d.IsSegment σ x y) (hτ : d.IsSegment τ x z) :
    ∃ w, d.IsSegment (σ ∩ τ) x w := by
  obtain ⟨c, hc⟩ := heven
  have hc0 : 0 ≤ c := by grind [d.triangle y x z, d.symm y x]
  obtain ⟨w, hw, hwc⟩ := hσ.exists_dist_eq hσ.left_mem hσ.right_mem hc0
    (by grind [d.triangle x y z])
  refine ⟨w, ?_⟩
  convert hσ.isSegment_sep hσ.left_mem hw using 1
  ext u
  simp only [mem_inter_iff, mem_sep_iff, d.refl, hwc, uIcc_of_le hc0, mem_Icc]
  refine ⟨fun ⟨hu, hu'⟩ => ⟨hu, d.nonneg x u, ?_⟩, fun ⟨hu, _, _⟩ => ⟨hu, ?_⟩⟩
  · grind [hσ.dist_add_dist hu, hτ.dist_add_dist hu', d.triangle y u z, d.symm u y]
  · exact hσ.mem_of_two_nsmul_dist_le hx hτ hu (by rw [two_nsmul]; grind)

end IsSegment

/-- A geodesic {lean}`Λ`-metric space which, for some base point {lean}`v`, has its Gromov products
$`(x \cdot y)_v` in {lean}`Λ` and is $`0`-hyperbolic,
$`\min ((x \cdot y)_v, (y \cdot z)_v) \le (x \cdot z)_v`, is a {lean}`Λ`-tree. Both conditions are
stated for the doubled Gromov products $`d(v, x) + d(v, y) - d(x, y)`. -/
theorem IsGeodesic.isTree (hd : d.IsGeodesic) (v : X)
    (heven : ∀ x y, Even (d v x + d v y - d x y))
    (hhyp : ∀ x y z,
      min (d v x + d v y - d x y) (d v y + d v z - d y z) ≤ d v x + d v z - d x z) :
    d.IsTree where
  nonempty := ⟨v⟩
  isGeodesic := hd
  exists_isSegment_union {σ τ x y z} hσ hτ hστ := by
    have hy := min_dist_add_dist_sub_dist_le_of_forall hhyp y
    -- The point of `σ` at distance `(x · z)_y` from `y` lies on `τ`, so it is `y`.
    obtain ⟨c, hc⟩ := even_dist_add_dist_sub_dist_of_forall heven y x z
    obtain ⟨w, hw, hwc⟩ := hσ.symm.exists_dist_eq hσ.right_mem hσ.left_mem (r := c)
      (by grind [d.triangle x y z, d.symm x y]) (by grind [d.triangle y x z])
    have hwτ : w ∈ τ := hσ.symm.mem_of_two_nsmul_dist_le hy hτ hw (by rw [hwc, two_nsmul, hc])
    have hwy : w = y := by
      rw [← mem_singleton_iff, ← hστ]
      exact ⟨hw, hwτ⟩
    rw [hwy, d.refl] at hwc
    exact ⟨x, z, hσ.union hτ (by grind [d.symm x y])⟩
  exists_isSegment_inter {σ τ x y z} hσ hτ :=
    ⟨x, hσ.exists_isSegment_inter (min_dist_add_dist_sub_dist_le_of_forall hhyp x)
      (even_dist_add_dist_sub_dist_of_forall heven x y z) hτ⟩

end TauCeti.LambdaMetric
