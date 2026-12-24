/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.Riemannian.PathELength
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riemannian distance on inner product spaces and their convex open subsets

The standard Riemannian metric of an inner product space $`F` restricts to any open subset
$`U \subseteq F` through the open-submanifold instances of
{module}`TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic`. This file computes the resulting
Riemannian distance when $`U` is convex. Straight segments stay in $`U`, so every two points of
$`U` are joined by a curve of length exactly the ambient norm distance, while no curve can be
shorter than that chord. Hence

* the Riemannian extended distance of a convex open subset equals the ambient norm distance;
* with its ambient metric, a convex open subset satisfies {name}`IsRiemannianManifold`, which makes
  the ordinary-metric layer ({name}`dist`, closed balls, {name}`ProperSpace`,
  {name}`CompleteSpace`) available on it.

This computation lets examples such as the open unit ball use the ordinary metric presentation.
No finite-dimensionality assumption is needed: convexity is the only substantive hypothesis. The
general facts about path length used along the way live in their canonical modules:
{name}`TauCeti.Manifold.pathELength_lineMap`
({module}`TauCeti.Geometry.Manifold.Riemannian.PathELength`), and
{name}`TauCeti.Manifold.pathELength_subtypeVal_comp`
({module}`TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic`). That module also proves
{name}`TopologicalSpace.Opens.riemannianEDist_le_riemannianEDist_subtype`: restriction to any open
submanifold cannot decrease distance.

## Main results

* {forward}`TopologicalSpace.Opens.riemannianEDist_eq_enorm_sub_of_convex`: on a convex open
  subset, the restricted Riemannian extended distance is the ambient norm distance.
* {forward}`TopologicalSpace.Opens.isRiemannianManifold_of_convex`: the ambient metric makes a
  convex open subset a Riemannian manifold.
* {forward}`TopologicalSpace.Opens.exists_pathELength_eq_edist_of_convex`: any two points of a
  convex open subset are joined by a $`C^1` path whose Riemannian length is their distance.

## References

* The ambient distance computation adapts the proof of the {name}`IsRiemannianManifold` instance
  of an inner product space $`F` with the model $`\mathcal{I}(\mathbb{R}, F)` in
  [Mathlib, {module}`Mathlib.Geometry.Manifold.Riemannian.Basic`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Geometry/Manifold/Riemannian/Basic.lean)
  by S. Gouëzel.
* M. P. do Carmo, _Riemannian Geometry_, Birkhäuser, 1992, Ch. 1, §2 (arc length; the length of a
  segment).
-/

public section

open Manifold Set TopologicalSpace
open scoped Bundle ENNReal Manifold TauCeti

namespace TopologicalSpace.Opens

/-! ### Convex open subsets of an inner product space -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (U : Opens F)

/-- The length of a straight segment in a convex open subset is the ambient norm distance between
its endpoints. -/
theorem pathELength_convexSegment (hU : Convex ℝ (U : Set F)) (x y : U) :
    pathELength (M := U) 𝓘(ℝ, F) ((U : Set F).convexSegment hU x y) 0 1 =
      ‖((x : F) - (y : F))‖ₑ := by
  rw [TauCeti.Manifold.pathELength_subtypeVal_comp]
  apply (Manifold.pathELength_congr ((U : Set F).convexSegment_val_eqOn hU x y)).trans
  rw [← ContinuousAffineMap.coe_lineMap_eq]
  exact TauCeti.Manifold.pathELength_lineMap _ _

/-- *The Riemannian distance of a convex open subset is the ambient norm distance.* For an open
subset {lean}`U` of a real inner product space {lean}`F`, endowed with the restriction of the
standard Riemannian metric, the Riemannian extended distance between two points of {lean}`U` equals
their norm distance read in {lean}`F`: the straight segment stays in {lean}`U` and realizes the
distance. Together with {forward}`TopologicalSpace.Opens.isRiemannianManifold_of_convex`, this
identifies the ambient metric with the distance induced by the restricted Riemannian metric. -/
@[simp]
theorem riemannianEDist_eq_enorm_sub_of_convex (hU : Convex ℝ (U : Set F)) (x y : U) :
    riemannianEDist 𝓘(ℝ, F) x y = ‖((x : F) - (y : F))‖ₑ :=
  ((riemannianEDist_le_pathELength
      (contMDiffOn_convexSegment U hU x y)
      (Set.convexSegment_zero (U : Set F) hU x y)
      (Set.convexSegment_one (U : Set F) hU x y)
      zero_le_one).trans_eq
    (pathELength_convexSegment U hU x y)).antisymm
    (by
      have h := U.riemannianEDist_le_riemannianEDist_subtype (I := 𝓘(ℝ, F)) x y
      rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, F)) (x : F) (y : F),
        eDist_eq_eNorm_sub] at h)

/-- A convex open subset of an inner product space, endowed with its ambient metric, satisfies the
{name}`IsRiemannianManifold` predicate: its ambient extended distance is the infimum of the lengths
of $`C^1` curves, because that infimum is exactly the norm distance. -/
theorem isRiemannianManifold_of_convex (hU : Convex ℝ (U : Set F)) :
    IsRiemannianManifold 𝓘(ℝ, F) U :=
  ⟨fun x y ↦ by
    rw [Subtype.edist_eq, eDist_eq_eNorm_sub,
      riemannianEDist_eq_enorm_sub_of_convex U hU x y]⟩

/-! ### Distance-realizing segments in convex open subsets -/

/-- A straight segment in a convex open subset realizes the ambient distance between its
endpoints. -/
theorem pathELength_convexSegment_eq_edist (hU : Convex ℝ (U : Set F)) (x y : U) :
    pathELength (M := U) 𝓘(ℝ, F) ((U : Set F).convexSegment hU x y) 0 1 = edist x y := by
  rw [pathELength_convexSegment U hU x y, Subtype.edist_eq, eDist_eq_eNorm_sub]

/-- Any two points of a convex open subset of a real inner-product space are joined by a $`C^1`
path whose Riemannian length is their ambient distance. -/
theorem exists_pathELength_eq_edist_of_convex (hU : Convex ℝ (U : Set F)) (x y : U) :
    ∃ γ : ℝ → U, CMDiff[Icc 0 1] 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧
      pathELength 𝓘(ℝ, F) γ 0 1 = edist x y := by
  exact ⟨(U : Set F).convexSegment hU x y, contMDiffOn_convexSegment U hU x y,
    Set.convexSegment_zero (U : Set F) hU x y, Set.convexSegment_one (U : Set F) hU x y,
    pathELength_convexSegment_eq_edist U hU x y⟩

end InnerProductSpace

end TopologicalSpace.Opens
