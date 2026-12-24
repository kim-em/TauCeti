/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.CircleFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientations on open subsets of the family of positive-period circles

An open subset $`U` of the family of positive-period circles {name}`TauCeti.CircleFamily` is a
manifold with the charts restricted from the family, and the orientation of the family restricts to
$`U` by {name}`TauCeti.Manifold.Orientation.restrict`. This file shows that the restriction keeps
the laws of the orientation of the family, for every open subset, including those that are not
products of an open subset of the half-line of periods and an open subset of a circle.

* *The oriented atlas.* The coordinate changes of the family preserve orientation, so the atlas
  of $`U`, made of the restricted charts, is oriented, and its orientation is the restriction of the
  orientation of the family
  ({forward}`TauCeti.CircleFamily.restrict_orientation_eq_isOrientedAtlas_orientation`).
* *Restricted maps.* Let $`A` be the normalization
  $`N : C \to \mathbb{R}_{>0} \times \operatorname{AddCircle}(1)` or the real cover
  $`Q : \mathbb{R}_{>0} \times \mathbb{R} \to C`, and $`f : U \to V` its restriction to open
  subsets, {forward_lean}`Subtype.val ∘ f = A ∘ Subtype.val`, which exists for every open
  $`U \subseteq A^{-1}(V)`. Then $`f` preserves the restricted orientations, as $`A` preserves the
  orientations
  ({name}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_iff_of_comp_eq`). The
  corresponding laws of the angle and time forms are in
  {module -checked}`TauCeti.Geometry.Manifold.DifferentialForm.CircleFamily.Opens`.

Successive restrictions to open subsets $`U \le W` are compatible
({name}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_inclusion`), and restriction
commutes with products of orientations
({name}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_prod_restrict_of_comp_eq`).

## Main results

* {forward}`TauCeti.CircleFamily.restrict_orientation_eq_isOrientedAtlas_orientation`: the
  restricted orientation of the family is the orientation of the oriented atlas of the open subset.
* {forward}`TauCeti.CircleFamily.isOrientationPreservingAt_restrict_of_comp_eq_normalization`:
  restricted normalizations.
* {forward}`TauCeti.CircleFamily.isOrientationPreservingAt_restrict_of_comp_eq_representative`:
  restricted real covers.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 15 (restriction of orientations to open
  submanifolds).
-/

public section

noncomputable section

open TopologicalSpace TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace TauCeti

namespace CircleFamily

/-- *The oriented atlas of an open subset of the family.* The charts of an open subset {lean}`U` of
the family are the restricted charts of the family, whose coordinate changes preserve orientation.
The orientation of this oriented atlas, in which the standard frame $`((1, 0), (0, 1))` of
$`\mathbb{R} \times \mathbb{R}` is positive, is the restriction to {lean}`U` of the orientation of
the family. -/
theorem restrict_orientation_eq_isOrientedAtlas_orientation {n : ℕ∞ω} [NeZero n]
    (U : Opens CircleFamily) :
    CircleFamily.orientation.restrict U =
      (isOrientedAtlas_atlas (𝓘(ℝ).prod 𝓘(ℝ)) n U).orientation
        (Module.Basis.finTwoProd ℝ).orientation (by simp) := by
  rw [orientation_eq_isOrientedAtlas_orientation (n := n), restrict_isOrientedAtlas_orientation]

/-- A restriction $`f : U \to V` of the normalization
$`N : C \to \mathbb{R}_{>0} \times \operatorname{AddCircle}(1)` to open subsets preserves the
restricted orientations: that of the family on {lean}`U`, and the product of the standard
orientations of $`\mathbb{R}_{>0}` and of {lean}`AddCircle (1 : ℝ)` on {lean}`V`. -/
theorem isOrientationPreservingAt_restrict_of_comp_eq_normalization {n : ℕ∞ω}
    {U : Opens CircleFamily} {V : Opens (PositivePeriod × AddCircle (1 : ℝ))} {f : U → V}
    (hf : Subtype.val ∘ f = normalization n ∘ Subtype.val) (z : U) :
    IsOrientationPreservingAt (CircleFamily.orientation.restrict U)
      ((periodOrientation.prod (AddCircle.orientation 1)).restrict V) f z :=
  (isOrientationPreservingAt_restrict_iff_of_comp_eq hf _ _ z).mpr
    (isOrientationPreservingAt_normalization n z)

/-- A restriction $`f : U \to V` of the real cover $`Q(p, t) = (p, [t]_p)` to open subsets preserves
the restricted orientations: the product of the standard orientations of $`\mathbb{R}_{>0}` and of
$`\mathbb{R}` on {lean}`U`, and that of the family on {lean}`V`. -/
theorem isOrientationPreservingAt_restrict_of_comp_eq_representative
    {U : Opens (PositivePeriod × ℝ)} {V : Opens CircleFamily} {f : U → V}
    (hf : Subtype.val ∘ f = representative ∘ Subtype.val) (y : U) :
    IsOrientationPreservingAt
      ((periodOrientation.prod Manifold.Orientation.real).restrict U)
      (CircleFamily.orientation.restrict V) f y :=
  (isOrientationPreservingAt_restrict_iff_of_comp_eq hf _ _ y).mpr
    (isOrientationPreservingAt_representative y)

end CircleFamily

end TauCeti
