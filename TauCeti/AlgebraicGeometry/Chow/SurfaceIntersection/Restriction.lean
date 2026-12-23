/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.IdealSheaf
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Normalization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Surface intersection as the degree on a Cartier curve

For an effective Cartier divisor $`D = V(I)` of dimension at most one on a projective scheme, the
surface pairing of $`\mathcal{O}_X(D)` with the inverse of a line-bundle class is the negative of
the degree of the restricted class. When $`D` is integral, negating the degree is equivalent to
inverting the restricted class, giving the comparison for an arbitrary line-bundle class without a
sign.

When the divisor is an integral proper curve, possibly singular, its degree can be read on the
normalization of the curve, which is regular.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_inv)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_inv`:
  the surface pairing of $`\mathcal{O}_X(V(I))` with $`a^{-1}` is the negative of the Euler degree
  of $`a` restricted to $`V(I)` when $`V(I)` has dimension at most one (possibly reducible or
  nonreduced).
* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf`:
  the surface intersection of $`\mathcal{O}_X(V(I))` with a line-bundle class is its degree on
  $`V(I)` when $`V(I)` is integral of dimension at most one.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_ker)}`Chow.classIntersectionNumber_inv_mk_ker`:
  the same comparison for an integral curve given by an arbitrary closed immersion
  $`i : C \longrightarrow X` whose ideal sheaf {name}`AlgebraicGeometry.Scheme.Hom.ker` of $`i` is
  effective Cartier.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_toLineBundleClass_of_isEffective)}`Chow.classIntersectionNumber_toLineBundleClass_of_isEffective`:
  the specialization to an effective Cartier divisor $`D` with integral sections subscheme.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_eulerDegree_pullback_fromNormalization)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_eulerDegree_pullback_fromNormalization`:
  when $`V(I)` is an integral proper curve, the pairing is the degree of the pullback to the
  normalization of $`V(I)`.

## References

* [The Stacks Project, Lemma 33.45.8, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU),
  the comparison in dimension two using the exact sequence of an effective Cartier divisor.
* The comparison for a curve given by an arbitrary closed immersion
  ({forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_ker)}`Chow.classIntersectionNumber_inv_mk_ker`)
  follows the source's comparison lemma for closed immersions whose kernel is effective Cartier in
  [QPainleve's surface intersection
  theory](https://github.com/q-painleve-lean/QPainleve/blob/4d6e61c9da24bd910dbec159db219d71bb0b5138/QPainleve/AlgebraicGeometry/Chow/SurfaceIntersection.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)

/-- If an effective Cartier divisor $`D = V(I)` has dimension at most one, the surface pairing of
$`\mathcal{O}_X(D)` with $`a^{-1}` is the negative of the Euler degree of {lean}`a` restricted to
$`D`. The divisor may be reducible or nonreduced. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_inv
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a⁻¹ =
      -LineBundleClass.intersectionNumber k I.subschemeι a := by
  have hdim₂ : topologicalKrullDim I.subscheme < (2 : ℕ) := hdim.trans_lt (by decide)
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have hO := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hdim₂ 1
  have hL := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hdim₂ a
  simp only [one_mul, LineBundleClass.pullback_one] at hO
  rw [classIntersectionNumber_eq, inv_inv, inv_inv,
    mul_comm (LineBundleClass.mk hI.toInvertibleSheaf), LineBundleClass.intersectionNumber_def,
    LineBundleClass.eulerDegree_eq_eulerCharBelow_sub]
  linarith

/-- The surface intersection of an effective Cartier divisor with a line-bundle class
is the degree of the restricted class on the divisor, when the divisor is integral
of dimension at most one. -/
@[stacks 0BEU "the dimension-two comparison, using the twisted ideal sequence"]
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf [IsIntegral I.subscheme]
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a =
      LineBundleClass.intersectionNumber k I.subschemeι a := by
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  have hinv := LineBundleClass.intersectionNumber_inv_of_isIntegral k I.subschemeι a
  simpa only [inv_inv, hinv, neg_neg] using
    classIntersectionNumber_inv_mk_toInvertibleSheaf_inv k I hI hdim a⁻¹

/-- *Intersection with an integral curve is the degree on it.* Let $`i : C \longrightarrow X` be a
closed immersion over {lean}`k` from an integral scheme of dimension at most one into a projective
{lean}`k`-scheme, whose ideal sheaf is an effective Cartier divisor. Then the surface intersection
of the class $`\mathcal{O}_X(C)`, the inverse of the class of the ideal sheaf, with a line-bundle
class {lean}`a` is the degree of {lean}`a` restricted to {lean}`C` along {lean}`i`. -/
theorem classIntersectionNumber_inv_mk_ker {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [IsIntegral C] (i : C ⟶ X) [IsClosedImmersion i]
    (hi : C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k)) (hI : i.ker.IsEffectiveCartier)
    (hC : topologicalKrullDim C ≤ 1) (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a =
      LineBundleClass.intersectionNumber k i a := by
  have : IsIntegral i.ker.subscheme := IsIntegral.of_isIso i.toImage
  have hdim : topologicalKrullDim i.ker.subscheme ≤ 1 := by
    rwa [← i.toImage.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  have he : i.toImage ≫ i.ker.subscheme ↘ Spec (.of k) = C ↘ Spec (.of k) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, ← Category.assoc, ← Scheme.Hom.imageι,
      i.toImage_imageι, hi]
  calc classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a
      _ = LineBundleClass.intersectionNumber k i.imageι a :=
        classIntersectionNumber_inv_mk_toInvertibleSheaf k i.ker hI hdim a
      _ = LineBundleClass.intersectionNumber k (i.toImage ≫ i.imageι) a := by
        rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
          ← LineBundleClass.pullback_comp]
        exact (LineBundleClass.eulerDegree_pullback_of_isIso i.toImage he _).symm
      _ = LineBundleClass.intersectionNumber k i a := by rw [i.toImage_imageι]

/-- For an effective Cartier divisor, the surface pairing of its native Cartier class
is the degree on the closed subscheme defined by its sections ideal. -/
theorem classIntersectionNumber_toLineBundleClass_of_isEffective [IsIntegral X]
    (D : Scheme.CartierDivisor X) (hD : D.IsEffective)
    [IsIntegral hD.sectionsIdealSheaf.subscheme]
    (hdim : topologicalKrullDim hD.sectionsIdealSheaf.subscheme ≤ 1)
    (a : LineBundleClass X) :
    classIntersectionNumber k X D.toLineBundleClass a =
      LineBundleClass.intersectionNumber k hD.sectionsIdealSheaf.subschemeι a := by
  simpa only [hD.mk_toInvertibleSheaf_sectionsIdealSheaf, inv_inv] using
    classIntersectionNumber_inv_mk_toInvertibleSheaf k hD.sectionsIdealSheaf
      hD.isEffectiveCartier_sectionsIdealSheaf hdim a

/-- *The surface pairing on the normalization of a Cartier curve.* For an effective Cartier divisor
$`C = V(I)` on a projective scheme over {lean}`k` which is an integral proper curve over {lean}`k`,
possibly singular, the surface intersection of $`\mathcal{O}_X(C)` with a line-bundle class is the
degree of the class pulled back along the normalization $`C' \longrightarrow C \longrightarrow X`.
-/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_eulerDegree_pullback_fromNormalization
    [I.subscheme.IsCurveOver k]
    [(I.subscheme.fromSpecStalk (genericPoint I.subscheme)).normalization.Over (Spec (.of k))]
    [(I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization.IsOver
      (Spec (.of k))]
    (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a =
      LineBundleClass.eulerDegree k (LineBundleClass.pullback
        ((I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization ≫
          I.subschemeι) a) := by
  rw [classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le, LineBundleClass.intersectionNumber_def,
    ← LineBundleClass.pullback_comp, LineBundleClass.eulerDegree_pullback_fromNormalization]

end TauCeti.AlgebraicGeometry.Chow
