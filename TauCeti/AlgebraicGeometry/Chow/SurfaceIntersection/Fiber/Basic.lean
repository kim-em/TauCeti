/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibre classes on a surface

Let $`X` be a projective scheme over a field $`k`, for instance a surface, and let
$`f : X \longrightarrow C` be a morphism to a scheme $`C`, typically a curve. If $`D = V(I)` is a
closed subscheme of $`C` whose inverse image $`F = f^{-1}(D) = V(f^{-1} I)` is an effective Cartier
divisor of dimension at most one, then $`F` is a union of fibres of $`f`, and every class pulled
back from $`C` is trivial on $`F` as soon as it is trivial on $`D`. Since the surface intersection
with $`\mathcal{O}_X(F)` is the degree on $`F`, such a class meets $`F` trivially:

$`\mathcal{O}_X(F) \cdot f^* b = 0` whenever $`b` restricts trivially to $`D`.

When $`D` is an effective Cartier divisor on $`C` with trivial Picard group, for instance a
$`k`-rational point, a closed point, or any finite set of closed points of a curve, the class
$`\mathcal{O}_X(F) = f^* \mathcal{O}_C(D)` is itself pulled back from $`C`, so two such fibres of
$`f` do not meet numerically, and in particular a fibre class is isotropic: $`F \cdot F = 0`.

Curves on $`X` meet pulled-back classes through their own degree. A section $`\sigma` of $`f` meets
$`f^* b` in the degree of $`b` on $`C`, and so meets the fibre over a $`k`-rational point once. A
curve $`i : C \longrightarrow X` whose composite with $`g : X \longrightarrow C'` is finite flat of
rank $`n` meets $`g^* b` in $`n` times the degree of $`b` on $`C'`, and so meets the fibre of $`g`
over a $`k`-rational point $`n` times.

For a product $`X = C \times_k C'` of schemes over $`k`, with projections $`f` and $`g`, the fibre
$`F_1 = f^{-1}(P)` over a $`k`-rational point $`P` of $`C` is a copy of $`C'`, on which $`g`
restricts to an isomorphism. The surface intersection of $`\mathcal{O}_X(F_1)` with a class pulled
back from $`C'` is therefore its degree on $`C'`. For $`k`-rational points $`P` of $`C` and $`P'` of
$`C'`, the two fibre classes $`F_1 = \{P\} \times C'` and $`F_2 = C \times \{P'\}` satisfy

$`F_1 \cdot F_1 = 0`, $`F_2 \cdot F_2 = 0`, $`F_1 \cdot F_2 = 1`,

the intersection table of the two rulings of $`\mathbb{P}^1 \times_k \mathbb{P}^1`, and of the
vertical and horizontal fibre classes of a product of curves used in the proof of the Weil bound via
surfaces. In that proof the diagonal of $`C \times_k C` is a section of both projections, and the
graph of the $`q`-power Frobenius is a section of the first projection covering the second factor
with rank $`q`, so the results on curves give their intersections with $`F_1` and $`F_2`.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_eq_zero)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_eq_zero`:
  $`\mathcal{O}_X(f^{-1} D) \cdot f^* b = 0` when $`b` is trivial on $`D`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_eq_zero)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_eq_zero`
  and
  {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_self_eq_zero)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_self_eq_zero`:
  two fibres over effective Cartier divisors meet trivially when the first divisor has trivial
  Picard group; in particular $`F \cdot F = 0`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_comp_eq_id)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_comp_eq_id`
  and
  {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_comap_eq_one_of_comp_eq_id)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_comap_eq_one_of_comp_eq_id`:
  a section $`\sigma` of $`f` has $`\sigma(C) \cdot f^* b = \deg b`, and meets the fibre over a
  rational point once.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_finrank_eq)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_finrank_eq`
  and
  {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_comap_eq_of_finrank_eq)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_comap_eq_of_finrank_eq`:
  a curve mapping to $`C'` finitely and flatly with rank $`n` has
  $`i(C) \cdot g^* b = n \cdot \deg b`, and meets the fibre over a rational point $`n` times.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_inv_of_isPullback)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_inv_of_isPullback`:
  on a product $`C \times_k C'`, the fibre over a rational point of $`C` pairs with $`g^* a` as the
  degree of $`a` on $`C'`.
* {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_self_eq_zero_of_isPullback)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_self_eq_zero_of_isPullback`
  and
  {forward (full := TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_comap_eq_one_of_isPullback)}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_comap_eq_one_of_isPullback`:
  the fibre classes over rational points of the two factors satisfy $`F_1 \cdot F_1 = 0` and
  $`F_1 \cdot F_2 = 1`; applied to the flipped square, the first also gives $`F_2 \cdot F_2 = 0`.

## References

* R. Hartshorne, _Algebraic Geometry_, Chapter V, Section 1 (Example 1.4.3 for
  $`\mathbb{P}^1 \times \mathbb{P}^1`) and Exercise 1.10 (the fibre classes of a product of curves
  in the proof of the Weil bound).
* J. S. Milne, _Algebraic Geometry_, Chapter 11, Example 11.55.
* The vanishing of the self-intersection of a fibre over a closed point follows the private lemma on
  the self-intersection of a fibre in [QPainleve's elementary transformations of
  rulings](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/RationalSurface/Ruling/ElementaryTransform.lean)
  (Apache-2.0), here for an arbitrary morphism and an arbitrary closed subscheme of the target.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Chow

section Fiber

variable (k : Type u) [Field k] {X C : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  (f : X ⟶ C) {I : C.IdealSheafData} (hF : (I.comap f).IsEffectiveCartier)

/-- *A divisor made of fibres meets pulled-back classes trivially.* Let $`f : X \longrightarrow C`
be a morphism from a projective scheme over {lean}`k`, and $`D = V(I)` a closed subscheme of
{lean}`C` whose inverse image $`F`, the zero locus of {lean}`I.comap f`, is an effective Cartier
divisor of dimension at most one. If a line-bundle class {lean}`b` on {lean}`C` restricts trivially
to $`D`, then $`\mathcal{O}_X(F) \cdot f^* b = 0`: the restriction of $`f^* b` to $`F` is pulled
back from $`D`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_eq_zero
    (hdim : topologicalKrullDim (I.comap f).subscheme ≤ 1) {b : LineBundleClass C}
    (hb : LineBundleClass.pullback I.subschemeι b = 1) :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback f b) = 0 := by
  have h := classIntersectionNumber_inv_mk_toInvertibleSheaf_inv k (I.comap f) hF hdim
    (LineBundleClass.pullback f b⁻¹)
  rw [LineBundleClass.intersectionNumber_pullback,
    ← Scheme.IdealSheafData.subschemeMap_subschemeι _ I f (I.le_map_comap f),
    LineBundleClass.intersectionNumber_def, ← LineBundleClass.pullback_comp] at h
  simpa [LineBundleClass.pullback_inv, hb] using h

/-- *Fibres over divisors with trivial Picard group do not meet numerically.* Let
$`f : X \longrightarrow C` be a morphism from a projective scheme over {lean}`k`, let $`D = V(I)` be
a closed subscheme of {lean}`C` with trivial Picard group, for instance a point or a finite set of
closed points, whose inverse image $`F`, the zero locus of {lean}`I.comap f`, is an effective
Cartier divisor of dimension at most one, and let $`D' = V(J)` be an effective Cartier divisor of
{lean}`C` whose inverse image $`F'`, the zero locus of {lean}`J.comap f`, is an effective Cartier
divisor. Then $`F \cdot F' = 0`, since $`\mathcal{O}_X(F') = f^* \mathcal{O}_C(D')` is trivial on
$`F`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_eq_zero
    (hdim : topologicalKrullDim (I.comap f).subscheme ≤ 1)
    [Subsingleton (LineBundleClass I.subscheme)] {J : C.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hF' : (J.comap f).IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF'.toInvertibleSheaf)⁻¹ = 0 := by
  rw [← hJ.pullback_mk_toInvertibleSheaf hF', ← LineBundleClass.pullback_inv]
  exact classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_eq_zero k f hF hdim
    (Subsingleton.elim _ _)

/-- *A fibre class is isotropic.* Let $`f : X \longrightarrow C` be a morphism from a projective
scheme over {lean}`k`, and $`D = V(I)` an effective Cartier divisor of {lean}`C` with trivial Picard
group, for instance a closed point of a regular curve, whose inverse image $`F`, the zero locus of
{lean}`I.comap f`, is an effective Cartier divisor of dimension at most one, such as the fibre of a
fibration of a surface over a curve. Then $`F \cdot F = 0`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_self_eq_zero
    (hdim : topologicalKrullDim (I.comap f).subscheme ≤ 1)
    [Subsingleton (LineBundleClass I.subscheme)] (hI : I.IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹ = 0 :=
  classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_eq_zero k f hF hdim hI hF

end Fiber

section Curve

variable (k : Type u) [Field k] {X C C' : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [C.Over (Spec (.of k))] [C'.Over (Spec (.of k))] [IsIntegral C]

/-- *A section meets pulled-back classes in their degree.* Let $`f : X \longrightarrow C` be a
morphism from a projective scheme over {lean}`k` to an integral scheme {lean}`C` of dimension at
most one, and let {lean}`σ` be a section of {lean}`f` over {lean}`k` which is a closed immersion
whose image $`\sigma(C)` is an effective Cartier divisor. Then for every line-bundle class {lean}`b`
on {lean}`C`, $`\mathcal{O}_X(\sigma(C)) \cdot f^* b` is the degree of {lean}`b`. For instance, the
diagonal of $`C \times_k C` and the graph of a morphism $`C \longrightarrow C'` in $`C \times_k C'`
are sections of the first projection. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_comp_eq_id
    (σ : C ⟶ X) [IsClosedImmersion σ] [σ.IsOver (Spec (.of k))] (hΓ : σ.ker.IsEffectiveCartier)
    {f : X ⟶ C} (hσ : σ ≫ f = 𝟙 C) (hC : topologicalKrullDim C ≤ 1) (b : LineBundleClass C) :
    classIntersectionNumber k X (LineBundleClass.mk hΓ.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback f b) = LineBundleClass.eulerDegree k b := by
  rw [classIntersectionNumber_inv_mk_ker k σ (comp_over σ (Spec (.of k))).symm hΓ hC,
    LineBundleClass.intersectionNumber_pullback, hσ, LineBundleClass.intersectionNumber_def,
    LineBundleClass.pullback_id]

/-- *A section meets the fibre over a rational point once.* Let $`f : X \longrightarrow C` be a
morphism from a projective scheme over {lean}`k` to an integral scheme {lean}`C` of dimension at
most one with finite-dimensional $`H^0(C, \mathcal{O})` and $`H^1(C, \mathcal{O})`, and let
{lean}`σ` be a section of {lean}`f` as in
{name}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_comp_eq_id`. If
{lean}`I` is an effective Cartier divisor of {lean}`C` cutting out a {lean}`k`-rational point $`P`,
whose inverse image $`F = f^{-1}(P)` is an effective Cartier divisor, then $`\sigma(C) \cdot F = 1`.
-/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_comap_eq_one_of_comp_eq_id
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]
    (σ : C ⟶ X) [IsClosedImmersion σ] [σ.IsOver (Spec (.of k))] (hΓ : σ.ker.IsEffectiveCartier)
    {f : X ⟶ C} (hσ : σ ≫ f = 𝟙 C) (hC : topologicalKrullDim C ≤ 1) {I : C.IdealSheafData}
    [IsIso (I.subschemeι ≫ C ↘ Spec (.of k))] (hI : I.IsEffectiveCartier)
    (hF : (I.comap f).IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hΓ.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹ = 1 := by
  rw [← hI.pullback_mk_toInvertibleSheaf hF, ← LineBundleClass.pullback_inv,
    classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_comp_eq_id k σ hΓ hσ hC,
    hI.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso k I]

variable [IsIntegral C'] [IsProper (C' ↘ Spec (.of k))] [RelativeDimensionLE 1 (C' ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 1)]

/-- *A curve covering {lean}`C'` meets pulled-back classes in a multiple of their degree.* Let
{lean}`X` be a projective scheme over {lean}`k` with a morphism $`g : X \longrightarrow C'` over
{lean}`k` to an integral proper curve, and let $`i : C \longrightarrow X` be a closed immersion over
{lean}`k` of an integral scheme of dimension at most one whose image is an effective Cartier
divisor. If $`i \gg g` is finite flat of constant rank {lean}`n`, then for every line-bundle class
{lean}`b` on {lean}`C'`, $`\mathcal{O}_X(i(C)) \cdot g^* b = n \cdot \deg b`. For instance the graph
of the $`q`-power Frobenius of a curve over $`\mathbb{F}_q` covers the second factor with $`n = q`.
-/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_finrank_eq
    (i : C ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))] (hΓ : i.ker.IsEffectiveCartier)
    (hC : topologicalKrullDim C ≤ 1) (g : X ⟶ C') [g.IsOver (Spec (.of k))] [IsFinite (i ≫ g)]
    [Flat (i ≫ g)] {n : ℕ} (hn : ∀ x, (i ≫ g).finrank x = n) (b : LineBundleClass C') :
    classIntersectionNumber k X (LineBundleClass.mk hΓ.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback g b) = n * LineBundleClass.eulerDegree k b := by
  rw [classIntersectionNumber_inv_mk_ker k i (comp_over i (Spec (.of k))).symm hΓ hC,
    LineBundleClass.intersectionNumber_pullback_of_finrank_eq k (i ≫ g) (𝟙 C') hn g
      (Category.comp_id _).symm,
    LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_id]

/-- *A curve covering {lean}`C'` with degree {lean}`n` meets the fibre over a rational point
{lean}`n` times.* In the situation of
{name}`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_finrank_eq`, let
{lean}`I'` be an effective Cartier divisor of {lean}`C'` cutting out a {lean}`k`-rational point
$`P'`, whose inverse image $`F = g^{-1}(P')` is an effective Cartier divisor. Then
$`i(C) \cdot F = n`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_comap_eq_of_finrank_eq
    (i : C ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))] (hΓ : i.ker.IsEffectiveCartier)
    (hC : topologicalKrullDim C ≤ 1) (g : X ⟶ C') [g.IsOver (Spec (.of k))] [IsFinite (i ≫ g)]
    [Flat (i ≫ g)] {n : ℕ} (hn : ∀ x, (i ≫ g).finrank x = n) {I' : C'.IdealSheafData}
    [IsIso (I'.subschemeι ≫ C' ↘ Spec (.of k))] (hI' : I'.IsEffectiveCartier)
    (hF : (I'.comap g).IsEffectiveCartier) :
    classIntersectionNumber k X (LineBundleClass.mk hΓ.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹ = n := by
  rw [← hI'.pullback_mk_toInvertibleSheaf hF, ← LineBundleClass.pullback_inv,
    classIntersectionNumber_inv_mk_toInvertibleSheaf_ker_pullback_of_finrank_eq k i hΓ hC g hn,
    hI'.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso k I', mul_one]

end Curve

section Product

variable (k : Type u) [Field k] {X C C' : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [C.Over (Spec (.of k))] [C'.Over (Spec (.of k))] {f : X ⟶ C} {g : X ⟶ C'}

/-- *The fibre of a product over a rational point pairs with classes as their degree.* Let
$`X = C \times_k C'` be a projective scheme over {lean}`k`, the fibre product of {lean}`C` and
{lean}`C'` over {lean}`k` with projections {lean}`f` and {lean}`g`, and let {lean}`I` cut out a
{lean}`k`-rational point $`P` of {lean}`C`, that is let $`V(I)` map isomorphically to
$`\operatorname{Spec} k`. If the fibre $`F = f^{-1}(P)` is an effective Cartier divisor and
{lean}`C'` has dimension at most one, then $`F` is a copy of {lean}`C'`, and for every line-bundle
class {lean}`a` on {lean}`C'`, $`\mathcal{O}_X(F) \cdot (g^* a)^{-1}` is minus the degree of
{lean}`a` on {lean}`C'`.
-/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_inv_of_isPullback
    (h : IsPullback f g (C ↘ Spec (.of k)) (C' ↘ Spec (.of k))) [g.IsOver (Spec (.of k))]
    {I : C.IdealSheafData} [IsIso (I.subschemeι ≫ C ↘ Spec (.of k))]
    (hF : (I.comap f).IsEffectiveCartier) (hC' : topologicalKrullDim C' ≤ 1)
    (a : LineBundleClass C') :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.pullback g a)⁻¹ = -LineBundleClass.eulerDegree k a := by
  -- The fibre `F` is the base change of the rational point `V(I) ≅ Spec k` along `C' ⟶ Spec k`.
  have := I.isIso_comap_subschemeι_comp_of_isPullback h
  rw [classIntersectionNumber_inv_mk_toInvertibleSheaf_inv k _ hF
      ((I.topologicalKrullDim_comap_subscheme_eq_of_isPullback h).trans_le hC'),
    LineBundleClass.intersectionNumber_pullback, LineBundleClass.intersectionNumber_def,
    LineBundleClass.eulerDegree_pullback_of_isIso _ (by
      rw [Category.assoc, comp_over g (Spec (.of k)),
        Scheme.IdealSheafData.over_eq_subschemeι_comp])]

/-- *The fibres of a product over rational points are isotropic.* Let $`X = C \times_k C'` be a
projective scheme over {lean}`k`, the fibre product of {lean}`C` and {lean}`C'` over {lean}`k` with
projections {lean}`f` and {lean}`g`, let {lean}`C'` have dimension at most one, and let {lean}`I` be
an effective Cartier divisor of {lean}`C` cutting out a {lean}`k`-rational point $`P`. If the fibre
$`F = f^{-1}(P) \cong C'` is an effective Cartier divisor, then $`F \cdot F = 0`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_self_eq_zero_of_isPullback
    (h : IsPullback f g (C ↘ Spec (.of k)) (C' ↘ Spec (.of k))) {I : C.IdealSheafData}
    [IsIso (I.subschemeι ≫ C ↘ Spec (.of k))] (hI : I.IsEffectiveCartier)
    (hF : (I.comap f).IsEffectiveCartier) (hC' : topologicalKrullDim C' ≤ 1) :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹ = 0 := by
  -- The rational point `V(I) ≅ Spec k` has a single point, so its Picard group is trivial.
  have : Subsingleton I.subscheme :=
    (I.subschemeι ≫ C ↘ Spec (.of k)).homeomorph.injective.subsingleton
  exact classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_self_eq_zero k f hF
    ((I.topologicalKrullDim_comap_subscheme_eq_of_isPullback h).trans_le hC') hI

/-- *The two fibre classes of a product meet once.* Let $`X = C \times_k C'` be a projective scheme
over {lean}`k`, the fibre product of {lean}`C` and {lean}`C'` over {lean}`k` with projections
{lean}`f` and {lean}`g`, where {lean}`C'` has dimension at most one and finite-dimensional
$`H^0(C', \mathcal{O})` and $`H^1(C', \mathcal{O})`. Let {lean}`I` cut out a {lean}`k`-rational
point $`P` of {lean}`C`, and let {lean}`I'` be an effective Cartier divisor of {lean}`C'` cutting
out a {lean}`k`-rational point $`P'`. If the fibres $`F_1 = f^{-1}(P) = \{P\} \times C'` and
$`F_2 = g^{-1}(P') = C \times \{P'\}` are effective Cartier divisors, then $`F_1 \cdot F_2 = 1`:
they meet transversally in the single rational point $`(P, P')`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_comap_comap_eq_one_of_isPullback
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C').obj 1)]
    (h : IsPullback f g (C ↘ Spec (.of k)) (C' ↘ Spec (.of k))) [g.IsOver (Spec (.of k))]
    {I : C.IdealSheafData} [IsIso (I.subschemeι ≫ C ↘ Spec (.of k))]
    {I' : C'.IdealSheafData} [IsIso (I'.subschemeι ≫ C' ↘ Spec (.of k))]
    (hI' : I'.IsEffectiveCartier) (hF : (I.comap f).IsEffectiveCartier)
    (hF' : (I'.comap g).IsEffectiveCartier) (hC' : topologicalKrullDim C' ≤ 1) :
    classIntersectionNumber k X (LineBundleClass.mk hF.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hF'.toInvertibleSheaf)⁻¹ = 1 := by
  rw [← hI'.pullback_mk_toInvertibleSheaf hF',
    classIntersectionNumber_inv_mk_toInvertibleSheaf_pullback_inv_of_isPullback k h hF hC',
    LineBundleClass.eulerDegree_mk, hI'.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso k I',
    neg_neg]

end Product

end TauCeti.AlgebraicGeometry.Chow
