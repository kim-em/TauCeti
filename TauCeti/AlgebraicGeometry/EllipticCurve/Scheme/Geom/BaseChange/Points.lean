/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.GroupLaw
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GroupLaw
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of points of an elliptic curve

Let $`E` be an elliptic curve over a scheme $`S` and $`E'` an elliptic curve over a scheme $`S'`,
and let $`g : E' \longrightarrow E` be a morphism lying over $`f : S' \longrightarrow S` such that
the square formed by $`g`, $`f` and the two structure morphisms is a pullback square, and carrying
the zero section of $`E'` to that of $`E`. Every $`S`-point $`P` of $`E` then has a base change
$`P'`, the unique $`S'`-point of $`E'` with $`P' \gg g = f \gg P`. This file shows that base change
of points is a homomorphism for the group laws on points
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback)}`EllipticCurveGeom.pointsPullback`),
that it is functorial in the pullback square, and that it is compatible with the ideal sheaves of
sections: the divisor $`[P']` on $`E'` is the inverse image of the divisor $`[P]` on $`E`
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.ker_pointsPullback_left)}`EllipticCurveGeom.ker_pointsPullback_left`).
This is what makes level structures defined through divisors of points, such as points of exact
order $`N`, pull back along base change; closed subgroup schemes are treated in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.ClosedSubgroup.Basic`.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback` applied to the hypotheses hg
  and h0: base change of $`S`-points of $`E` to $`S'`-points of $`E'`, as a group homomorphism.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsBaseChangeEquiv` applied to the
  hypotheses hg and h0: the group equivalence between points of $`E'` and points of $`E` valued
  in $`S'`.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.universalPoint E`: the diagonal section
  of $`E \times_S E`, as a point of the base change of $`E` to $`E`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.toBaseChangeSelf` applied to the
  hypothesis hg and $`P'`: the morphism from $`E'` to the base change of $`E` to $`E`, lying
  over the morphism $`S' \longrightarrow E` given by an $`S'`-point $`P'`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mul_left_comp_of_isPullback`: $`g` carries
  the sum of two points of $`E'`, with values in any scheme over $`S'`, to the sum of their images
  in $`E`;
  {forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.mul_left_comp_eq_of_isPullback)}`mul_left_comp_eq_of_isPullback`
  states this with the group law on points of $`E`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback_left_comp`: the base change
  $`P'` of $`P` satisfies $`P' \gg g = f \gg P`, and
  {forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.eq_pointsPullback_iff)}`eq_pointsPullback_iff`
  characterises it by this property.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback_id` and
  {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback_comp`: base change of points
  along the identity square is the identity, and along a pasted square it is the composite.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback_universalPoint`: every point
  of every base change of $`E` is the base change of the universal point, along the pullback square
  {forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_toBaseChangeSelf)}`isPullback_toBaseChangeSelf`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_zero_of_isPullback`: the zero
  section of $`E'` is the base change of the zero section of $`E`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.left_apply_eq_zero_iff_of_isPullback`: an
  $`S'`-point of $`E'` meets the zero section at $`s'` exactly when its image in $`E` meets the zero
  section of $`E` there; in particular
  ({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsPullback_left_apply_eq_zero_iff)}`pointsPullback_left_apply_eq_zero_iff`)
  the base change $`P'` of $`P` meets the zero section at a point $`s'` of $`S'` exactly when $`P`
  meets the zero section at $`f(s')`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pow_eq_one_iff_of_isPullback` and
  {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pow_left_apply_eq_zero_iff_of_isPullback`:
  compatible sections have multiples vanishing along the same base maps and base points.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.ker_pointsPullback_left`: the ideal sheaf of
  $`P'` is the inverse image of the ideal sheaf of $`P` along $`g`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 2.1 and Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S S' : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom S'}
  {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S} (hg : IsPullback g E'.structureMap E.structureMap f)
  (h0 : E'.zero ≫ g = f ≫ E.zero)

/-- An $`S`-point of an elliptic curve over $`S` is a section of its structure morphism. -/
@[reassoc (attr := simp)]
theorem left_comp_structureMap {T : Scheme.{u}} {C : EllipticCurveGeom T}
    (P : 𝟙_ (Over T) ⟶ Over.mk C.structureMap) : P.left ≫ C.structureMap = 𝟙 T := by
  simpa using Over.w P

-- The base change of an `S`-point of `E`, before it is bundled into a group homomorphism.
private noncomputable def pointPullback (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    𝟙_ (Over S') ⟶ Over.mk E'.structureMap :=
  Over.homMk (hg.lift (f ≫ P.left) (𝟙 S') (by simp)) (by simp)

@[reassoc]
private theorem pointPullback_left_comp (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    (pointPullback hg P).left ≫ g = f ≫ P.left :=
  hg.lift_fst _ _ _

include hg in
/-- An {lean}`S'`-point of {lean}`E'` is determined by its composite with {lean}`g`. -/
private theorem point_ext {P Q : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap}
    (h : P.left ≫ g = Q.left ≫ g) : P = Q := by
  ext1
  exact hg.hom_ext h (by simp)

include hg h0 in
/-- *Base change carries sums of points to sums of points.* For points {lean}`x` and {lean}`y` of
{lean}`E'` with values in a scheme {lean}`Z` over {lean}`S'`, the composite of their sum with
{lean}`g` is the sum, under the addition morphism of {lean}`E`, of the composites of {lean}`x` and
{lean}`y` with {lean}`g`. -/
theorem mul_left_comp_of_isPullback {Z : Over S'} (x y : Z ⟶ Over.mk E'.structureMap) :
    (x * y).left ≫ g = pullback.lift (x.left ≫ g) (y.left ≫ g)
      (by have hx := Over.w x; have hy := Over.w y; dsimp at hx hy
          simp [hg.w, reassoc_of% hx, reassoc_of% hy]) ≫ E.addition :=
  Over.mul_left_comp_of_mul_left_comp (G := Over.mk E.structureMap)
    (G' := Over.mk E'.structureMap) hg.w
    (by simpa only [mul_left, Over.mk_hom] using addition_comp_of_isPullback hg h0) x y

include hg h0 in
/-- *Base change carries sums of points to sums of points*, in terms of the group law on points of
{lean}`E`. If points {lean}`x` and {lean}`y` of {lean}`E'` with values in a scheme {lean}`Z` over
{lean}`S'` lie over points {lean}`x₀` and {lean}`y₀` of {lean}`E` with values in {lean}`Z`, viewed
as a scheme over {lean}`S`, then the sum of {lean}`x` and {lean}`y` lies over the sum of {lean}`x₀`
and {lean}`y₀`. The structure map {lean}`f'` of {lean}`Z` over {lean}`S` is identified with
{lean}`Z.hom ≫ f` by {lean}`e`. -/
theorem mul_left_comp_eq_of_isPullback {Z : Over S'} {x y : Z ⟶ Over.mk E'.structureMap}
    {f' : Z.left ⟶ S} (e : Z.hom ≫ f = f')
    {x₀ y₀ : Over.mk f' ⟶ Over.mk E.structureMap} (hx : x.left ≫ g = x₀.left)
    (hy : y.left ≫ g = y₀.left) : (x * y).left ≫ g = (x₀ * y₀).left := by
  subst f'
  rw [mul_left_comp_of_isPullback hg h0, hom_mul_left]
  congr 1
  apply pullback.hom_ext <;> simp [hx, hy]

/-- *Base change of points of an elliptic curve.* For a morphism $`g : E' \longrightarrow E` of
elliptic curves lying over $`f : S' \longrightarrow S`, forming a pullback square with the structure
morphisms and carrying the zero section of {lean}`E'` to that of {lean}`E`, the base change of an
{lean}`S`-point $`P` of {lean}`E` is the unique {lean}`S'`-point $`P'` of {lean}`E'` with
$`P' \gg g = f \gg P` ({forward}`eq_pointsPullback_iff`). Base change of points is a homomorphism
for the group laws on points. -/
noncomputable def pointsPullback :
    (𝟙_ (Over S) ⟶ Over.mk E.structureMap) →* (𝟙_ (Over S') ⟶ Over.mk E'.structureMap) where
  toFun := pointPullback hg
  map_one' := point_ext hg <| by
    simp [pointPullback_left_comp, h0]
  map_mul' P Q := point_ext hg <| by
    rw [mul_left_comp_of_isPullback hg h0, pointPullback_left_comp, hom_mul_left, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp [pointPullback_left_comp]

/-- Points of a base change are the points of the original elliptic curve valued in the
new base. Composition with the pullback projection gives an equivalence of groups. -/
noncomputable def pointsBaseChangeEquiv :
    (𝟙_ (Over S') ⟶ Over.mk E'.structureMap) ≃*
      (Over.mk f ⟶ Over.mk E.structureMap) where
  toFun P := Over.homMk (P.left ≫ g) (by simp [Category.assoc, hg.w])
  invFun Q := Over.homMk (hg.lift Q.left (𝟙 S') (by simpa using Over.w Q)) (by simp)
  left_inv P := point_ext hg (by simp)
  right_inv Q := by ext1; simp
  map_mul' P Q := by
    ext1
    exact mul_left_comp_eq_of_isPullback hg h0 (Category.id_comp f) rfl rfl

/-- The underlying morphism of the point corresponding to a base-changed point is its
composite with the pullback projection. -/
@[simp]
theorem pointsBaseChangeEquiv_left (P : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    (pointsBaseChangeEquiv hg h0 P).left = P.left ≫ g := by
  rfl

/-- The {lean}`S'`-point of {lean}`E'` given by a point {lean}`x` of {lean}`E` with values in
{lean}`S'` is the unique section $`P` of {lean}`E'` with $`P \gg g = x`. -/
@[reassoc (attr := simp)]
theorem pointsBaseChangeEquiv_symm_apply_left_comp (x : Over.mk f ⟶ Over.mk E.structureMap) :
    ((pointsBaseChangeEquiv hg h0).symm x).left ≫ g = x.left :=
  hg.lift_fst _ _ _

/-- The base change $`P'` of a point {lean}`P` satisfies $`P' \gg g = f \gg P`. -/
@[reassoc (attr := simp)]
theorem pointsPullback_left_comp (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    (pointsPullback hg h0 P).left ≫ g = f ≫ P.left :=
  pointPullback_left_comp hg P

/-- *The characterising property of the base change of a point*: an {lean}`S'`-point {lean}`Q` of
{lean}`E'` is the base change of the {lean}`S`-point {lean}`P` of {lean}`E` exactly when
$`Q \gg g = f \gg P`. -/
theorem eq_pointsPullback_iff {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    {Q : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap} :
    Q = pointsPullback hg h0 P ↔ Q.left ≫ g = f ≫ P.left :=
  ⟨fun h ↦ h ▸ pointsPullback_left_comp hg h0 P,
    fun h ↦ point_ext hg (h.trans (pointsPullback_left_comp hg h0 P).symm)⟩

/-- *Base change of points along the identity square* is the identity. -/
@[simp]
theorem pointsPullback_id (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    pointsPullback (.id_horiz E.structureMap) (by simp) P = P :=
  ((eq_pointsPullback_iff _ _).mpr (by simp)).symm

/-- *Base change of points is functorial*: base change of points along a pasted pullback square
is the composite of the base changes along the two squares. -/
theorem pointsPullback_comp {S'' : Scheme.{u}} {E'' : EllipticCurveGeom S''}
    {g' : E''.carrier ⟶ E'.carrier} {f' : S'' ⟶ S'}
    (hg' : IsPullback g' E''.structureMap E'.structureMap f') (h0' : E''.zero ≫ g' = f' ≫ E'.zero)
    (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    pointsPullback (hg'.paste_horiz hg) (by simp [reassoc_of% h0', h0]) P =
      pointsPullback hg' h0' (pointsPullback hg h0 P) :=
  ((eq_pointsPullback_iff _ _).mpr (by simp)).symm

variable (E) in
/-- The *universal point* of {lean}`E`: the diagonal section of $`E \times_S E`, viewed as a point
of the base change of {lean}`E` to {lean}`E` itself. Every point of every base change of {lean}`E`
is a base change of it, along the morphism to {lean}`E` that the point defines
({forward}`pointsPullback_universalPoint`). -/
noncomputable def universalPoint :
    𝟙_ (Over E.carrier) ⟶ Over.mk (E.baseChange E.structureMap).structureMap :=
  Over.homMk ((E.isPullback_baseChange E.structureMap).lift (𝟙 _) (𝟙 _) (by simp)) (by simp)

/-- The universal point composed with the projection to {lean}`E` is the identity. -/
@[reassoc (attr := simp)]
theorem universalPoint_left_baseChangeIso_hom_fst :
    (E.universalPoint).left ≫ (E.baseChangeIso E.structureMap).hom ≫
      pullback.fst E.structureMap E.structureMap = 𝟙 E.carrier :=
  (E.isPullback_baseChange E.structureMap).lift_fst _ _ _

/-- The morphism from a base change {lean}`E'` of {lean}`E` to the base change of {lean}`E` to
{lean}`E` itself, lying over the morphism $`S' \longrightarrow E` given by an {lean}`S'`-point
{lean}`P'` of {lean}`E'`. -/
noncomputable def toBaseChangeSelf (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    E'.carrier ⟶ (E.baseChange E.structureMap).carrier :=
  (E.isPullback_baseChange E.structureMap).lift g (E'.structureMap ≫ P'.left ≫ g)
    (by simp [hg.w])

/-- {name}`toBaseChangeSelf` composed with the projection to {lean}`E` is {lean}`g`. -/
theorem toBaseChangeSelf_fst (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    toBaseChangeSelf hg P' ≫ (E.baseChangeIso E.structureMap).hom ≫
      pullback.fst E.structureMap E.structureMap = g :=
  (E.isPullback_baseChange E.structureMap).lift_fst _ _ _

/-- {name}`toBaseChangeSelf` lies over the morphism $`S' \longrightarrow E` given by the point
{lean}`P'`. -/
theorem toBaseChangeSelf_structureMap (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    toBaseChangeSelf hg P' ≫ (E.baseChange E.structureMap).structureMap =
      E'.structureMap ≫ P'.left ≫ g :=
  (E.isPullback_baseChange E.structureMap).lift_snd _ _ _

/-- {lean}`E'` is the base change of the base change of {lean}`E` to {lean}`E` along the morphism
$`S' \longrightarrow E` given by an {lean}`S'`-point {lean}`P'` of {lean}`E'`, via
{name}`toBaseChangeSelf`. -/
theorem isPullback_toBaseChangeSelf (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    IsPullback (toBaseChangeSelf hg P') E'.structureMap (E.baseChange E.structureMap).structureMap
      (P'.left ≫ g) := by
  -- paste with the pullback square of `E ×_S E ⟶ E` over `E ⟶ S` to recover `hg`
  refine .of_right (h₁₂ := (E.baseChangeIso E.structureMap).hom ≫ pullback.fst _ _) ?_
    (toBaseChangeSelf_structureMap hg P') (E.isPullback_baseChange E.structureMap)
  have hw : (P'.left ≫ g) ≫ E.structureMap = f := by simp [hg.w]
  rwa [toBaseChangeSelf_fst, hw]

include h0 in
/-- {name}`toBaseChangeSelf` carries the zero section of {lean}`E'` to that of the base change of
{lean}`E` to {lean}`E`. -/
theorem zero_toBaseChangeSelf (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    E'.zero ≫ toBaseChangeSelf hg P' = (P'.left ≫ g) ≫ (E.baseChange E.structureMap).zero := by
  apply (E.isPullback_baseChange E.structureMap).hom_ext
  · rw [Category.assoc, toBaseChangeSelf_fst, h0]
    simp [reassoc_of% hg.w, pullbackSection_fst]
  · simp [toBaseChangeSelf_structureMap]

include h0 in
/-- *Every point of a base change of {lean}`E` is a base change of the universal point*, along the
morphism $`S' \longrightarrow E` it defines. -/
theorem pointsPullback_universalPoint (P' : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap) :
    pointsPullback (isPullback_toBaseChangeSelf hg P') (zero_toBaseChangeSelf hg h0 P')
      E.universalPoint = P' := by
  refine ((eq_pointsPullback_iff _ _).mpr ?_).symm
  apply (E.isPullback_baseChange E.structureMap).hom_ext
  · simp [toBaseChangeSelf_fst]
  · simp [toBaseChangeSelf_structureMap, universalPoint]

/-- Along a morphism $`t : T \longrightarrow S'`, the base change $`P'` of an {lean}`S`-point
{lean}`P` of {lean}`E` agrees with the zero section of {lean}`E'` exactly when {lean}`P` agrees with
the zero section of {lean}`E` along $`t \gg f`. -/
theorem comp_pointsPullback_left_eq_comp_zero_iff (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap)
    {T : Scheme.{u}} (t : T ⟶ S') :
    t ≫ (pointsPullback hg h0 P).left = t ≫ E'.zero ↔ (t ≫ f) ≫ P.left = (t ≫ f) ≫ E.zero :=
  ⟨fun h ↦ by simpa [h0] using congr($h ≫ g),
    fun h ↦ hg.hom_ext (by simpa [h0] using h) (by simp)⟩

include hg h0 in
/-- *The zero section of a base change is the base change of the zero section.* For a pullback
square of elliptic curves over $`f : S' \longrightarrow S`, the square formed by the zero sections,
{lean}`f` and {lean}`g` is a pullback square. -/
theorem isPullback_zero_of_isPullback : IsPullback E'.zero f g E.zero := by
  refine IsPullback.of_right ?_ h0 hg.flip
  rw [E'.zero_comp, E.zero_comp]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

include hg h0 in
/-- *A section of a base change meets the zero section where its image does.* For a pullback square
of elliptic curves over $`f : S' \longrightarrow S`, an {lean}`S'`-point {lean}`P` of {lean}`E'`
meets the zero section of {lean}`E'` at a point {lean}`s'` of {lean}`S'` exactly when {lean}`g`
sends $`P(s')` to the value of the zero section of {lean}`E` at {lean}`f s'`. -/
theorem left_apply_eq_zero_iff_of_isPullback (P : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap)
    (s' : S') : P.left s' = E'.zero s' ↔ g (P.left s') = E.zero (f s') := by
  refine ⟨fun h ↦ by rw [h, ← Scheme.Hom.comp_apply, h0, Scheme.Hom.comp_apply], fun h ↦ ?_⟩
  -- `P s'` lies in the fibre product `E' ×_E S` of `g` and the zero section, which is `S'`
  have hP := isPullback_zero_of_isPullback hg h0
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (P.left s') (f s') h
  have hw : E'.zero (hP.isoPullback.inv z) = P.left s' := by
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hz]
  have hs : hP.isoPullback.inv z = s' := by
    rw [← section_apply E'.zero_comp (hP.isoPullback.inv z), hw,
      section_apply (left_comp_structureMap P)]
  rw [← hw, hs]

/-- *A base-changed point meets the zero section exactly over the points where the original point
does.* For a pullback square of elliptic curves over $`f : S' \longrightarrow S` and an
{lean}`S`-point {lean}`P` of {lean}`E`, the base change $`P'` of {lean}`P` agrees with the zero
section of {lean}`E'` at a point {lean}`s'` of {lean}`S'` if and only if {lean}`P` agrees with the
zero section of {lean}`E` at {lean}`f s'`. -/
theorem pointsPullback_left_apply_eq_zero_iff (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap)
    (s' : S') :
    (pointsPullback hg h0 P).left s' = E'.zero s' ↔ P.left (f s') = E.zero (f s') := by
  rw [left_apply_eq_zero_iff_of_isPullback hg h0, ← Scheme.Hom.comp_apply,
    pointsPullback_left_comp, Scheme.Hom.comp_apply]

include hg h0 in
/-- For compatible sections in a cartesian square of pointed elliptic curves, a multiple of
the pulled-back section is zero exactly when the original multiple is zero along the base map. -/
theorem pow_eq_one_iff_of_isPullback
    {P : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap}
    {Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hP : P.left ≫ g = f ≫ Q.left) (n : ℕ) :
    P ^ n = 1 ↔ f ≫ (Q ^ n).left = f ≫ E.zero := by
  rw [(eq_pointsPullback_iff hg h0).mpr hP, ← map_pow]
  simpa [Over.OverMorphism.ext_iff, hom_one_left] using
    comp_pointsPullback_left_eq_comp_zero_iff hg h0 (Q ^ n) (𝟙 S')

include hg h0 in
/-- For compatible sections in a cartesian square of pointed elliptic curves, their multiples
meet the zero sections at corresponding points of the bases. -/
theorem pow_left_apply_eq_zero_iff_of_isPullback
    {P : 𝟙_ (Over S') ⟶ Over.mk E'.structureMap}
    {Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hP : P.left ≫ g = f ≫ Q.left) (n : ℕ) (s' : S') :
    (P ^ n).left s' = E'.zero s' ↔ (Q ^ n).left (f s') = E.zero (f s') := by
  rw [(eq_pointsPullback_iff hg h0).mpr hP, ← map_pow]
  exact pointsPullback_left_apply_eq_zero_iff hg h0 (Q ^ n) s'

/-- *The divisor of a base-changed point.* The ideal sheaf of the base change $`P'` of an
{lean}`S`-point {lean}`P` of {lean}`E`, which cuts out the divisor $`[P']` on {lean}`E'`, is the
inverse image along {lean}`g` of the ideal sheaf of {lean}`P`. -/
theorem ker_pointsPullback_left (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    (pointsPullback hg h0 P).left.ker = P.left.ker.comap g := by
  have := P.left.isClosedImmersion_of_comp_eq_id (f := E.structureMap) (left_comp_structureMap P)
  refine Scheme.IdealSheafData.ker_eq_comap_of_isPullback (g := f) _ ?_
  -- The square `P' ≫ g = f ≫ P` is the left half of a pasted square whose outer rectangle, the
  -- composite of `P'` and `P` with the structure morphisms, is the identity square over `f`.
  refine IsPullback.of_right ?_ (pointsPullback_left_comp hg h0 P) hg.flip
  rw [left_comp_structureMap, left_comp_structureMap]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
