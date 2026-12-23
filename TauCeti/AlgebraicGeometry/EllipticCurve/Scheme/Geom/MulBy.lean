/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.GroupLaw
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GroupLaw
import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by an integer on an elliptic curve over a scheme

Let $`E` be an elliptic curve over a scheme $`S`, with its group law: the object
{name (full := CategoryTheory.Over.mk)}`Over.mk` $`\pi` of {name}`CategoryTheory.Over` $`S`, for
the structure morphism $`\pi : E \longrightarrow S`, is a commutative group object
({name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.grpObj)}`EllipticCurveGeom.grpObj`). For
an integer $`n`, multiplication by $`n` is the endomorphism $`[n] : E \longrightarrow E` over $`S`
that sends a point $`x` of $`E`, with values in any $`T` over $`S`, to $`n \cdot x`, written $`x^n`
for the multiplicative group law on points. It is defined as the $`n`-th power of the identity of
$`E` in the commutative group of points of $`E` with values in $`E` itself, and it is a homomorphism
of group schemes over $`S`, so that {name}`CategoryTheory.Grp.ofHom` applied to
{forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy` $`E` $`n` is the corresponding morphism
of $`\operatorname{Grp}(\operatorname{Over}(S))`, to which the kernel constructions for group
schemes apply.

On underlying schemes, $`[0]` is the composite of the structure morphism and the zero section,
$`[-1]` is the negation morphism and $`[m + n]` is the sum of $`[m]` and $`[n]` under the addition
morphism. Multiplication by an integer commutes with every homomorphism of group schemes, and with
arbitrary base change: a pointed morphism of elliptic curves forming a pullback square over a
morphism of bases carries $`[n]` to $`[n]`.

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy E n`: multiplication by
  $`n : \mathbb{Z}` on $`E`, an endomorphism of the object over $`S` given by the structure morphism
  $`E \longrightarrow S` in {name}`CategoryTheory.Over` $`S`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isMonHom_mulBy`: multiplication by $`n` is a
  homomorphism of group schemes over $`S`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.comp_mulBy`: it sends a point $`x` to
  $`x^n`, so an $`S`-point is killed by $`n` exactly when $`[n]` carries it to the zero section
  ({forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.zpow_eq_one_iff_left_comp_mulBy_left`).
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_add`,
  {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_neg` and
  {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_mul`: $`[m + n] = [m] \cdot [n]`,
  $`[-n] = [n]^{-1}` and $`[m \cdot n] = [n] \gg [m]`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_comp`: every homomorphism of elliptic
  curves over $`S` commutes with multiplication by $`n`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isProper_mulBy_left`: multiplication by $`n`
  is proper.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.locallyOfFinitePresentation_mulBy_left`:
  multiplication by $`n` is locally of finite presentation.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_zero_left`,
  {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_neg_one_left` and
  {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_add_left`: $`[0]`, $`[-1]` and
  $`[m + n]` on underlying schemes.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_left_comp_of_isPullback`:
  multiplication by $`n` commutes with base change.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_mulBy_left_of_isPullback`:
  multiplication by $`n` on a base change of $`E` is the base change of multiplication by $`n` on
  $`E`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mulBy_left_baseChangeIso_hom_fst`: the
  projection from the base change {name}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChange` of
  $`E` along $`f` to $`E` carries $`[n]` to $`[n]`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, 2.3.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)

/-- The structure map of an elliptic curve regarded as a group object over {lean}`S` is smooth. -/
instance smooth_overMk_hom : Smooth (Over.mk E.structureMap).hom :=
  SmoothOfRelativeDimension.smooth 1 E.structureMap

/-- The structure map of an elliptic curve regarded as a group object over {lean}`S` is proper. -/
instance isProper_overMk_hom : IsProper (Over.mk E.structureMap).hom :=
  inferInstanceAs (IsProper E.structureMap)

/-! ### Multiplication by an integer -/

/-- *Multiplication by an integer* $`[n] : E \longrightarrow E` on an elliptic curve {lean}`E` over
a scheme {lean}`S`, as an endomorphism of {lean}`E` in {lean}`Over S`. It is the {lean}`n`-th power
of the identity of {lean}`E` for the group law on points of {lean}`E`, and it sends every point $`x`
of {lean}`E` to $`x^n` ({forward}`comp_mulBy`). -/
noncomputable def mulBy (n : ℤ) : Over.mk E.structureMap ⟶ Over.mk E.structureMap :=
  𝟙 _ ^ n

/-- Multiplication by {lean}`n` is the {lean}`n`-th power of the identity for the group law on
points. -/
theorem mulBy_eq_zpow (n : ℤ) : E.mulBy n = 𝟙 _ ^ n :=
  (rfl)

/-- Multiplication by {lean}`n` sends a point {lean}`x` of {lean}`E`, with values in any {lean}`Z`
over {lean}`S`, to $`x^n`. -/
@[reassoc (attr := simp)]
theorem comp_mulBy {Z : Over S} (x : Z ⟶ Over.mk E.structureMap) (n : ℤ) :
    x ≫ E.mulBy n = x ^ n := by
  rw [mulBy_eq_zpow, GrpObj.comp_zpow, Category.comp_id]

/-- *Multiplication by {lean}`n` is a homomorphism of group schemes.* -/
instance isMonHom_mulBy (n : ℤ) : IsMonHom (E.mulBy n) := by
  -- `𝟙 _ ^ n` is the underlying morphism of the `n`-th power of the identity of `E` in the
  -- category `Grp (Over S)` of group schemes over `S`
  have h := (𝟙 (Grp.mk (Over.mk E.structureMap)) ^ n).hom.isMonHom_hom
  rwa [Grp.Hom.hom_hom_zpow, Grp.id_hom_hom] at h

/-- $`[0]` is the zero point of the group of points of {lean}`E` with values in {lean}`E`. -/
@[simp]
theorem mulBy_zero : E.mulBy 0 = 1 := by
  simp [mulBy_eq_zpow]

/-- $`[1]` is the identity. -/
@[simp]
theorem mulBy_one : E.mulBy 1 = 𝟙 _ := by
  simp [mulBy_eq_zpow]

/-- $`[m + n]` is the product of $`[m]` and $`[n]` for the group law on points. -/
@[simp]
theorem mulBy_add (m n : ℤ) : E.mulBy (m + n) = E.mulBy m * E.mulBy n := by
  simp [mulBy_eq_zpow, zpow_add]

/-- $`[-n]` is the inverse of $`[n]` for the group law on points. -/
@[simp]
theorem mulBy_neg (n : ℤ) : E.mulBy (-n) = (E.mulBy n)⁻¹ := by
  simp [mulBy_eq_zpow]

/-- $`[m - n]` is the quotient of $`[m]` by $`[n]` for the group law on points. -/
@[simp]
theorem mulBy_sub (m n : ℤ) : E.mulBy (m - n) = E.mulBy m / E.mulBy n := by
  simp [sub_eq_add_neg, div_eq_mul_inv]

/-- $`[m \cdot n]` is $`[n]` followed by $`[m]`. -/
@[simp]
theorem mulBy_mul (m n : ℤ) : E.mulBy (m * n) = E.mulBy n ≫ E.mulBy m := by
  rw [comp_mulBy, mulBy_eq_zpow, mulBy_eq_zpow, zpow_mul']

/-- *Homomorphisms commute with multiplication by {lean}`n`.* A homomorphism of group schemes
$`f : E \longrightarrow E'` between elliptic curves over {lean}`S` satisfies
$`[n] \gg f = f \gg [n]`. -/
@[reassoc]
theorem mulBy_comp {E' : EllipticCurveGeom S} (n : ℤ)
    (f : Over.mk E.structureMap ⟶ Over.mk E'.structureMap) [IsMonHom f] :
    E.mulBy n ≫ f = f ≫ E'.mulBy n := by
  rw [mulBy_eq_zpow, GrpObj.zpow_comp, comp_mulBy, Category.id_comp]

/-! ### Multiplication by an integer on the underlying scheme -/

/-- Multiplication by {lean}`n` lies over {lean}`S`. -/
@[reassoc (attr := simp)]
theorem mulBy_left_structureMap (n : ℤ) :
    (E.mulBy n).left ≫ E.structureMap = E.structureMap :=
  (E.mulBy n).w

/-- *Multiplication by {lean}`n` is proper*, as a morphism over {lean}`S` between schemes proper
over {lean}`S`. -/
instance isProper_mulBy_left (n : ℤ) : IsProper (E.mulBy n).left := by
  rw [mulBy_eq_zpow]
  infer_instance

/-- *Multiplication by {lean}`n` is locally of finite presentation*: it is a morphism over {lean}`S`
between schemes smooth over {lean}`S`. -/
instance locallyOfFinitePresentation_mulBy_left (n : ℤ) :
    LocallyOfFinitePresentation (E.mulBy n).left :=
  have : Smooth E.structureMap := SmoothOfRelativeDimension.smooth 1 _
  have : LocallyOfFinitePresentation ((E.mulBy n).left ≫ E.structureMap) := by
    rw [mulBy_left_structureMap]
    infer_instance
  locallyOfFinitePresentation_of_comp _ E.structureMap

/-- Multiplication by {lean}`n` fixes the zero section. -/
@[reassoc (attr := simp)]
theorem zero_mulBy_left (n : ℤ) : E.zero ≫ (E.mulBy n).left = E.zero := by
  simpa only [Over.comp_left, one_left] using
    congrArg CommaMorphism.left (IsMonHom.one_hom (f := E.mulBy n))

open MonoidalCategory in
/-- *A point is killed by {lean}`n` exactly when $`[n]` carries it to the zero section.* An
{lean}`S`-point {lean}`P` of {lean}`E` satisfies $`P^n = 1` in the group of points if and only if
its composite with multiplication by {lean}`n` is the zero section. -/
theorem zpow_eq_one_iff_left_comp_mulBy_left (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (n : ℤ) :
    P ^ n = 1 ↔ P.left ≫ (E.mulBy n).left = E.zero := by
  rw [← Over.comp_left, comp_mulBy, Over.OverMorphism.ext_iff]
  simp

/-- On the underlying scheme, $`[0]` is the composite of the structure morphism and the zero
section. -/
theorem mulBy_zero_left : (E.mulBy 0).left = E.structureMap ≫ E.zero := by
  simp

/-- On the underlying scheme, $`[-1]` is the negation morphism. -/
theorem mulBy_neg_one_left : (E.mulBy (-1)).left = E.neg := by
  simp

/-- On the underlying scheme, $`[m + n]` is the sum of $`[m]` and $`[n]` under the addition
morphism. -/
theorem mulBy_add_left (m n : ℤ) :
    (E.mulBy (m + n)).left =
      pullback.lift (E.mulBy m).left (E.mulBy n).left (by simp) ≫ E.addition := by
  simp

/-! ### Multiplication by an integer and base change -/

section BaseChange

variable {S' : Scheme.{u}} {E} {E' : EllipticCurveGeom S'} {g : E'.carrier ⟶ E.carrier}
  {f : S' ⟶ S} (hg : IsPullback g E'.structureMap E.structureMap f)
  (h0 : E'.zero ≫ g = f ≫ E.zero)

include hg h0 in
/-- *Multiplication by {lean}`n` commutes with base change.* Let $`g : E' \longrightarrow E` be a
morphism of elliptic curves lying over $`f : S' \longrightarrow S`, such that the square formed by
{lean}`g`, {lean}`f` and the structure morphisms is a pullback square, and carrying the zero section
of {lean}`E'` to that of {lean}`E`. Then {lean}`g` carries multiplication by {lean}`n` on {lean}`E'`
to multiplication by {lean}`n` on {lean}`E`. -/
@[reassoc]
theorem mulBy_left_comp_of_isPullback (n : ℤ) :
    (E'.mulBy n).left ≫ g = g ≫ (E.mulBy n).left := by
  -- `g` carries the sum of two points of `E'` to the sum of their images
  have add (a b : E'.carrier ⟶ E'.carrier) (ha : a ≫ E'.structureMap = E'.structureMap)
      (hb : b ≫ E'.structureMap = E'.structureMap) :
      (pullback.lift a b (ha.trans hb.symm) ≫ E'.addition) ≫ g =
        pullback.lift (a ≫ g) (b ≫ g) (by simp [hg.w, reassoc_of% ha, reassoc_of% hb]) ≫
          E.addition := by
    rw [Category.assoc, addition_comp_of_isPullback hg h0, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp
  induction n using Int.induction_on with
  | zero => rw [mulBy_zero_left, mulBy_zero_left, Category.assoc, h0, ← hg.w_assoc]
  | succ n ih =>
    rw [mulBy_add_left, add _ _ (by simp) (by simp), mulBy_add_left, ← Category.assoc g]
    congr 1
    apply pullback.hom_ext <;> simp [ih]
  | pred n ih =>
    rw [sub_eq_add_neg, mulBy_add_left, add _ _ (by simp) (by simp), mulBy_add_left,
      ← Category.assoc g]
    congr 1
    apply pullback.hom_ext
    · simpa [neg_comp_of_isPullback_assoc hg h0] using ih
    · simp [neg_comp_of_isPullback hg h0]

include hg h0 in
/-- *Multiplication by {lean}`n` on a base change is a base change of multiplication by {lean}`n`.*
For a morphism $`g : E' \longrightarrow E` of elliptic curves forming a pullback square over
$`f : S' \longrightarrow S` and carrying the zero section of {lean}`E'` to that of {lean}`E`, the
square formed by {lean}`g` on both sides and the two multiplications by {lean}`n` is a pullback
square. -/
theorem isPullback_mulBy_left_of_isPullback (n : ℤ) :
    IsPullback g (E'.mulBy n).left (E.mulBy n).left g :=
  .of_bot (by simpa using hg) (mulBy_left_comp_of_isPullback hg h0 n).symm hg

end BaseChange

variable {S' : Scheme.{u}} (f : S' ⟶ S)

/-- *Multiplication by {lean}`n` on a base change.* The projection from the base change
{lean}`E.baseChange f` to {lean}`E` carries multiplication by {lean}`n` on {lean}`E.baseChange f` to
multiplication by {lean}`n` on {lean}`E`. -/
@[reassoc (attr := simp)]
theorem mulBy_left_baseChangeIso_hom_fst (n : ℤ) :
    ((E.baseChange f).mulBy n).left ≫ (E.baseChangeIso f).hom ≫ pullback.fst E.structureMap f =
      (E.baseChangeIso f).hom ≫ pullback.fst E.structureMap f ≫ (E.mulBy n).left := by
  rw [mulBy_left_comp_of_isPullback (E.isPullback_baseChange f) (by simp), Category.assoc]

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
