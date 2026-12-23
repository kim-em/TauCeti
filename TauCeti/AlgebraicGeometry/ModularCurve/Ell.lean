/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
import scripts.DocRoles

set_option doc.verso true

/-!
# The category $`\operatorname{Ell}/B` of elliptic curves over $`B`-schemes

Let $`B` be a scheme. The category $`\operatorname{Ell}/B` of Katz and Mazur has as objects the
pairs $`(S, E)` of a $`B`-scheme $`S` and an elliptic curve $`E` over $`S`
({forward_lean (ns := TauCeti.AlgebraicGeometry.EllObj.Hom)}`EllipticCurveGeom S`), and as arrows
$`(S', E') \longrightarrow (S, E)` the pairs of a morphism of $`B`-schemes
$`f : S' \longrightarrow S` and a morphism $`g : E' \longrightarrow E` carrying the zero section of
$`E'` to that of $`E`, such that the square formed by $`g`, $`f` and the two structure morphisms is
cartesian. Thus every arrow exhibits its source as a base change of its target. For a ring $`R`, the
category $`\operatorname{Ell}/R` of Katz and Mazur is $`\operatorname{Ell}/\operatorname{Spec} R`. A
moduli problem is a contravariant functor on this category.

The forgetful functor {forward}`TauCeti.AlgebraicGeometry.EllObj.forget`
$`B : \operatorname{Ell}/B \longrightarrow \operatorname{Sch}/B`, sending $`(S, E)` to $`S`, makes
$`\operatorname{Ell}/B` a category fibred in groupoids over $`\operatorname{Sch}/B`:

* every arrow of $`\operatorname{Ell}/B` is strongly cartesian
  ({forward (full := TauCeti.AlgebraicGeometry.EllObj.isStronglyCartesian)}`EllObj.isStronglyCartesian`):
  an arrow $`X \longrightarrow Z` factors through an arrow $`Y \longrightarrow Z` along any
  compatible morphism of bases, uniquely
  ({forward (full := TauCeti.AlgebraicGeometry.EllObj.Hom.lift)}`EllObj.Hom.lift` and
  {forward (full := TauCeti.AlgebraicGeometry.EllObj.Hom.eq_lift)}`EllObj.Hom.eq_lift`), because the
  square of $`Y \longrightarrow Z` is cartesian;
* every morphism $`T \longrightarrow S` of $`B`-schemes has a lift with target $`(S, E)`, namely the
  base change of $`E` to $`T`
  ({forward (full := TauCeti.AlgebraicGeometry.EllObj.baseChangeHom)}`EllObj.baseChangeHom`), so
  {forward_lean (ns := TauCeti.AlgebraicGeometry.EllObj.Hom)}`EllObj.forget B` is a fibered
  category;
* consequently an arrow of $`\operatorname{Ell}/B` is an isomorphism exactly when its morphism of
  bases is
  ({forward (full := TauCeti.AlgebraicGeometry.EllObj.isIso_iff_isIso_base)}`EllObj.isIso_iff_isIso_base`),
  and the fibre of $`\operatorname{Ell}/B` over a $`B`-scheme $`S` is the groupoid of elliptic
  curves over $`S`.

Base change of a fixed object $`X = (S, E)` is functorial in the scheme over $`S`
({forward (full := TauCeti.AlgebraicGeometry.EllObj.baseChangeFunctor)}`EllObj.baseChangeFunctor`),
with the canonical morphisms
{name (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChangeMap)}`EllipticCurveGeom.baseChangeMap`
between base changes as the morphisms of total spaces, and with the projections
{forward (full := TauCeti.AlgebraicGeometry.EllObj.baseChangeFunctorHom)}`EllObj.baseChangeFunctorHom`
to $`X`. Along an arrow $`f : X \longrightarrow Y` of $`\operatorname{Ell}/B`, base change of $`X`
is base change of $`Y` along the composite with {forward}`TauCeti.AlgebraicGeometry.EllObj.Hom.base`
of $`f`
({forward (full := TauCeti.AlgebraicGeometry.EllObj.baseChangeFunctorIso)}`EllObj.baseChangeFunctorIso`);
this is what makes the fibres of moduli problems over $`\operatorname{Ell}/B` compatible with base
change.

The $`T`-points of the base change $`E_T` of $`X = (S, E)` to a scheme $`T` over $`S` are the points
of $`E` with values in $`T`
({forward (full := TauCeti.AlgebraicGeometry.EllObj.baseChangePointsEquiv)}`EllObj.baseChangePointsEquiv`),
naturally in $`T`
({forward (full := TauCeti.AlgebraicGeometry.EllObj.baseChangePointsEquiv_pointsPullback)}`EllObj.baseChangePointsEquiv_pointsPullback`).

An arrow of $`\operatorname{Ell}/B` is determined by its morphism of total spaces
({forward (full := TauCeti.AlgebraicGeometry.EllObj.hom_ext)}`EllObj.hom_ext`): the morphism of
bases is recovered through the zero section
({forward (full := TauCeti.AlgebraicGeometry.EllObj.Hom.base_eq)}`EllObj.Hom.base_eq`). It is
automatically compatible with the group laws
({forward (full := TauCeti.AlgebraicGeometry.EllObj.Hom.addition_total)}`EllObj.Hom.addition_total`
and {forward (full := TauCeti.AlgebraicGeometry.EllObj.Hom.neg_total)}`EllObj.Hom.neg_total`).

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.EllObj B`: the objects of $`\operatorname{Ell}/B`.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllObj.Hom X Y`: the arrows of $`\operatorname{Ell}/B`,
  cartesian pointed morphisms of elliptic curves over morphisms of $`B`-schemes, with the category
  structure {forward (full := TauCeti.AlgebraicGeometry.EllObj.category)}`EllObj.category`.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllObj.forget B`: the functor
  $`\operatorname{Ell}/B \longrightarrow \operatorname{Over}(B)` to the base.
* {forward}`TauCeti.AlgebraicGeometry.EllObj.baseChange` and
  {forward}`TauCeti.AlgebraicGeometry.EllObj.baseChangeHom`: the base change of an object along a
  morphism of $`B`-schemes, with its arrow to the object.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllObj.baseChangeFunctor X`: base change of an object
  $`X = (S, E)` of $`\operatorname{Ell}/B` as a functor from schemes over $`S` to
  $`\operatorname{Ell}/B`.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllObj.baseChangeFunctorIso f`: for an arrow
  $`f : X \longrightarrow Y`, the natural isomorphism between base change of $`X` and base change of
  $`Y` along the composite with {forward}`TauCeti.AlgebraicGeometry.EllObj.Hom.base` of $`f`.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllObj.isoBaseChange g`: for an arrow
  $`g : X \longrightarrow Y`, the isomorphism of $`X` with the base change of $`Y` along
  {forward}`TauCeti.AlgebraicGeometry.EllObj.Hom.base` of $`g`.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllObj.baseChangePointsEquiv X T`: the $`T`-points of the
  base change of $`X = (S, E)` to $`T` are the points of $`E` with values in $`T`.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllObj.prodCurve B C`: an elliptic curve $`C` over a
  scheme $`M`, pulled back to $`B \times M`, as an object of $`\operatorname{Ell}/B`;
  {forward_lean (ns := TauCeti.AlgebraicGeometry.EllObj.Hom)}`prodCurvePoint B R` is the pullback of
  a point $`R` of $`C`.
* {forward_lean}`TauCeti.AlgebraicGeometry.EllObj.homProdCurveEquiv X`: arrows
  $`X \longrightarrow \operatorname{prodCurve}(B, C)` are the cartesian morphisms from the curve of
  $`X` to $`C` preserving the zero sections.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllObj.isStronglyCartesian`: every arrow of
  $`\operatorname{Ell}/B` is strongly cartesian over $`\operatorname{Sch}/B`.
* {forward}`TauCeti.AlgebraicGeometry.EllObj.isFibered_forget`: $`\operatorname{Ell}/B` is a fibered
  category over $`\operatorname{Sch}/B`.
* {forward}`TauCeti.AlgebraicGeometry.EllObj.isIso_iff_isIso_base`: an arrow of
  $`\operatorname{Ell}/B` is an isomorphism if and only if its morphism of bases is.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Chapter 4.
* The Stacks Project, _Categories_, Section _Fibred categories_ (Tag 02XJ) and Section
  _Categories fibred in groupoids_ (Tag 003S).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- An *object of $`\operatorname{Ell}/B`*: a scheme
{forward_lean (ns := TauCeti.AlgebraicGeometry.EllObj.Hom)}`base` over {lean}`B`, through
{forward (full := TauCeti.AlgebraicGeometry.EllObj.structureMap)}`structureMap`, together with an
elliptic curve {forward (full := TauCeti.AlgebraicGeometry.EllObj.curve)}`curve` over
{forward_lean (ns := TauCeti.AlgebraicGeometry.EllObj.Hom)}`base`. For a ring $`R`, the objects of
the category $`\operatorname{Ell}/R` of Katz and Mazur are the objects of
{forward_lean}`EllObj (Spec R)`. -/
structure EllObj (B : Scheme.{u}) where
  /-- The base scheme $`S` of the elliptic curve. -/
  base : Scheme.{u}
  /-- The structure morphism $`S \longrightarrow B` of the base. -/
  structureMap : base ⟶ B
  /-- The elliptic curve over $`S`. -/
  curve : EllipticCurveGeom base

namespace EllObj

variable {B : Scheme.{u}}

/-- An *arrow of $`\operatorname{Ell}/B`* from $`X = (S', E')` to $`Y = (S, E)`: a morphism of
{lean}`B`-schemes {name}`base` $`: S' \longrightarrow S` and a morphism
{forward (full := TauCeti.AlgebraicGeometry.EllObj.Hom.total)}`total` $`: E' \longrightarrow E` of
total spaces such that the square formed by
{forward (full := TauCeti.AlgebraicGeometry.EllObj.Hom.total)}`total`, {name}`base` and the two
structure morphisms is cartesian, and carrying the zero section of $`E'` to that of $`E`. It
exhibits $`E'` as the base change of $`E` along {name}`base`. -/
structure Hom (X Y : EllObj B) where
  /-- The morphism of bases. -/
  base : X.base ⟶ Y.base
  /-- The morphism of bases is a morphism of {lean}`B`-schemes. -/
  base_structureMap : base ≫ Y.structureMap = X.structureMap
  /-- The morphism of total spaces. -/
  total : X.curve.carrier ⟶ Y.curve.carrier
  /-- The square formed by {name (full := TauCeti.AlgebraicGeometry.EllObj.Hom.total)}`total`,
  {name}`base` and the structure morphisms is cartesian. -/
  isPullback : IsPullback total X.curve.structureMap Y.curve.structureMap base
  /-- The morphism of total spaces carries the zero section to the zero section. -/
  zero_total : X.curve.zero ≫ total = base ≫ Y.curve.zero

attribute [reassoc (attr := simp)] Hom.base_structureMap Hom.zero_total

namespace Hom

variable {X Y Z : EllObj B}

/-- The morphism of total spaces of an arrow of $`\operatorname{Ell}/B` lies over its morphism of
bases. -/
@[reassoc (attr := simp)]
theorem total_structureMap (f : Hom X Y) :
    f.total ≫ Y.curve.structureMap = X.curve.structureMap ≫ f.base :=
  f.isPullback.w

/-- The morphism of total spaces of an arrow of $`\operatorname{Ell}/B` carries the addition
morphism of its source to that of its target. -/
@[reassoc]
theorem addition_total (f : Hom X Y) :
    X.curve.addition ≫ f.total = pullback.map _ _ _ _ f.total f.total f.base
      f.isPullback.w.symm f.isPullback.w.symm ≫ Y.curve.addition :=
  EllipticCurveGeom.addition_comp_of_isPullback f.isPullback f.zero_total

/-- The morphism of total spaces of an arrow of $`\operatorname{Ell}/B` carries the negation
morphism of its source to that of its target. -/
@[reassoc]
theorem neg_total (f : Hom X Y) : X.curve.neg ≫ f.total = f.total ≫ Y.curve.neg :=
  EllipticCurveGeom.neg_comp_of_isPullback f.isPullback f.zero_total

/-- The morphism of bases of an arrow of $`\operatorname{Ell}/B` is determined by its morphism of
total spaces: it is the composite of the zero section, the morphism of total spaces and the
structure morphism. -/
theorem base_eq (f : Hom X Y) : f.base = X.curve.zero ≫ f.total ≫ Y.curve.structureMap := by
  simp

/-- Two arrows of $`\operatorname{Ell}/B` with the same morphism of total spaces are equal. -/
private theorem ext_total {f g : Hom X Y} (h : f.total = g.total) : f = g := by
  have hb : f.base = g.base := by rw [f.base_eq, g.base_eq, h]
  cases f
  cases g
  simp_all

end Hom

/-- The category $`\operatorname{Ell}/B`, whose arrows are the cartesian pointed morphisms
{name}`EllObj.Hom`. The composite of two arrows pastes their cartesian squares. -/
instance category : Category.{u} (EllObj B) where
  Hom := Hom
  id X :=
    { base := 𝟙 X.base
      base_structureMap := Category.id_comp _
      total := 𝟙 X.curve.carrier
      isPullback := IsPullback.of_horiz_isIso ⟨by simp⟩
      zero_total := by simp }
  comp f g :=
    { base := f.base ≫ g.base
      base_structureMap := by simp
      total := f.total ≫ g.total
      isPullback := f.isPullback.paste_horiz g.isPullback
      zero_total := by simp }
  -- the private `Hom.ext_total` is only visible from tactic proofs here
  id_comp f := by exact Hom.ext_total (Category.id_comp f.total)
  comp_id f := by exact Hom.ext_total (Category.comp_id f.total)
  assoc f g h := by exact Hom.ext_total (Category.assoc f.total g.total h.total)

variable {X Y Z : EllObj B}

/-- *Extensionality for arrows of $`\operatorname{Ell}/B`*: two arrows with the same morphism of
total spaces are equal. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.total = g.total) : f = g :=
  Hom.ext_total h

@[simp]
theorem id_base (X : EllObj B) : Hom.base (𝟙 X) = 𝟙 X.base :=
  (rfl)

@[simp]
theorem id_total (X : EllObj B) : Hom.total (𝟙 X) = 𝟙 X.curve.carrier :=
  (rfl)

@[simp]
theorem comp_base (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).base = f.base ≫ g.base :=
  (rfl)

@[simp]
theorem comp_total (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).total = f.total ≫ g.total :=
  (rfl)

/-! ### The cartesian factorisation -/

namespace Hom

/-- *The cartesian factorisation in $`\operatorname{Ell}/B`.* Given arrows
$`g : Y \longrightarrow Z` and $`f : X \longrightarrow Z` and a morphism of bases
{lean}`h : X.base ⟶ Y.base` with {lean}`h ≫ g.base = f.base`, this is the arrow
$`X \longrightarrow Y` over {lean}`h` whose composite with {lean}`g` is {lean}`f`
({forward}`Hom.lift_comp`). It is unique ({forward}`Hom.eq_lift`). Its morphism of total spaces is
{name}`EllipticCurveGeom.baseChangeLift`, induced by the cartesian square of {lean}`g`. -/
noncomputable def lift (g : Y ⟶ Z) (f : X ⟶ Z) (h : X.base ⟶ Y.base) (hh : h ≫ g.base = f.base) :
    X ⟶ Y where
  base := h
  base_structureMap := by rw [← g.base_structureMap, reassoc_of% hh, f.base_structureMap]
  total := EllipticCurveGeom.baseChangeLift g.isPullback f.isPullback.toCommSq hh
  isPullback := EllipticCurveGeom.isPullback_baseChangeLift g.isPullback f.isPullback hh
  zero_total := EllipticCurveGeom.zero_baseChangeLift g.isPullback f.isPullback.toCommSq hh
    g.zero_total f.zero_total

variable (g : Y ⟶ Z) (f : X ⟶ Z) (h : X.base ⟶ Y.base) (hh : h ≫ g.base = f.base)

@[simp]
theorem lift_base : (lift g f h hh).base = h :=
  (rfl)

@[reassoc (attr := simp)]
theorem lift_total_total : (lift g f h hh).total ≫ g.total = f.total :=
  EllipticCurveGeom.baseChangeLift_fst _ _ _

/-- The cartesian factorisation {lean}`Hom.lift g f h hh` composed with {lean}`g` is {lean}`f`. -/
@[reassoc (attr := simp)]
theorem lift_comp : lift g f h hh ≫ g = f :=
  hom_ext (lift_total_total g f h hh)

/-- *Uniqueness of the cartesian factorisation.* An arrow $`k : X \longrightarrow Y` over {lean}`h`
whose composite with {lean}`g` is {lean}`f` is the cartesian factorisation
{lean}`Hom.lift g f h hh`. -/
theorem eq_lift (k : X ⟶ Y) (hk : k ≫ g = f) (hkb : k.base = h) : k = lift g f h hh := by
  subst hk hkb
  ext
  exact g.isPullback.hom_ext (by simp) (by simp)

end Hom

/-! ### The forgetful functor to the base -/

variable (B) in
/-- The *forgetful functor* $`\operatorname{Ell}/B \longrightarrow \operatorname{Sch}/B`, sending an
elliptic curve $`E` over a {lean}`B`-scheme $`S` to $`S`, and an arrow of $`\operatorname{Ell}/B` to
its morphism of bases. -/
@[expose, simps]
def forget : EllObj B ⥤ Over B where
  obj X := Over.mk X.structureMap
  map f := Over.homMk f.base f.base_structureMap

/-- An arrow of $`\operatorname{Ell}/B` lies over every morphism of {lean}`B`-schemes with the same
underlying morphism of schemes as its morphism of bases. -/
theorem isHomLift_of_base_eq {f : X ⟶ Y} {g : (forget B).obj X ⟶ (forget B).obj Y}
    (h : f.base = g.left) : (forget B).IsHomLift g f := by
  obtain rfl : (forget B).map f = g := Over.OverMorphism.ext h
  infer_instance

/-- *Every arrow of $`\operatorname{Ell}/B` is strongly cartesian* over $`\operatorname{Sch}/B`: the
cartesian factorisation {name}`Hom.lift` is the unique lift of a morphism of bases. -/
instance isStronglyCartesian {R S : Over B} (g : R ⟶ S) (f : X ⟶ Y) [(forget B).IsHomLift g f] :
    (forget B).IsStronglyCartesian g f := by
  subst_hom_lift (forget B) g f
  refine { universal_property' := fun {X'} k φ _ ↦ ?_ }
  have hb : k.left ≫ f.base = φ.base :=
    congr_arg CommaMorphism.left (IsHomLift.eq_of_isHomLift (forget B) (k ≫ (forget B).map f) φ)
  refine ⟨Hom.lift f φ k.left hb,
    ⟨isHomLift_of_base_eq (Hom.lift_base _ _ _ _), Hom.lift_comp _ _ _ _⟩, ?_⟩
  rintro χ ⟨hχ, hχf⟩
  exact Hom.eq_lift _ _ _ _ χ hχf
    (congr_arg CommaMorphism.left (IsHomLift.eq_of_isHomLift (forget B) k χ)).symm

/-- Two arrows $`X \longrightarrow Y` of $`\operatorname{Ell}/B` with the same morphism of bases and
the same composite with an arrow $`g : Y \longrightarrow Z` are equal, since {lean}`g` is strongly
cartesian.
-/
theorem hom_ext_of_comp (g : Y ⟶ Z) {k k' : X ⟶ Y} (hk : k ≫ g = k' ≫ g)
    (hb : k.base = k'.base) : k = k' :=
  have := isHomLift_of_base_eq (f := k) (g := (forget B).map k) rfl
  have := isHomLift_of_base_eq (f := k') (g := (forget B).map k) hb.symm
  Functor.IsStronglyCartesian.ext (forget B) ((forget B).map g) g ((forget B).map k) hk

/-! ### Base change -/

/-- The *base change* of an object $`X = (S, E)` of $`\operatorname{Ell}/B` along a morphism
$`g : T \longrightarrow S` of {lean}`B`-schemes: the elliptic curve
{name}`EllipticCurveGeom.baseChange` of $`E` along {lean}`g.left` over {lean}`T`. -/
@[expose, simps]
noncomputable def baseChange (X : EllObj B) {T : Over B} (g : T ⟶ (forget B).obj X) : EllObj B where
  base := T.left
  structureMap := T.hom
  curve := X.curve.baseChange g.left

/-- The arrow of $`\operatorname{Ell}/B` from the base change of {lean}`X` along {lean}`g` to
{lean}`X`, lying over {lean}`g`. Its morphism of total spaces is the first projection of the fibre
product. -/
noncomputable def baseChangeHom (X : EllObj B) {T : Over B} (g : T ⟶ (forget B).obj X) :
    X.baseChange g ⟶ X where
  base := g.left
  base_structureMap := Over.w g
  total := (X.curve.baseChangeIso g.left).hom ≫ pullback.fst _ _
  isPullback := X.curve.isPullback_baseChange g.left
  zero_total := (X.curve.zero_baseChangeIso_hom_assoc g.left _).trans (pullbackSection_fst _ _ _ _)

variable (X : EllObj B) {T : Over B} (g : T ⟶ (forget B).obj X)

@[simp]
theorem baseChangeHom_base : (X.baseChangeHom g).base = g.left :=
  (rfl)

@[simp]
theorem baseChangeHom_total :
    (X.baseChangeHom g).total = (X.curve.baseChangeIso g.left).hom ≫ pullback.fst _ _ :=
  (rfl)

/-- The arrow {lean}`baseChangeHom X g` lies over {lean}`g`. -/
instance isHomLift_baseChangeHom : (forget B).IsHomLift g (X.baseChangeHom g) :=
  isHomLift_of_base_eq (baseChangeHom_base X g)

/-- *$`\operatorname{Ell}/B` is fibred over $`\operatorname{Sch}/B`*: every morphism of
{lean}`B`-schemes $`T \longrightarrow S` lifts to an arrow of $`\operatorname{Ell}/B` with target
any given elliptic curve over $`S`, namely the base change. Since every arrow of
$`\operatorname{Ell}/B` is cartesian, $`\operatorname{Ell}/B` is a category fibred in groupoids. -/
instance isFibered_forget : (forget B).IsFibered :=
  .of_exists_isStronglyCartesian fun X _ g ↦
    ⟨X.baseChange g, X.baseChangeHom g, inferInstance⟩

/-- The *base-change functor* of an object $`X = (S, E)` of $`\operatorname{Ell}/B`: it sends a
scheme $`T` over $`S`, through $`t : T \longrightarrow S`, to the elliptic curve
{name}`EllipticCurveGeom.baseChange` of $`E` along $`t` over the {lean}`B`-scheme $`T`, and a
morphism $`k : T' \longrightarrow T` of schemes over $`S` to the arrow of $`\operatorname{Ell}/B`
over $`k` whose morphism of total spaces is the canonical morphism
{name}`EllipticCurveGeom.baseChangeMap` of $`E` at $`k` between the base changes. -/
@[expose, simps obj_base obj_structureMap obj_curve map_base map_total]
noncomputable def baseChangeFunctor (X : EllObj B) : Over X.base ⥤ EllObj B where
  obj T := ⟨T.left, T.hom ≫ X.structureMap, X.curve.baseChange T.hom⟩
  map {T' T} k :=
    { base := k.left
      base_structureMap := by simp
      total := X.curve.baseChangeMap k.left (Over.w k)
      isPullback := .of_right (by simpa using X.curve.isPullback_baseChange T'.hom) (by simp)
        (X.curve.isPullback_baseChange T.hom)
      zero_total := X.curve.zero_baseChangeMap _ _ }
  map_id T := hom_ext (by simp)
  map_comp k l := hom_ext (by simp)

/-- *An arrow of $`\operatorname{Ell}/B` is an isomorphism if and only if its morphism of bases is.*
In particular, every arrow of $`\operatorname{Ell}/B` lying over the identity of its base is an
isomorphism, so the fibres of $`\operatorname{Ell}/B` are groupoids. -/
theorem isIso_iff_isIso_base (f : X ⟶ Y) : IsIso f ↔ IsIso f.base := by
  constructor
  -- `(Over.forget B).map ((forget B).map f)` is `f.base` by `Over.homMk_left`
  · intro
    exact Functor.map_isIso (Over.forget B) ((forget B).map f)
  · intro h
    have : IsIso ((Over.forget B).map ((forget B).map f)) := h
    have : IsIso ((forget B).map f) := isIso_of_reflects_iso _ (Over.forget B)
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso (forget B) ((forget B).map f) f

/-- The morphism of bases of an isomorphism of $`\operatorname{Ell}/B` is an isomorphism. -/
instance isIso_base {X Y : EllObj B} (f : X ⟶ Y) [IsIso f] : IsIso f.base :=
  (isIso_iff_isIso_base _ f).1 inferInstance

/-- The morphism of bases of the inverse of an isomorphism of $`\operatorname{Ell}/B` is the inverse
of its morphism of bases. -/
@[simp]
theorem inv_base {X Y : EllObj B} (f : X ⟶ Y) [IsIso f] : (inv f).base = inv f.base := by
  refine IsIso.eq_inv_of_hom_inv_id ?_
  rw [← comp_base, IsIso.hom_inv_id, id_base]

/-! ### Base change along an arrow of $`\operatorname{Ell}/B` -/

/-- The arrow of $`\operatorname{Ell}/B` from the base change {lean}`X.baseChangeFunctor.obj T` of
$`X = (S, E)` along $`T \longrightarrow S` to {lean}`X`, lying over the structure morphism of
{lean}`T`: the arrow {name}`baseChangeHom` along $`T \longrightarrow S`, whose source is
{lean}`X.baseChangeFunctor.obj T` by definition. Its morphism of total spaces is the first
projection of the fibre product. -/
noncomputable def baseChangeFunctorHom (X : EllObj B) (T : Over X.base) :
    X.baseChangeFunctor.obj T ⟶ X :=
  X.baseChangeHom (T := Over.mk (T.hom ≫ X.structureMap)) (Over.homMk T.hom)

@[simp]
theorem baseChangeFunctorHom_base {X : EllObj B} (T : Over X.base) :
    (X.baseChangeFunctorHom T).base = T.hom :=
  (rfl)

@[simp]
theorem baseChangeFunctorHom_total {X : EllObj B} (T : Over X.base) :
    (X.baseChangeFunctorHom T).total = (X.curve.baseChangeIso T.hom).hom ≫ pullback.fst _ _ :=
  (rfl)

/-- The arrows {name}`baseChangeFunctorHom` are natural in the scheme over the base of {lean}`X`. -/
@[reassoc (attr := simp)]
theorem baseChangeFunctor_map_baseChangeFunctorHom {X : EllObj B} {T' T : Over X.base}
    (k : T' ⟶ T) :
    X.baseChangeFunctor.map k ≫ X.baseChangeFunctorHom T = X.baseChangeFunctorHom T' := by
  ext
  -- the objects of these composites are only definitionally those of the two lemmas below, so
  -- `simp` cannot rewrite with them
  exact (X.curve.baseChangeMap_baseChangeIso_hom_assoc k.left (Over.w k) _).trans
    (congrArg ((X.curve.baseChangeIso T'.hom).hom ≫ ·) (pullback.mapSnd_fst _ _ _ _ _))

/-- The component at {lean}`T` of {lean}`baseChangeFunctorIso f`: the cartesian factorisation of
{lean}`X.baseChangeFunctorHom T ≫ f` through {lean}`Y.baseChangeFunctorHom`, over the identity of
{lean}`T`. -/
private noncomputable def baseChangeFunctorIsoApp {X Y : EllObj B} (f : X ⟶ Y) (T : Over X.base) :
    X.baseChangeFunctor.obj T ⟶ Y.baseChangeFunctor.obj ((Over.map f.base).obj T) :=
  Hom.lift (Y.baseChangeFunctorHom ((Over.map f.base).obj T)) (X.baseChangeFunctorHom T ≫ f)
    (𝟙 T.left) (Category.id_comp _)

@[reassoc (attr := simp)]
private theorem baseChangeFunctorIsoApp_comp {X Y : EllObj B} (f : X ⟶ Y) (T : Over X.base) :
    baseChangeFunctorIsoApp f T ≫ Y.baseChangeFunctorHom ((Over.map f.base).obj T) =
      X.baseChangeFunctorHom T ≫ f :=
  Hom.lift_comp _ _ _ _

private theorem baseChangeFunctorIsoApp_naturality {X Y : EllObj B} (f : X ⟶ Y)
    {T' T : Over X.base} (k : T' ⟶ T) :
    X.baseChangeFunctor.map k ≫ baseChangeFunctorIsoApp f T =
      baseChangeFunctorIsoApp f T' ≫ Y.baseChangeFunctor.map ((Over.map f.base).map k) :=
  -- the two morphisms of bases are `k.left ≫ 𝟙 T.left` and `𝟙 T'.left ≫ k.left` only after
  -- unfolding `baseChangeFunctor`, so they are compared by a term rather than by `simp`
  hom_ext_of_comp (Y.baseChangeFunctorHom _) (by simp)
    ((Category.comp_id k.left).trans (Category.id_comp _).symm)

/-- *Base change along an arrow of $`\operatorname{Ell}/B`.* For an arrow $`f : X \longrightarrow Y`
of $`\operatorname{Ell}/B`, the base change of {lean}`X` along a scheme $`T` over {lean}`X.base` is
identified with the base change of {lean}`Y` along the composite $`T \longrightarrow` {lean}`X.base`
$`\longrightarrow` {lean}`Y.base`, naturally in $`T`. The component at $`T` lies over the identity
of $`T` ({forward}`baseChangeFunctorIso_hom_app_base`) and is the cartesian factorisation of
{lean}`fun T ↦ X.baseChangeFunctorHom T ≫ f` through {lean}`Y.baseChangeFunctorHom`
({forward}`baseChangeFunctorIso_hom_app_comp`). -/
noncomputable def baseChangeFunctorIso {X Y : EllObj B} (f : X ⟶ Y) :
    X.baseChangeFunctor ≅ Over.map f.base ⋙ Y.baseChangeFunctor :=
  NatIso.ofComponents
    (fun T ↦
      have : IsIso (baseChangeFunctorIsoApp f T) :=
        (isIso_iff_isIso_base _ _).2 (inferInstanceAs (IsIso (𝟙 T.left)))
      asIso (baseChangeFunctorIsoApp f T))
    (baseChangeFunctorIsoApp_naturality f)

@[simp]
theorem baseChangeFunctorIso_hom_app_base {X Y : EllObj B} (f : X ⟶ Y) (T : Over X.base) :
    ((baseChangeFunctorIso f).hom.app T).base = 𝟙 T.left :=
  (rfl)

@[reassoc (attr := simp)]
theorem baseChangeFunctorIso_hom_app_comp {X Y : EllObj B} (f : X ⟶ Y) (T : Over X.base) :
    (baseChangeFunctorIso f).hom.app T ≫ Y.baseChangeFunctorHom ((Over.map f.base).obj T) =
      X.baseChangeFunctorHom T ≫ f :=
  baseChangeFunctorIsoApp_comp f T

/-! ### Arrows of $`\operatorname{Ell}/B` as base changes -/

/-- *Every arrow of $`\operatorname{Ell}/B` exhibits its source as a base change of its target.* For
an arrow $`g : X \longrightarrow Y` of $`\operatorname{Ell}/B`, this is the isomorphism of {lean}`X`
with the base change of {lean}`Y` along {lean}`g.base : X.base ⟶ Y.base`. It lies over the identity
of {lean}`X.base` ({forward}`isoBaseChange_hom_base`), and its composite with the projection of the
base change to {lean}`Y` is {lean}`g` ({forward}`isoBaseChange_hom_comp`). It is the cartesian
factorisation of {lean}`g` through {lean}`Y.baseChangeFunctorHom`. -/
noncomputable def isoBaseChange {X Y : EllObj B} (g : X ⟶ Y) :
    X ≅ Y.baseChangeFunctor.obj (Over.mk g.base) :=
  have : IsIso (Hom.lift (Y.baseChangeFunctorHom (Over.mk g.base)) g (𝟙 X.base)
      (Category.id_comp g.base)) :=
    (isIso_iff_isIso_base _ _).2 <| (congrArg IsIso <| Hom.lift_base
      (Y.baseChangeFunctorHom (Over.mk g.base)) g (𝟙 X.base) (Category.id_comp g.base)).mpr
        (IsIso.id X.base)
  asIso (Hom.lift (Y.baseChangeFunctorHom (Over.mk g.base)) g (𝟙 X.base)
    (Category.id_comp g.base))

@[simp]
theorem isoBaseChange_hom_base {X Y : EllObj B} (g : X ⟶ Y) :
    (isoBaseChange g).hom.base = 𝟙 X.base :=
  Hom.lift_base (Y.baseChangeFunctorHom (Over.mk g.base)) g (𝟙 X.base) (Category.id_comp g.base)

@[simp]
theorem isoBaseChange_inv_base {X Y : EllObj B} (g : X ⟶ Y) :
    (isoBaseChange g).inv.base = 𝟙 X.base := by
  rw [← IsIso.Iso.inv_hom, inv_base]
  simp only [isoBaseChange_hom_base]
  exact IsIso.inv_id

@[reassoc (attr := simp)]
theorem isoBaseChange_hom_comp {X Y : EllObj B} (g : X ⟶ Y) :
    (isoBaseChange g).hom ≫ Y.baseChangeFunctorHom (Over.mk g.base) = g :=
  Hom.lift_comp (Y.baseChangeFunctorHom (Over.mk g.base)) g (𝟙 X.base) (Category.id_comp g.base)

@[reassoc (attr := simp)]
theorem isoBaseChange_inv_comp {X Y : EllObj B} (g : X ⟶ Y) :
    (isoBaseChange g).inv ≫ g = Y.baseChangeFunctorHom (Over.mk g.base) := by
  rw [Iso.inv_comp_eq, isoBaseChange_hom_comp]

/-! ### Points of base changes -/

open MonoidalCategory MonObj

/-- *Points of a base change.* For an object $`X = (S, E)` of $`\operatorname{Ell}/B` and a scheme
{lean}`T` over $`S`, composing with the projection $`E_T \longrightarrow E` identifies the group of
{lean}`T`-points of the base change $`E_T` of $`E` to {lean}`T` with the group of points of $`E`
with values in {lean}`T`. -/
noncomputable def baseChangePointsEquiv (X : EllObj B) (T : Over X.base) :
    (𝟙_ (Over (X.baseChangeFunctor.obj T).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T).curve.structureMap) ≃*
      (T ⟶ Over.mk X.curve.structureMap) :=
  EllipticCurveGeom.pointsBaseChangeEquiv (X.baseChangeFunctorHom T).isPullback
    (X.baseChangeFunctorHom T).zero_total

@[simp]
theorem baseChangePointsEquiv_apply_left {X : EllObj B} {T : Over X.base}
    (P : 𝟙_ (Over (X.baseChangeFunctor.obj T).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T).curve.structureMap) :
    (X.baseChangePointsEquiv T P).left = P.left ≫ (X.baseChangeFunctorHom T).total :=
  EllipticCurveGeom.pointsBaseChangeEquiv_left _ _ P

/-- *Points of base changes are natural.* Along a morphism $`k : T' \longrightarrow T` of schemes
over the base of {lean}`X`, the base change to $`E_{T'}` of a {lean}`T`-point of $`E_T` corresponds
to the point of $`E` with values in {lean}`T` precomposed with {lean}`k`. -/
theorem baseChangePointsEquiv_pointsPullback {X : EllObj B} {T' T : Over X.base} (k : T' ⟶ T)
    (P : 𝟙_ (Over (X.baseChangeFunctor.obj T).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T).curve.structureMap) :
    X.baseChangePointsEquiv T' (EllipticCurveGeom.pointsPullback
        (X.baseChangeFunctor.map k).isPullback (X.baseChangeFunctor.map k).zero_total P) =
      k ≫ X.baseChangePointsEquiv T P := by
  ext1
  simp only [baseChangePointsEquiv_apply_left, Over.comp_left]
  rw [← baseChangeFunctor_map_baseChangeFunctorHom k, comp_total,
    EllipticCurveGeom.pointsPullback_left_comp_assoc, baseChangeFunctor_map_base]
  -- the two sides differ only in the objects through which `k.left` is typed, `T'.left` and the
  -- base `(X.baseChangeFunctor.obj T').base`, which is `T'.left` by definition
  rfl

/-! ### Elliptic curves over a product with $`B` -/

section ProdCurve

variable (B) {M : Scheme.{u}} (C : EllipticCurveGeom M)

/-- *An elliptic curve over a product with {lean}`B`.* For an elliptic curve {lean}`C` over a scheme
{lean}`M`, the object of $`\operatorname{Ell}/B` given by {lean}`C` pulled back to $`B \times M`
along the second projection, over {lean}`B` through the first projection. Universal families, such
as the universal elliptic curve with a basis of its $`3`-torsion over
$`M = \operatorname{Spec} \mathbb{Z}[1/3, \zeta_3][\mu, 1/(\mu^3 - 1)]`, are objects of this form.
-/
-- An `abbrev`, so that its base, structure morphism and curve are reducibly the product, the first
-- projection and the base change, and morphisms into the product compose with them.
noncomputable abbrev prodCurve : EllObj B where
  base := B ⨯ M
  structureMap := prod.fst
  curve := C.baseChange prod.snd

/-- The projection from the total space of {lean}`prodCurve B C` to that of {lean}`C`. -/
noncomputable def prodCurveProj : (prodCurve B C).curve.carrier ⟶ C.carrier :=
  (C.baseChangeIso prod.snd).hom ≫ pullback.fst _ _

/-- The curve of {lean}`prodCurve B C` is the base change of {lean}`C` along the second projection.
-/
theorem isPullback_prodCurveProj :
    IsPullback (prodCurveProj B C) (prodCurve B C).curve.structureMap C.structureMap prod.snd :=
  C.isPullback_baseChange prod.snd

/-- The projection {lean}`prodCurveProj B C` carries the zero section to the zero section. -/
@[reassoc]
theorem zero_prodCurveProj :
    (prodCurve B C).curve.zero ≫ prodCurveProj B C = prod.snd ≫ C.zero := by
  simp [prodCurveProj]

/-- The structure morphism of {lean}`prodCurve B C` is affine when {lean}`M` is affine. -/
instance isAffineHom_prodCurve_structureMap [IsAffine M] :
    IsAffineHom (prodCurve B C).structureMap :=
  MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _).flip inferInstance

/-- The base of {lean}`prodCurve B C` is affine when {lean}`B` and {lean}`M` are. -/
instance isAffine_prodCurve_base [IsAffine B] [IsAffine M] : IsAffine (prodCurve B C).base :=
  isAffine_of_isAffineHom (prodCurve B C).structureMap

variable {B C}

/-- *Arrows into {lean}`prodCurve B C`.* Arrows {lean}`X ⟶ prodCurve B C` of $`\operatorname{Ell}/B`
correspond to the pairs of a morphism $`f : S \longrightarrow M` and a morphism $`g` from $`E` to
{lean}`C` carrying the zero section to the zero section and exhibiting $`E` as the base change of
{lean}`C` along $`f`, for $`X = (E/S)`, by composing with the second projection and with
{lean}`prodCurveProj B C`. -/
noncomputable def homProdCurveEquiv (X : EllObj B) :
    (X ⟶ prodCurve B C) ≃ {fg : (X.base ⟶ M) × (X.curve.carrier ⟶ C.carrier) //
      IsPullback fg.2 X.curve.structureMap C.structureMap fg.1 ∧
        X.curve.zero ≫ fg.2 = fg.1 ≫ C.zero} where
  toFun k := ⟨(k.base ≫ prod.snd, k.total ≫ prodCurveProj B C),
    k.isPullback.paste_horiz (isPullback_prodCurveProj B C),
    by rw [k.zero_total_assoc, zero_prodCurveProj, Category.assoc]⟩
  invFun fg :=
    { base := prod.lift X.structureMap fg.val.1
      base_structureMap := prod.lift_fst _ _
      total := (isPullback_prodCurveProj B C).lift fg.val.2
        (X.curve.structureMap ≫ prod.lift X.structureMap fg.val.1) (by simp [fg.property.1.w])
      isPullback := .of_right (by simpa using fg.property.1) (IsPullback.lift_snd _ _ _ _)
        (isPullback_prodCurveProj B C)
      zero_total := (isPullback_prodCurveProj B C).hom_ext
        (by rw [Category.assoc, IsPullback.lift_fst, Category.assoc, zero_prodCurveProj,
              prod.lift_snd_assoc]
            exact fg.property.2)
        (by simp) }
  left_inv k := EllObj.hom_ext <| (isPullback_prodCurveProj B C).hom_ext (by simp) <| by
    rw [IsPullback.lift_snd, k.total_structureMap]
    congr 1
    exact prod.hom_ext ((prod.lift_fst _ _).trans k.base_structureMap.symm) (prod.lift_snd _ _)
  right_inv fg := Subtype.ext <| Prod.ext (prod.lift_snd _ _) (IsPullback.lift_fst _ _ _ _)

/-- The morphism of bases attached to an arrow {lean}`k : X ⟶ prodCurve B C` is {lean}`k.base`
followed by the second projection. -/
@[simp]
theorem homProdCurveEquiv_apply_fst {X : EllObj B} (k : X ⟶ prodCurve B C) :
    (homProdCurveEquiv X k).val.1 = k.base ≫ prod.snd :=
  (rfl)

/-- The morphism of curves attached to an arrow {lean}`k : X ⟶ prodCurve B C` is {lean}`k.total`
followed by the projection to {lean}`C`. -/
@[simp]
theorem homProdCurveEquiv_apply_snd {X : EllObj B} (k : X ⟶ prodCurve B C) :
    (homProdCurveEquiv X k).val.2 = k.total ≫ prodCurveProj B C :=
  (rfl)

variable (B) in
/-- The point of {lean}`prodCurve B C` given by the base change of a point {lean}`R` of {lean}`C`.
-/
noncomputable def prodCurvePoint (R : 𝟙_ (Over M) ⟶ Over.mk C.structureMap) :
    𝟙_ (Over (prodCurve B C).base) ⟶ Over.mk (prodCurve B C).curve.structureMap :=
  EllipticCurveGeom.pointsPullback (isPullback_prodCurveProj B C) (zero_prodCurveProj B C) R

/-- {lean}`prodCurvePoint B R` is the base change of {lean}`R` along the second projection. -/
theorem prodCurvePoint_def (R : 𝟙_ (Over M) ⟶ Over.mk C.structureMap) :
    prodCurvePoint B R =
      EllipticCurveGeom.pointsPullback (isPullback_prodCurveProj B C) (zero_prodCurveProj B C) R :=
  (rfl)

/-- The projection {lean}`prodCurveProj B C` carries the point {lean}`prodCurvePoint B R` to
{lean}`R`. -/
@[reassoc (attr := simp)]
theorem prodCurvePoint_left_prodCurveProj (R : 𝟙_ (Over M) ⟶ Over.mk C.structureMap) :
    (prodCurvePoint B R).left ≫ prodCurveProj B C = prod.snd ≫ R.left :=
  EllipticCurveGeom.pointsPullback_left_comp _ _ _

/-- *Points pulled back along an arrow into {lean}`prodCurve B C`.* For an arrow
{lean}`k : X ⟶ prodCurve B C`, with corresponding pair $`(f, g)` ({name}`homProdCurveEquiv`), a
point {lean}`P` of {lean}`X` is the pullback along {lean}`k` of the point {lean}`prodCurvePoint B R`
exactly when $`g` carries {lean}`P` to the pullback of {lean}`R` along $`f`. -/
theorem pointsPullback_prodCurvePoint_eq_iff {X : EllObj B} (k : X ⟶ prodCurve B C)
    (R : 𝟙_ (Over M) ⟶ Over.mk C.structureMap)
    (P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) :
    EllipticCurveGeom.pointsPullback k.isPullback k.zero_total (prodCurvePoint B R) = P ↔
      P.left ≫ (homProdCurveEquiv X k).val.2 = (homProdCurveEquiv X k).val.1 ≫ R.left := by
  rw [eq_comm, EllipticCurveGeom.eq_pointsPullback_iff, homProdCurveEquiv_apply_fst,
    homProdCurveEquiv_apply_snd]
  refine ⟨fun h ↦ ?_, fun h ↦ (isPullback_prodCurveProj B C).hom_ext ?_ ?_⟩
  -- in the first two goals, the two sides differ only in whether the point `R` is typed over `M`
  -- or over the base `(𝟙_ (Over M)).left`, which is `M` by definition
  · simp only [reassoc_of% h, prodCurvePoint_left_prodCurveProj, Category.assoc]
    rfl
  · simp only [Category.assoc, h, prodCurvePoint_left_prodCurveProj]
    rfl
  · rw [Category.assoc, Category.assoc, k.total_structureMap,
      EllipticCurveGeom.left_comp_structureMap_assoc, EllipticCurveGeom.left_comp_structureMap,
      Category.comp_id]
    exact Category.id_comp _

end ProdCurve

end EllObj

end TauCeti.AlgebraicGeometry
