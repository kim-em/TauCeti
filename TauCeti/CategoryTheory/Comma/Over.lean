/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphisms and base change of objects over a base

An isomorphism in {name}`CategoryTheory.Over` $`X` is an isomorphism of the underlying objects.
Mathlib records this for comma categories ({name}`CategoryTheory.Comma.instIsIsoLeft`) and for arrow
categories ({name}`CategoryTheory.Arrow.isIso_left`), but {name}`CategoryTheory.Over` $`X` is a
definition rather than an abbreviation for a comma category, so instance search does not see through
it to the comma statement. This file supplies the missing {name}`CategoryTheory.Over` form, which
lets {tactic}`infer_instance` discharge $`\operatorname{IsIso}` of the underlying morphism of
$`\varphi` goals that otherwise have to name the forgetful functor by hand.

Base change {name}`CategoryTheory.Over.pullback` $`f` along $`f : T \longrightarrow S` sends a
morphism $`g : A \longrightarrow B` over $`S` to the induced morphism
$`A \times_S T \longrightarrow B \times_S T`, which is the pullback of $`g` along the projection
$`B \times_S T \longrightarrow B`. For $`f : X \longrightarrow S` and $`g : S' \longrightarrow S`,
the two base changes of $`X` to an object $`T` over $`S'` agree,
$`T \times_{S'} (S' \times_S X) \cong T \times_S X`
({name}`CategoryTheory.Limits.pullbackRightPullbackFstIso`), naturally in $`T`.

Factorization through a morphism $`i` over $`S` can be checked after base change whenever the
projection to the source has the left lifting property against the underlying morphism of $`i`, for
instance when it is a strong epimorphism and $`i` is a monomorphism (Mathlib's
{name (full := CategoryTheory.StrongEpi.llp)}`StrongEpi.llp`). The factorization is obtained from
{name (full := CategoryTheory.CommSq.lift)}`CommSq.lift`.

## Main declarations

* {forward}`CategoryTheory.Over.isIso_left`: the underlying morphism of an isomorphism over a base
  is an isomorphism.
* {forward}`CategoryTheory.Over.isIso_of_isIso_left`: a morphism over a base whose underlying
  morphism is an isomorphism is an isomorphism.
* {forward}`CategoryTheory.Over.mapMkIso`: an object $`Z` over $`S` is the image under
  {name}`CategoryTheory.Over.map` $`p` of {name}`CategoryTheory.Over.mk` $`a`, for a lift $`a` of
  its structure morphism through $`p : S' \longrightarrow S`, with its forward morphism
  {name}`CategoryTheory.Over.homMk` of the identity of the underlying object of $`Z`
  ({forward}`CategoryTheory.Over.mapMkIso_hom`), and
  {forward}`CategoryTheory.Over.mapObjMkIdHom` its forward morphism for the identity lift.
* {forward}`CategoryTheory.Over.mapCompOfHom`: for $`p : Z' \longrightarrow Z` over $`U`, the
  identification of {name}`CategoryTheory.Over.map` of the structure morphism of $`Z'` with the
  composite of {name}`CategoryTheory.Over.map` of the underlying morphism of $`p` and
  {name}`CategoryTheory.Over.map` of the structure morphism of $`Z`.
* {forward}`CategoryTheory.Over.isPullback_pullback_map_left`: base change of a morphism over $`S`
  is a pullback of it.
* {forward}`CategoryTheory.Over.exists_comp_pullback_map_eq_iff`: factorization through a morphism
  $`i` can be checked after base change if the projection to the source has the left lifting
  property against the underlying morphism of $`i`.
* {forward}`CategoryTheory.Over.map_left_op_map_hom_op`: for a presheaf of types $`F` on $`C`,
  restricting a section of $`F` over $`S` to $`Y` and then along a morphism $`Z \longrightarrow Y`
  over $`S` is restricting it to $`Z`.
* {forward}`CategoryTheory.Over.pullbackRightPullbackFstIso_inv_comp_pullback_map`: the
  identification $`T \times_S X \cong T \times_{S'} (S' \times_S X)` is natural in $`T` over $`S'`.
* {forward}`CategoryTheory.Over.mapSection`: a section of a presheaf on {name}`CategoryTheory.Over`
  $`S` over $`T` restricts to a section of its restriction along
  {name}`CategoryTheory.Over.map` of the structure morphism of $`T`.
* {forward}`CategoryTheory.isPullback_overPost_iff`: for a functor $`F` from $`C` to $`D` and
  $`X : C`, a square in $`\operatorname{Over}(F(X))` with a side {name}`CategoryTheory.Over.post`
  $`F` applied via {name}`CategoryTheory.Functor.map` to snd is a pullback square exactly when the
  underlying square in $`D` is.
* {forward}`CategoryTheory.Over.postHomMk`: for $`F` full, a morphism from $`F(a)` to the underlying
  object of $`B` regarded as a morphism of $`\operatorname{Over}(F(X))` out of the image under
  {name}`CategoryTheory.Over.post` $`F` of an object over $`X`.
-/

public section

open CategoryTheory.Limits

universe w v u

namespace CategoryTheory

namespace Over

/-- A commutative square with a side over {lean}`S` remains commutative after composing to
{lean}`S`. -/
theorem Hom.comp_hom_eq_of_comm {C : Type u} [Category.{v} C] {S A B : C}
    {X Y : Over S} (f : X ⟶ Y) {x : A ⟶ X.left} {i : A ⟶ B} {y : B ⟶ Y.left}
    (w : x ≫ f.left = i ≫ y) : x ≫ X.hom = i ≫ y ≫ Y.hom := by
  calc
    x ≫ X.hom = (x ≫ f.left) ≫ Y.hom := by rw [Category.assoc, Over.w]
    _ = i ≫ y ≫ Y.hom := by rw [w, Category.assoc]

/-- A factorization through the underlying map of a slice morphism agrees over the base. -/
theorem Hom.comp_hom_eq_of_comp_left_eq {C : Type u} [Category.{v} C] {S A : C}
    {X Y : Over S} (f : X ⟶ Y) {x : A ⟶ X.left} {y : A ⟶ Y.left}
    (w : x ≫ f.left = y) : x ≫ X.hom = y ≫ Y.hom := by
  exact (f.comp_hom_eq_of_comm (i := 𝟙 A) (w.trans (Category.id_comp y).symm)).trans
    (Category.id_comp _)

/-- The underlying morphism of an isomorphism in {lean}`Over X` is an isomorphism. -/
instance isIso_left {T : Type u} [Category.{v} T] {X : T} {f g : Over X} (φ : f ⟶ g)
    [IsIso φ] : IsIso φ.left :=
  (Over.forget X).map_isIso φ

/-- A morphism in {lean}`Over X` is an isomorphism if its underlying morphism is an isomorphism. -/
theorem isIso_of_isIso_left {T : Type u} [Category.{v} T] {X : T} {f g : Over X} (φ : f ⟶ g)
    [IsIso φ.left] : IsIso φ :=
  have : IsIso ((Over.forget X).map φ) := by rw [Over.forget_map]; infer_instance
  isIso_of_reflects_iso φ (Over.forget X)

/-- An object {lean}`Z` over {lean}`S` is the image under {lean}`Over.map p` of {lean}`Over.mk a`,
for a lift {lean}`a : Z.left ⟶ S'` of its structure morphism through $`p : S' \longrightarrow S`. -/
def mapMkIso {T : Type u} [Category.{v} T] {S S' : T} {p : S' ⟶ S} {Z : Over S}
    (a : Z.left ⟶ S') (ha : a ≫ p = Z.hom) : (Over.map p).obj (Over.mk a) ≅ Z :=
  Over.isoMk (Iso.refl Z.left) (by simp [ha])

/-- The forward morphism of {name}`mapMkIso` is the morphism over {lean}`S` given by the identity of
{lean}`Z.left`. -/
theorem mapMkIso_hom {T : Type u} [Category.{v} T] {S S' : T} {p : S' ⟶ S} {Z : Over S}
    (a : Z.left ⟶ S') (ha : a ≫ p = Z.hom) :
    (mapMkIso a ha).hom =
      Over.homMk (U := (Over.map p).obj (Over.mk a)) (𝟙 Z.left) (by simp [ha]) := by
  ext
  simp [mapMkIso]

/-- The isomorphism {name}`mapMkIso` is the identity on underlying objects. -/
@[simp]
theorem mapMkIso_hom_left {T : Type u} [Category.{v} T] {S S' : T} {p : S' ⟶ S} {Z : Over S}
    (a : Z.left ⟶ S') (ha : a ≫ p = Z.hom) : (mapMkIso a ha).hom.left = 𝟙 Z.left := by
  simp [mapMkIso]

/-- The inverse of {name}`mapMkIso` is the identity on underlying objects. -/
@[simp]
theorem mapMkIso_inv_left {T : Type u} [Category.{v} T] {S S' : T} {p : S' ⟶ S} {Z : Over S}
    (a : Z.left ⟶ S') (ha : a ≫ p = Z.hom) : (mapMkIso a ha).inv.left = 𝟙 Z.left := by
  simp [mapMkIso]

/-- The forward morphism of {name}`mapMkIso` for the identity lift: the morphism
{lean}`(Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ⟶ Z` of {lean}`Over U` whose underlying morphism is
the identity of {lean}`Z.left`. -/
abbrev mapObjMkIdHom {T : Type u} [Category.{v} T] {U : T} (Z : Over U) :
    (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ⟶ Z :=
  (mapMkIso (𝟙 Z.left) (Category.id_comp Z.hom)).hom

/-- For $`p : Z' \longrightarrow Z` in {lean}`Over U`, the identification of {lean}`Over.map Z'.hom`
with the composite of {lean}`Over.map p.left` and {lean}`Over.map Z.hom`. -/
abbrev mapCompOfHom {T : Type u} [Category.{v} T] {U : T} {Z Z' : Over U} (p : Z' ⟶ Z) :
    Over.map Z'.hom ≅ Over.map p.left ⋙ Over.map Z.hom :=
  Over.mapCongr Z'.hom (p.left ≫ Z.hom) (Over.w p).symm ≪≫ Over.mapComp p.left Z.hom

/-- Base change along $`f : T \longrightarrow S` of a morphism $`g : A \longrightarrow B` over
{lean}`S` is the pullback of {lean}`g.left` along the projection $`B \times_S T \longrightarrow B`:
the square formed by $`A \times_S T \longrightarrow B \times_S T`, the two first projections and
{lean}`g.left` is cartesian. -/
theorem isPullback_pullback_map_left {C : Type u} [Category.{v} C] {S T : C} (f : T ⟶ S)
    [HasPullbacksAlong f] {A B : Over S} (g : A ⟶ B) :
    IsPullback ((Over.pullback f).map g).left (pullback.fst A.hom f) (pullback.fst B.hom f)
      g.left := by
  refine IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback B.hom f).flip
  simpa using (IsPullback.of_hasPullback A.hom f).flip

/-- The identification $`T \times_S X \cong T \times_{S'} (S' \times_S X)` of the two base changes
of $`f : X \longrightarrow S` to an object {lean}`T` over {lean}`S'`, where {lean}`T` lies over
{lean}`S` through $`g : S' \longrightarrow S`, commutes with the morphisms induced by a morphism
$`\varphi : T \longrightarrow T'` over {lean}`S'`. -/
@[reassoc]
theorem pullbackRightPullbackFstIso_inv_comp_pullback_map {C : Type u} [Category.{v} C]
    {S S' X : C} (f : X ⟶ S) (g : S' ⟶ S) [HasPullbacksAlong f]
    [HasPullbacksAlong (pullback.fst g f)] {T T' : Over S'} (φ : T ⟶ T') :
    (pullbackRightPullbackFstIso g f T.hom).inv ≫ ((Over.pullback (pullback.fst g f)).map φ).left =
      ((Over.pullback f).map ((Over.map g).map φ)).left ≫
        (pullbackRightPullbackFstIso g f T'.hom).inv := by
  apply pullback.hom_ext
  · simp
  · apply pullback.hom_ext
    · simp
    · simp

/-- A morphism $`f : Z \longrightarrow Y` over {lean}`S` factors through $`i : X \longrightarrow Y`
if and only if its base change along {lean}`p` does, provided the projection
$`Z \times_S S' \longrightarrow Z` has the left lifting property against {lean}`i.left`. This holds
when that projection is a strong epimorphism and {lean}`i` is a monomorphism. -/
theorem exists_comp_pullback_map_eq_iff {C : Type u} [Category.{v} C]
    {S S' : C} (p : S' ⟶ S) [HasPullbacksAlong p]
    {X Y Z : Over S} (i : X ⟶ Y) (f : Z ⟶ Y)
    [HasLiftingProperty (pullback.fst Z.hom p) i.left] :
    (∃ g : (Over.pullback p).obj Z ⟶ (Over.pullback p).obj X,
      g ≫ (Over.pullback p).map i = (Over.pullback p).map f) ↔
      ∃ g : Z ⟶ X, g ≫ i = f := by
  constructor
  · rintro ⟨g, hg⟩
    have sq : CommSq (g.left ≫ pullback.fst X.hom p) (pullback.fst Z.hom p) i.left f.left := by
      constructor
      simpa using congr(($hg).left ≫ pullback.fst Y.hom p)
    refine ⟨Over.homMk sq.lift ?_, ?_⟩
    · simpa only [Category.assoc, i.w, f.w] using congr($(sq.fac_right) ≫ Y.hom)
    · ext1
      simpa only [comp_left, homMk_left] using sq.fac_right
  · rintro ⟨g, rfl⟩
    exact ⟨(Over.pullback p).map g, ((Over.pullback p).map_comp g i).symm⟩

/-- For a presheaf of types {lean}`F` on {lean}`C` and a morphism $`f : Z \longrightarrow Y` over
{lean}`S`, restricting a section {lean}`z` of {lean}`F` over {lean}`S` to {lean}`Y` and then along
{lean}`f.left` is restricting it to {lean}`Z`. -/
lemma map_left_op_map_hom_op {C : Type u} [Category.{v} C] {S : C} (F : Cᵒᵖ ⥤ Type w)
    {Y Z : Over S} (f : Z ⟶ Y) (z : F.obj (Opposite.op S)) :
    F.map f.left.op (F.map Y.hom.op z) = F.map Z.hom.op z := by
  rw [← Functor.map_comp_apply, ← op_comp, Over.w]

/-- A section {lean}`ξ` of a presheaf {lean}`F` on {lean}`Over S` over an object {lean}`T` restricts
to every object {lean}`(Over.map T.hom).obj` $`T'` for $`T'` over {lean}`T.left`, along the morphism
$`T'` itself; these restrictions form a section of the presheaf {lean}`(Over.map T.hom).op ⋙ F` on
{lean}`Over T.left`. -/
def mapSection {C : Type u} [Category.{v} C] {S : C} (F : (Over S)ᵒᵖ ⥤ Type*) {T : Over S}
    (ξ : F.obj (Opposite.op T)) : ((Over.map T.hom).op ⋙ F).sections where
  val T' := F.map (Over.homMk T'.unop.hom : (Over.map T.hom).obj T'.unop ⟶ T).op ξ
  property {T₁ T₂} f := by
    dsimp
    rw [← Functor.map_comp_apply, ← op_comp]
    congr 3
    ext
    simp

/-- The section {lean}`mapSection F ξ` over {lean}`T'` is the restriction of {lean}`ξ` along
{lean}`T'`. -/
@[simp]
lemma mapSection_coe {C : Type u} [Category.{v} C] {S : C} (F : (Over S)ᵒᵖ ⥤ Type*) {T : Over S}
    (ξ : F.obj (Opposite.op T)) (T' : (Over T.left)ᵒᵖ) :
    (mapSection F ξ).val T' =
      F.map (Over.homMk T'.unop.hom : (Over.map T.hom).obj T'.unop ⟶ T).op ξ :=
  (rfl)

end Over

section OverPost

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (F : C ⥤ D) {X : C}

/-- A square in {lean}`Over (F.obj X)` with a side {lean}`(Over.post F).map snd` is a pullback
square exactly when the underlying square in {lean}`D` is. -/
lemma isPullback_overPost_iff {A B : Over (F.obj X)} {f : A ⟶ B} {a b : Over X}
    {g : (Over.post F).obj a ⟶ B} {fst : (Over.post F).obj b ⟶ A} {snd : b ⟶ a} :
    IsPullback fst ((Over.post F).map snd) f g ↔
      IsPullback fst.left (F.map snd.left) f.left g.left := by
  refine ⟨fun h ↦ h.map (Over.forget _), fun h ↦ IsPullback.of_map (Over.forget _) ?_ h⟩
  ext
  exact h.w

variable {F}

/-- A pullback square in {lean}`D` with sides {lean}`F.map snd` and {lean}`g.left`, for
{lean}`g : (Over.post F).obj a ⟶ B` in {lean}`Over (F.obj X)`, lifts to a pullback square in
{lean}`Over (F.obj X)`, with {lean}`b` lying over {lean}`X` through {lean}`snd ≫ a.hom`. -/
lemma IsPullback.overPost_homMk {A B : Over (F.obj X)} {f : A ⟶ B} {a : Over X} {b : C}
    {g : (Over.post F).obj a ⟶ B} {fst : F.obj b ⟶ A.left} {snd : b ⟶ a.left}
    (h : IsPullback fst (F.map snd) f.left g.left) :
    IsPullback (Over.homMk (U := (Over.post F).obj (Over.mk (snd ≫ a.hom))) fst
        (by rw [← Over.w f, reassoc_of% h.w, Over.w g]; exact (F.map_comp _ _).symm) : _ ⟶ A)
      ((Over.post F).map (Over.homMk snd : Over.mk (snd ≫ a.hom) ⟶ a)) f g :=
  (isPullback_overPost_iff F).2 h

variable [F.Full]

/-- A morphism {lean}`g : F.obj a ⟶ B.left` to the underlying object of {lean}`B : Over (F.obj X)`,
regarded as a morphism of {lean}`Over (F.obj X)` out of the image under {lean}`Over.post F` of
{lean}`a` over {lean}`X`. -/
noncomputable abbrev Over.postHomMk {B : Over (F.obj X)} {a : C} (g : F.obj a ⟶ B.left) :
    (Over.post F).obj (Over.mk (F.preimage (g ≫ B.hom))) ⟶ B :=
  Over.homMk g (by simp)

end OverPost

end CategoryTheory
