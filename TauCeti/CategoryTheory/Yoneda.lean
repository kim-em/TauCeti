/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Representable
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import scripts.DocRoles

set_option doc.verso true

/-!
# Consequences of the Yoneda lemma

## Isomorphism criteria through descriptions of morphisms out of an object

Let $`f : A' \to A` be a morphism. Suppose that for every object $`F` the morphisms $`A \to F` are
described as the elements of some type $`X(F)` satisfying a property $`P(F)`, the morphisms
$`A' \to F` as the elements of $`X'(F)` satisfying $`P'(F)`, and that under these descriptions
precomposition with $`f` is a map $`r(F) : X(F) \to X'(F)`. By the Yoneda lemma, $`f` is an
isomorphism if and only if every element of $`X'(F)` satisfying $`P'(F)` is the image under
$`r(F)` of a unique element of $`X(F)` satisfying $`P(F)`.

A typical instance is a map of relative free sheaves, where morphisms out of the relative free
sheaf of $`i : U \to V` are the sections over $`V` that restrict to zero along $`i`, and $`r(F)` is
a restriction map of sections.

## Representations of presheaves

For representations $`R` of presheaves $`F : C^{\mathrm{op}} \to \mathrm{Type}_w` by objects $`Y`
({name}`CategoryTheory.Functor.RepresentableBy`), this file records how classifying elements
behave under transport of $`R` along an isomorphism of presheaves, under the comparison
isomorphism between two representing objects, and under postcomposition with a morphism between
representing objects.

The universe-lifted Yoneda presheaf is represented by its defining object. Its classifying
equivalence sends a morphism to its universe lift.

## Corepresentations of functors to types

For a functor $`Y : C \to \mathrm{Type}_w` corepresented by $`A`, natural transformations from $`Y`
to any functor $`G` are the elements of $`G(A)`
({forward}`CategoryTheory.Functor.CorepresentableBy.natTransEquiv`). Mathlib states this only for
the standard corepresentable functors, the values of {name}`CategoryTheory.coyoneda` at
$`A^{\mathrm{op}}`, and their universe lifts. In particular an endomorphism $`g` of $`A` induces
the endomorphism of $`Y` that precomposes with $`g`
({forward}`CategoryTheory.Functor.CorepresentableBy.precompEndo`); its classifying morphism is
$`g`
({forward}`CategoryTheory.Functor.CorepresentableBy.homEquiv_symm_precompEndo_app_homEquiv_id`),
and it sends $`\mathbb{1}_A` to $`\mathbb{1}_Y` and reverses composition
({forward}`CategoryTheory.Functor.CorepresentableBy.precompEndo_id` and
{forward}`CategoryTheory.Functor.CorepresentableBy.precompEndo_comp`).
The comparison isomorphism between two corepresenting objects classifies, under the first
corepresentation, the universal element of the second.

A corepresentation of $`Y` by $`A` is also a representation by $`A^{\mathrm{op}}` of the presheaf
$`\operatorname{unopUnop}(C) \ggg Y` on $`C^{\mathrm{op}}`
({forward}`CategoryTheory.Functor.CorepresentableBy.unopUnop`), which brings the presheaf API,
such as group objects built from representing presheaves, to corepresentable functors.

A representable presheaf on $`C^{\mathrm{op}}`, read on $`C` through {name}`CategoryTheory.opOp`,
is corepresentable: the functor
$`\operatorname{opOp}(C) \ggg \operatorname{yoneda}(X^{\mathrm{op}})` is corepresented by $`X`
({forward}`CategoryTheory.Functor.CorepresentableBy.opOpCompYonedaObj`). This is how the functor
of points of an affine scheme, a presheaf on the opposite of the category of commutative algebras,
is corepresented by its algebra.

## Main results

* {forward}`TauCeti.CategoryTheory.isIso_iff_existsUnique_of_homEquiv`: the isomorphism criterion.
* {forward}`CategoryTheory.yonedaEquiv_symm_eq_yoneda_map`: a morphism $`f`, viewed as a point of a
  representable presheaf, corresponds under the Yoneda lemma to its image under
  {name}`CategoryTheory.yoneda`.
* {forward}`CategoryTheory.Functor.RepresentableBy.ofIso_homEquiv_apply`: transporting a
  representation along an isomorphism $`e` of presheaves applies $`e` to its classifying elements.
* {forward}`CategoryTheory.Functor.RepresentableBy.homEquiv_uniqueUpToIso_hom`: the isomorphism
  between two representing objects classifies the universal element of the first.
* {forward}`CategoryTheory.Functor.RepresentableBy.homEquiv_comp_uniqueUpToIso_inv`:
  postcomposition with the inverse comparison identifies the two representations on every point.
* {forward}`CategoryTheory.Functor.RepresentableBy.homEquiv_homEquiv_symm_comp_naturality`:
  postcomposition with a morphism between representing objects, read through the two
  representations, commutes with the maps of the presheaves.
* {forward}`CategoryTheory.Functor.RepresentableBy.homOfNatTrans`: the morphism of representing
  objects classified by a natural transformation, with its action on points and its functoriality.
* {forward}`CategoryTheory.Functor.RepresentableBy.ofShrink`: transport a representation of a
  presheaf with shrunken values back to the original presheaf, with computation rule
  {forward}`CategoryTheory.Functor.RepresentableBy.ofShrink_homEquiv_apply`.
* {forward}`CategoryTheory.Functor.RepresentableBy.uliftYoneda`: the representation of the
  universe-lifted Yoneda presheaf.
* {forward}`CategoryTheory.Functor.CorepresentableBy.natTransEquiv`: the Yoneda lemma for an
  arbitrary corepresentation of a functor to types, and
  {forward}`CategoryTheory.Functor.CorepresentableBy.precompEndo_app_apply`: the endomorphism
  attached to $`g : A \to A` precomposes with $`g`.
* {forward}`CategoryTheory.Functor.CorepresentableBy.homEquiv_uniqueUpToIso_hom`: the isomorphism
  between two corepresenting objects classifies the universal element of the second.
* {forward}`CategoryTheory.Functor.CorepresentableBy.unopUnop`: a corepresentation as a
  representation on the opposite category.
* {forward}`CategoryTheory.Functor.CorepresentableBy.opOpCompYonedaObj`: the functor
  $`\operatorname{opOp}(C) \ggg \operatorname{yoneda}(X^{\mathrm{op}})` is corepresented by $`X`.
* {forward}`CategoryTheory.Functor.CorepresentableBy.whiskerLeft`: restricting a functor
  corepresented by $`\varphi(A')` along a fully faithful functor $`\varphi` gives a functor
  corepresented by $`A'`.
* {forward}`CategoryTheory.uliftCoyoneda_naturality_down`: a natural transformation
  $`Y \to \operatorname{Hom}(R, -)` assigns to the image of a point along $`g` the morphism it
  assigns to the point, followed by $`g`.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, file
  [src/Lib/Cohomology/Etale/Basic.lean][grh-Basic] (declaration
  [New.Variety.homReprEquiv][grh-homReprEquiv-1109], the free abelian group adjunction followed by
  Mathlib's {name}`CategoryTheory.uliftCoyonedaEquiv`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  {forward}`CategoryTheory.Functor.CorepresentableBy.natTransEquiv` generalises its Yoneda step to
  an arbitrary corepresentation.

[grh-Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean
[grh-homReprEquiv-1109]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean#L1109
-/

public section

open CategoryTheory

universe w w' v u

namespace TauCeti.CategoryTheory

variable {D : Type u} [Category.{v} D]

/-- Let $`f : A' \longrightarrow A`, and suppose that for every object $`F`, morphisms
$`A \longrightarrow F` and $`A' \longrightarrow F` correspond to the elements of $`X(F)` satisfying
$`P(F)` and of $`X'(F)` satisfying $`P'(F)`, in such a way that precomposition with {lean}`f`
becomes $`r F : X F \to X' F`. Then {lean}`f` is an isomorphism if and only if every element of
$`X'(F)` satisfying $`P'(F)` is $`r(F, t)` for a unique $`t` satisfying $`P(F)`. -/
theorem isIso_iff_existsUnique_of_homEquiv {A' A : D} (f : A' ⟶ A) {X X' : D → Type w}
    {P : ∀ F, X F → Prop} {P' : ∀ F, X' F → Prop} (r : ∀ F, X F → X' F)
    (e : ∀ F, (A ⟶ F) ≃ {t // P F t}) (e' : ∀ F, (A' ⟶ F) ≃ {s // P' F s})
    (he : ∀ F (g : A ⟶ F), (e' F (f ≫ g) : X' F) = r F (e F g)) :
    IsIso f ↔ ∀ F (s : X' F), P' F s → ∃! t : X F, P F t ∧ r F t = s := by
  -- both directions compare precomposition with `f` and `r` through `e` and `e'`
  have key (F : D) (g : A ⟶ F) (g' : A' ⟶ F) : f ≫ g = g' ↔ r F (e F g) = e' F g' := by
    rw [← he, Subtype.coe_inj, (e' F).injective.eq_iff]
  constructor
  · intro _ F s hs
    let g' := (e' F).symm ⟨s, hs⟩
    refine ⟨e F (inv f ≫ g'), ⟨(e F _).property, ?_⟩, ?_⟩
    · simpa [g'] using (key F (inv f ≫ g') g').1 (IsIso.hom_inv_id_assoc f g')
    · rintro t ⟨ht, hts⟩
      have h : f ≫ (e F).symm ⟨t, ht⟩ = g' := (key F _ g').2 (by simpa [g'] using hts)
      rw [← h, IsIso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  · intro h
    refine isIso_of_coyoneda_map_bijective f fun F ↦ ⟨fun g₁ g₂ hg ↦ ?_, fun g' ↦ ?_⟩
    · set s := e' F (f ≫ g₂)
      apply (e F).injective
      exact Subtype.ext <| (h F s s.property).unique ⟨(e F g₁).property, (key F g₁ _).1 hg⟩
        ⟨(e F g₂).property, (key F g₂ _).1 rfl⟩
    · obtain ⟨t, ⟨ht, hts⟩, -⟩ := h F _ (e' F g').property
      refine ⟨(e F).symm ⟨t, ht⟩, (key F _ g').2 ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hts

end TauCeti.CategoryTheory

namespace CategoryTheory

/-- A morphism $`f : X \longrightarrow Y`, viewed as a point of the presheaf {lean}`yoneda.obj Y`,
corresponds under the Yoneda lemma to {lean}`yoneda.map f`: Mathlib's
{name}`CategoryTheory.yonedaEquiv_yoneda_map`, read through the inverse equivalence. -/
lemma yonedaEquiv_symm_eq_yoneda_map {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) :
    (yonedaEquiv (F := yoneda.obj Y)).symm f = yoneda.map f :=
  yonedaEquiv.symm_apply_eq.2 (yonedaEquiv_yoneda_map f).symm

end CategoryTheory

namespace CategoryTheory.Functor.RepresentableBy

/-- A presheaf with exactly one element at each object is represented by a terminal object. -/
noncomputable def ofIsTerminal {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w)
    {Y : C} (hY : Limits.IsTerminal Y) [∀ T, Unique (F.obj T)] :
    F.RepresentableBy Y where
  homEquiv := Equiv.ofBijective (fun _ ↦ default)
    ⟨fun _ _ _ ↦ hY.hom_ext _ _, fun x ↦ ⟨hY.from _, Subsingleton.elim _ x⟩⟩
  homEquiv_comp _ _ := Subsingleton.elim _ _

open Opposite

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} {Y : C} (R : F.RepresentableBy Y)

/-- An object represents its Yoneda presheaf after lifting the universe of its values. -/
def uliftYoneda (X : C) : (yoneda.obj X ⋙ uliftFunctor.{w}).RepresentableBy X :=
  representableByUliftFunctorEquiv.symm (RepresentableBy.yoneda X)

/-- The class of a morphism in the lifted Yoneda representation is its universe lift. -/
-- Simplify the value before the presheaf's object type is rewritten by `Functor.comp_obj`.
@[simp↓]
theorem uliftYoneda_homEquiv_apply {X T : C} (f : T ⟶ X) :
    (uliftYoneda X).homEquiv f = ULift.up.{w} f :=
  (rfl)

/-- A representation of the shrunken presheaf represents the original presheaf. -/
noncomputable def ofShrink {P : Cᵒᵖ ⥤ Type w'} [FunctorToTypes.Small.{w} P]
    (r : (FunctorToTypes.shrink.{w} P).RepresentableBy Y) : P.RepresentableBy Y where
  homEquiv := r.homEquiv.trans (equivShrink _).symm
  homEquiv_comp f a := by
    apply (equivShrink.{w} _).injective
    simp [r.homEquiv_comp, FunctorToTypes.shrink_map]

/-- The transported representation applies the inverse shrink equivalence to its classifying
element. -/
@[simp]
theorem ofShrink_homEquiv_apply {P : Cᵒᵖ ⥤ Type w'} [FunctorToTypes.Small.{w} P]
    (r : (FunctorToTypes.shrink.{w} P).RepresentableBy Y) {X : C} (f : X ⟶ Y) :
    r.ofShrink.homEquiv f = (equivShrink _).symm (r.homEquiv f) :=
  (rfl)

/-- Transporting a representation along a presheaf isomorphism applies that isomorphism to
its classifying element. -/
@[simp]
theorem ofIso_homEquiv_apply {G : Cᵒᵖ ⥤ Type w} (e : F ≅ G) {X : C} (f : X ⟶ Y) :
    (R.ofIso e).homEquiv f = e.hom.app (op X) (R.homEquiv f) :=
  rfl

/-- The isomorphism between two representing objects of {lean}`F` classifies, under the second
representation, the universal element of the first. -/
-- top-down (`↓`): bottom-up, `simp` first rewrites the comparison isomorphism by
-- `uniqueUpToIso_hom` into a Yoneda preimage, after which this lemma no longer matches
@[simp↓]
theorem homEquiv_uniqueUpToIso_hom {Y' : C} (R' : F.RepresentableBy Y') :
    R'.homEquiv (R.uniqueUpToIso R').hom = R.homEquiv (𝟙 Y) := by
  rw [uniqueUpToIso_hom, Yoneda.fullyFaithful_preimage]
  -- the preimage under Yoneda is the image of `𝟙 Y` under `R'.homEquiv.symm ∘ R.homEquiv`
  exact R'.homEquiv.apply_symm_apply _

/-- The comparison {name}`uniqueUpToIso` of two representing objects carries the representation
{lean}`e'` to the representation {lean}`e`. -/
lemma homEquiv_comp_uniqueUpToIso_inv
    {C : Type*} [Category C] {F : Cᵒᵖ ⥤ Type*} {Y Y' : C} (e : F.RepresentableBy Y)
    (e' : F.RepresentableBy Y') {T : C} (x : T ⟶ Y') :
    e.homEquiv (x ≫ (e.uniqueUpToIso e').inv) = e'.homEquiv x := by
  have h : e.homEquiv (e.uniqueUpToIso e').inv = e'.homEquiv (𝟙 Y') :=
    e.homEquiv.apply_symm_apply _
  rw [e.homEquiv_comp, h, ← e'.homEquiv_comp, Category.comp_id]

/-- Postcomposition with a morphism $`s : Y \longrightarrow Y'` between representing objects, read
through the representations {lean}`R` of {lean}`F` and {lean}`R'` of {lean}`G`, commutes with the
maps of {lean}`F` and {lean}`G`. -/
theorem homEquiv_homEquiv_symm_comp_naturality {G : Cᵒᵖ ⥤ Type w'} {Y' : C}
    (R' : G.RepresentableBy Y') (s : Y ⟶ Y') {X X' : C} (f : X ⟶ X') (x : F.obj (op X')) :
    R'.homEquiv (R.homEquiv.symm (F.map f.op x) ≫ s) =
      G.map f.op (R'.homEquiv (R.homEquiv.symm x ≫ s)) := by
  rw [← comp_homEquiv_symm, Category.assoc, homEquiv_comp]

section HomOfNatTrans

variable {G H : Cᵒᵖ ⥤ Type w} {Z W : C} (R' : G.RepresentableBy Z)

/-- A transformation of represented presheaves induces a morphism of representing objects.
It is classified by the image of the universal element of the source. -/
def homOfNatTrans (α : F ⟶ G) : Y ⟶ Z :=
  R'.homEquiv.symm (α.app (op Y) (R.homEquiv (𝟙 Y)))

/-- The class of the induced morphism is the image of the universal element. -/
@[simp]
theorem homEquiv_homOfNatTrans (α : F ⟶ G) :
    R'.homEquiv (R.homOfNatTrans R' α) = α.app (op Y) (R.homEquiv (𝟙 Y)) :=
  R'.homEquiv.apply_symm_apply _

/-- Postcomposing a point with the induced morphism applies the transformation to its class. -/
@[simp]
theorem homEquiv_comp_homOfNatTrans (α : F ⟶ G) {X : C} (f : X ⟶ Y) :
    R'.homEquiv (f ≫ R.homOfNatTrans R' α) = α.app (op X) (R.homEquiv f) := by
  rw [R'.homEquiv_comp, homEquiv_homOfNatTrans, R.homEquiv_eq f]
  exact (α.naturality_apply f.op (R.homEquiv (𝟙 Y))).symm

/-- The identity transformation induces the identity on a representing object. -/
@[simp]
theorem homOfNatTrans_id : R.homOfNatTrans R (𝟙 F) = 𝟙 Y := by
  apply R.homEquiv.injective
  simp only [homEquiv_homOfNatTrans, NatTrans.id_app, types_id_apply]

/-- A composite of transformations induces the composite of the representing morphisms. -/
theorem homOfNatTrans_comp (R'' : H.RepresentableBy W) (α : F ⟶ G) (β : G ⟶ H) :
    R.homOfNatTrans R'' (α ≫ β) = R.homOfNatTrans R' α ≫ R'.homOfNatTrans R'' β := by
  apply R''.homEquiv.injective
  rw [homEquiv_homOfNatTrans, homEquiv_comp_homOfNatTrans, homEquiv_homOfNatTrans]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]

end HomOfNatTrans

end CategoryTheory.Functor.RepresentableBy

namespace CategoryTheory.Functor.CorepresentableBy

variable {C : Type u} [Category.{v} C] {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A)

/-- *Yoneda lemma* for a functor {lean}`Y : C ⥤ Type w` corepresented by {lean}`A`: natural
transformations from {lean}`Y` to a functor {lean}`G` are the elements of $`G(A)`, by evaluation at
the universal element. -/
def natTransEquiv (G : C ⥤ Type w) : (Y ⟶ G) ≃ G.obj A where
  toFun φ := φ.app A (e.homEquiv (𝟙 A))
  invFun g :=
    { app _ := ↾fun y ↦ G.map (e.homEquiv.symm y) g
      naturality _ _ f := by
        ext y
        simp [← e.homEquiv_symm_comp] }
  left_inv φ := by
    ext c y
    obtain ⟨f, rfl⟩ := e.homEquiv.surjective y
    simp [← NatTrans.naturality_apply, ← e.homEquiv_comp]
  right_inv g := by simp

/-- The Yoneda bijection evaluates a natural transformation at the universal element. -/
@[simp]
lemma natTransEquiv_apply (G : C ⥤ Type w) (φ : Y ⟶ G) :
    e.natTransEquiv G φ = φ.app A (e.homEquiv (𝟙 A)) :=
  (rfl)

/-- The natural transformation corresponding to $`g \in G(A)` sends $`y \in Y(c)`, the image of a
morphism $`A \longrightarrow c`, to the image of {lean}`g` under that morphism. -/
@[simp]
lemma natTransEquiv_symm_apply_app (G : C ⥤ Type w) (g : G.obj A) {c : C} (y : Y.obj c) :
    ((e.natTransEquiv G).symm g).app c y = G.map (e.homEquiv.symm y) g :=
  (rfl)

/-- Let {lean}`e'` corepresent {lean}`G` by {lean}`B`. A morphism $`p : B \longrightarrow A` that
classifies $`\varphi : Y \longrightarrow G` at the universal element of {lean}`Y` sends a morphism
$`g : A \longrightarrow c` to the element that {lean}`φ` assigns to the element classified by
{lean}`g`. -/
theorem homEquiv_comp_eq_app {G : C ⥤ Type w} {B : C} (e' : G.CorepresentableBy B) {φ : Y ⟶ G}
    {p : B ⟶ A} (hp : e'.homEquiv p = φ.app A (e.homEquiv (𝟙 A))) {c : C} (g : A ⟶ c) :
    e'.homEquiv (p ≫ g) = φ.app c (e.homEquiv g) := by
  rw [e'.homEquiv_comp, hp, e.homEquiv_eq g]
  exact (NatTrans.naturality_apply φ g _).symm

/-- The endomorphism of a functor {lean}`Y` corepresented by {lean}`A` induced by
$`g : A \longrightarrow A`: the natural transformation that the Yoneda bijection
{lean}`e.natTransEquiv Y` attaches to the element of $`Y(A)` given by {lean}`g`. The element of
$`Y(c)` given by a morphism $`k : A \longrightarrow c` goes to the one given by $`g \gg k`
({forward}`CategoryTheory.Functor.CorepresentableBy.precompEndo_app_apply`). -/
def precompEndo (g : A ⟶ A) : Y ⟶ Y :=
  (e.natTransEquiv Y).symm (e.homEquiv g)

/-- The Yoneda bijection {lean}`e.natTransEquiv Y` sends {lean}`e.precompEndo g` to the element of
$`Y(A)` given by {lean}`g`. -/
lemma natTransEquiv_precompEndo (g : A ⟶ A) :
    e.natTransEquiv Y (e.precompEndo g) = e.homEquiv g :=
  (e.natTransEquiv Y).apply_symm_apply _

/-- The morphism $`A \longrightarrow A` classifying {lean}`e.precompEndo g`, given by the image of
the universal element {lean}`e.homEquiv (𝟙 A)`, is {lean}`g`. -/
lemma homEquiv_symm_precompEndo_app_homEquiv_id (g : A ⟶ A) :
    e.homEquiv.symm ((e.precompEndo g).app A (e.homEquiv (𝟙 A))) = g :=
  (congrArg e.homEquiv.symm (e.natTransEquiv_precompEndo g)).trans (e.homEquiv.symm_apply_apply g)

/-- {lean}`e.precompEndo g` precomposes with {lean}`g` the morphism that an element represents. -/
@[simp]
lemma precompEndo_app_apply (g : A ⟶ A) (c : C) (y : Y.obj c) :
    (e.precompEndo g).app c y = e.homEquiv (g ≫ e.homEquiv.symm y) :=
  (e.natTransEquiv_symm_apply_app Y _ y).trans (e.homEquiv_comp _ _).symm

/-- Precomposition with the identity is the identity. -/
@[simp]
lemma precompEndo_id : e.precompEndo (𝟙 A) = 𝟙 Y := by
  ext c y
  simp

/-- Precomposition with $`g \gg g'` first precomposes with {lean}`g'`, then with {lean}`g`. -/
lemma precompEndo_comp (g g' : A ⟶ A) :
    e.precompEndo (g ≫ g') = e.precompEndo g' ≫ e.precompEndo g := by
  ext c y
  simp

/-- The isomorphism between two corepresenting objects of {lean}`Y` classifies, under the first
corepresentation, the universal element of the second. -/
-- top-down (`↓`): bottom-up, `simp` first rewrites the comparison isomorphism by
-- `uniqueUpToIso_hom` into a coyoneda preimage, after which this lemma no longer matches
@[simp↓]
theorem homEquiv_uniqueUpToIso_hom {A' : C} (e' : Y.CorepresentableBy A') :
    e.homEquiv (e.uniqueUpToIso e').hom = e'.homEquiv (𝟙 A') := by
  rw [uniqueUpToIso_hom, Coyoneda.fullyFaithful_preimage]
  -- the preimage under coyoneda is the image of `𝟙 A'` under `e.homEquiv.symm ∘ e'.homEquiv`
  exact e.homEquiv.apply_symm_apply _

/-- Compatibility of {lean}`coyoneda.map φ.op` with the canonical corepresentations of
{name}`coyoneda`. -/
theorem coyoneda_map_app_homEquiv {C : Type u} [Category.{v} C] {B X A : C} (φ : B ⟶ X)
    (g : X ⟶ A) :
    (coyoneda.map φ.op).app A ((Functor.CorepresentableBy.coyoneda (Opposite.op X)).homEquiv g) =
      (Functor.CorepresentableBy.coyoneda (Opposite.op B)).homEquiv (φ ≫ g) := by
  simp [Functor.CorepresentableBy.coyoneda_homEquiv]

/-- Compatibility of {lean}`uliftCoyoneda.map φ.op` with the canonical corepresentations of
{name}`uliftCoyoneda`. -/
theorem uliftCoyoneda_map_app_homEquiv {C : Type u} [Category.{v} C] {B X A : C} (φ : B ⟶ X)
    (g : X ⟶ A) :
    (uliftCoyoneda.{w}.map φ.op).app A
        ((Functor.corepresentableByUliftFunctorEquiv.{w}.symm
          (Functor.CorepresentableBy.coyoneda (Opposite.op X))).homEquiv g) =
      (Functor.corepresentableByUliftFunctorEquiv.{w}.symm
        (Functor.CorepresentableBy.coyoneda (Opposite.op B))).homEquiv (φ ≫ g) := by
  simp [Functor.CorepresentableBy.coyoneda_homEquiv]

/-- A corepresentation of a functor {lean}`Y : C ⥤ Type w` by {lean}`A` is a representation by
$`\operatorname{op} A` of the presheaf {lean}`CategoryTheory.unopUnop C ⋙ Y` on the opposite
category $`C^{\mathrm{op}}`.
-/
def unopUnop : (unopUnop C ⋙ Y).RepresentableBy (Opposite.op A) where
  homEquiv {X} := (opEquiv X (Opposite.op A)).trans e.homEquiv
  homEquiv_comp {X X'} f g := by
    -- This conversion unfolds only `Equiv.trans` and the forward application of `opEquiv`. The
    -- composite-functor map stays visible for the explicit variance rewrite rather than being
    -- discharged by definitional equality.
    change e.homEquiv ((f ≫ g).unop) = (CategoryTheory.unopUnop C ⋙ Y).map f.op (e.homEquiv g.unop)
    rw [unop_comp, e.homEquiv_comp, Functor.comp_map, unopUnop_map, Quiver.Hom.unop_op]

/-- The representation of {lean}`CategoryTheory.unopUnop C ⋙ Y` on the opposite category classifies
a morphism by the classifying element of its underlying morphism of {lean}`C`. Not {attr}`@[simp]`:
{tactic}`simp` rewrites the type of the left-hand side, so the lemma would not be in simp normal
form. -/
theorem unopUnop_homEquiv_apply {X : Cᵒᵖ} (f : X ⟶ Opposite.op A) :
    e.unopUnop.homEquiv f = e.homEquiv f.unop :=
  (rfl)

/-- The functor {lean}`opOp C ⋙ yoneda.obj (Opposite.op X)`, which sends $`Y` to the morphisms
$`op Y \longrightarrow op X`, is corepresented by {lean}`X`: a morphism $`f : X \longrightarrow Y`
corresponds to {name}`Quiver.Hom.op` of $`f`. On the opposite of the category of commutative
algebras, this says that the functor of points of an affine scheme, evaluated on algebras, is
corepresented by its algebra. -/
def opOpCompYonedaObj (X : C) : (opOp C ⋙ yoneda.obj (Opposite.op X)).CorepresentableBy X where
  homEquiv := Quiver.Hom.opEquiv
  homEquiv_comp _ _ := rfl

/-- The corepresentation of {lean}`opOp C ⋙ yoneda.obj (Opposite.op X)` by {lean}`X` is
{name}`Quiver.Hom.opEquiv`: it sends $`f : X \longrightarrow Y` to {name}`Quiver.Hom.op` of $`f`,
and a point $`g : op Y \longrightarrow op X` back to {name}`Quiver.Hom.unop` of $`g`. Stated as an
equation of equivalences, like Mathlib's
{name}`CategoryTheory.Functor.CorepresentableBy.coyoneda_homEquiv`: on applied forms {tactic}`simp`
would first rewrite the type of the point through {name}`CategoryTheory.Functor.comp_obj`. -/
@[simp]
lemma opOpCompYonedaObj_homEquiv (X Y : C) :
    (opOpCompYonedaObj X).homEquiv (Y := Y) = Quiver.Hom.opEquiv :=
  (rfl)

/-- Restriction along a fully faithful functor {lean}`φ : C' ⥤ C` preserves corepresentations: if
{lean}`Y` is corepresented by {lean}`φ.obj A'`, then {lean}`φ ⋙ Y` is corepresented by {lean}`A'`,
since morphisms out of {lean}`A'` are the morphisms out of {lean}`φ.obj A'` between objects in the
image of {lean}`φ`. -/
def whiskerLeft {C' : Type*} [Category* C'] {φ : C' ⥤ C} (hφ : φ.FullyFaithful) {A' : C'}
    (e : Y.CorepresentableBy (φ.obj A')) : (φ ⋙ Y).CorepresentableBy A' where
  homEquiv := hφ.homEquiv.trans e.homEquiv
  homEquiv_comp g f := by simp [e.homEquiv_comp]

/-- The restricted corepresentation classifies a morphism by its image under {lean}`φ`. The coercion
is taken with values in {lean}`Y.obj (φ.obj c)`, the {tactic}`simp`-normal form of
{lean}`(φ ⋙ Y).obj c`, so that the left-hand side is in {tactic}`simp`-normal form. -/
@[simp]
lemma whiskerLeft_homEquiv {C' : Type*} [Category* C'] {φ : C' ⥤ C} (hφ : φ.FullyFaithful)
    {A' : C'} (e : Y.CorepresentableBy (φ.obj A')) {c : C'} (f : A' ⟶ c) :
    DFunLike.coe (F := (A' ⟶ c) ≃ Y.obj (φ.obj c)) (e.whiskerLeft hφ).homEquiv f =
      e.homEquiv (φ.map f) :=
  (rfl)

end CategoryTheory.Functor.CorepresentableBy

namespace CategoryTheory

/-- A natural transformation $`s : Y \longrightarrow \operatorname{Hom}(R, -)` (universe-lifted)
assigns to the image of a point $`y \in Y(B)` along $`g : B \longrightarrow B'` the morphism
$`R \longrightarrow B` it assigns to {lean}`y`, followed by {lean}`g`. Not a {tactic}`simp` lemma:
{tactic}`simp` proves it from {name}`NatTrans.naturality_apply` and the {tactic}`simp` lemmas for
{name}`uliftCoyoneda`. -/
lemma uliftCoyoneda_naturality_down {C : Type u} [Category.{v} C] {R : C}
    {Y : C ⥤ Type (max w v)} (s : Y ⟶ uliftCoyoneda.{w}.obj (Opposite.op R)) {B B' : C}
    (g : B ⟶ B') (y : Y.obj B) :
    (s.app B' (Y.map g y)).down = (s.app B y).down ≫ g :=
  congrArg ULift.down (NatTrans.naturality_apply s g y)

end CategoryTheory
