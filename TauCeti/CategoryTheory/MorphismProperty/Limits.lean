/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Whiskering
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Base changes of base changes

Let $`P` be a property of morphisms stable under base change. If the base change
{name (full := CategoryTheory.Limits.pullback.snd)}`pullback.snd` of $`f` along $`k` has $`P`, then
so does every further base change of $`f` along a morphism factoring through $`k`: this file
records the forms of this used when reducing a property of morphisms of schemes to an affine base.
Mathlib's
{name (full := CategoryTheory.MorphismProperty.pullback_snd)}`MorphismProperty.pullback_snd` is the
case where $`f` itself has $`P`. If $`P` is moreover stable under composition, then the product of
two morphisms of {name (full := CategoryTheory.Over)}`Over` $`S` has $`P` on underlying morphisms
whenever both factors do and the source, target, and intermediate binary products exist. The same
holds for the composite $`f \gg \Delta_g` of $`f` with the diagonal of $`g` whenever $`f` and the
diagonal of $`f \gg g` have the property. The arrow comparisons also identify successive base
changes and base-changed diagonals.

## Main results

* {forward}`CategoryTheory.MorphismProperty.pullback_snd_comp`: $`P` of
  {name (full := CategoryTheory.Limits.pullback.snd)}`pullback.snd` applied to $`f` and $`k` implies
  $`P` of {name (full := CategoryTheory.Limits.pullback.snd)}`pullback.snd` applied to $`f` and
  $`e \gg k`;
  {forward (full := CategoryTheory.MorphismProperty.pullback_snd_of_comp_eq)}`pullback_snd_of_comp_eq`
  is the same for a morphism equal to $`e \gg k`.
* {forward}`CategoryTheory.MorphismProperty.pullback_snd_pullback_fst_comp`: the base change of $`f`
  along $`Y \times_S T \longrightarrow Y` passes its property to the base change along
  $`Y \times_S T' \longrightarrow Y` for any $`T' \longrightarrow T`.
* {forward}`CategoryTheory.MorphismProperty.pullback_snd_pullback_snd`: $`P` of
  {name (full := CategoryTheory.Limits.pullback.snd)}`pullback.snd` applied to $`f` and $`k` implies
  $`P` of the base change
  {name (full := CategoryTheory.Limits.pullback.snd)}`pullback.snd` applied to
  {name (full := CategoryTheory.Limits.pullback.snd)}`pullback.snd` applied to $`f` and $`v`, and to
  $`a`, whenever $`a \gg v` factors through $`k`.
* {forward}`CategoryTheory.MorphismProperty.pullback_snd_comp_of_iterated_pullback`: a property
  invariant under isomorphism passes from an iterated pullback to the pullback along the composite.
* {forward}`CategoryTheory.MorphismProperty.overPullbackMap_comp_iff`: an isomorphism-invariant
  property holds for successive base changes exactly when it holds for the composite.
* {forward}`CategoryTheory.MorphismProperty.exists_overPullback_comp_iff`: existence of a morphism
  satisfying the property is equivalent for composite and successive base changes.
* {forward}`CategoryTheory.MorphismProperty.overPullbackMap_comp`: base change of an over-category
  morphism along $`b` passes the property to base change along $`a \gg b`.
* {forward}`CategoryTheory.MorphismProperty.overPullback_diagonal_iff`: the base change of a
  diagonal has the property exactly when the diagonal of the base-changed morphism does.
* {forward}`CategoryTheory.MorphismProperty.pullbackMap_iff_overPullbackMap`: the two presentations
  of a base-changed morphism satisfy the same isomorphism-invariant properties.
* {forward}`CategoryTheory.MorphismProperty.pullback_snd_comp_left`: if $`P` is moreover stable
  under composition, $`P(e)` and $`P` of
  {name (full := CategoryTheory.Limits.pullback.snd)}`pullback.snd` applied to $`f` and $`k` imply
  $`P` of {name (full := CategoryTheory.Limits.pullback.snd)}`pullback.snd` applied to $`e \gg f`
  and $`k`.
* {forward}`CategoryTheory.MorphismProperty.prod_map_left`: if $`P` is moreover stable under
  composition, $`P` of the underlying morphism
  {name (full := CategoryTheory.CommaMorphism.left)}`left` of $`f` and $`P` of the underlying
  morphism {name (full := CategoryTheory.CommaMorphism.left)}`left` of $`g` imply $`P` of the
  underlying morphism ({name (full := CategoryTheory.CommaMorphism.left)}`left`) of
  {name (full := CategoryTheory.Limits.prod.map)}`prod.map` of $`f` and $`g` for morphisms $`f` and
  $`g` of {name (full := CategoryTheory.Over)}`Over` $`S`, assuming the source, target, and
  intermediate binary products exist.
* {forward}`CategoryTheory.MorphismProperty.comp_diagonal`: if $`P` is moreover stable under
  composition, $`P(f)` and $`P \Delta_{f \gg g}` imply $`P (f \gg \Delta_g)`.
-/

public section

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type*} [Category* C] {P : MorphismProperty C}
  {X Y W W' : C}

/-- The pullback map with the base first and the base change in the over category satisfy
the same properties invariant under arrow isomorphisms. -/
theorem pullbackMap_iff_overPullbackMap (P : MorphismProperty C) [P.RespectsIso]
    {S T : C} (t : T ⟶ S) [HasPullbacksAlong t] {X Y : Over S} (f : X ⟶ Y)
    [HasPullback t X.hom] [HasPullback t Y.hom] :
    P (pullback.map t X.hom t Y.hom (𝟙 _) f.left (𝟙 _) (by simp) (by simp)) ↔
      P ((Over.pullback t).map f).left :=
  P.arrow_mk_iso_iff (Over.pullbackMapIso t f)

/-- A property invariant under isomorphism passes from an iterated pullback to the pullback
along the composite. -/
theorem pullback_snd_comp_of_iterated_pullback [P.RespectsIso] {Y' T : C}
    (f : X ⟶ Y) (v : Y' ⟶ Y) (a : T ⟶ Y') [HasPullback f v]
    [HasPullback (pullback.snd f v) a] [HasPullback f (a ≫ v)]
    (h : P (pullback.snd (pullback.snd f v) a)) : P (pullback.snd f (a ≫ v)) := by
  rw [← pullbackLeftPullbackSndIso_inv_snd_snd f v a]
  exact (P.cancel_left_of_respectsIso _ _).2 h

/-- An isomorphism-invariant property of an over-category morphism holds after successive base
changes along {lean}`b` and {lean}`a` exactly when it holds after base change along $`d = a \gg b`.
-/
theorem overPullbackMap_comp_eq_iff {S T U : C} (P : MorphismProperty C) [P.RespectsIso]
    {a : U ⟶ T} {b : T ⟶ S} {d : U ⟶ S} [HasPullbacksAlong a] [HasPullbacksAlong b]
    [HasPullbacksAlong d] {X Y : Over S} (f : X ⟶ Y) (h : a ≫ b = d) :
    P ((Over.pullback a).map ((Over.pullback b).map f)).left ↔
      P ((Over.pullback d).map f).left :=
  P.arrow_mk_iso_iff (Arrow.isoOfNatIso
    (Functor.isoWhiskerRight (Over.pullbackCompIsoOfEq h) (Over.forget U)) (Arrow.mk f))

private theorem over_iso_comp_iff (P : MorphismProperty C) [P.RespectsIso] {S : C}
    {A B A' B' : Over S} (eA : A' ≅ A) (eB : B' ≅ B) (f : A ⟶ B) :
    P (eA.hom ≫ f ≫ eB.inv).left ↔ P f.left := by
  simp only [Over.comp_left, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]

/-- Transport from composite to successive base change preserves and reflects a property
that respects isomorphisms. -/
theorem overPullback_comp_hom_iff (P : MorphismProperty C) [P.RespectsIso]
    {S T U : C} {a : U ⟶ T} {b : T ⟶ S} {d : U ⟶ S} [HasPullbacksAlong a] [HasPullbacksAlong b]
    [HasPullbacksAlong d] (h : a ≫ b = d) {A B : Over S}
    (u : (Over.pullback d).obj A ⟶ (Over.pullback d).obj B) :
    P ((Over.pullbackCompIsoOfEq h).hom.app A ≫
      u ≫ (Over.pullbackCompIsoOfEq h).inv.app B).left ↔ P u.left := by
  let e := Over.pullbackCompIsoOfEq h
  exact P.over_iso_comp_iff (e.app A) (e.app B) u

/-- A morphism with an isomorphism-invariant property between two composite base changes
exists exactly when one exists between the corresponding successive base changes. -/
theorem exists_overPullback_comp_iff (P : MorphismProperty C) [P.RespectsIso]
    {S T U : C} {a : U ⟶ T} {b : T ⟶ S} {d : U ⟶ S} [HasPullbacksAlong a] [HasPullbacksAlong b]
    [HasPullbacksAlong d] (h : a ≫ b = d) {A B : Over S} :
    (∃ u : (Over.pullback d).obj A ⟶ (Over.pullback d).obj B, P u.left) ↔
      ∃ v : (Over.pullback b ⋙ Over.pullback a).obj A ⟶
        (Over.pullback b ⋙ Over.pullback a).obj B, P v.left := by
  let e := Over.pullbackCompIsoOfEq h
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨_, (P.overPullback_comp_hom_iff h u).2 hu⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, (P.over_iso_comp_iff (e.app A).symm (e.app B).symm v).2 hv⟩

/-- An isomorphism-invariant property of an over-category morphism holds after successive
base changes exactly when it holds after base change along their composite. -/
theorem overPullbackMap_comp_iff {S T U : C} (P : MorphismProperty C) [P.RespectsIso]
    (a : U ⟶ T) (b : T ⟶ S) [HasPullbacksAlong a] [HasPullbacksAlong b]
    {X Y : Over S} (f : X ⟶ Y) :
    P ((Over.pullback a).map ((Over.pullback b).map f)).left ↔
      P ((Over.pullback (a ≫ b)).map f).left :=
  P.overPullbackMap_comp_eq_iff f rfl

variable [P.IsStableUnderBaseChange]

/-- A stable property of a morphism pulled back along {lean}`b` persists after further pullback
along {lean}`a`, through the canonical identification with pullback along $`a \gg b`. -/
theorem overPullbackMap_comp {S T U : C} (P : MorphismProperty C)
    [P.IsStableUnderBaseChange] (a : U ⟶ T) (b : T ⟶ S)
    [HasPullbacksAlong a] [HasPullbacksAlong b] {X Y : Over S} (f : X ⟶ Y)
    (h : P ((Over.pullback b).map f).left) :
    P ((Over.pullback (a ≫ b)).map f).left :=
  (P.overPullbackMap_comp_iff a b f).mp (P.overPullbackMap a ((Over.pullback b).map f) h)

/-- The base change of a diagonal satisfies {lean}`P` exactly when the diagonal of the base-changed
morphism does, by {name}`CategoryTheory.Limits.diagonal_pullback_fst`. -/
theorem overPullback_diagonal_iff [HasPullbacks C] (P : MorphismProperty C) [P.RespectsIso]
    {S T X : C} (g : T ⟶ S) (p : X ⟶ S) :
    P (((Over.pullback g).map
      (Over.homMk (pullback.diagonal p) : Over.mk p ⟶ Over.mk (pullback.snd p p ≫ p))).left) ↔
      P.diagonal (pullback.fst g p) := by
  rw [MorphismProperty.diagonal, diagonal_pullback_fst,
    cancel_left_of_respectsIso (P := P), cancel_right_of_respectsIso (P := P)]

/-- The diagonal of the pullback with the base second satisfies {lean}`P` exactly when the
base change of the diagonal in the over category does. -/
theorem diagonal_pullback_snd_iff_overPullback [HasPullbacks C]
    (P : MorphismProperty C) [P.RespectsIso] {S T X : C} (t : T ⟶ S) (p : X ⟶ S) :
    P.diagonal (pullback.snd p t) ↔
      P (((Over.pullback t).map
        (Over.homMk (pullback.diagonal p) : Over.mk p ⟶ Over.mk (pullback.snd p p ≫ p))).left) := by
  rw [P.overPullback_diagonal_iff t p, ← pullbackSymmetry_hom_comp_fst p t,
    P.diagonal.cancel_left_of_respectsIso]

/-- A base change of {lean}`pullback.snd f k` along {lean}`e` is the base change of {lean}`f` along
$`e \gg k`, so it inherits every property stable under base change. -/
theorem pullback_snd_comp (f : X ⟶ Y) (k : W ⟶ Y) (e : W' ⟶ W) [HasPullback f k]
    [HasPullback f (e ≫ k)] (h : P (pullback.snd f k)) : P (pullback.snd f (e ≫ k)) :=
  P.of_isPullback ((IsPullback.of_hasPullback f (e ≫ k)).of_right' (.of_hasPullback f k)) h

/-- A form of {name}`pullback_snd_comp` for a morphism {lean}`a` known to factor as $`e \gg k`. Its
conclusion does not mention the composite, so it can be applied where rewriting with the
factorisation inside {name}`pullback` is not possible. -/
theorem pullback_snd_of_comp_eq (f : X ⟶ Y) (k : W ⟶ Y) (e : W' ⟶ W) {a : W' ⟶ Y}
    [HasPullback f k] [HasPullback f a] (hfac : e ≫ k = a) (h : P (pullback.snd f k)) :
    P (pullback.snd f a) := by
  subst hfac
  exact pullback_snd_comp f k e h

/-- If the base change of {lean}`f` along $`Y \times_S T \longrightarrow Y` has {lean}`P`, then so
does its base change along $`Y \times_S T' \longrightarrow Y` for every $`t : T' \longrightarrow T`,
since the latter factors through the former. -/
theorem pullback_snd_pullback_fst_comp {S T T' : C} (f : X ⟶ Y) (g : Y ⟶ S) (r : T ⟶ S)
    (t : T' ⟶ T) [HasPullback g r] [HasPullback g (t ≫ r)]
    [HasPullback f (pullback.fst g r)] [HasPullback f (pullback.fst g (t ≫ r))]
    (h : P (pullback.snd f (pullback.fst g r))) :
    P (pullback.snd f (pullback.fst g (t ≫ r))) :=
  pullback_snd_of_comp_eq f _
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ t) (by simp [pullback.condition]))
    (pullback.lift_fst _ _ _) h

/-- If $`a \gg v` factors as $`e \gg k`, then the base change of {lean}`pullback.snd f v` along
{lean}`a` inherits from {lean}`pullback.snd f k` every property stable under base change. -/
theorem pullback_snd_pullback_snd {Y' T : C} (f : X ⟶ Y) (v : Y' ⟶ Y) (a : T ⟶ Y')
    (k : W ⟶ Y) (e : T ⟶ W) [HasPullback f v] [HasPullback (pullback.snd f v) a] [HasPullback f k]
    (hfac : a ≫ v = e ≫ k) (h : P (pullback.snd f k)) : P (pullback.snd (pullback.snd f v) a) := by
  have hpb := (IsPullback.of_hasPullback (pullback.snd f v) a).paste_horiz (.of_hasPullback f v)
  rw [hfac] at hpb
  exact P.of_isPullback (hpb.of_right' (.of_hasPullback f k)) h

/-- For a property stable under base change and composition, precomposing {lean}`f` with a morphism
having the property keeps the property of {lean}`pullback.snd f k`. -/
theorem pullback_snd_comp_left [P.IsStableUnderComposition] {X' : C} (f : X ⟶ Y) (k : W ⟶ Y)
    (e : X' ⟶ X) [HasPullback f k] [HasPullback (e ≫ f) k] (he : P e) (h : P (pullback.snd f k)) :
    P (pullback.snd (e ≫ f) k) := by
  simpa using P.comp_mem _ _ (P.of_isPullback
    ((IsPullback.of_hasPullback (e ≫ f) k).of_bot' (.of_hasPullback f k)) he) h

/-- For a property stable under base change and composition, a product {lean}`prod.map f g` of
morphisms $`f : X \longrightarrow X'` and $`g : Y \longrightarrow Y'` in {lean}`Over S` has the
property on underlying morphisms when both factors do and the source product {lean}`X ⨯ Y`, target
product {lean}`X' ⨯ Y'`, and intermediate product {lean}`X' ⨯ Y` exist. This parallels Mathlib's
{name}`MorphismProperty.pullbackMap`, which treats {name}`pullback.map`. -/
theorem prod_map_left [P.IsStableUnderComposition] {S : C} {X Y X' Y' : Over S}
    [HasBinaryProduct X Y] [HasBinaryProduct X' Y] [HasBinaryProduct X' Y'] (f : X ⟶ X')
    (g : Y ⟶ Y') (hf : P f.left) (hg : P g.left) : P (prod.map f g).left := by
  have h₁ : P (prod.map f (𝟙 Y)).left :=
    P.of_isPullback ((IsPullback.of_prod_fst_with_id f Y).map (Over.forget S)) hf
  have h₂ : P (prod.map (𝟙 X') g).left :=
    P.of_isPullback ((IsPullback.of_prod_snd_with_id X' g).map (Over.forget S)) hg
  simpa [← Over.comp_left] using P.comp_mem _ _ h₁ h₂

/-- For a property stable under base change and composition, {lean}`P f` and $`P \Delta_{f \gg g}`
imply $`P (f \gg \Delta_g)`: by {name}`pullback.comp_diagonal`, $`f \gg \Delta_g` is
$`\Delta_{f \gg g}` followed by the map $`f \times_Z f`, which has the property by Mathlib's
{name}`MorphismProperty.pullbackMap`. -/
theorem comp_diagonal [P.IsStableUnderComposition] [HasPullbacks C] {Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (hf : P f) (h : P (pullback.diagonal (f ≫ g))) :
    P (f ≫ pullback.diagonal g) := by
  rw [pullback.comp_diagonal]
  exact P.comp_mem _ _ h (P.pullbackMap hf hf rfl rfl)

end CategoryTheory.MorphismProperty
