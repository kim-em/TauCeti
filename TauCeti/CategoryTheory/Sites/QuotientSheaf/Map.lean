/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.QuotientSheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps of quotient sheaves

Let $`J` be a subcanonical Grothendieck topology on a category $`C`. Let
$`s t : R \longrightarrow U` and $`s' t' : R' \longrightarrow V` be two pre-relations. A morphism
$`a : U \longrightarrow V` that is carried to $`s'` and $`t'` by a morphism
$`r : R \longrightarrow R'` (that is, $`r \gg s' = s \gg a` and $`r \gg t' = t \gg a`) induces a
morphism of quotient sheaves $`U/R \longrightarrow V/R'`. This file constructs it, shows that it is
compatible with identities and composition, and shows that two such induced morphisms are equal
exactly when the pair of their underlying morphisms factors through
$`(t', s') : R' \longrightarrow V \times V`, if $`(t', s')` is an equivalence relation.

## Main definitions

* {forward}`TauCeti.CategoryTheory.quotientSheaf.map`: the morphism $`U/R \longrightarrow V/R'`
  induced by $`a` and $`r`.

## Main results

* {forward}`TauCeti.CategoryTheory.quotientSheaf.π_map`:
  {forward (full := TauCeti.CategoryTheory.quotientSheaf.map)}`map` is compatible with the
  projections.
* {forward}`TauCeti.CategoryTheory.quotientSheaf.map_id`,
  {forward}`TauCeti.CategoryTheory.quotientSheaf.map_comp`: functoriality of
  {forward (full := TauCeti.CategoryTheory.quotientSheaf.map)}`map`.
* {forward}`TauCeti.CategoryTheory.quotientSheaf.uliftYoneda_map_π_eq_iff`: for an equivalence
  relation $`(t', s')`, two morphisms $`T \longrightarrow V` agree after the projection onto $`V/R'`
  if and only if the pair factors through $`(t', s')`.
* {forward}`TauCeti.CategoryTheory.quotientSheaf.map_eq_map_iff`: for an equivalence relation
  $`(t', s')`, two induced morphisms are equal if and only if there is $`e : U \longrightarrow R'`
  with $`e \gg t' = a_1` and $`e \gg s' = a_2`.
* {forward}`TauCeti.CategoryTheory.quotientSheaf.map_eq_map_of_factor`: the "if" part, without
  hypothesis on $`(t', s')`.

## References

* [Stacks Project, Lemma 39.20.4](https://stacks.math.columbia.edu/tag/045Y)
-/

public section

open CategoryTheory Limits

namespace TauCeti.CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]
  [HasWeakSheafify J (Type (max v w))] {R U R' V : C} {s t : R ⟶ U} {s' t' : R' ⟶ V}

/-- A morphism $`a : U \longrightarrow V` and a morphism $`r : R \longrightarrow R'` with
$`r \gg s' = s \gg a` and $`r \gg t' = t \gg a` induce a morphism of quotient sheaves
$`U/R \longrightarrow V/R'`. -/
noncomputable def quotientSheaf.map (a : U ⟶ V) (r : R ⟶ R') (hs : r ≫ s' = s ≫ a)
    (ht : r ≫ t' = t ≫ a) : quotientSheaf.{w} J s t ⟶ quotientSheaf.{w} J s' t' :=
  quotientSheaf.desc (J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t') (by
    simp only [← Category.assoc, ← Functor.map_comp, ← ht, ← hs]
    simp only [Functor.map_comp, Category.assoc, quotientSheaf.condition])

variable {J}

/-- The induced morphism $`U/R \longrightarrow V/R'` is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem quotientSheaf.π_map (a : U ⟶ V) (r : R ⟶ R') (hs : r ≫ s' = s ≫ a)
    (ht : r ≫ t' = t ≫ a) :
    quotientSheaf.π.{w} J s t ≫ quotientSheaf.map.{w} J a r hs ht =
      J.uliftYoneda.{w}.map a ≫ quotientSheaf.π.{w} J s' t' :=
  quotientSheaf.π_desc _ _

/-- The identity of {lean}`U` induces the identity of the quotient sheaf. -/
@[simp]
theorem quotientSheaf.map_id :
    quotientSheaf.map.{w} J (𝟙 U) (𝟙 R) ((Category.id_comp s).trans (Category.comp_id s).symm)
      ((Category.id_comp t).trans (Category.comp_id t).symm) = 𝟙 (quotientSheaf.{w} J s t) :=
  quotientSheaf.hom_ext (by simp)

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
@[reassoc]
theorem quotientSheaf.map_comp {R'' W : C} {s'' t'' : R'' ⟶ W} (a : U ⟶ V) (a' : V ⟶ W)
    (r : R ⟶ R') (r' : R' ⟶ R'') (hs : r ≫ s' = s ≫ a) (ht : r ≫ t' = t ≫ a)
    (hs' : r' ≫ s'' = s' ≫ a') (ht' : r' ≫ t'' = t' ≫ a') :
    quotientSheaf.map.{w} J (a ≫ a') (r ≫ r')
        (by simp [hs', reassoc_of% hs])
        (by simp [ht', reassoc_of% ht]) =
      quotientSheaf.map.{w} J a r hs ht ≫ quotientSheaf.map.{w} J a' r' hs' ht' :=
  quotientSheaf.hom_ext (by simp)

/-- Two morphisms $`a_1 a_2 : T \longrightarrow V` agree after the projection onto $`V/R'` if the
pair $`(a_1, a_2)` factors through $`(t', s')`, that is, if some $`e : T \longrightarrow R'` has
$`e \gg t' = a_1` and $`e \gg s' = a_2`. -/
theorem quotientSheaf.uliftYoneda_map_π_eq_of_factor {T : C} {a₁ a₂ : T ⟶ V} (e : T ⟶ R')
    (he₁ : e ≫ t' = a₁) (he₂ : e ≫ s' = a₂) :
    J.uliftYoneda.{w}.map a₁ ≫ quotientSheaf.π.{w} J s' t' =
      J.uliftYoneda.{w}.map a₂ ≫ quotientSheaf.π.{w} J s' t' := by
  subst he₁ he₂
  simp [quotientSheaf.condition]

/-- For an equivalence relation $`(t', s')` on {lean}`V`, two morphisms
$`a_1 a_2 : T \longrightarrow V` agree after the projection onto $`V/R'` if and only if the pair
$`(a_1, a_2)` factors through $`(t', s')`: the pair $`(t', s')` is the kernel pair of the
projection. -/
theorem quotientSheaf.uliftYoneda_map_π_eq_iff [HasSheafify J (Type (max v w))]
    (h : IsEquivalenceRelation t' s') {T : C} {a₁ a₂ : T ⟶ V} :
    J.uliftYoneda.{w}.map a₁ ≫ quotientSheaf.π.{w} J s' t' =
        J.uliftYoneda.{w}.map a₂ ≫ quotientSheaf.π.{w} J s' t' ↔
      ∃ e : T ⟶ R', e ≫ t' = a₁ ∧ e ≫ s' = a₂ := by
  refine ⟨fun hq ↦ ?_, fun ⟨e, he₁, he₂⟩ ↦
    quotientSheaf.uliftYoneda_map_π_eq_of_factor e he₁ he₂⟩
  have k := quotientSheaf.kernelPair.{w} (J := J) h
  refine ⟨J.uliftYoneda.{w}.preimage (k.lift _ _ hq), ?_, ?_⟩ <;>
    apply J.uliftYoneda.{w}.map_injective <;> rw [Functor.map_comp, Functor.map_preimage]
  · exact k.lift_fst _ _ _
  · exact k.lift_snd _ _ _

/-- Two induced morphisms $`U/R \longrightarrow V/R'` are equal exactly when the underlying
morphisms agree after the projection onto $`V/R'`. -/
theorem quotientSheaf.map_eq_map_iff_uliftYoneda_map_π_eq {a₁ a₂ : U ⟶ V} {r₁ r₂ : R ⟶ R'}
    (hs₁ : r₁ ≫ s' = s ≫ a₁) (ht₁ : r₁ ≫ t' = t ≫ a₁)
    (hs₂ : r₂ ≫ s' = s ≫ a₂) (ht₂ : r₂ ≫ t' = t ≫ a₂) :
    quotientSheaf.map.{w} J a₁ r₁ hs₁ ht₁ = quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂ ↔
      J.uliftYoneda.{w}.map a₁ ≫ quotientSheaf.π.{w} J s' t' =
        J.uliftYoneda.{w}.map a₂ ≫ quotientSheaf.π.{w} J s' t' := by
  rw [← quotientSheaf.π_map a₁ r₁ hs₁ ht₁, ← quotientSheaf.π_map a₂ r₂ hs₂ ht₂]
  exact ⟨fun h ↦ congrArg _ h, quotientSheaf.hom_ext⟩

/-- Two induced morphisms $`U/R \longrightarrow V/R'` agree if the pair $`(a_1, a_2)` factors
through $`(t', s')`, that is, if some $`e : U \longrightarrow R'` has $`e \gg t' = a_1` and
$`e \gg s' = a_2`. -/
theorem quotientSheaf.map_eq_map_of_factor {a₁ a₂ : U ⟶ V} {r₁ r₂ : R ⟶ R'}
    (hs₁ : r₁ ≫ s' = s ≫ a₁) (ht₁ : r₁ ≫ t' = t ≫ a₁)
    (hs₂ : r₂ ≫ s' = s ≫ a₂) (ht₂ : r₂ ≫ t' = t ≫ a₂)
    (e : U ⟶ R') (he₁ : e ≫ t' = a₁) (he₂ : e ≫ s' = a₂) :
    quotientSheaf.map.{w} J a₁ r₁ hs₁ ht₁ = quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂ :=
  (quotientSheaf.map_eq_map_iff_uliftYoneda_map_π_eq hs₁ ht₁ hs₂ ht₂).2
    (quotientSheaf.uliftYoneda_map_π_eq_of_factor e he₁ he₂)

/-- For an equivalence relation $`(t', s')` on {lean}`V`, two induced morphisms
$`U/R \longrightarrow V/R'` are equal if and only if the pair $`(a_1, a_2)` factors through
$`(t', s')`: some $`e : U \longrightarrow R'` has $`e \gg t' = a_1` and $`e \gg s' = a_2`. -/
theorem quotientSheaf.map_eq_map_iff [HasSheafify J (Type (max v w))]
    (h : IsEquivalenceRelation t' s') {a₁ a₂ : U ⟶ V} {r₁ r₂ : R ⟶ R'}
    (hs₁ : r₁ ≫ s' = s ≫ a₁) (ht₁ : r₁ ≫ t' = t ≫ a₁)
    (hs₂ : r₂ ≫ s' = s ≫ a₂) (ht₂ : r₂ ≫ t' = t ≫ a₂) :
    quotientSheaf.map.{w} J a₁ r₁ hs₁ ht₁ = quotientSheaf.map.{w} J a₂ r₂ hs₂ ht₂ ↔
      ∃ e : U ⟶ R', e ≫ t' = a₁ ∧ e ≫ s' = a₂ :=
  (quotientSheaf.map_eq_map_iff_uliftYoneda_map_π_eq hs₁ ht₁ hs₂ ht₂).trans
    (quotientSheaf.uliftYoneda_map_π_eq_iff h)

end TauCeti.CategoryTheory
