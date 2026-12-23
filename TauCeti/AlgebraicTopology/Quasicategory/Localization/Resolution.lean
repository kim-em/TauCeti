/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Localizing a full subcategory with a resolution functor

Let $`D` be a category with a class of maps $`W`, let $`\iota \colon D_0 \to D` be a fully faithful
functor, and let $`Q \colon D \to D_0` be a _resolution functor_: it sends $`W` into the maps of
$`D_0` that $`\iota` sends to $`W`, and there is a natural transformation
$`\varepsilon \colon \iota \circ Q \Rightarrow \mathrm{id}_D` whose components lie in $`W`. For
instance $`D` may be a category of complexes, $`D_0` its full subcategory of K-flat complexes and
$`Q` a functorial K-flat resolution. Resolutions in the other direction, such as K-injective ones
with a natural transformation $`\mathrm{id}_D \Rightarrow \iota \circ Q`, are not covered by the
statements here. This file shows that the localization of the nerve of $`D_0` at the maps of $`W`
between its objects is equivalent to the localization of the nerve of $`D` at $`W`, both in the
sense of {name}`SSet.IsLocalization` and with quasicategory targets: the map induced by $`\iota` on
the localizations is a categorical equivalence. When $`W` contains the identities, applying this
with $`\iota` and $`Q` the identity functors and $`\varepsilon` the identity gives the uniqueness of
the localization of a nerve ({name}`SSet.IsLocalization.exists_isCategoricalEquivalence`) in that
case.

The result is first proved for two arbitrary functors $`\iota \colon D_0 \to D` and
$`Q \colon D \to D_0` between categories with classes of maps $`W_0` and $`W`, with natural
transformations $`Q \circ \iota \Rightarrow \mathrm{id}_{D_0}` and
$`\iota \circ Q \Rightarrow \mathrm{id}_D` whose components are in $`W_0` and in $`W`. Such a
natural transformation $`\theta` induces a simplicial homotopy of nerves
({name}`CategoryTheory.NatTrans.nerveHomotopy`), hence an edge of the functor quasicategory, and
after a map $`L` out of the nerve of the target this edge is an equivalence exactly when $`L` sends
the components of $`\theta` to equivalences
({name}`CategoryTheory.NatTrans.isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff`). The
two composites of the maps induced by $`\iota` and $`Q` on the localizations are then equivalent to
the identities, because restriction along a localization detects equivalences
({name}`SSet.IsLocalization.nonempty_iso_comp_id_of_isEquivalence`), and
{name}`SSet.QCat.isCategoricalEquivalence_of_isEquivalence_comp` concludes.

The objects and the maps of the categories may live in two different universes, as for the
category of complexes of modules, whose objects are one universe above its maps.

## Main results

* {forward}`SSet.IsLocalization.isCategoricalEquivalence_of_natTrans`: functors $`\iota` and $`Q`
  that are inverse to each other up to natural transformations with marked components induce a
  categorical equivalence of the localizations of the nerves.
* {forward}`SSet.IsLocalization.isCategoricalEquivalence_of_resolution` and
  {forward}`SSet.IsLocalization.exists_isCategoricalEquivalence_of_resolution`: the localization of
  a full subcategory with a resolution functor is equivalent to the localization of the category.

## References

* J. Lurie, _Higher Algebra_, Definition 1.3.4.1.
* D.-C. Cisinski, _Higher Categories and Homotopical Algebra_, §7.1.
-/

public section

universe v u

open CategoryTheory Simplicial SSet

namespace SSet.IsLocalization

variable {D₀ D : Type u} [Category.{v} D₀] [Category.{v} D]
  {W₀ : MorphismProperty D₀} {W : MorphismProperty D}
  {X₀ X : SSet.{max u v}} {L₀ : nerve D₀ ⟶ X₀} {L : nerve D ⟶ X}

/-- Let {lean}`ι : D₀ ⥤ D` and {lean}`Q : D ⥤ D₀` be functors and {lean}`η : ι ⋙ Q ⟶ 𝟭 D₀` a natural
transformation whose components a map $`L_0 : N D_0 \longrightarrow X_0` to a quasicategory sends to
equivalences. If $`L \gg h` is equivalent to {lean}`nerveMap Q ≫ L₀` in
$`\operatorname{Fun}(N D, X_0)`, then {lean}`nerveMap ι ≫ L ≫ h` is equivalent to {lean}`L₀` in
$`\operatorname{Fun}(N D_0, X_0)`. -/
private theorem exists_isEquivalence_nerveMap_comp_comp [Quasicategory X₀] {ι : D₀ ⥤ D}
    {Q : D ⥤ D₀} (η : ι ⋙ Q ⟶ 𝟭 D₀) (hη : ∀ a, ((nerve.edgeMk (η.app a)).map L₀).IsEquivalence)
    {h : X ⟶ X₀}
    (β : Edge ((ihomObj₀Equiv _ _).symm (L ≫ h)) ((ihomObj₀Equiv _ _).symm (nerveMap Q ≫ L₀)))
    (hβ : β.IsEquivalence) :
    ∃ β' : Edge ((ihomObj₀Equiv _ _).symm ((nerveMap ι ≫ L) ≫ h)) ((ihomObj₀Equiv _ _).symm L₀),
      β'.IsEquivalence := by
  obtain ⟨i⟩ := HomotopyCategory.nonempty_iso_mk_iff.2
    ⟨β.map ((MonoidalClosed.pre (nerveMap ι)).app X₀), hβ.map _⟩
  obtain ⟨j⟩ := HomotopyCategory.nonempty_iso_mk_iff.2
    ⟨_, (η.isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff L₀).2 hη⟩
  simp only [pre_app_app_ihomObj₀Equiv_symm] at i
  simp only [Functor.nerveMap_comp, TauCeti.nerveMap_id, Category.assoc, Category.id_comp] at j
  exact HomotopyCategory.nonempty_iso_mk_iff.1 ⟨eqToIso (by rw [Category.assoc]) ≪≫ i ≪≫ j⟩

/-- *Functors inverse up to marked natural transformations induce equivalent localizations.* Let
{lean}`ι : D₀ ⥤ D` and {lean}`Q : D ⥤ D₀` be functors between categories with classes of maps
{lean}`W₀` and {lean}`W`, such that {lean}`Q` sends {lean}`W` into {lean}`W₀`, with natural
transformations {lean}`ι ⋙ Q ⟶ 𝟭 D₀` and {lean}`Q ⋙ ι ⟶ 𝟭 D` whose components are in {lean}`W₀` and
in {lean}`W`. Let {lean}`L₀` and {lean}`L` be localizations of the nerves of {lean}`D₀` and
{lean}`D` at {lean}`W₀` and {lean}`W`, with quasicategory targets. Then every map {lean}`g` between
the targets such that $`L_0 \gg g` is equivalent to {lean}`nerveMap ι ≫ L` is a categorical
equivalence. -/
theorem isCategoricalEquivalence_of_natTrans [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W₀ e.hom}) (hL : IsLocalization L {e | W e.hom})
    {ι : D₀ ⥤ D} {Q : D ⥤ D₀} (hQ : W ≤ W₀.inverseImage Q) (η : ι ⋙ Q ⟶ 𝟭 D₀)
    (hη : ∀ a, W₀ (η.app a)) (ε : Q ⋙ ι ⟶ 𝟭 D) (hε : ∀ b, W (ε.app b)) (g : X₀ ⟶ X)
    (α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)))
    (hα : α.IsEquivalence) :
    QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
      (ObjectProperty.homMk g) := by
  -- The functor `Q` induces a map `h` in the other direction, with `L ≫ h` equivalent to
  -- `nerveMap Q ≫ L₀`.
  obtain ⟨h, β, hβ⟩ :=
    hL.exists_factorization_up_to_equivalence _ (hL₀.isEquivalence_map_nerveMap_comp Q hQ)
  obtain ⟨β', hβ'⟩ := exists_isEquivalence_nerveMap_comp_comp η
    (fun a ↦ hL₀.isEquivalence_edgeMk_map (hη a)) β hβ
  obtain ⟨α', hα'⟩ := exists_isEquivalence_nerveMap_comp_comp ε
    (fun b ↦ hL.isEquivalence_edgeMk_map (hε b)) α hα
  -- Restriction along `L₀` and along `L` identifies `g ≫ h` and `h ≫ g` with the identities.
  obtain ⟨e₁, he₁⟩ := HomotopyCategory.nonempty_iso_mk_iff.1
    (nonempty_iso_comp_id_of_isEquivalence hL₀ α hα β' hβ')
  obtain ⟨e₂, he₂⟩ := HomotopyCategory.nonempty_iso_mk_iff.1
    (nonempty_iso_comp_id_of_isEquivalence hL β hβ α' hα')
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp (ObjectProperty.homMk h) he₁ he₂

/-- Functors {lean}`ι` and {lean}`Q` as in
{name}`SSet.IsLocalization.isCategoricalEquivalence_of_natTrans`, with {lean}`ι` sending {lean}`W₀`
into {lean}`W`, induce a categorical equivalence $`g` of the localizations such that $`L_0 \gg g` is
equivalent to {lean}`nerveMap ι ≫ L`. -/
theorem exists_isCategoricalEquivalence_of_natTrans [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W₀ e.hom}) (hL : IsLocalization L {e | W e.hom})
    {ι : D₀ ⥤ D} {Q : D ⥤ D₀} (hι : W₀ ≤ W.inverseImage ι) (hQ : W ≤ W₀.inverseImage Q)
    (η : ι ⋙ Q ⟶ 𝟭 D₀) (hη : ∀ a, W₀ (η.app a)) (ε : Q ⋙ ι ⟶ 𝟭 D) (hε : ∀ b, W (ε.app b)) :
    ∃ g : X₀ ⟶ X,
      QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
        (ObjectProperty.homMk g) ∧
      ∃ α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)),
        α.IsEquivalence := by
  obtain ⟨g, α, hα⟩ :=
    hL₀.exists_factorization_up_to_equivalence _ (hL.isEquivalence_map_nerveMap_comp ι hι)
  exact ⟨g, isCategoricalEquivalence_of_natTrans hL₀ hL hQ η hη ε hε g α hα, α, hα⟩

section Resolution

variable {ι : D₀ ⥤ D} [ι.Full] [ι.Faithful] {Q : D ⥤ D₀}

/-- *The localization of a full subcategory with a resolution functor.* Let {lean}`ι : D₀ ⥤ D` be
fully faithful and let {lean}`Q : D ⥤ D₀` send {lean}`W` into the maps that {lean}`ι` sends to
{lean}`W`, with a natural transformation {lean}`ε : Q ⋙ ι ⟶ 𝟭 D` whose components are in {lean}`W`.
Let {lean}`L₀` be a localization of the nerve of {lean}`D₀` at the maps that {lean}`ι` sends to
{lean}`W`, and {lean}`L` a localization of the nerve of {lean}`D` at {lean}`W`, with quasicategory
targets. Then every map {lean}`g` between the targets such that $`L_0 \gg g` is equivalent to
{lean}`nerveMap ι ≫ L` is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_resolution [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W.inverseImage ι e.hom}) (hL : IsLocalization L {e | W e.hom})
    (hQ : W ≤ (W.inverseImage ι).inverseImage Q) (ε : Q ⋙ ι ⟶ 𝟭 D) (hε : ∀ b, W (ε.app b))
    (g : X₀ ⟶ X)
    (α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)))
    (hα : α.IsEquivalence) :
    QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
      (ObjectProperty.homMk g) :=
  -- The components of `ε` at the objects of `D₀` lift along `ι` to `ι ⋙ Q ⟶ 𝟭 D₀`.
  isCategoricalEquivalence_of_natTrans hL₀ hL hQ
    (((Functor.FullyFaithful.ofFullyFaithful ι).whiskeringRight D₀).preimage
      (Functor.whiskerLeft ι ε)) (fun a ↦ by simpa using hε (ι.obj a)) ε hε g α hα

/-- The localization of a full subcategory with a resolution functor, as in
{name}`SSet.IsLocalization.isCategoricalEquivalence_of_resolution`, is equivalent to the
localization of the category: there is a categorical equivalence $`g` such that $`L_0 \gg g` is
equivalent to {lean}`nerveMap ι ≫ L`. -/
theorem exists_isCategoricalEquivalence_of_resolution [Quasicategory X₀] [Quasicategory X]
    (hL₀ : IsLocalization L₀ {e | W.inverseImage ι e.hom}) (hL : IsLocalization L {e | W e.hom})
    (hQ : W ≤ (W.inverseImage ι).inverseImage Q) (ε : Q ⋙ ι ⟶ 𝟭 D) (hε : ∀ b, W (ε.app b)) :
    ∃ g : X₀ ⟶ X,
      QCat.IsCategoricalEquivalence (X := ⟨X₀, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
        (ObjectProperty.homMk g) ∧
      ∃ α : Edge ((ihomObj₀Equiv _ _).symm (L₀ ≫ g)) ((ihomObj₀Equiv _ _).symm (nerveMap ι ≫ L)),
        α.IsEquivalence := by
  obtain ⟨g, α, hα⟩ :=
    hL₀.exists_factorization_up_to_equivalence _ (hL.isEquivalence_map_nerveMap_comp ι le_rfl)
  exact ⟨g, isCategoricalEquivalence_of_resolution hL₀ hL hQ ε hε g α hα, α, hα⟩

end Resolution

end SSet.IsLocalization
