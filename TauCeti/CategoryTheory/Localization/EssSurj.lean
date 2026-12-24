/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import scripts.DocRoles

set_option doc.verso true

/-!
# Essential surjectivity of localizations restricted to a class of objects

Let $`L : C \to D` be a localization with respect to a class of morphisms $`W`, and $`Q` a class of
objects of $`C`. If every object $`X` has a morphism $`X \longrightarrow Y` in $`W` with $`Y` in
$`Q` (a resolution by $`Q`), then the restriction $`\iota_Q \ggg L` (the inclusion of $`Q` followed
by $`L`) is essentially surjective: every object of $`D` is isomorphic to $`L(X)` for some $`X`, and
$`L(X) \cong L(Y)` since $`L` inverts $`W`. The same holds with morphisms $`Y \longrightarrow X` in
$`W`.

Together with fully faithfulness, this shows that resolutions by a suitable class compute a
localization, as for derived categories computed by complexes of injectives or projectives.

## Main results

* {forward}`CategoryTheory.ObjectProperty.essSurj_ι_comp_of_exists_to`: resolutions through
  morphisms in $`W` out of each object.
* {forward}`CategoryTheory.ObjectProperty.essSurj_ι_comp_of_exists_from`: resolutions through
  morphisms in $`W` into each object.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] (W : MorphismProperty C) (L : C ⥤ D)
  [L.IsLocalization W] {Q : ObjectProperty C}

/-- If every object has a morphism in {lean}`W` to an object of {lean}`Q`, then {lean}`Q.ι ⋙ L` is
essentially surjective for a localization {lean}`L` with respect to {lean}`W`. -/
theorem essSurj_ι_comp_of_exists_to
    (hs : ∀ X : C, ∃ (Y : C) (s : X ⟶ Y), Q Y ∧ W s) : (Q.ι ⋙ L).EssSurj where
  mem_essImage Z := by
    obtain ⟨X, ⟨e⟩⟩ := (Localization.essSurj L W).mem_essImage Z
    obtain ⟨Y, s, hY, hs⟩ := hs X
    have := Localization.inverts L W s hs
    exact ⟨⟨Y, hY⟩, ⟨(asIso (L.map s)).symm ≪≫ e⟩⟩

/-- If every object has a morphism in {lean}`W` from an object of {lean}`Q`, then {lean}`Q.ι ⋙ L` is
essentially surjective for a localization {lean}`L` with respect to {lean}`W`. -/
theorem essSurj_ι_comp_of_exists_from
    (hs : ∀ X : C, ∃ (Y : C) (s : Y ⟶ X), Q Y ∧ W s) : (Q.ι ⋙ L).EssSurj where
  mem_essImage Z := by
    obtain ⟨X, ⟨e⟩⟩ := (Localization.essSurj L W).mem_essImage Z
    obtain ⟨Y, s, hY, hs⟩ := hs X
    have := Localization.inverts L W s hs
    exact ⟨⟨Y, hY⟩, ⟨asIso (L.map s) ≪≫ e⟩⟩

end CategoryTheory.ObjectProperty
