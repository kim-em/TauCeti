/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting properties of images of morphism properties

The right lifting property against a union of classes of morphisms is the intersection of the right
lifting properties against each class
({forward (full := CategoryTheory.MorphismProperty.rlp_iSup)}`MorphismProperty.rlp_iSup`).

For an adjunction $`F \dashv G`, a morphism $`p` has the right lifting property against the image
$`\operatorname{strictMap}(T, F)` of a class $`T` exactly when $`G(p)` has the right lifting
property against $`T` ({forward}`CategoryTheory.Adjunction.rlp_strictMap`). Dually, $`F` carries
maps with the left lifting property against a class $`P` to maps with the left lifting property
against every class whose image under $`G` lies in $`P`
({forward}`CategoryTheory.Adjunction.strictMap_llp_le_llp`).

These are the formal steps that transfer generating cofibrations along a left adjoint, as in the
construction of projective model structures on diagram categories or on module categories. The image
of a small class of morphisms is small
({forward (full := CategoryTheory.MorphismProperty.isSmall_strictMap)}`MorphismProperty.isSmall_strictMap`),
so such transferred generators remain admissible for the small object argument.

## References

* P. S. Hirschhorn, _Model categories and their localizations_, Mathematical Surveys and
  Monographs 99, American Mathematical Society, 2003, Section 11.3.
-/

public section

universe w v v' u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace MorphismProperty

/-- If {lean}`p` is a split epimorphism and $`p \gg q` lifts against {lean}`W`, then {lean}`q` lifts
against {lean}`W`. -/
lemma rlp_of_precomp_of_isSplitEpi (W : MorphismProperty C) {X Y Z : C} {p : X ⟶ Y}
    {q : Y ⟶ Z} [IsSplitEpi p] (hpq : W.rlp (p ≫ q)) : W.rlp q := by
  intro A B i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' : CommSq (a ≫ section_ p) i (p ≫ q) b := ⟨by simp [sq.w]⟩
  have := hpq i hi
  exact ⟨⟨{ l := sq'.lift ≫ p
            fac_left := by rw [sq'.fac_left_assoc]; simp
            fac_right := by rw [Category.assoc, sq'.fac_right] }⟩⟩

/-- The right lifting property against a union of classes is the intersection of the right
lifting properties against each class. -/
@[simp]
lemma rlp_iSup {ι : Sort*} (T : ι → MorphismProperty C) :
    (⨆ i, T i).rlp = ⨅ i, (T i).rlp :=
  gc_llp_rlp.u_iInf

/-- The image of a family of morphisms is the family of their images. -/
lemma strictMap_ofHoms {ι : Type*} {A B : ι → C} (f : ∀ i, A i ⟶ B i) (F : C ⥤ D) :
    (ofHoms f).strictMap F = ofHoms (fun i ↦ F.map (f i)) := by
  ext X Y g
  constructor
  · rintro ⟨⟨i⟩⟩
    exact ⟨i⟩
  · rintro ⟨i⟩
    exact ⟨⟨i⟩⟩

/-- The image of a small class of morphisms is small. -/
instance isSmall_strictMap (T : MorphismProperty C) [IsSmall.{w} T] (F : C ⥤ D) :
    IsSmall.{w} (T.strictMap F) := by
  obtain ⟨ι, A, B, f, rfl⟩ := (isSmall_iff_eq_ofHoms.{w} T).1 inferInstance
  rw [strictMap_ofHoms]
  infer_instance

end MorphismProperty

namespace Adjunction

open MorphismProperty

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- A morphism has the right lifting property against the images under a left adjoint {lean}`F` of
the morphisms of {lean}`T` exactly when its image under the right adjoint has the right lifting
property against {lean}`T`. -/
lemma rlp_strictMap (T : MorphismProperty C) :
    (T.strictMap F).rlp = T.rlp.inverseImage G := by
  ext X Y p
  constructor
  · intro hp A B i hi
    exact (adj.hasLiftingProperty_iff i p).1 (hp _ ⟨hi⟩)
  · rintro hp _ _ _ ⟨hi⟩
    exact (adj.hasLiftingProperty_iff _ p).2 (hp _ hi)

/-- A left adjoint {lean}`F` carries maps with the left lifting property against {lean}`P` to maps
with the left lifting property against every class {lean}`W` whose image under the right adjoint
lies in {lean}`P`. -/
lemma strictMap_llp_le_llp {P : MorphismProperty C} {W : MorphismProperty D}
    (h : W ≤ P.inverseImage G) : P.llp.strictMap F ≤ W.llp := by
  rintro _ _ _ ⟨hi⟩ X Y p hp
  exact (adj.hasLiftingProperty_iff _ p).2 (hi _ (h _ hp))

end Adjunction

end CategoryTheory
