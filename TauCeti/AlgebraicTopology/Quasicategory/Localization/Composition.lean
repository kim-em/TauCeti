/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Composites of localizations

Let $`f_1 : X \longrightarrow Y` be a localization at a set $`V_1` of edges of $`X` and
$`f_2 : Y \longrightarrow Z` a localization at a set $`V_2` of edges of $`Y`. Suppose that $`f_1`
sends a set $`V` of edges of $`X` into $`V_2`, and that $`V_2` is inverted by every map
$`g : Y \longrightarrow E` to a quasicategory whose composite $`f_1 \gg g` inverts $`V`. Then
$`f_1 \gg f_2` is a localization of $`X` at $`V_1 \cup V` ({forward}`SSet.IsLocalization.comp`).

The universal property of $`f_1` identifies the functor quasicategory $`\operatorname{Fun}(Y, E)`
with the maps $`X \longrightarrow E` inverting $`V_1`. Under this identification the maps
$`Y \longrightarrow E` inverting $`V_2` are those whose composite with $`f_1` inverts $`V` as well.
This condition is invariant under equivalences of functors, so the identification restricts to these
full subcategories ({name}`SSet.QCat.IsCategoricalEquivalence.fullEnhancedSubcategory_map`), and
composing with the universal property of $`f_2` gives that of $`f_1 \gg f_2`.

The typical application localizes in stages: a product $`f \otimes g` of localizations is the
composite of $`f \triangleright C'` and $`D \triangleleft g`.

## References

* D.-C. Cisinski, _Higher Categories and Homotopical Algebra_, §7.1.
* J. Lurie, _Higher Algebra_, Definition 1.3.4.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

namespace IsLocalization

variable {X Y Z : SSet.{u}} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {V₁ V : Set (X _⦋1⦌)}
  {V₂ : Set (Y _⦋1⦌)}

/-- The restriction stage of {forward}`SSet.IsLocalization.comp`: if {lean}`f₁` is a localization at
{lean}`V₁` and the maps $`g : Y \longrightarrow E` inverting {lean}`V₂` are those for which
$`f_1 \gg g` inverts {lean}`V`, then precomposition with {lean}`f₁` is a categorical equivalence
from the maps $`Y \longrightarrow E` inverting {lean}`V₂` to the maps $`X \longrightarrow E`
inverting $`V_1 \cup V`. -/
private lemma isCategoricalEquivalence_lift_precomp (h₁ : IsLocalization f₁ V₁)
    (E : SSet.{u}) [Quasicategory E]
    (hiff : ∀ g : Y ⟶ E, (∀ v ∈ V₂, ((Edge.mk' v).map g).IsEquivalence) ↔
      ∀ v ∈ V, ((Edge.mk' v).map (f₁ ≫ g)).IsEquivalence)
    (hle : Subcomplex.range ((functorsInverting V₂ E).ι ≫ (pre f₁).app E) ≤
      functorsInverting (V₁ ∪ V) E) :
    QCat.IsCategoricalEquivalence (X := ⟨functorsInverting V₂ E, inferInstance⟩)
      (Y := ⟨functorsInverting (V₁ ∪ V) E, inferInstance⟩)
      (ObjectProperty.homMk (Subcomplex.lift _ hle)) := by
  -- Restrict precomposition `F` with `f₁` to the maps whose composite with `f₁` inverts `V`. This
  -- condition is invariant under equivalences of `Fun(X, E)`.
  let F := functorsInverting.precomp f₁ h₁.isIso_homotopyCategoryHomMk_map E
  let P : (functorsInverting V₁ E : SSet) _⦋0⦌ → Prop := fun b ↦
    ∀ v ∈ V, ((Edge.mk' v).map (ihomObj₀Equiv _ _ b.val)).IsEquivalence
  have hR := (h₁.isCategoricalEquivalence E).fullEnhancedSubcategory_map P
      fun b₀ b₁ e he h v hv ↦ by
    have hα := (Edge.isEquivalence_ofEq_iff (e := e.map (Subcomplex.ι _))
      ((ihomObj₀Equiv X E).symm_apply_apply b₀.val).symm
      ((ihomObj₀Equiv X E).symm_apply_apply b₁.val).symm).2 (he.map _)
    have h' := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (h v hv)
    exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
      ((hα.isIso_homotopyCategoryHomMk_map_iff v).1 h')
  -- Its source is the full subcategory of the maps inverting `V₂`, and its target that of the
  -- maps inverting `V₁ ∪ V`.
  have hsrc : functorsInverting V₂ E =
      ((ihom Y).obj E).fullEnhancedSubcategory fun a ↦ P (F.app _ a) := by
    ext n x
    rw [mem_functorsInverting_obj_iff, mem_fullEnhancedSubcategory_obj_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [P, F]
    rw [functorsInverting.ihomObj₀Equiv_precomp_app]
    exact hiff _
  let k := Subcomplex.isoOfPreimageEq (Iso.refl ((ihom Y).obj E))
    (A := functorsInverting V₂ E) (by rw [Iso.refl_inv, Subcomplex.preimage_id, hsrc])
  let j := functorsInverting.unionIso V₁ V E
  have heq : Subcomplex.lift _ hle =
      k.hom ≫ fullEnhancedSubcategory.map F (fun _ h ↦ h) ≫ j.hom := by
    rw [← cancel_mono (functorsInverting (V₁ ∪ V) E).ι]
    simp [k, j, F, P]
  -- The `1`-morphisms of the bicategory of quasicategories compose as maps of simplicial sets.
  let Q₂ : QCat.{u} := ⟨functorsInverting V₂ E, inferInstance⟩
  let QA : QCat.{u} := ⟨((ihom Y).obj E).fullEnhancedSubcategory fun a ↦ P (F.app _ a),
    inferInstance⟩
  let QB : QCat.{u} := ⟨(functorsInverting V₁ E).toSSet.fullEnhancedSubcategory P, inferInstance⟩
  let Q : QCat.{u} := ⟨functorsInverting (V₁ ∪ V) E, inferInstance⟩
  have hcomp : ObjectProperty.homMk (Subcomplex.lift _ hle) =
      ObjectProperty.homMk (X := Q₂) (Y := QA) k.hom ≫
      ObjectProperty.homMk (Y := QB) (fullEnhancedSubcategory.map F (fun _ h ↦ h)) ≫
      ObjectProperty.homMk (Y := Q) j.hom := by
    ext1
    exact heq
  rw [hcomp]
  exact (QCat.IsCategoricalEquivalence.of_isIso
    (ObjectProperty.isoMk (P := Quasicategory) (X := Q₂) (Y := QA) k).hom).comp
    (hR.comp (QCat.IsCategoricalEquivalence.of_isIso
      (ObjectProperty.isoMk (P := Quasicategory) (X := QB) (Y := Q) j).hom))

/-- *Composites of localizations.* Let $`f_1 : X \longrightarrow Y` be a localization at {lean}`V₁`
and $`f_2 : Y \longrightarrow Z` a localization at {lean}`V₂`. If {lean}`f₁` sends the edges of
{lean}`V` into {lean}`V₂`, and every map $`g : Y \longrightarrow E` to a quasicategory such that
$`f_1 \gg g` inverts {lean}`V` also inverts {lean}`V₂`, then $`f_1 \gg f_2` is a localization at
$`V_1 \cup V`. -/
theorem comp (h₁ : IsLocalization f₁ V₁) (h₂ : IsLocalization f₂ V₂)
    (hV : ∀ v ∈ V, f₁.app _ v ∈ V₂)
    (hV₂ : ∀ (E : SSet.{u}) [Quasicategory E] (g : Y ⟶ E),
      (∀ v ∈ V, ((Edge.mk' v).map (f₁ ≫ g)).IsEquivalence) →
        ∀ v ∈ V₂, ((Edge.mk' v).map g).IsEquivalence) :
    IsLocalization (f₁ ≫ f₂) (V₁ ∪ V) := by
  -- The image under `g` of the edge `f₁ v` is the image of `v` under `f₁ ≫ g`.
  have key (v : X _⦋1⦌) {E : SSet.{u}} (g : Y ⟶ E) :
      ((Edge.mk' (f₁.app _ v)).map g).edge = ((Edge.mk' v).map (f₁ ≫ g)).edge := by
    simp only [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply]
  have hiso : ∀ v ∈ V₁ ∪ V, IsIso (HomotopyCategory.homMk ((Edge.mk' v).map (f₁ ≫ f₂))) := by
    rintro v (hv | hv)
    · exact isIso_homotopyCategoryHomMk_map_comp V₁ h₁.isIso_homotopyCategoryHomMk_map f₂ v hv
    · exact (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq (key v f₂)).1
        (h₂.isIso_homotopyCategoryHomMk_map _ (hV v hv))
  refine ⟨hiso, fun E _ ↦ ?_⟩
  -- A map `g : Y ⟶ E` inverts `V₂` exactly when `f₁ ≫ g` inverts `V`.
  have hiff (g : Y ⟶ E) : (∀ v ∈ V₂, ((Edge.mk' v).map g).IsEquivalence) ↔
      ∀ v ∈ V, ((Edge.mk' v).map (f₁ ≫ g)).IsEquivalence :=
    ⟨fun h v hv ↦ (Edge.isEquivalence_iff_of_edge_eq (key v g)).1 (h _ (hV v hv)), hV₂ E g⟩
  have hle : Subcomplex.range ((functorsInverting V₂ E).ι ≫ (pre f₁).app E) ≤
      functorsInverting (V₁ ∪ V) E := by
    rw [range_le_functorsInverting_iff]
    rintro ⟨a, ha⟩
    obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective a
    have hg : ihomObj₀Equiv _ _ (((functorsInverting V₂ E).ι ≫ (pre f₁).app E).app _ ⟨_, ha⟩) =
        f₁ ≫ g := by
      simp
    rw [hg]
    rintro v (hv | hv)
    · exact isEquivalence_map_comp V₁ h₁.isIso_homotopyCategoryHomMk_map g v hv
    · exact (hiff g).1 ((ihomObj₀Equiv_symm_mem_functorsInverting_iff V₂ g).1 ha) v hv
  -- Precomposition with `f₁ ≫ f₂` is precomposition with `f₂`, followed by that with `f₁`.
  have hcomp : (ObjectProperty.homMk (functorsInverting.precomp (f₁ ≫ f₂) hiso E) :
      (⟨(ihom Z).obj E, inferInstance⟩ : QCat.{u}) ⟶
        ⟨functorsInverting (V₁ ∪ V) E, inferInstance⟩) =
      ObjectProperty.homMk (Y := (⟨functorsInverting V₂ E, inferInstance⟩ : QCat.{u}))
        (functorsInverting.precomp f₂ h₂.isIso_homotopyCategoryHomMk_map E) ≫
      ObjectProperty.homMk (Subcomplex.lift _ hle) := by
    -- The `1`-morphisms of the bicategory of quasicategories compose as maps of simplicial sets.
    ext1
    exact (by
      rw [← cancel_mono (functorsInverting (V₁ ∪ V) E).ι]
      simp [pre_map] : functorsInverting.precomp (f₁ ≫ f₂) hiso E =
        functorsInverting.precomp f₂ h₂.isIso_homotopyCategoryHomMk_map E ≫
          Subcomplex.lift _ hle)
  rw [hcomp]
  exact (h₂.isCategoricalEquivalence E).comp
    (isCategoricalEquivalence_lift_precomp h₁ E hiff hle)

end IsLocalization

end SSet
