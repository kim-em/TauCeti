/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Elements.FreeAbelian
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

set_option doc.verso true

/-!
# Cohomology over a space via its category of elements

For a set-valued functor $`X \colon C \to \mathrm{Type}_w`, let
$`\pi \colon X.\mathrm{Elements} \to C` (that is, {name}`CategoryTheory.Functor.Elements.π`
applied to $`X`) be the projection from its category of elements. Combining the exact left
adjoint {name}`CategoryTheory.Functor.elementsLeftKan` applied to $`X`
({module}`TauCeti.CategoryTheory.Elements.Abelian`), the free-abelian and tensor identifications
({module}`TauCeti.CategoryTheory.Elements.FreeAbelian`), and the general
exact-adjunction comparison criterion
{name}`CategoryTheory.Functor.isExtComparisonBijective_of_leftAdjoint_iso`
({module}`TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison`), we obtain the slice and
relative cohomology comparison theorems over $`X`:

* {forward}`CategoryTheory.Functor.bijective_extComparison_tensorTautologicalSection`: for any
  functors $`N, F \colon C \to \mathrm{AddCommGrp}_w`, restricting along $`\pi` and pulling back
  along $`n \mapsto n \otimes [x]` gives bijections
  $`\operatorname{Ext}^n(N \otimes \mathbb{Z}[X], F) \to \operatorname{Ext}^n(\pi \ggg N, \pi \ggg F)`
  in every degree $`n`.
* {forward}`CategoryTheory.Functor.bijective_extComparison_tautologicalSection` and
  {forward}`CategoryTheory.Functor.bijective_extComparison_relTautologicalSection`: for any
  subfunctor $`U` of $`X` and coefficient $`G \colon C \to \mathrm{AddCommGrp}_w`, restricting along
  $`\pi` and pulling back along the tautological section $`\mathrm{pt} \to \pi \ggg X` gives
  bijections
  $`\operatorname{Ext}^n(\mathbb{Z}[X], G) \to \operatorname{Ext}^n(\mathbb{Z}[\mathrm{pt}], \pi \ggg G)`
  and
  $`\operatorname{Ext}^n(\mathbb{Z}[X] / \mathbb{Z}[U], G) \to \operatorname{Ext}^n(\mathbb{Z}[\mathrm{pt}] / \mathbb{Z}[U'], \pi \ggg G)`
  in every degree $`n`, where $`U'` is the preimage of $`U` along the tautological section.

* {forward}`CategoryTheory.Functor.bijective_postcomp_of_isIso_of_nonempty`: pushforward along
  $`\beta \colon G \to G'` is bijective on $`\operatorname{Ext}^n(\mathbb{Z}[X], -)` when
  $`\beta_c` is an isomorphism wherever $`X(c)` is nonempty.

## References

* ShortProof: [grh-lean](https://github.com/lsernau/grh-lean), file
  src/Lib/Cohomology/TorsionTheories.lean (its declarations for the tautological section, for the
  bijectivity of the relative free-abelian comparison along it, and for the slice equivalence);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statements are adapted from these declarations and
  proved uniformly via {name (full := CategoryTheory.Functor.elementsLeftKan)}`elementsLeftKan` and
  {name (full := CategoryTheory.Functor.isExtComparisonBijective_of_leftAdjoint_iso)}`isExtComparisonBijective_of_leftAdjoint_iso`.
-/

public section

open CategoryTheory Abelian Limits

universe t t' w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (X : C ⥤ Type w)

/-- *Slice comparison for $`N \otimes \mathbb{Z}[X]`.* Restricting along
{lean}`(Elements.π X : X.Elements ⥤ C)` and pulling back along $`n \mapsto n \otimes [x]`
({lean}`tensorTautologicalSection X N`) induces bijections
$`\operatorname{Ext}^n(N \otimes \mathbb{Z}[X], F) \to \operatorname{Ext}^n(\pi \ggg N, \pi \ggg F)`
in every degree {lean}`n`. -/
theorem bijective_extComparison_tensorTautologicalSection
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (N F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective
      (extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ F))
        (tensorTautologicalSection X N) n) :=
  (isExtComparisonBijective_of_leftAdjoint_iso (Elements.π X) (elementsLeftKanAdjunction X)
    (elementsLeftKanCompIso X N) (α := tensorTautologicalSection X N)
    (NatTrans.ext (funext fun a ↦ by simp))).bijective n

/-- *Cohomology of {lean}`X` on its category of elements.* Restricting along
{lean}`(Elements.π X : X.Elements ⥤ C)` and pulling back along {lean}`tautologicalSection X` induces
bijections
$`\operatorname{Ext}^n(\mathbb{Z}[X], G) \to \operatorname{Ext}^n(\mathbb{Z}[\mathrm{pt}], \pi \ggg G)`
in every degree {lean}`n`. -/
theorem bijective_extComparison_tautologicalSection
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (G : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective
      (extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G))
        (whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫
          (Functor.associator _ _ _).hom) n) :=
  (isExtComparisonBijective_of_leftAdjoint_iso (Elements.π X) (elementsLeftKanAdjunction X)
    (elementsLeftKanFreeConstIso X)
    (unit_comp_whiskerLeft_elementsLeftKanFreeConstIso_hom X)).bijective n

/-- If $`\beta : G \longrightarrow G'` is an isomorphism at every object where
{lean}`X : C ⥤ Type w` is nonempty, then pushforward along {lean}`β` induces bijections
$`\operatorname{Ext}^n(\mathbb{Z}[X], G) \to \operatorname{Ext}^n(\mathbb{Z}[X], G')` in every
degree {lean}`n`. -/
theorem bijective_postcomp_of_isIso_of_nonempty
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    {G G' : C ⥤ AddCommGrpCat.{w}} (β : G ⟶ G')
    (hβ : ∀ c : C, X.obj c → IsIso (β.app c)) (n : ℕ) :
    Function.Bijective ((Ext.mk₀ β).postcomp (X ⋙ AddCommGrpCat.free) (add_zero n)) := by
  have : ∀ a : X.Elements, IsIso (((Elements.π X).whiskerLeft β).app a) :=
    fun a ↦ hβ a.obj a.val
  have : IsIso ((Elements.π X).whiskerLeft β) := NatIso.isIso_of_isIso_app _
  let α := whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫ (Functor.associator _ _ _).hom
  have hsq : extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G')) α n ∘
      (Ext.mk₀ β).postcomp (X ⋙ AddCommGrpCat.free) (add_zero n) =
    extComparison.{t', t'} (𝟭 X.Elements) ((Elements.π X).whiskerLeft β) (𝟙 _) n ∘
      extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G)) α n := funext fun x ↦ by
    simp only [Function.comp_apply, extComparison_id_apply, Ext.mk₀_id_comp]
    exact extComparison_comp_mk₀ (Elements.π X) (by simp) _ x
  rw [← (bijective_extComparison_tautologicalSection.{t, t'} X G' n).of_comp_iff', hsq]
  exact ((isExtComparisonBijective_id_of_isIso ((Elements.π X).whiskerLeft β)
      (𝟙 _)).bijective n).comp (bijective_extComparison_tautologicalSection.{t, t'} X G n)

/-- *Relative cohomology of $`(X, U)` on the category of elements of {lean}`X`.* For a subfunctor
{lean}`U : Subfunctor X`, restricting along {lean}`(Elements.π X : X.Elements ⥤ C)` and pulling back
along {lean}`relTautologicalSection X U` gives bijections
$`\operatorname{Ext}^n(\mathbb{Z}[X] / \mathbb{Z}[U], G) \to \operatorname{Ext}^n(\mathbb{Z}[\mathrm{pt}] / \mathbb{Z}[U'], \pi \ggg G)`
in every degree {lean}`n`. -/
theorem bijective_extComparison_relTautologicalSection
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (U : Subfunctor X) (G : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective
      (extComparison.{t, t'} (Elements.π X) (𝟙 (Elements.π X ⋙ G))
        (relTautologicalSection X U) n) := by
  let U' : Subfunctor ((Functor.const X.Elements).obj PUnit.{w + 1}) :=
    (U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)
  let L := elementsLeftKan X
  let eU := elementsLeftKanFreeSubfunctorIso X U
  let eX := elementsLeftKanFreeConstIso X
  have hsq : L.map (whiskerRight U'.ι AddCommGrpCat.free) ≫ eX.hom =
      eU.hom ≫ whiskerRight U.ι AddCommGrpCat.free := by
    refine NatTrans.ext (funext fun c ↦ elementsLeftKan.hom_ext X fun x ↦ ?_)
    simp only [L, eU, eX, U', NatTrans.comp_app, elementsLeftKan.ι_comp_map_app_assoc,
      ι_comp_elementsLeftKanFreeConstIso_hom_app,
      ι_comp_elementsLeftKanFreeSubfunctorIso_hom_app_assoc, whiskerRight_app, ← Functor.map_comp]
    refine congrArg AddCommGrpCat.free.map ?_
    ext ⟨p, hp⟩
    simp [Subfunctor.ι_app]
  let eQ : L.obj (cokernel (whiskerRight U'.ι AddCommGrpCat.free)) ≅
      cokernel (whiskerRight U.ι AddCommGrpCat.free) :=
    PreservesCokernel.iso L (whiskerRight U'.ι AddCommGrpCat.free) ≪≫
      cokernel.mapIso (L.map (whiskerRight U'.ι AddCommGrpCat.free))
        (whiskerRight U.ι AddCommGrpCat.free) eU eX hsq
  refine (isExtComparisonBijective_of_leftAdjoint_iso (Elements.π X) (elementsLeftKanAdjunction X)
    eQ ?_).bijective n
  apply (cancel_epi (cokernel.π (whiskerRight U'.ι AddCommGrpCat.free))).mp
  have hnat := (elementsLeftKanAdjunction X).unit.naturality
    (cokernel.π (whiskerRight U'.ι AddCommGrpCat.free))
  dsimp only [Functor.id_map, Functor.comp_map, whiskeringLeft_obj_map] at hnat
  have hπ : L.map (cokernel.π (whiskerRight U'.ι AddCommGrpCat.free)) ≫ eQ.hom =
      eX.hom ≫ cokernel.π (whiskerRight U.ι AddCommGrpCat.free) := by
    simp [eQ]
  calc
    cokernel.π (whiskerRight U'.ι AddCommGrpCat.free) ≫
        (elementsLeftKanAdjunction X).unit.app (cokernel (whiskerRight U'.ι AddCommGrpCat.free)) ≫
        (Elements.π X).whiskerLeft eQ.hom
        = (elementsLeftKanAdjunction X).unit.app _ ≫
            (Elements.π X).whiskerLeft (L.map (cokernel.π _) ≫ eQ.hom) := by
          rw [← Category.assoc, hnat, Category.assoc, Functor.whiskerLeft_comp]
    _ = ((elementsLeftKanAdjunction X).unit.app _ ≫ (Elements.π X).whiskerLeft eX.hom) ≫
          (Elements.π X).whiskerLeft (cokernel.π (whiskerRight U.ι AddCommGrpCat.free)) := by
          rw [hπ, Functor.whiskerLeft_comp, Category.assoc]
    _ = cokernel.π _ ≫ relTautologicalSection X U := by
          rw [unit_comp_whiskerLeft_elementsLeftKanFreeConstIso_hom,
            cokernel_π_comp_relTautologicalSection, Category.assoc]

end CategoryTheory.Functor
