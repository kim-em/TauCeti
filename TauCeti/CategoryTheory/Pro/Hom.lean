/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Basic
public import Mathlib.CategoryTheory.Limits.Types.Filtered
import TauCeti.CategoryTheory.Presentable.Ind
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms of pro-objects

For small cofiltered diagrams $`Y : I \to C` and $`Z : J \to C`, morphisms between the presented
pro-objects are computed by the double-limit formula
$`\operatorname{Hom}(\operatorname{mk}(Y), \operatorname{mk}(Z)) \simeq \lim_j \operatorname{colim}_i \operatorname{Hom}(Y_i, Z_j)`.

The colimit half says that morphisms to a constant pro-object are determined at a stage: every
morphism $`\operatorname{mk}(Y) \longrightarrow \operatorname{const}(A)` factors as
$`\pi(Y, i) \gg \operatorname{const}(g)` ({forward}`TauCeti.Pro.exists_π_comp_const_map_eq`), and
two stage representatives give the same morphism exactly when they agree at a common earlier stage
({forward}`TauCeti.Pro.π_comp_const_map_eq_iff`), a condition that faithful functors detect
({forward}`TauCeti.Pro.π_comp_const_map_map_eq_iff`). Dually to $`\operatorname{Ind}`, this is
finite presentability of representable ind-objects. The limit half is the universal property of
$`\operatorname{mk}(Z)` ({name}`TauCeti.Pro.mkConeIsLimit`).

The formula is stated on the chosen stage maps: a coordinate of $`\operatorname{homEquiv}(Y, Z, f)`
is the class of a stage map $`g` exactly when
$`f \gg \pi(Z, j) = \pi(Y, i) \gg \operatorname{const}(g)`, and precomposition and postcomposition
with the pro-morphisms induced by natural transformations become the stagewise maps
$`h \mapsto a_i \gg h \gg b_j`.

For a cone $`c` over $`F`, the comparison
$`\operatorname{lift}(\operatorname{const}(c)) : \operatorname{const}(c_{\mathrm{pt}}) \longrightarrow \operatorname{mk}(F)`
is an isomorphism exactly when a single map $`g : F(i) \longrightarrow c_{\mathrm{pt}}` is a
retraction of the leg at $`i` and inverts the legs up to the transition maps
({forward}`TauCeti.Pro.isIso_lift_mapCone_iff`). Every functor carries such a $`g` along, so it
preserves these isomorphisms ({forward}`TauCeti.Pro.isIso_lift_mapCone_mapCone`).

## Main definitions

* {forward}`TauCeti.Pro.homConstEquiv` $`Y` $`A`:
  $`\operatorname{Hom}(\operatorname{mk}(Y), \operatorname{const}(A)) \simeq \operatorname{colim}_i \operatorname{Hom}(Y_i, A)`.
* {forward}`TauCeti.Pro.homStage` $`Y` $`Z`: the diagram
  $`j \mapsto (i \mapsto \operatorname{Hom}(Y_i, Z_j))` of the double-limit formula.
* {forward}`TauCeti.Pro.homEquiv` $`Y` $`Z`:
  $`\operatorname{Hom}(\operatorname{mk}(Y), \operatorname{mk}(Z)) \simeq \lim_j \operatorname{colim}_i \operatorname{Hom}(Y_i, Z_j)`.

## Main results

* {forward}`TauCeti.Pro.homEquiv_π_apply_eq_ι_iff`: the coordinates of
  {forward (full := TauCeti.Pro.homEquiv)}`homEquiv` on stage representatives.
* {forward}`TauCeti.Pro.homEquiv_naturality`: naturality in both diagrams.
* {forward}`TauCeti.Pro.isIso_lift_mapCone_iff`: the comparison from the constant pro-object on the
  vertex of a cone is an isomorphism exactly when the legs are inverted at one stage.
* {forward}`TauCeti.Pro.isIso_lift_mapCone_mapCone`,
  {forward}`TauCeti.Pro.isIso_lift_mapCone_mapCone_iff`: functors preserve these isomorphisms, and
  fully faithful functors reflect them.

## References

* M. Kashiwara and P. Schapira, _Categories and Sheaves_, §6.1, by duality.
* P. Scholze, _Étale cohomology of diamonds_, §7, Proposition 7.10.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti

universe v u

namespace Pro

variable {C : Type u} [Category.{v} C] {I : Type v} [SmallCategory I] {J : Type v}
  [SmallCategory J]

section Stage

variable (Y : I ⥤ C) (Z : J ⥤ C)

/-- The stages of the double-limit formula for morphisms $`mk Y \longrightarrow mk Z`: the functor
sending $`j` to the diagram $`i \mapsto (Y(i) \longrightarrow Z(j))`. -/
@[expose]
def homStage : J ⥤ Iᵒᵖ ⥤ Type v :=
  Z ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj Y.op

@[simp]
theorem homStage_obj (j : J) : (homStage Y Z).obj j = Y.op ⋙ yoneda.obj (Z.obj j) := (rfl)

@[simp]
theorem homStage_map {j j' : J} (b : j ⟶ j') :
    (homStage Y Z).map b = Functor.whiskerLeft Y.op (yoneda.map (Z.map b)) := (rfl)

variable {Y Z} {Y' : I ⥤ C} {Z' : J ⥤ C}

/-- Precomposition with $`a : Y' \longrightarrow Y` and postcomposition with
$`b : Z \longrightarrow Z'` on the stages of the double-limit formula:
$`h \mapsto a_i \gg h \gg b_j`.
-/
def homStageMap (a : Y' ⟶ Y) (b : Z ⟶ Z') : homStage Y Z ⟶ homStage Y' Z' :=
  Functor.whiskerRight b (yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj Y.op) ≫
    Functor.whiskerLeft (Z' ⋙ yoneda) ((Functor.whiskeringLeft _ _ _).map (NatTrans.op a))

@[simp]
theorem homStageMap_app_app_apply (a : Y' ⟶ Y) (b : Z ⟶ Z') (j : J) (i : Iᵒᵖ)
    (h : Y.obj i.unop ⟶ Z.obj j) :
    ((homStageMap a b).app j).app i h = a.app i.unop ≫ h ≫ b.app j := (rfl)

end Stage

variable [IsCofiltered I] [IsCofiltered J]

attribute [local instance] IsCofiltered.isConnected

section Const

variable (Y : I ⥤ C) {A : C}

/-- A stage representative, read in the ind-category of $`C^{\mathrm{op}}` that defines
{lean}`Pro C`. -/
private theorem π_comp_const_map_eq_op {i : I} (g : Y.obj i ⟶ A) :
    π Y i ≫ const.map g = (Ind.yoneda.map g.op ≫ colimit.ι (Y.op ⋙ Ind.yoneda) (op i)).op := by
  rw [π_def, const_map]
  -- Both sides are now the same composite: `op_comp` holds definitionally.
  rfl

/-- Every morphism from a presented pro-object to a constant pro-object factors through one of
its stages. -/
theorem exists_π_comp_const_map_eq (f : mk Y ⟶ const.obj A) :
    ∃ (i : I) (g : Y.obj i ⟶ A), π Y i ≫ const.map g = f := by
  -- By `const_obj` and `mk_def`, `f.unop` is a map from a representable ind-object to the
  -- filtered colimit presenting `mk Y`.
  obtain ⟨⟨i⟩, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (colimit.isColimit (Y.op ⋙ Ind.yoneda)) (X := Ind.yoneda.obj (op A))
    (f.unop : Ind.yoneda.obj (op A) ⟶ colimit (Y.op ⋙ Ind.yoneda))
  refine ⟨i, (Ind.yoneda.preimage p).unop, ?_⟩
  rw [π_comp_const_map_eq_op, Quiver.Hom.op_unop, Functor.map_preimage]
  exact congrArg Quiver.Hom.op hp

/-- Two stage representatives give the same morphism to a constant pro-object exactly when they
agree at a common earlier stage. -/
theorem π_comp_const_map_eq_iff {i i' : I} (g : Y.obj i ⟶ A) (g' : Y.obj i' ⟶ A) :
    π Y i ≫ const.map g = π Y i' ≫ const.map g' ↔
      ∃ (k : I) (a : k ⟶ i) (b : k ⟶ i'), Y.map a ≫ g = Y.map b ≫ g' := by
  constructor
  · intro h
    rw [π_comp_const_map_eq_op, π_comp_const_map_eq_op] at h
    obtain ⟨k, a, b, hab⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
      (colimit.isColimit (Y.op ⋙ Ind.yoneda)) (Ind.yoneda.map g.op) (Ind.yoneda.map g'.op)
      (Quiver.Hom.op_inj h)
    refine ⟨k.unop, a.unop, b.unop, Quiver.Hom.op_inj (Ind.yoneda.map_injective ?_)⟩
    simpa using hab
  · rintro ⟨k, a, b, hab⟩
    rw [← π_naturality Y a, ← π_naturality Y b, Category.assoc, Category.assoc, ← const.map_comp,
      ← const.map_comp, hab]

/-- A faithful functor detects equality of stage representatives: the images under {lean}`G` of two
stage maps represent the same morphism from {lean}`mk (Y ⋙ G)` exactly when the maps represent the
same morphism from {lean}`mk Y`. -/
theorem π_comp_const_map_map_eq_iff {D : Type*} [Category.{v} D] (G : C ⥤ D) [G.Faithful]
    {i i' : I} (g : Y.obj i ⟶ A) (g' : Y.obj i' ⟶ A) :
    π (Y ⋙ G) i ≫ const.map (G.map g) = π (Y ⋙ G) i' ≫ const.map (G.map g') ↔
      π Y i ≫ const.map g = π Y i' ≫ const.map g' := by
  simp only [π_comp_const_map_eq_iff, Functor.comp_map, ← G.map_comp, G.map_injective.eq_iff]

/-- The stage representatives of morphisms from {lean}`mk Y` to {lean}`const.obj A`, as a cocone
over the diagram {lean}`fun i => (Y.obj i ⟶ A)`. -/
private def homConstCocone : Cocone (Y.op ⋙ yoneda.obj A) where
  pt := mk Y ⟶ const.obj A
  ι :=
    { app i := TypeCat.ofHom fun g ↦ π Y i.unop ≫ const.map g
      naturality i i' a := by
        ext g
        simp }

private theorem bijective_colimitDesc_homConstCocone :
    Function.Bijective (colimit.desc _ (homConstCocone Y (A := A))) := by
  constructor
  · intro x x' h
    obtain ⟨i, g, rfl⟩ := Types.jointly_surjective' x
    obtain ⟨i', g', rfl⟩ := Types.jointly_surjective' x'
    rw [colimit.ι_desc_apply, colimit.ι_desc_apply] at h
    obtain ⟨k, a, b, hab⟩ := (π_comp_const_map_eq_iff Y g g').1 h
    exact (Types.FilteredColimit.colimit_eq_iff _).2 ⟨op k, a.op, b.op, hab⟩
  · intro f
    obtain ⟨i, g, rfl⟩ := exists_π_comp_const_map_eq Y f
    exact ⟨colimit.ι (Y.op ⋙ yoneda.obj A) (op i) g, colimit.ι_desc_apply _ _ _⟩

/-- Morphisms from a presented pro-object to a constant pro-object are the filtered colimit of the
morphisms from its stages:
$`\operatorname{Hom}(\operatorname{mk}(Y), \operatorname{const}(A)) \simeq \operatorname{colim}_i \operatorname{Hom}(Y_i, A)`.
-/
def homConstEquiv (A : C) : (mk Y ⟶ const.obj A) ≃ colimit (Y.op ⋙ yoneda.obj A) :=
  (Equiv.ofBijective _ (bijective_colimitDesc_homConstCocone Y)).symm

/-- The morphism represented by a stage map {lean}`g : Y.obj i ⟶ A` is {lean}`π Y i ≫ const.map g`.
-/
@[simp]
theorem homConstEquiv_symm_ι {i : I} (g : Y.obj i ⟶ A) :
    dsimp% (homConstEquiv Y A).symm (colimit.ι (Y.op ⋙ yoneda.obj A) (op i) g) =
      π Y i ≫ const.map g :=
  -- The inverse of `homConstEquiv` is `colimit.desc` of `homConstCocone`, whose legs are these
  -- composites by definition.
  colimit.ι_desc_apply (homConstCocone Y) (op i) g

/-- The class of a stage representative of a morphism to a constant pro-object. -/
@[simp]
theorem homConstEquiv_π_comp_const_map {i : I} (g : Y.obj i ⟶ A) :
    homConstEquiv Y A (π Y i ≫ const.map g) = colimit.ι (Y.op ⋙ yoneda.obj A) (op i) g := by
  rw [← Equiv.eq_symm_apply, homConstEquiv_symm_ι]

/-- Postcomposition with a constant morphism acts on stage representatives by postcomposition. -/
theorem homConstEquiv_comp_const_map {B : C} (f : mk Y ⟶ const.obj A) (h : A ⟶ B) :
    homConstEquiv Y B (f ≫ const.map h) =
      colimMap (Functor.whiskerLeft Y.op (yoneda.map h)) (homConstEquiv Y A f) := by
  obtain ⟨i, g, rfl⟩ := exists_π_comp_const_map_eq Y f
  simp [← Functor.map_comp]

/-- Precomposition with the pro-morphism induced by $`a : Y' \longrightarrow Y` acts on stage
representatives by precomposition with the components of {lean}`a`. -/
theorem homConstEquiv_lim_map_comp {Y' : I ⥤ C} (a : Y' ⟶ Y) (f : mk Y ⟶ const.obj A) :
    homConstEquiv Y' A (lim.map a ≫ f) =
      colimMap (Functor.whiskerRight (NatTrans.op a) (yoneda.obj A)) (homConstEquiv Y A f) := by
  obtain ⟨i, g, rfl⟩ := exists_π_comp_const_map_eq Y f
  simp [← Functor.map_comp]

end Const

section Hom

variable (Y : I ⥤ C) (Z : J ⥤ C)

/-- Morphisms from {lean}`mk Y` to the constant pro-objects $`\operatorname{const}(Z(j))`, computed
stagewise by {name}`homConstEquiv`. -/
private def homConstNatIso : (Z ⋙ const) ⋙ coyoneda.obj (op (mk Y)) ≅ homStage Y Z ⋙ colim :=
  NatIso.ofComponents (fun j ↦ (homConstEquiv Y (Z.obj j)).toIso) (fun b ↦ by
    ext f
    exact homConstEquiv_comp_const_map Y f (Z.map b))

/-- Maps into {lean}`mk Z` are the compatible families of maps into its stages. -/
private def homLimitIso : (mk Y ⟶ mk Z) ≅ limit ((Z ⋙ const) ⋙ coyoneda.obj (op (mk Y))) :=
  (isLimitOfPreserves (coyoneda.obj (op (mk Y))) (mkConeIsLimit Z)).conePointUniqueUpToIso
    (limit.isLimit _)

@[reassoc]
private theorem homLimitIso_hom_π (j : J) :
    (homLimitIso Y Z).hom ≫ limit.π _ j = (coyoneda.obj (op (mk Y))).map (π Z j) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ j

/-- The double-limit formula as an isomorphism of types. -/
private def homIso : (mk Y ⟶ mk Z) ≅ limit (homStage Y Z ⋙ colim) :=
  homLimitIso Y Z ≪≫ Limits.lim.mapIso (homConstNatIso Y Z)

private theorem homIso_hom_π (j : J) :
    (homIso Y Z).hom ≫ limit.π (homStage Y Z ⋙ colim) j =
      (coyoneda.obj (op (mk Y))).map (π Z j) ≫ (homConstNatIso Y Z).hom.app j := by
  simp only [homIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, lim_map, limMap_π]
  exact homLimitIso_hom_π_assoc Y Z j _

/-- Morphisms of pro-objects are given by the double-limit formula
$`\operatorname{Hom}(\operatorname{mk}(Y), \operatorname{mk}(Z)) \simeq \lim_j \operatorname{colim}_i \operatorname{Hom}(Y_i, Z_j)`.
-/
def homEquiv : (mk Y ⟶ mk Z) ≃ limit (homStage Y Z ⋙ colim) :=
  (homIso Y Z).toEquiv

/-- The {lean}`j`-th coordinate of {lean}`homEquiv Y Z f` is the class of {lean}`f ≫ π Z j`. -/
@[simp]
theorem homEquiv_π_apply (f : mk Y ⟶ mk Z) (j : J) :
    dsimp% limit.π (homStage Y Z ⋙ colim) j (homEquiv Y Z f) =
      homConstEquiv Y (Z.obj j) (f ≫ π Z j) :=
  ConcreteCategory.congr_hom (homIso_hom_π Y Z j) f

/-- The {lean}`j`-th coordinate of {lean}`homEquiv Y Z f` is represented by a stage map
{lean}`g : Y.obj i ⟶ Z.obj j` exactly when {lean}`g` represents {lean}`f` at the stage {lean}`j` of
{lean}`mk Z`. -/
theorem homEquiv_π_apply_eq_ι_iff (f : mk Y ⟶ mk Z) {i : I} {j : J} (g : Y.obj i ⟶ Z.obj j) :
    limit.π (homStage Y Z ⋙ colim) j (homEquiv Y Z f) =
        colimit.ι (Y.op ⋙ yoneda.obj (Z.obj j)) (op i) g ↔
      f ≫ π Z j = π Y i ≫ const.map g := by
  rw [homEquiv_π_apply]
  exact (Equiv.eq_symm_apply _).symm.trans (Eq.congr_right (homConstEquiv_symm_ι Y g))

/-- The pro-morphism with given double-limit coordinates has the corresponding stage
projections. -/
@[simp]
theorem homEquiv_symm_apply_comp_π (x : limit (homStage Y Z ⋙ colim)) (j : J) :
    (homEquiv Y Z).symm x ≫ π Z j =
      (homConstEquiv Y (Z.obj j)).symm (limit.π (homStage Y Z ⋙ colim) j x) := by
  obtain ⟨f, rfl⟩ := (homEquiv Y Z).surjective x
  rw [Equiv.symm_apply_apply, homEquiv_π_apply]
  exact ((homConstEquiv Y (Z.obj j)).symm_apply_apply _).symm

end Hom

section Naturality

variable {Y Y' : I ⥤ C} {Z Z' : J ⥤ C}

/-- Under the double-limit formula, precomposition with {lean}`lim.map a` and postcomposition with
{lean}`lim.map b` become the stagewise maps $`h \mapsto a_i \gg h \gg b_j`. -/
theorem homEquiv_naturality (a : Y' ⟶ Y) (f : mk Y ⟶ mk Z) (b : Z ⟶ Z') :
    homEquiv Y' Z' (lim.map a ≫ f ≫ lim.map b) =
      limMap (Functor.whiskerRight (homStageMap a b) colim) (homEquiv Y Z f) := by
  refine Types.limit_ext _ _ _ fun j ↦ ?_
  -- Stagewise, `homStageMap a b` is postcomposition with `b.app j` followed by precomposition
  -- with `a`.
  have hab : colimMap ((homStageMap a b).app j) =
      colimMap (Functor.whiskerLeft Y.op (yoneda.map (b.app j))) ≫
        colimMap (Functor.whiskerRight (NatTrans.op a) (yoneda.obj (Z'.obj j))) :=
    colim.map_comp _ _
  have h := homConstEquiv_lim_map_comp Y a ((f ≫ π Z j) ≫ const.map (b.app j))
  rw [homConstEquiv_comp_const_map, ← ConcreteCategory.comp_apply, ← hab] at h
  simp only [Functor.comp_obj, colim_obj, limMap_π_apply, homEquiv_π_apply, Category.assoc,
    lim_map_π, Functor.whiskerRight_app, colim_map] at h ⊢
  exact h

end Naturality

section ConeComparison

universe u'

variable {F : I ⥤ C}

/-- *Pro-isomorphism criterion.* For a cone {lean}`c` over a cofiltered diagram {lean}`F`, the
comparison {lean}`lift (const.mapCone c) : const.obj c.pt ⟶ mk F` from the constant pro-object on
the vertex is an isomorphism exactly when, at some stage $`i`, the leg of {lean}`c` has a retraction
$`g` that inverts the legs up to the transition maps: for every stage $`j` there are
$`a : k \longrightarrow i` and $`b : k \longrightarrow j` with $`F(a) \gg g \gg \pi_j = F(b)`.
-/
theorem isIso_lift_mapCone_iff (c : Cone F) :
    IsIso (lift (const.mapCone c)) ↔ ∃ (i : I) (g : F.obj i ⟶ c.pt), c.π.app i ≫ g = 𝟙 c.pt ∧
      ∀ j, ∃ (k : I) (a : k ⟶ i) (b : k ⟶ j), F.map a ≫ g ≫ c.π.app j = F.map b := by
  -- The morphism represented by `g` is a left inverse of the comparison iff `g` is a retraction.
  have left (i : I) (g : F.obj i ⟶ c.pt) :
      lift (const.mapCone c) ≫ π F i ≫ const.map g = 𝟙 (const.obj c.pt) ↔
        c.π.app i ≫ g = 𝟙 c.pt := by
    rw [lift_π_assoc, Functor.mapCone_π_app, ← const.map_comp, ← const.map_id]
    exact const.map_injective.eq_iff
  -- It is a right inverse iff, at every stage `j`, the representatives `g ≫ c.π.app j` and `𝟙` of
  -- the stage projection agree at a common earlier stage.
  have right (i : I) (g : F.obj i ⟶ c.pt) :
      (π F i ≫ const.map g) ≫ lift (const.mapCone c) = 𝟙 (mk F) ↔
        ∀ j, ∃ (k : I) (a : k ⟶ i) (b : k ⟶ j), F.map a ≫ g ≫ c.π.app j = F.map b := by
    have hj (j : I) : (π F i ≫ const.map g) ≫ lift (const.mapCone c) ≫ π F j =
        π F i ≫ const.map (g ≫ c.π.app j) := by simp
    refine ⟨fun h j ↦ ?_, fun h ↦ hom_ext fun j ↦ ?_⟩
    · have hπ := congr($h ≫ π F j)
      rw [Category.assoc, hj, Category.id_comp, ← Category.comp_id (π F j), ← const.map_id] at hπ
      simpa only [Category.comp_id] using (π_comp_const_map_eq_iff F _ _).1 hπ
    · obtain ⟨k, a, b, hab⟩ := h j
      rw [Category.assoc, hj, Category.id_comp, ← Category.comp_id (π F j), ← const.map_id]
      exact (π_comp_const_map_eq_iff F _ _).2 ⟨k, a, b, by rw [Category.comp_id, hab]⟩
  refine ⟨fun h ↦ ?_, fun ⟨i, g, hg, hj⟩ ↦ ⟨π F i ≫ const.map g, (left i g).2 hg, (right i g).2 hj⟩⟩
  obtain ⟨i, g, hg⟩ := exists_π_comp_const_map_eq F (inv (lift (const.mapCone c)))
  -- The vertex of `const.mapCone c` is `const.obj c.pt` by definition.
  exact ⟨i, g, (left i g).1 (by rw [hg, IsIso.hom_inv_id]; rfl),
    (right i g).1 (by rw [hg, IsIso.inv_hom_id])⟩

/-- Functors preserve the criterion of {name}`isIso_lift_mapCone_iff`: if the comparison from the
constant pro-object on {lean}`c.pt` to {lean}`mk F` is an isomorphism, so is the comparison from the
constant pro-object on {lean}`G.obj c.pt` to {lean}`mk (F ⋙ G)` given by the image cone, with the
same witnessing stages. For instance, a direct sum of copies of such a pro-isomorphism is again one.
-/
theorem isIso_lift_mapCone_mapCone {D : Type u'} [Category.{v} D] (G : C ⥤ D) (c : Cone F)
    [IsIso (lift (const.mapCone c))] : IsIso (lift (const.mapCone (G.mapCone c))) := by
  obtain ⟨i, g, hg, h⟩ := (isIso_lift_mapCone_iff c).1 inferInstance
  refine (isIso_lift_mapCone_iff (G.mapCone c)).2 ⟨i, G.map g, ?_, fun j ↦ ?_⟩
  · -- The image cone has vertex `G.obj c.pt` and legs `G.map (c.π.app j)` by definition.
    exact (G.map_comp _ _).symm.trans ((congrArg G.map hg).trans (G.map_id _))
  · obtain ⟨k, a, b, hab⟩ := h j
    refine ⟨k, a, b, ?_⟩
    rw [Functor.comp_map, Functor.comp_map, Functor.mapCone_π_app, ← G.map_comp, ← G.map_comp,
      hab]

/-- A fully faithful functor reflects the criterion of {name}`isIso_lift_mapCone_iff`: the
comparison for the image cone {lean}`G.mapCone c` is an isomorphism exactly when the comparison for
{lean}`c` is. -/
theorem isIso_lift_mapCone_mapCone_iff {D : Type u'} [Category.{v} D] (G : C ⥤ D) [G.Full]
    [G.Faithful] (c : Cone F) :
    IsIso (lift (const.mapCone (G.mapCone c))) ↔ IsIso (lift (const.mapCone c)) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isIso_lift_mapCone_mapCone G c⟩
  obtain ⟨i, g, hg, h⟩ := (isIso_lift_mapCone_iff (G.mapCone c)).1 h
  refine (isIso_lift_mapCone_iff c).2 ⟨i, G.preimage g, G.map_injective ?_, fun j ↦ ?_⟩
  · rw [G.map_comp, G.map_preimage]
    exact hg.trans (G.map_id _).symm
  · obtain ⟨k, a, b, hab⟩ := h j
    refine ⟨k, a, b, G.map_injective ?_⟩
    rw [G.map_comp, G.map_comp, G.map_preimage]
    exact hab

end ConeComparison

end Pro

end TauCeti
