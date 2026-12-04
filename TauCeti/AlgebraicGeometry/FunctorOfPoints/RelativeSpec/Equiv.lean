/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.RelativeSpec.AffineAlgebra
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.RelativeSpec.FullyFaithful

/-!
# The relative spectrum is an equivalence onto affine morphisms

Every affine morphism `α : G ⟶ F` is the relative spectrum of a commutative algebra over `F`: the
algebra `hα.commMon` of the algebras representing the fibres of `α`
(`TauCeti.FunctorOfPoints.IsAffineHom.relativeSpecIso`). A point `b ∈ G(D)` corresponds to its
image `α b ∈ F(D)` together with the algebra map `fiber hα (α b) ⟶ D` classifying `b`, and
conversely a point `(x, s)` of the relative spectrum gives the image of the universal point over
`x` along the algebra map `s`. With the full faithfulness of the relative spectrum on commutative
algebras (`fullyFaithfulRelativeSpecCommMonFunctor`), this gives the equivalence
`relativeSpecEquiv` between commutative algebras over `F` and affine morphisms to `F`.

## Main declarations

* `TauCeti.FunctorOfPoints.IsAffineHom.relativeSpecIso`: `relativeSpec hα.mon ≅ G`, over `F`
  (`relativeSpecIso_hom_comp`).
* `TauCeti.FunctorOfPoints.relativeSpecAffineFunctor`: the relative spectrum as a functor to the
  full subcategory of `Over F` of affine morphisms.
* `TauCeti.FunctorOfPoints.relativeSpecEquiv`: it is an equivalence.

## References

* [Stacks Project, Section 01LQ](https://stacks.math.columbia.edu/tag/01LQ), for the relative
  spectrum in the locally ringed space setting.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite MonoidalCategory MonObj
open scoped TensorProduct

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {α : G ⟶ F}

namespace IsAffineHom

open _root_.TauCeti.FunctorOfPoints.Module

variable (hα : IsAffineHom α) {D D' : CommAlgCat.{u} R}

/-- The commutative algebra of an affine morphism, as a monoid in modules over `F`. -/
noncomputable abbrev mon : Mon (Module F) :=
  hα.commMon.toMon

variable {hα}

lemma ptHom_fiberι {x : F.obj (op (op D))} (s : monAt hα.mon x ⟶ Mon.trivial (ModuleCat.{u} D))
    (d : D) : s.hom.hom ((hα.fiberι x).hom d) = d :=
  congrArg (fun f ↦ f.hom d) (IsMonHom.one_hom s.hom)

/-- The algebra map `fiber hα x ⟶ D` underlying a point of the relative spectrum over
`x ∈ F(D)`. -/
noncomputable def algHomOfPt {x : F.obj (op (op D))}
    (s : monAt hα.mon x ⟶ Mon.trivial (ModuleCat.{u} D)) : hα.fiber x ⟶ D :=
  CommAlgCat.ofHom
    { toFun c := s.hom.hom c
      map_one' := (congrArg s.hom.hom (map_one (hα.fiberι x).hom).symm).trans (ptHom_fiberι s 1)
      map_mul' c c' := congrArg (fun f ↦ f.hom (c ⊗ₜ c')) (IsMonHom.mul_hom s.hom)
      map_zero' := map_zero s.hom.hom
      map_add' := map_add s.hom.hom
      commutes' r := (congrArg s.hom.hom ((hα.fiberι x).hom.commutes r).symm).trans
        (ptHom_fiberι s _) }

lemma algHomOfPt_apply {x : F.obj (op (op D))}
    (s : monAt hα.mon x ⟶ Mon.trivial (ModuleCat.{u} D)) (c : hα.fiber x) :
    (algHomOfPt s).hom c = s.hom.hom c :=
  rfl

@[reassoc (attr := simp)]
lemma fiberι_algHomOfPt {x : F.obj (op (op D))}
    (s : monAt hα.mon x ⟶ Mon.trivial (ModuleCat.{u} D)) :
    hα.fiberι x ≫ algHomOfPt s = 𝟙 D := by
  ext d
  exact ptHom_fiberι s d

variable (hα) in
/-- The point of the relative spectrum over `x ∈ F(D)` given by an algebra map
`fiber hα x ⟶ D` that is a retraction of the structure map. -/
noncomputable def ptOfAlgHom {x : F.obj (op (op D))} (h : hα.fiber x ⟶ D)
    (hh : hα.fiberι x ≫ h = 𝟙 D) : monAt hα.mon x ⟶ Mon.trivial (ModuleCat.{u} D) :=
  Mon.Hom.mk' (ModuleCat.ofHom (X := (monAt hα.mon x).X) (Y := (Mon.trivial (ModuleCat.{u} D)).X)
    { toFun c := h.hom (show hα.fiber x from c)
      map_add' := map_add h.hom
      map_smul' d c := (map_mul h.hom ((hα.fiberι x).hom d) (show hα.fiber x from c)).trans
        (congrArg (· * _) (congrArg (fun f ↦ f.hom d) hh)) })
    (ModuleCat.hom_ext (LinearMap.ext fun d ↦ congrArg (fun f ↦ f.hom d) hh))
    (ModuleCat.MonoidalCategory.tensor_ext fun c c' ↦ map_mul h.hom (show hα.fiber x from c) c')

lemma ptOfAlgHom_apply {x : F.obj (op (op D))} (h : hα.fiber x ⟶ D)
    (hh : hα.fiberι x ≫ h = 𝟙 D) (c : hα.fiber x) :
    (hα.ptOfAlgHom h hh).hom.hom c = h.hom c :=
  rfl

variable (hα) in
/-- The point of the relative spectrum classifying a point `b ∈ G(D)`: its image `α b ∈ F(D)`
with the algebra map `fiber hα (α b) ⟶ D` classifying `b`. -/
noncomputable def toPt (b : G.obj (op (op D))) : RelativeSpec.Pt hα.mon D :=
  ⟨α.app _ b, hα.ptOfAlgHom (hα.fiberLift (α.app _ b) (𝟙 D) b (by simp)) (by simp)⟩

variable (hα) in
/-- The point of `G` given by a point of the relative spectrum. -/
noncomputable def ofPt (p : RelativeSpec.Pt hα.mon D) : G.obj (op (op D)) :=
  G.map (algHomOfPt p.2).op.op (hα.fiberPt p.1)

lemma ofPt_toPt (b : G.obj (op (op D))) : hα.ofPt (hα.toPt b) = b :=
  hα.map_fiberLift_fiberPt (α.app _ b) (𝟙 D) b (by simp)

lemma app_ofPt (p : RelativeSpec.Pt hα.mon D) : α.app _ (hα.ofPt p) = p.1 := by
  rw [ofPt, NatTrans.naturality_apply, app_fiberPt, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    fiberι_algHomOfPt]
  simp

lemma toPt_ofPt (p : RelativeSpec.Pt hα.mon D) : hα.toPt (hα.ofPt p) = p := by
  obtain ⟨x, s⟩ := p
  refine RelativeSpec.Pt.mk_eq_mk (app_ofPt _) (Mon.Hom.ext (ModuleCat.hom_ext
    (LinearMap.ext fun m ↦ ?_)))
  have key : hα.fiberLift (α.app _ (hα.ofPt ⟨x, s⟩)) (𝟙 D) (hα.ofPt ⟨x, s⟩) (by simp) =
      hα.fiberMap (𝟙 D) (α.app _ (hα.ofPt ⟨x, s⟩)) x (by rw [app_ofPt]; simp) ≫
        algHomOfPt s :=
    fiber_hom_ext (by simp) (by
      rw [map_fiberLift_fiberPt, op_comp, op_comp, Functor.map_comp_apply, map_fiberMap_fiberPt]
      rfl)
  -- `erw`: the points of the relative spectrum are typed through `monAt`.
  erw [RelativeSpec.eqToHom_comp_apply (app_ofPt _), ptOfAlgHom_apply, key]
  exact (congrArg s.hom.hom (hα.eqToHom_fiberModule_apply (app_ofPt _) _ m)).symm

lemma map_toPt (k : D ⟶ D') (b : G.obj (op (op D))) :
    RelativeSpec.map hα.mon k (hα.toPt b) = hα.toPt (G.map k.op.op b) := by
  refine RelativeSpec.Pt.mk_eq_mk (NatTrans.naturality_apply α k.op.op b).symm
    ((eq_liftEquiv_iff _ k _ _ _).2 fun m ↦ ?_).symm
  have key : hα.fiberMap k (α.app _ b) _ rfl ≫
      hα.fiberMap (𝟙 D') _ (α.app _ (G.map k.op.op b)) (by simp [NatTrans.naturality_apply]) ≫
        hα.fiberLift (α.app _ (G.map k.op.op b)) (𝟙 D') (G.map k.op.op b) (by simp) =
      hα.fiberLift (α.app _ b) (𝟙 D) b (by simp) ≫ k :=
    fiber_hom_ext (by simp) (by simp [op_comp])
  -- `erw`: the points of the relative spectrum are typed through `monAt`.
  erw [RelativeSpec.eqToHom_comp_apply (NatTrans.naturality_apply α k.op.op b).symm,
    RelativeSpec.comp_toRestrictMon_apply, ptOfAlgHom_apply, ptOfAlgHom_apply,
    module_baseChangeSemilinearMap_apply, eqToHom_fiberModule_apply _ _ (by simp)]
  · exact congrArg (fun f ↦ f.hom m) key
  · exact (NatTrans.naturality_apply α k.op.op b).symm
  · simp

variable (hα) in
/-- The comparison `G ⟶ relativeSpec hα.mon`, sending a point `b` to its image in `F` together
with the algebra map classifying `b`. -/
@[simps]
noncomputable def toRelativeSpec : G ⟶ relativeSpec hα.mon where
  app _ := ↾hα.toPt
  naturality _ _ k := ConcreteCategory.hom_ext _ _ fun b ↦ (hα.map_toPt k.unop.unop b).symm

variable (hα) in
/-- An affine morphism `α : G ⟶ F` is the relative spectrum of its commutative algebra. -/
noncomputable def relativeSpecIso : relativeSpec hα.mon ≅ G :=
  (NatIso.ofComponents (fun X ↦ Equiv.toIso (X := G.obj X) (Y := (relativeSpec hα.mon).obj X)
    { toFun := hα.toPt
      invFun := hα.ofPt
      left_inv b := ofPt_toPt (hα := hα) b
      right_inv p := toPt_ofPt (hα := hα) p }) fun k ↦ (hα.toRelativeSpec).naturality k).symm

lemma relativeSpecIso_hom_comp : (hα.relativeSpecIso).hom ≫ α = relativeSpecProj hα.mon :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ (app_ofPt p : _))

end IsAffineHom

variable (F) in
/-- The relative spectrum, as a functor from commutative algebras over `F` to affine morphisms
over `F`. -/
noncomputable def relativeSpecAffineFunctor :
    (CommMon (Module F))ᵒᵖ ⥤ ObjectProperty.FullSubcategory (fun Y : Over F ↦ IsAffineHom Y.hom) :=
  ObjectProperty.lift _ (relativeSpecCommMonFunctor F) fun 𝒜 ↦
    haveI : IsCommMonObj 𝒜.unop.toMon.X := 𝒜.unop.comm
    isAffineHom_relativeSpecProj 𝒜.unop.toMon

instance : (relativeSpecAffineFunctor F).Faithful :=
  haveI := (fullyFaithfulRelativeSpecCommMonFunctor (F := F)).faithful
  Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)

instance : (relativeSpecAffineFunctor F).Full :=
  haveI := (fullyFaithfulRelativeSpecCommMonFunctor (F := F)).full
  Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)

instance : (relativeSpecAffineFunctor F).EssSurj where
  mem_essImage Y := ⟨op Y.property.commMon, ⟨ObjectProperty.isoMk _
    (Over.isoMk Y.property.relativeSpecIso Y.property.relativeSpecIso_hom_comp)⟩⟩

instance : (relativeSpecAffineFunctor F).IsEquivalence where

variable (F) in
/-- **The relative spectrum.** Commutative algebras over a presheaf `F` on the algebraic affine
site are dual to affine morphisms to `F`. -/
noncomputable def relativeSpecEquiv :
    (CommMon (Module F))ᵒᵖ ≌ ObjectProperty.FullSubcategory (fun Y : Over F ↦ IsAffineHom Y.hom) :=
  (relativeSpecAffineFunctor F).asEquivalence

end TauCeti.FunctorOfPoints
