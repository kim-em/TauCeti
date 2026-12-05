/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Zariski.SheafEquiv
public import TauCeti.AlgebraicGeometry.Sites.Big.AffineOpensLimit

/-!
# The inverse of the Zariski sheaf comparison is a limit over affine opens

The equivalence `TauCeti.CommAlgCat.zariskiSheafEquiv` between Zariski sheaves of sets on
LRS-schemes over `Spec R` and algebraic Zariski sheaves of sets restricts along `algSpec`. This file
computes its inverse: for an algebraic Zariski sheaf `F` and an LRS-scheme `X` over `Spec R`, the
value of the extended sheaf at `X` is the limit of the values `F(Γ(U))` over the poset of affine
opens `U` of `X`, where `Γ(U)` is the `R`-algebra of global sections of `U` (`Mathlib`'s `algΓ`).
The projections are the restriction maps along the inclusions `U ⟶ X`, followed by the
identification of an affine open `U` with the relative spectrum of `Γ(U)`.

## Main declarations

* `TauCeti.CommAlgCat.inverseObjRestrictIso`: the extended sheaf
  `(zariskiSheafEquiv R).inverse.obj F` restricts along `algSpec` to `F`, naturally in `F`.
* `TauCeti.CommAlgCat.affineOpensInverseObjIso`: its values on the affine opens `U` of `X` are the
  `F(Γ(U))`.
* `TauCeti.CommAlgCat.zariskiSheafEquivInverseCone`,
  `TauCeti.CommAlgCat.isLimitZariskiSheafEquivInverseCone`: the value of
  `(zariskiSheafEquiv R).inverse.obj F` at `X` is the limit of the `F(Γ(U))` over the affine
  opens `U` of `X`.
* `TauCeti.CommAlgCat.zariskiSheafEquivInverseObjIso`: the corresponding isomorphism with the
  chosen limit.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] (X : Over (Spec (CommRingCat.of R)))

/-- The `R`-algebras of global sections `Γ(U)` of the affine opens `U` of `X`, with the restriction
maps. -/
noncomputable abbrev affineOpensAlgΓ : X.left.affineOpens ⥤ (_root_.CommAlgCat.{u} R)ᵒᵖ :=
  Scheme.affineOpensFunctor X ⋙ algΓ (CommRingCat.of R)

/-- An affine open `U` of `X` is the relative spectrum of its `R`-algebra of global sections,
naturally in `U`: the unit of `algΓ ⊣ algSpec` is an isomorphism at affine schemes. -/
noncomputable def affineOpensIsoAlgSpecAlgΓ :
    Scheme.affineOpensFunctor X ≅ affineOpensAlgΓ X ⋙ algSpec (CommRingCat.of R) :=
  -- Instance search does not find Mathlib's `Full` and `Faithful` instances of `algSpec` at
  -- `algSpec (CommRingCat.of R)`, so they are provided from `algSpec.fullyFaithful`.
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  have : ∀ U, IsIso ((algΓAlgSpecAdjunction (CommRingCat.of R)).unit.app
      ((Scheme.affineOpensFunctor X).obj U)) := fun U ↦
    (algΓAlgSpecAdjunction (CommRingCat.of R)).isIso_unit_app_iff_mem_essImage.2
      (essImage_algSpec.2 U.property)
  NatIso.ofComponents
    (fun U ↦ asIso ((algΓAlgSpecAdjunction (CommRingCat.of R)).unit.app
      ((Scheme.affineOpensFunctor X).obj U)))
    fun _ ↦ (algΓAlgSpecAdjunction (CommRingCat.of R)).unit.naturality _

variable (R) in
/-- The functor of `zariskiSheafEquiv` is restriction along `algSpec`, as a natural isomorphism of
functors to presheaves. -/
noncomputable def zariskiSheafEquivFunctorCompIso :
    (zariskiSheafEquiv R).functor ⋙ sheafToPresheaf _ (Type u) ≅
      sheafToPresheaf _ (Type u) ⋙
        (Functor.whiskeringLeft _ _ (Type u)).obj (algSpec (CommRingCat.of R)).op :=
  eqToIso (by rw [zariskiSheafEquiv_functor]) ≪≫
    Functor.sheafPushforwardContinuousCompSheafToPresheafIso _ _ _ _

/-- For an algebraic Zariski sheaf `F`, the restriction along `algSpec` of the extended sheaf
`(zariskiSheafEquiv R).inverse.obj F` is `F`, as a presheaf. -/
noncomputable def inverseObjRestrictIso (F : Sheaf (zariskiTopology R) (Type u)) :
    (algSpec (CommRingCat.of R)).op ⋙ ((zariskiSheafEquiv R).inverse.obj F).obj ≅ F.obj :=
  (zariskiSheafEquivFunctorCompIso R).symm.app ((zariskiSheafEquiv R).inverse.obj F) ≪≫
    (sheafToPresheaf _ _).mapIso ((zariskiSheafEquiv R).counitIso.app F)

/-- `inverseObjRestrictIso` is natural in the algebraic Zariski sheaf `F`. -/
@[reassoc]
theorem inverseObjRestrictIso_hom_naturality {F F' : Sheaf (zariskiTopology R) (Type u)}
    (φ : F ⟶ F') :
    Functor.whiskerLeft (algSpec (CommRingCat.of R)).op ((zariskiSheafEquiv R).inverse.map φ).hom ≫
        (inverseObjRestrictIso F').hom =
      (inverseObjRestrictIso F).hom ≫ φ.hom := by
  have h := (zariskiSheafEquivFunctorCompIso R).inv.naturality ((zariskiSheafEquiv R).inverse.map φ)
  simp only [Functor.comp_map, Functor.whiskeringLeft_obj_map] at h
  simp only [inverseObjRestrictIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  exact ((reassoc_of% h) _).trans <| congrArg (_ ≫ ·) <| (Functor.map_comp _ _ _).symm.trans <|
    (congrArg (sheafToPresheaf _ _).map ((zariskiSheafEquiv R).counitIso.hom.naturality φ)).trans
      (Functor.map_comp _ _ _)

/-- For an algebraic Zariski sheaf `F`, the values of the extended sheaf
`(zariskiSheafEquiv R).inverse.obj F` on the affine opens `U` of `X` are the values `F(Γ(U))`,
naturally in `U`. -/
noncomputable def affineOpensInverseObjIso (F : Sheaf (zariskiTopology R) (Type u)) :
    (Scheme.affineOpensFunctor X).op ⋙ ((zariskiSheafEquiv R).inverse.obj F).obj ≅
      (affineOpensAlgΓ X).op ⋙ F.obj :=
  Functor.isoWhiskerRight (NatIso.op (affineOpensIsoAlgSpecAlgΓ X)).symm
      ((zariskiSheafEquiv R).inverse.obj F).obj ≪≫
    Functor.isoWhiskerLeft (affineOpensAlgΓ X).op (inverseObjRestrictIso F)

/-- The component of `affineOpensInverseObjIso` at `U` restricts along the identification of `U`
with the relative spectrum of `Γ(U)`, then applies `inverseObjRestrictIso`. -/
theorem affineOpensInverseObjIso_hom_app (F : Sheaf (zariskiTopology R) (Type u))
    (U : X.left.affineOpensᵒᵖ) :
    (affineOpensInverseObjIso X F).hom.app U =
      ((zariskiSheafEquiv R).inverse.obj F).obj.map
          ((affineOpensIsoAlgSpecAlgΓ X).inv.app U.unop).op ≫
        (inverseObjRestrictIso F).hom.app (op ((affineOpensAlgΓ X).obj U.unop)) :=
  (rfl)

/-- The cone exhibiting the value at `X` of the extended sheaf `(zariskiSheafEquiv R).inverse.obj F`
as the limit of the values `F(Γ(U))` on the affine opens `U` of `X`. -/
@[expose] noncomputable def zariskiSheafEquivInverseCone (F : Sheaf (zariskiTopology R) (Type u)) :
    Cone ((affineOpensAlgΓ X).op ⋙ F.obj) :=
  (Cone.postcompose (affineOpensInverseObjIso X F).hom).obj
    (Scheme.affineOpensCone X ((zariskiSheafEquiv R).inverse.obj F).obj)

/-- The cone point of `zariskiSheafEquivInverseCone` is the value of the extended sheaf at `X`. -/
@[simp]
theorem zariskiSheafEquivInverseCone_pt (F : Sheaf (zariskiTopology R) (Type u)) :
    (zariskiSheafEquivInverseCone X F).pt =
      ((zariskiSheafEquiv R).inverse.obj F).obj.obj (op X) :=
  (rfl)

/-- **The inverse of the Zariski sheaf comparison is a limit over affine opens.** For an algebraic
Zariski sheaf `F` and an LRS-scheme `X` over `Spec R`, the value of the extended sheaf
`(zariskiSheafEquiv R).inverse.obj F` at `X` is the limit of the values `F(Γ(U))` over the poset of
affine opens `U` of `X`. -/
noncomputable def isLimitZariskiSheafEquivInverseCone (F : Sheaf (zariskiTopology R) (Type u)) :
    IsLimit (zariskiSheafEquivInverseCone X F) :=
  (IsLimit.postcomposeHomEquiv (affineOpensInverseObjIso X F) _).symm
    (Scheme.isLimitAffineOpensCone X ((zariskiSheafEquiv R).inverse.obj F))

/-- The value at `X` of the extended sheaf `(zariskiSheafEquiv R).inverse.obj F` is the limit of
the values `F(Γ(U))` over the affine opens `U` of `X`. -/
noncomputable def zariskiSheafEquivInverseObjIso (F : Sheaf (zariskiTopology R) (Type u)) :
    ((zariskiSheafEquiv R).inverse.obj F).obj.obj (op X) ≅
      limit ((affineOpensAlgΓ X).op ⋙ F.obj) :=
  (isLimitZariskiSheafEquivInverseCone X F).conePointUniqueUpToIso (limit.isLimit _)

/-- The projections of `zariskiSheafEquivInverseObjIso` are those of
`zariskiSheafEquivInverseCone`. -/
@[reassoc (attr := simp)]
theorem zariskiSheafEquivInverseObjIso_hom_π (F : Sheaf (zariskiTopology R) (Type u))
    (U : X.left.affineOpensᵒᵖ) :
    (zariskiSheafEquivInverseObjIso X F).hom ≫ limit.π _ U =
      (zariskiSheafEquivInverseCone X F).π.app U :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

/-- `zariskiSheafEquivInverseObjIso` is natural in the algebraic Zariski sheaf `F`. -/
@[reassoc]
theorem zariskiSheafEquivInverseObjIso_naturality {F F' : Sheaf (zariskiTopology R) (Type u)}
    (φ : F ⟶ F') :
    ((zariskiSheafEquiv R).inverse.map φ).hom.app (op X) ≫
        (zariskiSheafEquivInverseObjIso X F').hom =
      (zariskiSheafEquivInverseObjIso X F).hom ≫
        limMap (Functor.whiskerLeft (affineOpensAlgΓ X).op φ.hom) := by
  refine limit.hom_ext fun U ↦ ?_
  rw [Category.assoc, Category.assoc, limMap_π, zariskiSheafEquivInverseObjIso_hom_π,
    ← Category.assoc (zariskiSheafEquivInverseObjIso X F).hom,
    zariskiSheafEquivInverseObjIso_hom_π]
  simp only [zariskiSheafEquivInverseCone, Cone.postcompose_obj_π, NatTrans.comp_app,
    Functor.const_obj_obj, Scheme.affineOpensCone_π_app, affineOpensInverseObjIso_hom_app]
  -- Move the components of the extended map past both restrictions, by naturality.
  have hT := ((zariskiSheafEquiv R).inverse.map φ).hom.naturality_assoc
  exact ((hT _ _).symm.trans <| congrArg (_ ≫ ·) <| (hT _ _).symm.trans <| congrArg (_ ≫ ·) <|
      NatTrans.congr_app (inverseObjRestrictIso_hom_naturality φ)
        (op ((affineOpensAlgΓ X).obj U.unop))).trans
    (by
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
      exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

end TauCeti.CommAlgCat
