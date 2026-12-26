/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.CategoryTheory.Abelian.FunctorialResolution
public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.Topology.Sheaves.Skyscraper
public import TauCeti.Topology.Sheaves.Flasque.Products
import TauCeti.Topology.Sheaves.Stalks
import scripts.DocRoles

set_option doc.verso true

/-!
# The Godement sheaf and the canonical flasque embedding

Let $`C` be a category with colimits and products, and $`X` a topological space. Taking all stalks
of a sheaf is a functor
$`\operatorname{stalksFunctor}(C, X) : \operatorname{Sheaf}(X, C) \longrightarrow (X \to C)` to
families of objects indexed by the points of $`X`. It has the right adjoint
{forward (full := TauCeti.Topology.skyscraperProductFunctor)}`skyscraperProductFunctor` applied to
$`C` and $`X`, which sends a family $`M` to the product $`\prod_x (i_x)_* (M(x))` of the skyscraper
sheaves at the points of $`X`
({forward (full := TauCeti.Topology.stalksSkyscraperProductAdjunction)}`stalksSkyscraperProductAdjunction`).
Informally, families indexed by $`X` are the sheaves on $`X` with the discrete topology, and this is
the adjunction $`f^* \dashv f_*` for the identity map $`f` from $`X` with the discrete topology to
$`X`.

The composite
$`\operatorname{godement}(C, X) = \operatorname{stalksFunctor}(C, X) \ggg \operatorname{skyscraperProductFunctor}(C, X)`
is the *Godement sheaf* functor $`F \mapsto \prod_x (i_x)_* F_x`, whose coordinate at $`x` on a
morphism is the induced morphism of skyscraper sheaves
({forward (full := TauCeti.Topology.godement_map_π)}`godement_map_π`). Whenever $`C` has zero
morphisms, colimits, and products, {forward (full := TauCeti.Topology.godement)}`godement` applied
to $`C` and $`X` is local, sending morphisms that vanish on all opens inside $`V` to morphisms that
vanish on all opens inside $`V`
({forward (full := TauCeti.Topology.godement_map_app_eq_zero_of_app_eq_zero)}`godement_map_app_eq_zero_of_app_eq_zero`);
when $`C` is abelian, it is also additive
({forward (full := TauCeti.Topology.additive_godement)}`additive_godement`). The unit of the
adjunction is the canonical morphism {forward (full := TauCeti.Topology.toGodement)}`toGodement`
applied to $`C` and $`X`, from $`F` to $`\operatorname{godement}(C, X, F)`
({forward (full := TauCeti.Topology.toGodement_eq_unit)}`toGodement_eq_unit`), whose coordinate at
$`x` sends a section over an open containing $`x` to its germ at $`x`
({forward (full := TauCeti.Topology.toGodement_app_π_hom_app)}`toGodement_app_π_hom_app`), as the
unit of the adjunction between the stalk at $`x` and the skyscraper sheaf at $`x` does
({name}`TauCeti.Topology.stalkSkyscraperSheafAdjunction_unit_app_hom_app`).

A product of skyscraper sheaves whose values admit morphisms from the terminal object is flasque
({forward (full := TauCeti.Topology.isFlasque_skyscraperProductFunctor_obj)}`isFlasque_skyscraperProductFunctor_obj`):
the restriction maps of each skyscraper presheaf are then split epimorphisms
({name}`TauCeti.Topology.isSplitEpi_skyscraperPresheaf_map`), and so are their products. In
particular, when $`C` has a zero object every Godement sheaf is flasque
({forward (full := TauCeti.Topology.isFlasque_godement_obj)}`isFlasque_godement_obj`). At each point
$`x` the map of stalks $`F_x \longrightarrow (\operatorname{godement}(C, X, F))_x` is a split
monomorphism, retracted through the coordinate at $`x`
({forward (full := TauCeti.Topology.isSplitMono_stalkFunctor_map_toGodement_app)}`isSplitMono_stalkFunctor_map_toGodement_app`),
so for sheaves valued in a concrete category with the usual stalk hypotheses
{forward (full := TauCeti.Topology.toGodement)}`toGodement` applied to $`C` and $`X` is a
monomorphism ({forward (full := TauCeti.Topology.mono_toGodement_app)}`mono_toGodement_app`). Thus,
when $`C` also has a zero object, as for modules over a ring or abelian groups, every such sheaf
embeds functorially in a flasque sheaf.

Iterating this embedding on cokernels gives the _Godement resolution_
$`F \longrightarrow G^0(F) \longrightarrow G^1(F) \longrightarrow \cdots`
({forward (full := TauCeti.Topology.godementResolution)}`godementResolution` applied to $`C` and
$`X`), where $`G^0(F) = \operatorname{godement}(C, X, F)`,
$`Z^1 = \operatorname{coker}(F \longrightarrow G^0(F))`,
$`G^1(F) = \operatorname{godement}(C, X, Z^1)`, and so on. It is the resolution
{name}`CategoryTheory.NatTrans.resolution` of the natural monomorphism
{forward (full := TauCeti.Topology.toGodement)}`toGodement` applied to $`C` and $`X`, so for sheaves
valued in an abelian concrete category with the usual stalk hypotheses its augmentation
{forward (full := TauCeti.Topology.toGodementResolution)}`toGodementResolution` applied to $`C` and
$`X` from $`F` placed in degree $`0` is a quasi-isomorphism
({forward (full := TauCeti.Topology.quasiIso_toGodementResolution_app)}`quasiIso_toGodementResolution_app`),
and all its terms are flasque
({forward (full := TauCeti.Topology.isFlasque_godementResolution_obj_X)}`isFlasque_godementResolution_obj_X`).

## Main definitions

* {forward}`TauCeti.Topology.stalksFunctor` $`C` $`X`: the family of all stalks of a sheaf.
* {forward}`TauCeti.Topology.skyscraperProductFunctor` $`C` $`X`: the product of skyscraper sheaves
  of a family.
* {forward}`TauCeti.Topology.stalksSkyscraperProductAdjunction` $`C` $`X`: the adjunction between
  them.
* {forward}`TauCeti.Topology.godement` $`C` $`X`: the Godement sheaf functor
  $`F \mapsto \prod_x (i_x)_* F_x`.
* {forward}`TauCeti.Topology.toGodement` $`C` $`X`: the canonical morphism
  $`F \longrightarrow \operatorname{godement}(C, X, F)`.
* {forward}`TauCeti.Topology.godementResolution` $`C` $`X`: the Godement resolution, as a functor to
  cochain complexes of sheaves.
* {forward}`TauCeti.Topology.toGodementResolution` $`C` $`X`: its augmentation.

## Main results

* {forward}`TauCeti.Topology.godement_map_π`: the coordinates of the Godement sheaf of a morphism.
* {forward}`TauCeti.Topology.godement_map_app_eq_zero_of_app_eq_zero`: locality of the Godement
  functor for categories with zero morphisms, colimits, and products.
* {forward}`TauCeti.Topology.additive_godement`: additivity of the Godement functor for abelian
  targets.
* {forward}`TauCeti.Topology.toGodement_app_π`: the coordinate of
  {forward (full := TauCeti.Topology.toGodement)}`toGodement` at $`x` is the unit of the adjunction
  between the stalk at $`x` and the skyscraper sheaf at $`x`.
* {forward}`TauCeti.Topology.toGodement_app_π_hom_app`: this coordinate sends a section to its germ
  at $`x`.
* {forward}`TauCeti.Topology.isFlasque_skyscraperProductFunctor_obj`: products of skyscraper sheaves
  are flasque.
* {forward}`TauCeti.Topology.isFlasque_godement_obj`: Godement sheaves are flasque.
* {forward}`TauCeti.Topology.isSplitMono_stalkFunctor_map_toGodement_app`:
  {forward (full := TauCeti.Topology.toGodement)}`toGodement` is a split monomorphism on stalks.
* {forward}`TauCeti.Topology.mono_toGodement_app`:
  {forward (full := TauCeti.Topology.toGodement)}`toGodement` is a monomorphism for sheaves valued
  in a concrete category.
* {forward}`TauCeti.Topology.quasiIso_toGodementResolution_app`: the Godement resolution of a sheaf
  of modules or abelian groups is a resolution.
* {forward}`TauCeti.Topology.isFlasque_godementResolution_obj_X`: the terms of the Godement
  resolution are flasque.

## References

* R. Godement, _Topologie algébrique et théorie des faisceaux_, Chapitre II, §4.3.
* The Stacks Project, Cohomology of Sheaves, Section 20.30 (Godement resolution), tag 0FKR.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

namespace TauCeti.Topology

section Adjunction

variable (C : Type*) [Category.{u} C] (X : TopCat.{u})

section Stalks

variable [HasColimits C]

/-- The family of all stalks of a sheaf on {lean}`X`, as a functor to families of objects of
{lean}`C` indexed by the points of {lean}`X`. -/
@[expose] def stalksFunctor : X.Sheaf C ⥤ (X → C) :=
  Functor.pi' fun x ↦ TopCat.Sheaf.forget C X ⋙ TopCat.Presheaf.stalkFunctor C x

/-- The value of {lean}`stalksFunctor C X` on {lean}`F` at {lean}`x` is the stalk of {lean}`F` at
{lean}`x`. -/
@[simp]
theorem stalksFunctor_obj (F : X.Sheaf C) (x : X) :
    (stalksFunctor C X).obj F x = F.presheaf.stalk x :=
  rfl

/-- The value of {lean}`stalksFunctor C X` on a morphism at {lean}`x` is its map of stalks at
{lean}`x`. -/
@[simp]
theorem stalksFunctor_map {F G : X.Sheaf C} (α : F ⟶ G) (x : X) :
    (stalksFunctor C X).map α x = (TopCat.Presheaf.stalkFunctor C x).map α.hom :=
  rfl

end Stalks

variable [HasProducts.{u} C]

open scoped Classical in
/-- The product $`\prod_x (i_x)_* (M(x))` of the skyscraper sheaves at the points of {lean}`X` of a
family $`M` of objects of {lean}`C`, as a functor of the family. This is Mathlib's composite
{lean}`Functor.pi (fun x ↦ skyscraperSheafFunctor (C := C) x) ⋙ Pi.functor X`,
whose functor laws it reuses; its values are restated so that they are reducibly products over
$`x \mapsto (i_x)_* (M(x))`, which the projections {name}`Pi.π` below are stated for. -/
abbrev skyscraperProductFunctor : (X → C) ⥤ X.Sheaf C where
  obj M := ∏ᶜ fun x ↦ (skyscraperSheafFunctor x).obj (M x)
  map f := Limits.Pi.map fun x ↦ (skyscraperSheafFunctor x).map (f x)
  map_id := (Functor.pi (fun x ↦ skyscraperSheafFunctor x) ⋙ Pi.functor X).map_id
  map_comp := (Functor.pi (fun x ↦ skyscraperSheafFunctor x) ⋙ Pi.functor X).map_comp

open scoped Classical in
/-- The value of {lean}`skyscraperProductFunctor C X` on {lean}`M` is the product of the skyscraper
sheaves $`(i_x)_* (M(x))`. -/
@[simp]
theorem skyscraperProductFunctor_obj (M : X → C) :
    (skyscraperProductFunctor C X).obj M = ∏ᶜ fun x ↦ (skyscraperSheafFunctor x).obj (M x) :=
  rfl

open scoped Classical in
/-- The value of {lean}`skyscraperProductFunctor C X` on a morphism of families is the product of
the induced morphisms of skyscraper sheaves. -/
@[simp]
theorem skyscraperProductFunctor_map {M N : X → C} (f : M ⟶ N) :
    (skyscraperProductFunctor C X).map f =
      Limits.Pi.map fun x ↦ (skyscraperSheafFunctor x).map (f x) :=
  rfl

variable [HasColimits C]

open scoped Classical in
/-- Morphisms from a sheaf {lean}`F` to $`\prod_x (i_x)_* (M(x))` are families of morphisms
$`F_x \longrightarrow M x`. -/
private def homEquiv (F : X.Sheaf C) (M : X → C) :
    ((stalksFunctor C X).obj F ⟶ M) ≃ (F ⟶ (skyscraperProductFunctor C X).obj M) where
  toFun f := Pi.lift fun x ↦ (stalkSkyscraperSheafAdjunction x).homEquiv _ _ (f x)
  invFun g x := ((stalkSkyscraperSheafAdjunction x).homEquiv _ _).symm
    (g ≫ Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (M y)) x)
  left_inv f := funext fun x ↦ by
    dsimp only [skyscraperProductFunctor_obj]
    rw [Pi.lift_comp_π]
    exact Equiv.symm_apply_apply _ _
  right_inv g := Pi.hom_ext _ _ fun x ↦ by
    dsimp only [skyscraperProductFunctor_obj]
    rw [Pi.lift_comp_π]
    exact Equiv.apply_symm_apply _ _

open scoped Classical in
private theorem homEquiv_apply_π {F : X.Sheaf C} {M : X → C}
    (f : (stalksFunctor C X).obj F ⟶ M) (x : X) :
    homEquiv C X F M f ≫ Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (M y)) x =
      (stalkSkyscraperSheafAdjunction x).homEquiv _ _ (f x) :=
  Pi.lift_comp_π _ x

open scoped Classical in
private theorem homEquiv_symm_apply {F : X.Sheaf C} {M : X → C}
    (g : F ⟶ (skyscraperProductFunctor C X).obj M) (x : X) :
    (homEquiv C X F M).symm g x = ((stalkSkyscraperSheafAdjunction x).homEquiv _ _).symm
      (g ≫ Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (M y)) x) :=
  rfl

open scoped Classical in
/-- Taking all stalks is left adjoint to the product of skyscraper sheaves: a morphism from a
sheaf $`F` to $`\prod_x (i_x)_* (M(x))` is a family of morphisms $`F_x \longrightarrow M x`. -/
def stalksSkyscraperProductAdjunction :
    stalksFunctor C X ⊣ skyscraperProductFunctor C X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv C X
      homEquiv_naturality_left_symm f g := funext fun x ↦ by
        rw [Pi.comp_apply, homEquiv_symm_apply, homEquiv_symm_apply, Category.assoc,
          Adjunction.homEquiv_naturality_left_symm]
        rfl
      homEquiv_naturality_right f g := Pi.hom_ext _ _ fun x ↦ by
        rw [homEquiv_apply_π, Category.assoc, Limits.Pi.map_π,
          ← Category.assoc, homEquiv_apply_π, Pi.comp_apply]
        exact Adjunction.homEquiv_naturality_right _ _ _ }

open scoped Classical in
/-- The coordinate at {lean}`x` of the morphism $`F \longrightarrow \prod_x (i_x)_* (M(x))`
corresponding to a family of morphisms $`F_x \longrightarrow M x` is the morphism
$`F \longrightarrow (i_x)_* (M(x))` corresponding to its member at {lean}`x`. -/
@[reassoc (attr := simp)]
theorem stalksSkyscraperProductAdjunction_homEquiv_apply_π {F : X.Sheaf C} {M : X → C}
    (f : (stalksFunctor C X).obj F ⟶ M) (x : X) :
    (stalksSkyscraperProductAdjunction C X).homEquiv F M f ≫
        Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (M y)) x =
      (stalkSkyscraperSheafAdjunction x).homEquiv _ _ (f x) := by
  rw [stalksSkyscraperProductAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact homEquiv_apply_π C X f x

open scoped Classical in
/-- The family of morphisms $`F_x \longrightarrow M x` corresponding to a morphism
$`F \longrightarrow \prod_x (i_x)_* (M(x))` consists of the morphisms corresponding to its
coordinates. -/
@[simp]
theorem stalksSkyscraperProductAdjunction_homEquiv_symm_apply {F : X.Sheaf C} {M : X → C}
    (g : F ⟶ (skyscraperProductFunctor C X).obj M) (x : X) :
    ((stalksSkyscraperProductAdjunction C X).homEquiv F M).symm g x =
      ((stalkSkyscraperSheafAdjunction x).homEquiv _ _).symm
        (g ≫ Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (M y)) x) := by
  rw [stalksSkyscraperProductAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact homEquiv_symm_apply C X g x

open scoped Classical in
/-- The counit of {name}`stalksSkyscraperProductAdjunction` at a family {lean}`M` is, at {lean}`x`,
the stalk at {lean}`x` of the coordinate at {lean}`x`, followed by the counit
$`((i_x)_* (M(x)))_x \longrightarrow M(x)` of the adjunction between the stalk at {lean}`x` and the
skyscraper sheaf at {lean}`x`. -/
theorem stalksSkyscraperProductAdjunction_counit_app_apply (M : X → C) (x : X) :
    (stalksSkyscraperProductAdjunction C X).counit.app M x =
      (TopCat.Presheaf.stalkFunctor C x).map
          (Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (M y)) x).hom ≫
        (stalkSkyscraperSheafAdjunction x).counit.app (M x) := by
  rw [← Adjunction.homEquiv_symm_id, stalksSkyscraperProductAdjunction_homEquiv_symm_apply,
    Category.id_comp]
  exact (stalkSkyscraperSheafAdjunction (C := C) x).homEquiv_counit _ _ _

/-- The _Godement sheaf_ functor $`F \mapsto \prod_x (i_x)_* F_x`: the product over the points $`x`
of {lean}`X` of the skyscraper sheaves at $`x` with value the stalk of $`F` at $`x`. -/
@[expose] def godement : X.Sheaf C ⥤ X.Sheaf C :=
  stalksFunctor C X ⋙ skyscraperProductFunctor C X

open scoped Classical in
/-- The Godement sheaf of {lean}`F` is the product of the skyscraper sheaves $`(i_x)_* F_x`. -/
@[simp]
theorem godement_obj (F : X.Sheaf C) :
    (godement C X).obj F = ∏ᶜ fun x ↦ (skyscraperSheafFunctor x).obj (F.presheaf.stalk x) :=
  rfl

open scoped Classical in
/-- The coordinate at {lean}`x` of the Godement sheaf of a morphism {lean}`α` is the morphism of
skyscraper sheaves at {lean}`x` induced by the map of stalks of {lean}`α` at {lean}`x`. -/
@[reassoc (attr := simp)]
theorem godement_map_π {F G : X.Sheaf C} (α : F ⟶ G) (x : X) :
    (godement C X).map α ≫ Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (G.presheaf.stalk y)) x =
      Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (F.presheaf.stalk y)) x ≫
        (skyscraperSheafFunctor x).map ((TopCat.Presheaf.stalkFunctor C x).map α.hom) :=
  Limits.Pi.map_π
    (fun y ↦ (skyscraperSheafFunctor y).map ((TopCat.Presheaf.stalkFunctor C y).map α.hom)) x

/-- The canonical morphism $`F \longrightarrow \prod_x (i_x)_* F_x` from a sheaf to its Godement
sheaf, the unit of {name}`stalksSkyscraperProductAdjunction`. -/
def toGodement : 𝟭 (X.Sheaf C) ⟶ godement C X :=
  (stalksSkyscraperProductAdjunction C X).unit

/-- {lean}`toGodement C X` is the unit of {name}`stalksSkyscraperProductAdjunction`. -/
theorem toGodement_eq_unit : toGodement C X = (stalksSkyscraperProductAdjunction C X).unit :=
  (rfl)

open scoped Classical in
/-- The coordinate at {lean}`x` of $`F \longrightarrow \prod_x (i_x)_* F_x` is the unit
$`F \longrightarrow (i_x)_* F_x` of the adjunction between the stalk at {lean}`x` and the skyscraper
sheaf at {lean}`x`. -/
@[reassoc (attr := simp)]
theorem toGodement_app_π (F : X.Sheaf C) (x : X) :
    (toGodement C X).app F ≫ Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (F.presheaf.stalk y)) x =
      (stalkSkyscraperSheafAdjunction x).unit.app F := by
  have h :=
    stalksSkyscraperProductAdjunction_homEquiv_apply_π C X (𝟙 ((stalksFunctor C X).obj F)) x
  rw [Adjunction.homEquiv_id] at h
  exact h.trans ((stalkSkyscraperSheafAdjunction x).homEquiv_id F)

open scoped Classical in
/-- The coordinate at {lean}`x` of $`F \longrightarrow \prod_x (i_x)_* F_x` sends a section over an
open {lean}`U` containing {lean}`x` to its germ at {lean}`x`. -/
theorem toGodement_app_π_hom_app (F : X.Sheaf C) (x : X) (U : Opens X) (hx : x ∈ U) :
    ((toGodement C X).app F ≫
        Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (F.presheaf.stalk y)) x).hom.app (op U) =
      F.presheaf.germ U x hx ≫ eqToHom (ite_eq_left hx).symm := by
  rw [toGodement_app_π, stalkSkyscraperSheafAdjunction_unit_app_hom_app]

end Adjunction

section Flasque

variable (C : Type*) [Category.{u} C] (X : TopCat.{u}) [HasProducts.{u} C]

open scoped Classical in
/-- A product of skyscraper sheaves is flasque when each value $`M(x)` admits a morphism from the
terminal object, as in a category with a zero object. -/
instance isFlasque_skyscraperProductFunctor_obj (M : X → C)
    [∀ x, IsSplitEpi (terminalIsTerminal.from (M x))] :
    ((skyscraperProductFunctor C X).obj M).IsFlasque :=
  -- Products of sheaves are computed in presheaves.
  have : (∏ᶜ fun x ↦
      (TopCat.Sheaf.forget C X).obj ((skyscraperSheafFunctor x).obj (M x))).IsFlasque :=
    TopCat.Presheaf.isFlasque_piObj_of_isSplitEpi _ fun x _ _ i ↦
      isSplitEpi_skyscraperPresheaf_map x (M x) i
  .of_iso (PreservesProduct.iso (TopCat.Sheaf.forget C X) _).symm

/-- The Godement sheaf of a sheaf valued in a category with a zero object is flasque. -/
instance isFlasque_godement_obj [HasZeroObject C] [HasColimits C] (F : X.Sheaf C) :
    ((godement C X).obj F).IsFlasque :=
  -- The terminal object is a zero object, so it maps to every stalk.
  have (A : C) : IsSplitEpi (terminalIsTerminal.from A) :=
    ⟨⟨((isZero_zero C).of_iso HasZeroObject.zeroIsoTerminal.symm).to_ A,
      terminalIsTerminal.hom_ext _ _⟩⟩
  isFlasque_skyscraperProductFunctor_obj C X _

end Flasque

section Mono

variable (C : Type*) [Category.{u} C] [HasColimits C] [HasProducts.{u} C] (X : TopCat.{u})

/-- On the stalk at {lean}`x`, the canonical morphism $`F \longrightarrow \prod_x (i_x)_* F_x` is a
split monomorphism: it is retracted by the counit of {name}`stalksSkyscraperProductAdjunction` at
{lean}`x`, that is, by the stalk at {lean}`x` of the coordinate at {lean}`x` followed by the counit
$`((i_x)_* F_x)_x \longrightarrow F_x` ({name}`stalksSkyscraperProductAdjunction_counit_app_apply`).
-/
instance isSplitMono_stalkFunctor_map_toGodement_app (F : X.Sheaf C) (x : X) :
    IsSplitMono ((TopCat.Presheaf.stalkFunctor C x).map ((toGodement C X).app F).hom) :=
  ⟨⟨(stalksSkyscraperProductAdjunction C X).counit.app ((stalksFunctor C X).obj F) x,
    -- The triangle identity, evaluated at `x`: composition and identities of families are
    -- pointwise, and `stalksFunctor` takes stalks pointwise.
    congrFun ((stalksSkyscraperProductAdjunction C X).left_triangle_components F) x⟩⟩

section Concrete

variable {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [instCC : ConcreteCategory.{u} C FC] [PreservesFilteredColimits (CategoryTheory.forget C)]
  [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]

include instCC in
/-- For sheaves valued in a concrete category with the usual stalk hypotheses, such as modules over
a ring or abelian groups, the canonical morphism $`F \longrightarrow \prod_x (i_x)_* F_x` is a
monomorphism: a section is determined by its germs. -/
instance mono_toGodement_app (F : X.Sheaf C) : Mono ((toGodement C X).app F) :=
  TopCat.Presheaf.mono_of_stalk_mono _

end Concrete

end Mono

section Additive

variable (C : Type*) [Category.{u} C] [Abelian C] [HasColimits C] [HasProducts.{u} C]
  (X : TopCat.{u})

open scoped Classical in
/-- The Godement functor on sheaves valued in an abelian category is additive. -/
instance additive_godement : (godement C X).Additive where
  map_add {F G} α β := by
    refine Pi.hom_ext _ _ fun x ↦ ?_
    have hsky : (skyscraperSheafFunctor x).map
          ((TopCat.Presheaf.stalkFunctor C x).map (α + β).hom) =
        (skyscraperSheafFunctor x).map ((TopCat.Presheaf.stalkFunctor C x).map α.hom) +
          (skyscraperSheafFunctor x).map ((TopCat.Presheaf.stalkFunctor C x).map β.hom) := by
      rw [← Functor.map_add]
      exact congrArg (skyscraperSheafFunctor x).map (TopCat.Presheaf.stalkFunctor C x).map_add
    -- `godement` and `Presheaf.stalk` are semireducible, so `trans` avoids `simp`/`rw`
    -- implicit-transparency mismatches across `godement_map_π`.
    exact ((godement_map_π C X (α + β) x).trans
      ((congrArg _ hsky).trans (Preadditive.comp_add _ _ _ _ _ _))).trans
      ((Preadditive.add_comp _ _ _ ((godement C X).map α) ((godement C X).map β) _).trans
        (congrArg₂ (· + ·) (godement_map_π C X α x) (godement_map_π C X β x))).symm

end Additive

section Locality

variable {C : Type*} [Category.{u} C] [HasZeroMorphisms C] [HasColimits C] [HasProducts.{u} C]
  {X : TopCat.{u}}

/-- Locality of the Godement functor: if $`\alpha : F \longrightarrow G` vanishes on all opens
inside {lean}`V`, then so does {lean}`(godement C X).map α`. -/
theorem godement_map_app_eq_zero_of_app_eq_zero {F G : X.Sheaf C} (α : F ⟶ G) {V : Opens X}
    (hα : ∀ ⦃W : Opens X⦄, W ≤ V → α.hom.app (op W) = 0) ⦃W : Opens X⦄ (hW : W ≤ V) :
    ((godement C X).map α).hom.app (op W) = 0 := by
  classical
  let fam : X → X.Sheaf C := fun y ↦ (skyscraperSheafFunctor y).obj (G.presheaf.stalk y)
  let evW : X.Sheaf C ⥤ C :=
    sheafToPresheaf (Opens.grothendieckTopology X) C ⋙ (evaluation (Opens X)ᵒᵖ C).obj (op W)
  have hlim : IsLimit (evW.mapCone (limit.cone (Discrete.functor fam))) :=
    isLimitOfPreserves evW (limit.isLimit (Discrete.functor fam))
  rw [← evaluation_obj_map,
    ← ObjectProperty.ι_map (TopCat.Presheaf.IsSheaf (X := X)),
    ← Functor.comp_map]
  refine hlim.hom_ext fun ⟨y⟩ ↦ ?_
  have hπcone :
      (evW.mapCone (limit.cone (Discrete.functor fam))).π.app ⟨y⟩ = evW.map (Pi.π fam y) := by
    rw [Functor.mapCone_π_app, limit.cone_π]
  refine ((congrArg (evW.map ((godement C X).map α) ≫ ·) hπcone).trans
    ((evW.map_comp ((godement C X).map α) (Pi.π fam y)).symm.trans ?_)).trans zero_comp.symm
  by_cases hyW : y ∈ W
  · have hstalk := TopCat.Presheaf.stalkFunctor_map_eq_zero_of_app_eq_zero α.hom hα (hW hyW)
    have hskyW : evW.map ((skyscraperSheafFunctor y).map
        ((TopCat.Presheaf.stalkFunctor C y).map α.hom)) = 0 := by
      dsimp only [evW]
      rw [hstalk, Functor.comp_map, ObjectProperty.ι_map, evaluation_obj_map,
        skyscraperSheafFunctor_map_hom_app_of_mem y 0 hyW, zero_comp, comp_zero]
    exact (congrArg evW.map (godement_map_π C X α y)).trans
      ((evW.map_comp _ _).trans ((congrArg (_ ≫ ·) hskyW).trans comp_zero))
  · exact (isTerminalSkyscraperSheafObjObjOfNotMem hyW).hom_ext _ _

end Locality

section Resolution

variable (C : Type*) [Category.{u} C] [Abelian C] [HasColimits C] [HasProducts.{u} C]
  (X : TopCat.{u}) [HasSheafify (Opens.grothendieckTopology X) C]

/-- The _Godement resolution_
$`G^0(F) \longrightarrow G^1(F) \longrightarrow G^2(F) \longrightarrow \cdots` of a sheaf $`F`, as a
functor of $`F`: $`G^0(F) = \prod_x (i_x)_* F_x` is the Godement sheaf of $`F`, and $`G^{n+1}(F)` is
the Godement sheaf of the cokernel of $`G^{n-1}(F) \longrightarrow G^n(F)` (of
$`F \longrightarrow G^0(F)` when $`n = 0`). It is the resolution
{name}`CategoryTheory.NatTrans.resolution` of {lean}`toGodement C X`, whose API applies to it. -/
abbrev godementResolution : X.Sheaf C ⥤ CochainComplex (X.Sheaf C) ℕ :=
  (toGodement C X).resolution

/-- The augmentation of the Godement resolution: the canonical morphism $`F \longrightarrow G^0(F)`
from $`F` placed in degree $`0`. For sheaves valued in a concrete category with the usual stalk
hypotheses it is a quasi-isomorphism, by {name}`CategoryTheory.NatTrans.quasiIso_toResolution_app`
and {name}`mono_toGodement_app`. -/
abbrev toGodementResolution :
    CochainComplex.single₀ (X.Sheaf C) ⟶ godementResolution C X :=
  (toGodement C X).toResolution

/-- Every term of the Godement resolution is a Godement sheaf, hence flasque. -/
instance isFlasque_godementResolution_obj_X (F : X.Sheaf C) (n : ℕ) :
    (((godementResolution C X).obj F).X n).IsFlasque := by
  rw [NatTrans.resolution_obj_X]
  infer_instance

section Concrete

variable {FC : C → C → Type*} {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [instCC : ConcreteCategory.{u} C FC] [PreservesFilteredColimits (CategoryTheory.forget C)]
  [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]

include instCC in
/-- For sheaves valued in an abelian concrete category with the usual stalk hypotheses, such as
modules over a ring or abelian groups, the Godement resolution of {lean}`F` is a resolution of
{lean}`F`: its augmentation is a quasi-isomorphism. This is the instance
{name}`CategoryTheory.NatTrans.quasiIso_toResolution_app` for the monomorphism
{lean}`toGodement C X`. -/
theorem quasiIso_toGodementResolution_app (F : X.Sheaf C) :
    QuasiIso ((toGodementResolution C X).app F) :=
  inferInstance

end Concrete

end Resolution

end TauCeti.Topology
